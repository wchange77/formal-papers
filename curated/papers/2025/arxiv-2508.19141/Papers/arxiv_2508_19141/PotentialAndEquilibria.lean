module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Chiariotti, Andrea Zanella, "A
   Theory of Goal-Oriented Medium Access: Protocol Design and Distributed Bandit Learning",
   arXiv:2508.19141 (v1), https://arxiv.org/abs/2508.19141. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2508_19141.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2508_19141.BestResponse

/-!
# Non-Convexity, Potential Game Structure, and Nash Equilibrium Convergence in GoMA

Formalizes Section III (`sec:solution`) of Chiariotti and Zanella under standard Lean axioms:

- **Identical-interest potential game (`PotentialFormulation`)**: equips every node with the
  common expected network reward `gomaUtility V p ψ` and establishes exact and ordinal
  potentiality (`isExactPotentialOn_gomaUtility`, `isOrdinalPotentialOn_gomaUtility`) with
  potential function `expectedReward V p ψ`.
- **Non-convexity of the discrete GoMA problem (`NonConvexity`)**: defines the Hessian entry
  `negExpectedRewardHessianEntry` and $2 \times 2$ principal minor quadratic form
  `hessianPrincipalMinorQuadForm`, proves the mixed second partial derivative identity at the
  origin (`hasDerivAt_neg_expectedReward_mixed`), proves strict indefiniteness of the $2 \times 2$
  principal minor (`hessianPrincipalMinorQuadForm_indefinite`), and proves directly that
  `fun x ↦ -expectedReward V p ψ x` fails `ConvexOn` on the strategy box
  (`not_convexOn_neg_expectedReward`).
- **Nash equilibrium existence and $\varepsilon$-IBR polynomial step bound
  (`EquilibriumAndConvergence`)**: proves existence of a pure-strategy Nash equilibrium
  maximizing `expectedReward V p ψ` (`exists_isNashEquilibriumOn_goma`), derives explicit reward
  bounds (`expectedReward_le_card_mul_max`, `expectedReward_ge_neg_card_mul_max`), proves the
  $O(1/\varepsilon)$ bound on $\varepsilon$-improvement paths (`epsImprovementPath_length_le`,
  `epsImprovementPath_length_le_nat_floor`, `epsImprovementPath_length_le_explicit`) and
  termination at an $\varepsilon$-Nash equilibrium
  (`exists_epsNashEquilibriumOn_of_maximal_epsImprovementPath`), formalizes actual
  $\varepsilon$-improving best-response steps and paths (`IBRStepOn`, `IsIBRPathOn`,
  `ibrPath_length_le_explicit`, `exists_epsNashEquilibriumOn_of_maximal_ibrPath`), gives a
  counterexample showing an $\varepsilon$-Nash equilibrium need not have expected reward within
  $\varepsilon$ of any Nash equilibrium (`exists_epsNashEquilibrium_far_reward_from_ne`), and
  establishes the finite best-response property on finite threshold grids
  (`finite_best_response_property_threshold_grid`).

## Main declarations

- `gomaUtility`, `isExactPotentialOn_gomaUtility`, `isOrdinalPotentialOn_gomaUtility`
- `negExpectedRewardHessianEntry`, `negExpectedRewardHessianEntry_eq_div`,
  `hessianPrincipalMinorQuadForm`, `hessianPrincipalMinorQuadForm_indefinite`,
  `hasDerivAt_neg_expectedReward_mixed`, `not_convexOn_neg_expectedReward`
- `exists_isNashEquilibriumOn_goma`, `expectedReward_le_card_mul_max`,
  `expectedReward_ge_neg_card_mul_max`, `EpsBetterResponseStepOn`, `IsEpsImprovementPathOn`,
  `epsImprovementPath_length_le`, `epsImprovementPath_length_le_nat_floor`,
  `epsImprovementPath_length_le_explicit`,
  `exists_epsNashEquilibriumOn_of_maximal_epsImprovementPath`, `IBRStepOn`, `ibrStepOn_def`,
  `ibrStepOn_iff`, `IBRStepOn.to_epsBetterResponseStepOn`, `IsIBRPathOn`, `isIBRPathOn_def`,
  `isIBRPathOn_iff`, `IsIBRPathOn.to_isEpsImprovementPathOn`, `ibrPath_length_le_explicit`,
  `exists_epsNashEquilibriumOn_of_maximal_ibrPath`,
  `exists_epsNashEquilibrium_far_reward_from_ne`,
  `finite_best_response_property_threshold_grid`

## Source correspondence

- `paper.tex` (`arXiv:2508.19141v1`), Section III (`sec:solution`),
  Lemma 1 (`lm:discrete_nonconvexity`), Equations (7)–(8), and Theorem 1 (`th:nash_discrete`).

## Formalization Notes

- Theorem 1 (`th:nash_discrete`, line 285) glosses an $\varepsilon$-Nash equilibrium as "a
  solution with an expected reward within $\varepsilon$ from that of an NE". Under the standard
  unilateral-deviation definition (`GameTheory.IsEpsNashEquilibriumOn`), every unilateral
  deviation gain is at most $\varepsilon$, which does not bound the expected reward within
  $\varepsilon$ of a Nash equilibrium: `exists_epsNashEquilibrium_far_reward_from_ne` constructs a
  4-node instance with $V = \{1\}$, $\psi = 1/100$, $\varepsilon = 1/50$, and an
  $\varepsilon$-Nash equilibrium $x \equiv 99/100$ having negative expected reward strictly below
  $-\varepsilon$, whereas every exact Nash equilibrium achieves nonnegative expected reward, so
  the reward gap strictly exceeds $\varepsilon$.
-/

public section

namespace Papers.arxiv_2508_19141

open scoped BigOperators

section PotentialFormulation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Identical-interest utility for the discrete push-based GoMA game: every node `i : ι`
receives the common network expected reward `expectedReward V p ψ x`. -/
def gomaUtility (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) : ι → (ι → ℝ → ℝ) → ℝ :=
  fun _ x ↦ expectedReward V p ψ x

/-- Definitional equality for `gomaUtility`. -/
theorem gomaUtility_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    gomaUtility V p ψ = fun _ x ↦ expectedReward V p ψ x := by
  unfold gomaUtility
  rfl

/-- Pointwise evaluation of `gomaUtility`. -/
@[simp, grind =]
theorem gomaUtility_apply (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) (i : ι) (x : ι → ℝ → ℝ) :
    gomaUtility V p ψ i x = expectedReward V p ψ x := by
  unfold gomaUtility
  rfl

/-- Unconstrained exact potentiality of `gomaUtility V p ψ` with potential
`expectedReward V p ψ`. -/
theorem isExactPotential_gomaUtility (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    GameTheory.IsExactPotential (gomaUtility V p ψ) (expectedReward V p ψ) :=
  fun _ _ _ ↦ by simp only [gomaUtility_apply]

/-- The discrete push-based GoMA game `gomaUtility V p ψ` is an exact potential game on
`strategyBox ι V` with exact potential `expectedReward V p ψ`. -/
theorem isExactPotentialOn_gomaUtility (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    GameTheory.IsExactPotentialOn (strategyBox ι V) (gomaUtility V p ψ)
      (expectedReward V p ψ) :=
  (isExactPotential_gomaUtility V p ψ).isExactPotentialOn (strategyBox ι V)

/-- The discrete push-based GoMA game `gomaUtility V p ψ` is an ordinal potential game on
`strategyBox ι V` with ordinal potential `expectedReward V p ψ`. -/
theorem isOrdinalPotentialOn_gomaUtility (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    GameTheory.IsOrdinalPotentialOn (strategyBox ι V) (gomaUtility V p ψ)
      (expectedReward V p ψ) :=
  (isExactPotentialOn_gomaUtility V p ψ).isOrdinalPotentialOn

end PotentialFormulation

section NonConvexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second partial derivative entry of `-expectedReward V p ψ`: equals `0` on the diagonal `m = n`
and $(u + v) p_{n,v} p_{m,u} \prod_{\ell \notin \{n, m\}} (1 - \bar{x}_\ell)$ when `m ≠ n`. -/
def negExpectedRewardHessianEntry (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    (n : ι) (v : ℝ) (m : ι) (u : ℝ) : ℝ :=
  if m = n then 0
  else (u + v) * p n v * p m u *
    ∏ l ∈ (Finset.univ.erase n).erase m, (1 - expectedTxProb V (p l) (x l))

/-- Definitional equality for `negExpectedRewardHessianEntry`. -/
theorem negExpectedRewardHessianEntry_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ) :
    negExpectedRewardHessianEntry V p x = fun n v m u ↦
      if m = n then 0
      else (u + v) * p n v * p m u *
        ∏ l ∈ (Finset.univ.erase n).erase m, (1 - expectedTxProb V (p l) (x l)) := by
  unfold negExpectedRewardHessianEntry
  rfl

/-- Pointwise evaluation of `negExpectedRewardHessianEntry`. -/
@[simp, grind =]
theorem negExpectedRewardHessianEntry_apply (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    (n : ι) (v : ℝ) (m : ι) (u : ℝ) :
    negExpectedRewardHessianEntry V p x n v m u =
      if m = n then 0
      else (u + v) * p n v * p m u *
        ∏ l ∈ (Finset.univ.erase n).erase m, (1 - expectedTxProb V (p l) (x l)) := by
  unfold negExpectedRewardHessianEntry
  rfl

/-- Diagonal entries of `negExpectedRewardHessianEntry` vanish (`m = n`). -/
theorem negExpectedRewardHessianEntry_self (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    (n : ι) (v u : ℝ) :
    negExpectedRewardHessianEntry V p x n v n u = 0 := by
  simp

/-- Off-diagonal evaluation of `negExpectedRewardHessianEntry` when `m ≠ n`. -/
theorem negExpectedRewardHessianEntry_of_ne (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    {n m : ι} (hmn : m ≠ n) (v u : ℝ) :
    negExpectedRewardHessianEntry V p x n v m u =
      (u + v) * p n v * p m u *
        ∏ l ∈ (Finset.univ.erase n).erase m, (1 - expectedTxProb V (p l) (x l)) := by
  simp [hmn]

/-- Symmetry of `negExpectedRewardHessianEntry` under swapping `(n, v)` and `(m, u)`. -/
theorem negExpectedRewardHessianEntry_symm (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    (n : ι) (v : ℝ) (m : ι) (u : ℝ) :
    negExpectedRewardHessianEntry V p x n v m u =
      negExpectedRewardHessianEntry V p x m u n v := by
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [negExpectedRewardHessianEntry_of_ne V p x hmn,
      negExpectedRewardHessianEntry_of_ne V p x (Ne.symm hmn), Finset.erase_right_comm]
    ring

/-- Quotient representation of `negExpectedRewardHessianEntry` in terms of `otherSilenceProb`
when `m ≠ n` and `expectedTxProb V (p m) (x m) ≠ 1`. -/
theorem negExpectedRewardHessianEntry_eq_div (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    {n m : ι} (hmn : m ≠ n) (hx_m : expectedTxProb V (p m) (x m) ≠ 1) (v u : ℝ) :
    negExpectedRewardHessianEntry V p x n v m u =
      (u + v) * otherSilenceProb V p x n * p n v * p m u *
        (1 - expectedTxProb V (p m) (x m))⁻¹ := by
  rw [negExpectedRewardHessianEntry_of_ne V p x hmn,
    otherSilenceProb_eq_mul_of_ne V p x hmn.symm]
  have hne : 1 - expectedTxProb V (p m) (x m) ≠ 0 := sub_ne_zero.mpr hx_m.symm
  calc
    (u + v) * p n v * p m u *
        ∏ l ∈ (Finset.univ.erase n).erase m, (1 - expectedTxProb V (p l) (x l))
      = ((u + v) * p n v * p m u *
          ∏ l ∈ (Finset.univ.erase n).erase m, (1 - expectedTxProb V (p l) (x l))) *
          ((1 - expectedTxProb V (p m) (x m)) * (1 - expectedTxProb V (p m) (x m))⁻¹) := by
        rw [mul_inv_cancel₀ hne, mul_one]
    _ = (u + v) * ((1 - expectedTxProb V (p m) (x m)) *
          ∏ l ∈ (Finset.univ.erase n).erase m, (1 - expectedTxProb V (p l) (x l))) *
          p n v * p m u * (1 - expectedTxProb V (p m) (x m))⁻¹ := by ring

/-- At the zero strategy profile `fun _ _ ↦ 0`, off-diagonal Hessian entries simplify to
`(u + v) * p n v * p m u`. -/
theorem negExpectedRewardHessianEntry_zero (V : Finset ℝ) (p : ι → ℝ → ℝ)
    (n : ι) (v : ℝ) (m : ι) (u : ℝ) :
    negExpectedRewardHessianEntry V p (fun _ _ ↦ 0) n v m u =
      if m = n then 0 else (u + v) * p n v * p m u := by
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [negExpectedRewardHessianEntry_of_ne V p _ hmn,
      ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]
    have hprod : ∏ l ∈ (Finset.univ.erase n).erase m,
        (1 - expectedTxProb V (p l) (fun _ ↦ 0)) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by simp [expectedTxProb_def]
    rw [hprod, mul_one]

/-- Quadratic form $\mathbf{z}^T \mathbf{M} \mathbf{z}$ of the $2 \times 2$ principal minor
associated with two node-value coordinates `(n, v)` and `(m, u)` at profile `x`. -/
def hessianPrincipalMinorQuadForm (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    (n : ι) (v : ℝ) (m : ι) (u : ℝ) (z₁ z₂ : ℝ) : ℝ :=
  z₁ * (negExpectedRewardHessianEntry V p x n v n v * z₁ +
      negExpectedRewardHessianEntry V p x n v m u * z₂) +
    z₂ * (negExpectedRewardHessianEntry V p x m u n v * z₁ +
      negExpectedRewardHessianEntry V p x m u m u * z₂)

/-- Definitional equality for `hessianPrincipalMinorQuadForm`. -/
theorem hessianPrincipalMinorQuadForm_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ) :
    hessianPrincipalMinorQuadForm V p x = fun n v m u z₁ z₂ ↦
      z₁ * (negExpectedRewardHessianEntry V p x n v n v * z₁ +
          negExpectedRewardHessianEntry V p x n v m u * z₂) +
        z₂ * (negExpectedRewardHessianEntry V p x m u n v * z₁ +
          negExpectedRewardHessianEntry V p x m u m u * z₂) := by
  unfold hessianPrincipalMinorQuadForm
  rfl

/-- Pointwise evaluation of `hessianPrincipalMinorQuadForm`. -/
@[simp, grind =]
theorem hessianPrincipalMinorQuadForm_apply (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    (n : ι) (v : ℝ) (m : ι) (u : ℝ) (z₁ z₂ : ℝ) :
    hessianPrincipalMinorQuadForm V p x n v m u z₁ z₂ =
      z₁ * (negExpectedRewardHessianEntry V p x n v n v * z₁ +
          negExpectedRewardHessianEntry V p x n v m u * z₂) +
        z₂ * (negExpectedRewardHessianEntry V p x m u n v * z₁ +
          negExpectedRewardHessianEntry V p x m u m u * z₂) := by
  unfold hessianPrincipalMinorQuadForm
  rfl

/-- Because the $2 \times 2$ principal minor is hollow and symmetric, its quadratic form
simplifies to `2 * z₁ * z₂ * negExpectedRewardHessianEntry V p x n v m u`. -/
theorem hessianPrincipalMinorQuadForm_eq_two_mul (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    (n : ι) (v : ℝ) (m : ι) (u : ℝ) (z₁ z₂ : ℝ) :
    hessianPrincipalMinorQuadForm V p x n v m u z₁ z₂ =
      2 * z₁ * z₂ * negExpectedRewardHessianEntry V p x n v m u := by
  rw [hessianPrincipalMinorQuadForm_apply, negExpectedRewardHessianEntry_self,
    negExpectedRewardHessianEntry_self, negExpectedRewardHessianEntry_symm V p x m u n v]
  ring

/-- Evaluation of `hessianPrincipalMinorQuadForm` at the zero strategy profile when `m ≠ n`. -/
theorem hessianPrincipalMinorQuadForm_zero_eq (V : Finset ℝ) (p : ι → ℝ → ℝ)
    {n m : ι} (hmn : m ≠ n) (v u z₁ z₂ : ℝ) :
    hessianPrincipalMinorQuadForm V p (fun _ _ ↦ 0) n v m u z₁ z₂ =
      2 * z₁ * z₂ * ((u + v) * p n v * p m u) := by
  rw [hessianPrincipalMinorQuadForm_eq_two_mul, negExpectedRewardHessianEntry_zero,
    ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]

/-- Indefiniteness of the $2 \times 2$ principal minor at the zero strategy profile: for `m ≠ n`,
`0 < u + v`, `0 < p n v`, and `0 < p m u`, the quadratic form is strictly negative at
`(z₁, z₂) = (1, -1)` and strictly positive at `(z₁, z₂) = (1, 1)`. -/
theorem hessianPrincipalMinorQuadForm_indefinite (V : Finset ℝ) (p : ι → ℝ → ℝ)
    {n m : ι} (hmn : m ≠ n) {v u : ℝ}
    (huv : 0 < u + v) (hpn : 0 < p n v) (hpm : 0 < p m u) :
    hessianPrincipalMinorQuadForm V p (fun _ _ ↦ 0) n v m u 1 (-1) < 0 ∧
      0 < hessianPrincipalMinorQuadForm V p (fun _ _ ↦ 0) n v m u 1 1 := by
  have hpos : 0 < (u + v) * p n v * p m u := mul_pos (mul_pos huv hpn) hpm
  rw [hessianPrincipalMinorQuadForm_zero_eq V p hmn,
    hessianPrincipalMinorQuadForm_zero_eq V p hmn]
  exact ⟨by linarith, by linarith⟩

/-- Indicator strategy supported at the single node-value coordinate `(n, v)`. -/
private noncomputable def basisStrategy (n : ι) (v : ℝ) : ι → ℝ → ℝ :=
  fun k w ↦ if k = n ∧ w = v then 1 else 0

omit [Fintype ι] in
private lemma basisStrategy_mem_strategyBox (V : Finset ℝ) (n : ι) (v : ℝ) :
    basisStrategy n v ∈ Set.pi Set.univ (strategyBox ι V) := by
  intro k _ w _
  dsimp only [basisStrategy]
  split_ifs <;> norm_num

/-- Closed-form evaluation of `expectedReward` along two-coordinate perturbations
`fun k w ↦ s * basisStrategy n v k w + t * basisStrategy m u k w` for `n ≠ m` and `v, u ∈ V`. -/
private lemma expectedReward_linearComb_basis (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    {n m : ι} (hnm : n ≠ m) {v u : ℝ} (hv : v ∈ V) (hu : u ∈ V) (s t : ℝ) :
    expectedReward V p ψ (fun k w ↦ s * basisStrategy n v k w + t * basisStrategy m u k w) =
      (v - ψ) * p n v * s + (u - ψ) * p m u * t - (u + v) * p n v * p m u * s * t := by
  let x : ι → ℝ → ℝ := fun k w ↦ s * basisStrategy n v k w + t * basisStrategy m u k w
  have htx_single : ∀ {k : ι} {w₀ : ℝ} {c : ℝ}, w₀ ∈ V →
      (∀ w ∈ V, w ≠ w₀ → x k w = 0) → x k w₀ = c →
      expectedTxProb V (p k) (x k) = c * p k w₀ := by
    intro k w₀ c hw₀ hzero hval
    rw [expectedTxProb_def, Finset.sum_eq_single w₀
      (fun w hw hne ↦ by rw [hzero w hw hne, mul_zero]) (fun h ↦ (h hw₀).elim), hval, mul_comm]
  have htx_n : expectedTxProb V (p n) (x n) = s * p n v :=
    htx_single hv (fun w _ hwv ↦ by simp [x, basisStrategy, hwv, hnm])
      (by simp [x, basisStrategy, hnm])
  have htx_m : expectedTxProb V (p m) (x m) = t * p m u :=
    htx_single hu (fun w _ hwu ↦ by simp [x, basisStrategy, hwu, hnm.symm])
      (by simp [x, basisStrategy, hnm.symm])
  have htx_other : ∀ k : ι, k ≠ n → k ≠ m → expectedTxProb V (p k) (x k) = 0 := fun k hkn hkm ↦ by
    rw [expectedTxProb_def]
    exact Finset.sum_eq_zero fun w _ ↦ by simp [x, basisStrategy, hkn, hkm]
  have hm_mem : m ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hnm.symm, Finset.mem_univ m⟩
  have hsum_tx : ∑ k : ι, expectedTxProb V (p k) (x k) = s * p n v + t * p m u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
      ← Finset.add_sum_erase (Finset.univ.erase n) _ hm_mem, htx_n, htx_m]
    have hrest : ∑ k ∈ (Finset.univ.erase n).erase m, expectedTxProb V (p k) (x k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        htx_other k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
    rw [hrest, add_zero]
  have hsil_n : otherSilenceProb V p x n = 1 - t * p m u := by
    rw [otherSilenceProb_eq_mul_of_ne V p x hnm, htx_m]
    have hprod : ∏ l ∈ (Finset.univ.erase n).erase m, (1 - expectedTxProb V (p l) (x l)) = 1 :=
      Finset.prod_eq_one fun l hl ↦ by
        rw [htx_other l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          (Finset.mem_erase.mp hl).1, sub_zero]
    rw [hprod, mul_one]
  have hsil_m : otherSilenceProb V p x m = 1 - s * p n v := by
    rw [otherSilenceProb_eq_mul_of_ne V p x hnm.symm, htx_n]
    have hprod : ∏ l ∈ (Finset.univ.erase m).erase n, (1 - expectedTxProb V (p l) (x l)) = 1 :=
      Finset.prod_eq_one fun l hl ↦ by
        rw [htx_other l (Finset.mem_erase.mp hl).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1, sub_zero]
    rw [hprod, mul_one]
  have hval_n : ∑ w ∈ V, w * otherSilenceProb V p x n * p n w * x n w =
      v * (1 - t * p m u) * p n v * s := by
    rw [Finset.sum_eq_single v (fun w _ hwv ↦ by simp [x, basisStrategy, hwv, hnm])
      (fun h ↦ (h hv).elim), hsil_n]
    simp [x, basisStrategy, hnm]
  have hval_m : ∑ w ∈ V, w * otherSilenceProb V p x m * p m w * x m w =
      u * (1 - s * p n v) * p m u * t := by
    rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [x, basisStrategy, hwu, hnm.symm])
      (fun h ↦ (h hu).elim), hsil_m]
    simp [x, basisStrategy, hnm.symm]
  have hsum_val : ∑ k : ι, ∑ w ∈ V, w * otherSilenceProb V p x k * p k w * x k w =
      v * (1 - t * p m u) * p n v * s + u * (1 - s * p n v) * p m u * t := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
      ← Finset.add_sum_erase (Finset.univ.erase n) _ hm_mem, hval_n, hval_m]
    have hrest : ∑ k ∈ (Finset.univ.erase n).erase m,
        ∑ w ∈ V, w * otherSilenceProb V p x k * p k w * x k w = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun w _ ↦ by
        simp [x, basisStrategy, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
          (Finset.mem_erase.mp hk).1]
    rw [hrest, add_zero]
  change (∑ k : ι, ∑ w ∈ V, w * otherSilenceProb V p x k * p k w * x k w) -
    ψ * ∑ k : ι, expectedTxProb V (p k) (x k) = _
  rw [hsum_val, hsum_tx]
  ring

/-- Exact mixed second partial derivative of `-expectedReward V p ψ` with respect to `(n, v)` and
`(m, u)` at the zero strategy profile (`n ≠ m`, `v, u ∈ V`), recovering
`negExpectedRewardHessianEntry V p (fun _ _ ↦ 0) n v m u`. -/
theorem hasDerivAt_neg_expectedReward_mixed (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    {n m : ι} (hnm : n ≠ m) {v u : ℝ} (hv : v ∈ V) (hu : u ∈ V) :
    let e₁ : ι → ℝ → ℝ := fun k w ↦ if k = n ∧ w = v then 1 else 0
    let e₂ : ι → ℝ → ℝ := fun k w ↦ if k = m ∧ w = u then 1 else 0
    (∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ -expectedReward V p ψ (fun k w ↦ s * e₁ k w + t * e₂ k w))
      ((ψ - v) * p n v + (u + v) * p n v * p m u * t) 0) ∧
    HasDerivAt (fun t : ℝ ↦ (ψ - v) * p n v + (u + v) * p n v * p m u * t)
      (negExpectedRewardHessianEntry V p (fun _ _ ↦ 0) n v m u) 0 := by
  intro e₁ e₂
  have heq : ∀ s t : ℝ,
      -expectedReward V p ψ (fun k w ↦ s * e₁ k w + t * e₂ k w) =
        ((ψ - v) * p n v + (u + v) * p n v * p m u * t) * s + (ψ - u) * p m u * t := by
    intro s t
    dsimp only [e₁, e₂]
    have hlin := expectedReward_linearComb_basis V p ψ hnm hv hu s t
    change -expectedReward V p ψ
      (fun k w ↦ s * basisStrategy n v k w + t * basisStrategy m u k w) = _
    rw [hlin]
    ring
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hfn : (fun s : ℝ ↦ -expectedReward V p ψ (fun k w ↦ s * e₁ k w + t * e₂ k w)) =
        (fun s : ℝ ↦ ((ψ - v) * p n v + (u + v) * p n v * p m u * t) * s +
          (ψ - u) * p m u * t) := funext fun s ↦ heq s t
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
      ((ψ - v) * p n v + (u + v) * p n v * p m u * t)).add_const ((ψ - u) * p m u * t)
  · rw [negExpectedRewardHessianEntry_zero, ite_eq_right_iff.mpr fun h ↦ (hnm h.symm).elim]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((u + v) * p n v * p m u)).const_add
      ((ψ - v) * p n v)

/-- Whenever two distinct nodes `n ≠ m` have positive-mass values `v, u ∈ V` (`0 < p n v`,
`0 < p m u`) with `0 < u + v`, the minimization objective `fun x ↦ -expectedReward V p ψ x` is
not convex on the strategy box `Set.pi Set.univ (strategyBox ι V)`. -/
theorem not_convexOn_neg_expectedReward (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    {n m : ι} (hnm : n ≠ m) {v u : ℝ} (hv : v ∈ V) (hu : u ∈ V)
    (huv : 0 < u + v) (hpn : 0 < p n v) (hpm : 0 < p m u) :
    ¬ ConvexOn ℝ (Set.pi Set.univ (strategyBox ι V)) (fun x ↦ -expectedReward V p ψ x) := by
  intro hconv
  let x₁ : ι → ℝ → ℝ := basisStrategy n v
  let x₂ : ι → ℝ → ℝ := basisStrategy m u
  have hx₁ : x₁ ∈ Set.pi Set.univ (strategyBox ι V) := basisStrategy_mem_strategyBox V n v
  have hx₂ : x₂ ∈ Set.pi Set.univ (strategyBox ι V) := basisStrategy_mem_strategyBox V m u
  have hx₁_eq : x₁ =
      fun k w ↦ (1 : ℝ) * basisStrategy n v k w + (0 : ℝ) * basisStrategy m u k w := by
    ext k w; simp [x₁]
  have hx₂_eq : x₂ =
      fun k w ↦ (0 : ℝ) * basisStrategy n v k w + (1 : ℝ) * basisStrategy m u k w := by
    ext k w; simp [x₂]
  have hr₁ : expectedReward V p ψ x₁ = (v - ψ) * p n v := by
    rw [hx₁_eq, expectedReward_linearComb_basis V p ψ hnm hv hu 1 0]; ring
  have hr₂ : expectedReward V p ψ x₂ = (u - ψ) * p m u := by
    rw [hx₂_eq, expectedReward_linearComb_basis V p ψ hnm hv hu 0 1]; ring
  have hrmid : expectedReward V p ψ ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) =
      (1 / 2) * (v - ψ) * p n v + (1 / 2) * (u - ψ) * p m u -
        (1 / 4) * (u + v) * p n v * p m u := by
    change expectedReward V p ψ
      (fun k w ↦ (1 / 2 : ℝ) * basisStrategy n v k w + (1 / 2 : ℝ) * basisStrategy m u k w) = _
    rw [expectedReward_linearComb_basis V p ψ hnm hv hu (1 / 2) (1 / 2)]; ring
  have hineq := hconv.2 hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hineq
  rw [hrmid, hr₁, hr₂] at hineq
  have hpos : 0 < (u + v) * p n v * p m u := mul_pos (mul_pos huv hpn) hpm
  linarith

end NonConvexity

section EquilibriumAndConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def restrictToSupport (V : Finset ℝ) (f : ℝ → ℝ) : ↥V → ℝ := fun v ↦ f v.1

private noncomputable def extendFromSupport (V : Finset ℝ) (g : ↥V → ℝ) : ℝ → ℝ :=
  fun v ↦ if hv : v ∈ V then g ⟨v, hv⟩ else 0

private noncomputable def extendProfile (V : Finset ℝ) (y : ι → ↥V → ℝ) : ι → ℝ → ℝ :=
  fun i ↦ extendFromSupport V (y i)

omit [Fintype ι] [DecidableEq ι] in
private lemma extendFromSupport_mem_strategyBox (V : Finset ℝ) (i : ι) {g : ↥V → ℝ}
    (hg : g ∈ Set.pi Set.univ (fun _ : ↥V ↦ Set.Icc (0 : ℝ) 1)) :
    extendFromSupport V g ∈ strategyBox ι V i := by
  intro v hv
  dsimp only [extendFromSupport]
  split_ifs
  exact hg ⟨v, hv⟩ trivial

omit [Fintype ι] [DecidableEq ι] in
private lemma restrictToSupport_mem (V : Finset ℝ) (i : ι) {f : ℝ → ℝ}
    (hf : f ∈ strategyBox ι V i) :
    restrictToSupport V f ∈ Set.pi Set.univ (fun _ : ↥V ↦ Set.Icc (0 : ℝ) 1) :=
  fun v _ ↦ hf v.1 v.2

private lemma expectedReward_extendProfile_restrict (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) :
    expectedReward V p ψ (extendProfile V (fun i ↦ restrictToSupport V (x i))) =
      expectedReward V p ψ x := by
  have htx : ∀ l, expectedTxProb V (p l) (extendProfile V (fun i ↦ restrictToSupport V (x i)) l) =
      expectedTxProb V (p l) (x l) := fun l ↦
    Finset.sum_congr rfl fun v hv ↦ by
      simp [extendProfile, extendFromSupport, restrictToSupport, hv]
  have hsil : ∀ n,
      otherSilenceProb V p (extendProfile V (fun i ↦ restrictToSupport V (x i))) n =
        otherSilenceProb V p x n := fun n ↦ by simp only [otherSilenceProb_def, htx]
  simp only [expectedReward_def, htx, hsil]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun v hv ↦ by
    simp [extendProfile, extendFromSupport, restrictToSupport, hv]

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun b' hb' ↦ hf b' (Finset.mem_insert_of_mem hb'))

private lemma continuous_prod_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∏ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hb ih =>
    simp only [Finset.prod_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).mul
      (ih fun b' hb' ↦ hf b' (Finset.mem_insert_of_mem hb'))

private lemma continuous_expectedReward_extendProfile (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    Continuous (fun y : ι → ↥V → ℝ ↦ expectedReward V p ψ (extendProfile V y)) := by
  have htx : ∀ l : ι, Continuous (fun y : ι → ↥V → ℝ ↦
      expectedTxProb V (p l) (extendProfile V y l)) := by
    intro l
    have heq : (fun y : ι → ↥V → ℝ ↦ expectedTxProb V (p l) (extendProfile V y l)) =
        (fun y : ι → ↥V → ℝ ↦ ∑ v : ↥V, p l v.1 * y l v) := by
      ext y
      simp only [expectedTxProb_def, extendProfile, extendFromSupport]
      rw [← Finset.sum_coe_sort V (fun v ↦ p l v * if hv : v ∈ V then y l ⟨v, hv⟩ else 0)]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [v.2]
    rw [heq]
    exact continuous_sum_finset Finset.univ _ fun v _ ↦
      continuous_const.mul ((continuous_apply v).comp (continuous_apply l))
  have hsil : ∀ n : ι, Continuous (fun y : ι → ↥V → ℝ ↦
      otherSilenceProb V p (extendProfile V y) n) := fun n ↦
    continuous_prod_finset (Finset.univ.erase n) _ fun l _ ↦ continuous_const.sub (htx l)
  have hval : Continuous (fun y : ι → ↥V → ℝ ↦
      ∑ n : ι, ∑ v ∈ V, v * otherSilenceProb V p (extendProfile V y) n * p n v *
        extendProfile V y n v) := by
    have heq : (fun y : ι → ↥V → ℝ ↦
        ∑ n : ι, ∑ v ∈ V, v * otherSilenceProb V p (extendProfile V y) n * p n v *
          extendProfile V y n v) =
        (fun y : ι → ↥V → ℝ ↦
          ∑ n : ι, ∑ v : ↥V, v.1 * otherSilenceProb V p (extendProfile V y) n * p n v.1 *
            y n v) := by
      ext y
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_coe_sort V (fun v ↦
        v * otherSilenceProb V p (extendProfile V y) n * p n v * extendProfile V y n v)]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [extendProfile, extendFromSupport, v.2]
    rw [heq]
    exact continuous_sum_finset Finset.univ _ fun n _ ↦
      continuous_sum_finset Finset.univ _ fun v _ ↦
        ((continuous_const.mul (hsil n)).mul continuous_const).mul
          ((continuous_apply v).comp (continuous_apply n))
  exact hval.sub (continuous_const.mul (continuous_sum_finset Finset.univ _ fun n _ ↦ htx n))

/-- The discrete push-based GoMA game admits a constrained pure-strategy Nash equilibrium
`x* ∈ Set.pi Set.univ (strategyBox ι V)` that globally maximizes `expectedReward V p ψ` over
`Set.pi Set.univ (strategyBox ι V)`. -/
theorem exists_isNashEquilibriumOn_goma (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    ∃ x, GameTheory.IsNashEquilibriumOn (strategyBox ι V) (gomaUtility V p ψ) x ∧
      IsMaxOn (expectedReward V p ψ) (Set.pi Set.univ (strategyBox ι V)) x := by
  let S_V : ι → Set (↥V → ℝ) := fun _ ↦ Set.pi Set.univ (fun _ : ↥V ↦ Set.Icc (0 : ℝ) 1)
  let u_V : ι → (ι → ↥V → ℝ) → ℝ := fun i y ↦ gomaUtility V p ψ i (extendProfile V y)
  let Φ_V : (ι → ↥V → ℝ) → ℝ := fun y ↦ expectedReward V p ψ (extendProfile V y)
  have hne_V : ∀ i, (S_V i).Nonempty := fun _ ↦ ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hcomp_V : ∀ i, IsCompact (S_V i) := fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hpot_V : GameTheory.IsWeightedPotentialOn S_V u_V (fun _ ↦ 1) Φ_V :=
    GameTheory.isWeightedPotentialOn_one_iff.mpr fun _ _ _ _ _ ↦ by simp [u_V, Φ_V]
  obtain ⟨y_star, hne_y, hmax_y⟩ :=
    GameTheory.exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact
      hne_V hcomp_V (fun _ ↦ zero_le_one) hpot_V
      (continuous_expectedReward_extendProfile V p ψ).continuousOn
  let x_star : ι → ℝ → ℝ := extendProfile V y_star
  have hx_mem : x_star ∈ Set.pi Set.univ (strategyBox ι V) := fun i _ ↦
    extendFromSupport_mem_strategyBox V i (hne_y.mem i)
  have hx_max : IsMaxOn (expectedReward V p ψ) (Set.pi Set.univ (strategyBox ι V)) x_star :=
    isMaxOn_iff.mpr fun x hx ↦ by
      rw [← expectedReward_extendProfile_restrict V p ψ x]
      exact isMaxOn_iff.mp hmax_y (fun i ↦ restrictToSupport V (x i))
        (fun i _ ↦ restrictToSupport_mem V i (hx i trivial))
  exact ⟨x_star,
    (isExactPotentialOn_gomaUtility V p ψ).isNashEquilibriumOn_of_isMaxOn hx_mem hx_max, hx_max⟩

/-- Absolute bound `|expectedReward V p ψ x| ≤ (Fintype.card ι : ℝ) * (V_max + |ψ|)` on
`Set.pi Set.univ (strategyBox ι V)` when `|v| ≤ V_max` for all `v ∈ V` and `0 ≤ V_max`. -/
private lemma abs_expectedReward_le_card_mul_max {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ V_max : ℝ}
    {x : ι → ℝ → ℝ} (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v) (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1)
    (hV_nonneg : 0 ≤ V_max) (hV : ∀ v ∈ V, |v| ≤ V_max)
    (hx : x ∈ Set.pi Set.univ (strategyBox ι V)) :
    |expectedReward V p ψ x| ≤ (Fintype.card ι : ℝ) * (V_max + |ψ|) := by
  rw [expectedReward_def]
  have htx0 : ∀ n, 0 ≤ expectedTxProb V (p n) (x n) := fun n ↦
    expectedTxProb_nonneg (hp_nonneg n) (hx n trivial)
  have htx1 : ∀ n, expectedTxProb V (p n) (x n) ≤ 1 := fun n ↦
    expectedTxProb_le_one (hp_nonneg n) (hp_sum n) (hx n trivial)
  have hsil0 : ∀ n, 0 ≤ otherSilenceProb V p x n := fun n ↦
    otherSilenceProb_nonneg hp_nonneg hp_sum (fun l ↦ hx l trivial) n
  have hsil1 : ∀ n, otherSilenceProb V p x n ≤ 1 := fun n ↦
    otherSilenceProb_le_one hp_nonneg hp_sum (fun l ↦ hx l trivial) n
  have hval : |∑ n : ι, ∑ v ∈ V, v * otherSilenceProb V p x n * p n v * x n v| ≤
      (Fintype.card ι : ℝ) * V_max := by
    calc
      |∑ n : ι, ∑ v ∈ V, v * otherSilenceProb V p x n * p n v * x n v|
        ≤ ∑ n : ι, |∑ v ∈ V, v * otherSilenceProb V p x n * p n v * x n v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : ι, V_max := Finset.sum_le_sum fun n _ ↦ by
        calc
          |∑ v ∈ V, v * otherSilenceProb V p x n * p n v * x n v|
            ≤ ∑ v ∈ V, |v * otherSilenceProb V p x n * p n v * x n v| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v ∈ V, V_max * otherSilenceProb V p x n * p n v * x n v :=
              Finset.sum_le_sum fun v hv ↦ by
                have hfac : 0 ≤ otherSilenceProb V p x n * p n v * x n v :=
                  mul_nonneg (mul_nonneg (hsil0 n) (hp_nonneg n v hv)) (hx n trivial v hv).1
                have heq1 : v * otherSilenceProb V p x n * p n v * x n v =
                    v * (otherSilenceProb V p x n * p n v * x n v) := by ring
                rw [heq1, abs_mul, abs_of_nonneg hfac]
                calc
                  |v| * (otherSilenceProb V p x n * p n v * x n v)
                    ≤ V_max * (otherSilenceProb V p x n * p n v * x n v) :=
                      mul_le_mul_of_nonneg_right (hV v hv) hfac
                  _ = V_max * otherSilenceProb V p x n * p n v * x n v := by ring
          _ = V_max * otherSilenceProb V p x n * expectedTxProb V (p n) (x n) := by
              rw [expectedTxProb_def, Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ ↦ by ring
          _ ≤ V_max := by
              have h1 : V_max * otherSilenceProb V p x n ≤ V_max * 1 :=
                mul_le_mul_of_nonneg_left (hsil1 n) hV_nonneg
              have h2 : 0 ≤ V_max * otherSilenceProb V p x n := mul_nonneg hV_nonneg (hsil0 n)
              exact (mul_le_mul_of_nonneg_left (htx1 n) h2).trans (by linarith)
      _ = (Fintype.card ι : ℝ) * V_max := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcost : |ψ * ∑ n : ι, expectedTxProb V (p n) (x n)| ≤ (Fintype.card ι : ℝ) * |ψ| := by
    have hsum0 : 0 ≤ ∑ n : ι, expectedTxProb V (p n) (x n) :=
      Finset.sum_nonneg fun n _ ↦ htx0 n
    have hsum1 : ∑ n : ι, expectedTxProb V (p n) (x n) ≤ (Fintype.card ι : ℝ) := by
      calc
        ∑ n : ι, expectedTxProb V (p n) (x n) ≤ ∑ _n : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ htx1 n
        _ = (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [abs_mul, abs_of_nonneg hsum0, mul_comm |ψ|]
    exact mul_le_mul_of_nonneg_right hsum1 (abs_nonneg ψ)
  have hsub := abs_sub (∑ n : ι, ∑ v ∈ V, v * otherSilenceProb V p x n * p n v * x n v)
    (ψ * ∑ n : ι, expectedTxProb V (p n) (x n))
  linarith

/-- Explicit upper bound on `expectedReward V p ψ x` over `Set.pi Set.univ (strategyBox ι V)`
when `|v| ≤ V_max` for all `v ∈ V` and `0 ≤ V_max`. -/
theorem expectedReward_le_card_mul_max {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ V_max : ℝ}
    {x : ι → ℝ → ℝ} (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v) (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1)
    (hV_nonneg : 0 ≤ V_max) (hV : ∀ v ∈ V, |v| ≤ V_max)
    (hx : x ∈ Set.pi Set.univ (strategyBox ι V)) :
    expectedReward V p ψ x ≤ (Fintype.card ι : ℝ) * (V_max + |ψ|) :=
  (le_abs_self _).trans (abs_expectedReward_le_card_mul_max hp_nonneg hp_sum hV_nonneg hV hx)

/-- Explicit lower bound on `expectedReward V p ψ x` over `Set.pi Set.univ (strategyBox ι V)`
when `|v| ≤ V_max` for all `v ∈ V` and `0 ≤ V_max`. -/
theorem expectedReward_ge_neg_card_mul_max {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ V_max : ℝ}
    {x : ι → ℝ → ℝ} (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v) (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1)
    (hV_nonneg : 0 ≤ V_max) (hV : ∀ v ∈ V, |v| ≤ V_max)
    (hx : x ∈ Set.pi Set.univ (strategyBox ι V)) :
    -((Fintype.card ι : ℝ) * (V_max + |ψ|)) ≤ expectedReward V p ψ x :=
  (abs_le.mp (abs_expectedReward_le_card_mul_max hp_nonneg hp_sum hV_nonneg hV hx)).1

/-- Unilateral $\varepsilon$-better-response step on `strategyBox ι V`: starting from feasible
profile `x`, some node `n` updates its strategy to `f ∈ strategyBox ι V n` so that
`y = Function.update x n f` and `expectedReward V p ψ x + ε < expectedReward V p ψ y`. -/
def EpsBetterResponseStepOn (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ ε : ℝ)
    (x y : ι → ℝ → ℝ) : Prop :=
  x ∈ Set.pi Set.univ (strategyBox ι V) ∧
    ∃ n, ∃ f ∈ strategyBox ι V n,
      y = Function.update x n f ∧ expectedReward V p ψ x + ε < expectedReward V p ψ y

/-- Definitional equality for `EpsBetterResponseStepOn`. -/
theorem epsBetterResponseStepOn_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ ε : ℝ) :
    EpsBetterResponseStepOn V p ψ ε = fun x y ↦
      x ∈ Set.pi Set.univ (strategyBox ι V) ∧
        ∃ n, ∃ f ∈ strategyBox ι V n,
          y = Function.update x n f ∧ expectedReward V p ψ x + ε < expectedReward V p ψ y := by
  rfl

/-- Logical characterization of `EpsBetterResponseStepOn`. -/
@[simp, grind =]
theorem epsBetterResponseStepOn_iff {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ}
    {x y : ι → ℝ → ℝ} :
    EpsBetterResponseStepOn V p ψ ε x y ↔
      x ∈ Set.pi Set.univ (strategyBox ι V) ∧
        ∃ n, ∃ f ∈ strategyBox ι V n,
          y = Function.update x n f ∧ expectedReward V p ψ x + ε < expectedReward V p ψ y := by
  exact Iff.rfl

/-- Source feasibility for `EpsBetterResponseStepOn`. -/
theorem EpsBetterResponseStepOn.left_mem {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ}
    {x y : ι → ℝ → ℝ} (h : EpsBetterResponseStepOn V p ψ ε x y) :
    x ∈ Set.pi Set.univ (strategyBox ι V) :=
  h.1

/-- Target feasibility for `EpsBetterResponseStepOn`. -/
theorem EpsBetterResponseStepOn.right_mem {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ}
    {x y : ι → ℝ → ℝ} (h : EpsBetterResponseStepOn V p ψ ε x y) :
    y ∈ Set.pi Set.univ (strategyBox ι V) := by
  rcases h with ⟨hx, n, f, hf, rfl, -⟩
  intro j _
  by_cases hjn : j = n
  · subst hjn; simpa only [Function.update_self] using hf
  · simpa only [Function.update_of_ne hjn] using hx j trivial

/-- Strict `ε`-improvement of `expectedReward` across `EpsBetterResponseStepOn`. -/
theorem EpsBetterResponseStepOn.reward_lt {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ}
    {x y : ι → ℝ → ℝ} (h : EpsBetterResponseStepOn V p ψ ε x y) :
    expectedReward V p ψ x + ε < expectedReward V p ψ y := by
  rcases h with ⟨-, -, -, -, -, hlt⟩
  exact hlt

/-- Finite $\varepsilon$-improvement path $(x^{(0)}, \dots, x^{(m)})$ of length $m$ on
`strategyBox ι V`: every vertex is feasible and each step is an `EpsBetterResponseStepOn`. -/
def IsEpsImprovementPathOn (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ ε : ℝ) {m : ℕ}
    (path : Fin (m + 1) → ι → ℝ → ℝ) : Prop :=
  (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ (strategyBox ι V)) ∧
    ∀ k : Fin m, EpsBetterResponseStepOn V p ψ ε (path k.castSucc) (path k.succ)

/-- Definitional equality for `IsEpsImprovementPathOn`. -/
theorem isEpsImprovementPathOn_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ ε : ℝ) {m : ℕ} :
    IsEpsImprovementPathOn V p ψ ε (m := m) = fun path ↦
      (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ (strategyBox ι V)) ∧
        ∀ k : Fin m, EpsBetterResponseStepOn V p ψ ε (path k.castSucc) (path k.succ) := by
  rfl

/-- Logical characterization of `IsEpsImprovementPathOn`. -/
@[simp, grind =]
theorem isEpsImprovementPathOn_iff {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ} {m : ℕ}
    {path : Fin (m + 1) → ι → ℝ → ℝ} :
    IsEpsImprovementPathOn V p ψ ε path ↔
      (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ (strategyBox ι V)) ∧
        ∀ k : Fin m, EpsBetterResponseStepOn V p ψ ε (path k.castSucc) (path k.succ) := by
  exact Iff.rfl

/-- Cumulative potential gain along an $\varepsilon$-improvement path of length `m`:
`expectedReward V p ψ (path 0) + m * ε ≤ expectedReward V p ψ (path (Fin.last m))`. -/
theorem epsImprovementPath_reward_ge {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ} {m : ℕ}
    {path : Fin (m + 1) → ι → ℝ → ℝ} (hpath : IsEpsImprovementPathOn V p ψ ε path) :
    expectedReward V p ψ (path 0) + (m : ℝ) * ε ≤
      expectedReward V p ψ (path (Fin.last m)) := by
  rw [isEpsImprovementPathOn_iff] at hpath
  have haux : ∀ k (hk : k ≤ m),
      expectedReward V p ψ (path 0) + (k : ℝ) * ε ≤
        expectedReward V p ψ (path ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hstep : expectedReward V p ψ (path ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) +
          ε < expectedReward V p ψ (path ⟨k + 1, Nat.lt_succ_of_le hk⟩) :=
        (hpath.2 ⟨k, hk⟩).reward_lt
      have hih := ih (Nat.le_of_succ_le hk)
      push_cast; linarith
  exact haux m le_rfl

/-- Linear span bound: any $\varepsilon$-improvement path of length `m` satisfies
`(m : ℝ) * ε ≤ U - L` whenever `expectedReward V p ψ` lies in `[L, U]` on
`Set.pi Set.univ (strategyBox ι V)`. -/
theorem epsImprovementPath_length_le {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε L U : ℝ} {m : ℕ}
    (hL : ∀ x ∈ Set.pi Set.univ (strategyBox ι V), L ≤ expectedReward V p ψ x)
    (hU : ∀ x ∈ Set.pi Set.univ (strategyBox ι V), expectedReward V p ψ x ≤ U)
    {path : Fin (m + 1) → ι → ℝ → ℝ} (hpath : IsEpsImprovementPathOn V p ψ ε path) :
    (m : ℝ) * ε ≤ U - L := by
  have hmem := (isEpsImprovementPathOn_iff.mp hpath).1
  have h0 := hL (path 0) (hmem 0)
  have hm := hU (path (Fin.last m)) (hmem (Fin.last m))
  have hgain := epsImprovementPath_reward_ge hpath
  linarith

/-- Polynomial $O(1/\varepsilon)$ step bound: for `0 < ε`, any $\varepsilon$-improvement path of
length `m` satisfies `m ≤ Nat.floor ((U - L) / ε)`. -/
theorem epsImprovementPath_length_le_nat_floor {V : Finset ℝ} {p : ι → ℝ → ℝ}
    {ψ ε L U : ℝ} (hε : 0 < ε)
    (hL : ∀ x ∈ Set.pi Set.univ (strategyBox ι V), L ≤ expectedReward V p ψ x)
    (hU : ∀ x ∈ Set.pi Set.univ (strategyBox ι V), expectedReward V p ψ x ≤ U)
    {m : ℕ} {path : Fin (m + 1) → ι → ℝ → ℝ}
    (hpath : IsEpsImprovementPathOn V p ψ ε path) :
    m ≤ Nat.floor ((U - L) / ε) :=
  Nat.le_floor ((le_div_iff₀ hε).mpr (epsImprovementPath_length_le hL hU hpath))

/-- Explicit $O(1/\varepsilon)$ step bound in terms of `Fintype.card ι`, `V_max`, `ψ`, and `ε`:
every $\varepsilon$-improvement path has at most
`⌊2 * (Fintype.card ι : ℝ) * (V_max + |ψ|) / ε⌋₊` steps. -/
theorem epsImprovementPath_length_le_explicit {V : Finset ℝ} {p : ι → ℝ → ℝ}
    {ψ ε V_max : ℝ} (hε : 0 < ε)
    (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v) (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1)
    (hV_nonneg : 0 ≤ V_max) (hV : ∀ v ∈ V, |v| ≤ V_max)
    {m : ℕ} {path : Fin (m + 1) → ι → ℝ → ℝ}
    (hpath : IsEpsImprovementPathOn V p ψ ε path) :
    m ≤ Nat.floor (2 * (Fintype.card ι : ℝ) * (V_max + |ψ|) / ε) := by
  let B : ℝ := (Fintype.card ι : ℝ) * (V_max + |ψ|)
  have hdiff : B - (-B) = 2 * (Fintype.card ι : ℝ) * (V_max + |ψ|) := by dsimp only [B]; ring
  rw [← hdiff]
  exact epsImprovementPath_length_le_nat_floor hε
    (fun _ hx ↦ expectedReward_ge_neg_card_mul_max hp_nonneg hp_sum hV_nonneg hV hx)
    (fun _ hx ↦ expectedReward_le_card_mul_max hp_nonneg hp_sum hV_nonneg hV hx) hpath

/-- Any terminal profile of an $\varepsilon$-improvement path admitting no outgoing
`EpsBetterResponseStepOn` is a constrained `ε`-Nash equilibrium on `strategyBox ι V`. -/
theorem isEpsNashEquilibriumOn_of_not_exists_epsBetterResponseStepOn
    {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ} {x : ι → ℝ → ℝ}
    (hx : x ∈ Set.pi Set.univ (strategyBox ι V))
    (hno : ¬ ∃ y, EpsBetterResponseStepOn V p ψ ε x y) :
    GameTheory.IsEpsNashEquilibriumOn (strategyBox ι V) (gomaUtility V p ψ) ε x := by
  refine ⟨fun i ↦ hx i trivial, fun i f hf ↦ ?_⟩
  simp only [gomaUtility_apply]
  exact le_of_not_gt fun hlt ↦ hno (⟨Function.update x i f,
    epsBetterResponseStepOn_iff.mpr ⟨hx, i, f, hf, rfl, hlt⟩⟩)

private def snocPath {α : Type*} {m : ℕ} (path : Fin (m + 1) → α) (z : α) :
    Fin (m + 2) → α := Fin.snoc path z

private lemma isEpsImprovementPathOn_snoc {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ} {m : ℕ}
    {path : Fin (m + 1) → ι → ℝ → ℝ} (hpath : IsEpsImprovementPathOn V p ψ ε path)
    {z : ι → ℝ → ℝ} (hstep : EpsBetterResponseStepOn V p ψ ε (path (Fin.last m)) z) :
    IsEpsImprovementPathOn V p ψ ε (snocPath path z) := by
  rw [isEpsImprovementPathOn_iff] at hpath ⊢
  refine ⟨fun k ↦ Fin.lastCases ?_ (fun j ↦ ?_) k, fun k ↦ Fin.lastCases ?_ (fun j ↦ ?_) k⟩
  · simpa only [snocPath, Fin.snoc_last] using hstep.right_mem
  · simpa only [snocPath, Fin.snoc_castSucc] using hpath.1 j
  · have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    simpa only [snocPath, Fin.snoc_castSucc, hsucc, Fin.snoc_last] using hstep
  · have h2 : j.castSucc.succ = j.succ.castSucc := (Fin.castSucc_succ j).symm
    simpa only [snocPath, Fin.snoc_castSucc, h2] using hpath.2 j

/-- For every `0 < ε` and every initial feasible profile `x₀ ∈ Set.pi Set.univ (strategyBox ι V)`,
there exists a maximal $\varepsilon$-improvement path of length `m ≤ Nat.floor ((U - L) / ε)`
starting at `x₀` whose terminal profile `path (Fin.last m)` is a constrained `ε`-Nash equilibrium
on `strategyBox ι V`. -/
theorem exists_epsNashEquilibriumOn_of_maximal_epsImprovementPath {V : Finset ℝ}
    {p : ι → ℝ → ℝ} {ψ ε L U : ℝ} (hε : 0 < ε)
    (hL : ∀ x ∈ Set.pi Set.univ (strategyBox ι V), L ≤ expectedReward V p ψ x)
    (hU : ∀ x ∈ Set.pi Set.univ (strategyBox ι V), expectedReward V p ψ x ≤ U)
    {x₀ : ι → ℝ → ℝ} (hx₀ : x₀ ∈ Set.pi Set.univ (strategyBox ι V)) :
    ∃ (m : ℕ) (path : Fin (m + 1) → ι → ℝ → ℝ),
      m ≤ Nat.floor ((U - L) / ε) ∧
      path 0 = x₀ ∧
      IsEpsImprovementPathOn V p ψ ε path ∧
      GameTheory.IsEpsNashEquilibriumOn (strategyBox ι V) (gomaUtility V p ψ) ε
        (path (Fin.last m)) := by
  by_contra hall
  push Not at hall
  have hbuild : ∀ k : ℕ, ∃ (path : Fin (k + 1) → ι → ℝ → ℝ),
      path 0 = x₀ ∧ IsEpsImprovementPathOn V p ψ ε path := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ ↦ x₀, rfl, isEpsImprovementPathOn_iff.mpr ⟨fun _ ↦ hx₀, fun j ↦ Fin.elim0 j⟩⟩
    | succ k ih =>
      obtain ⟨path, h0, hpath⟩ := ih
      have hk_le : k ≤ Nat.floor ((U - L) / ε) :=
        epsImprovementPath_length_le_nat_floor hε hL hU hpath
      have hnot_ne := hall k path hk_le h0 hpath
      have hex_step : ∃ z, EpsBetterResponseStepOn V p ψ ε (path (Fin.last k)) z := by
        by_contra hno
        exact hnot_ne (isEpsNashEquilibriumOn_of_not_exists_epsBetterResponseStepOn
          ((isEpsImprovementPathOn_iff.mp hpath).1 (Fin.last k)) hno)
      obtain ⟨z, hz⟩ := hex_step
      refine ⟨snocPath path z, ?_, isEpsImprovementPathOn_snoc hpath hz⟩
      have h0_eq : snocPath path z 0 = snocPath path z ((0 : Fin (k + 1)).castSucc) := rfl
      rw [h0_eq]
      dsimp only [snocPath]
      rw [Fin.snoc_castSucc, h0]
  obtain ⟨path, -, hpath⟩ := hbuild (Nat.floor ((U - L) / ε) + 1)
  have hle := epsImprovementPath_length_le_nat_floor hε hL hU hpath
  omega

/-- Unilateral $\varepsilon$-improving best-response (IBR) step on `strategyBox ι V`: starting
from feasible profile `x`, some node `n` updates its strategy to a constrained best response
`f ∈ strategyBox ι V n` (`IsBestResponseOn`) such that `y = Function.update x n f` and
`expectedReward V p ψ x + ε < expectedReward V p ψ y`. -/
def IBRStepOn (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ ε : ℝ) (x y : ι → ℝ → ℝ) : Prop :=
  x ∈ Set.pi Set.univ (strategyBox ι V) ∧
    ∃ n, ∃ f ∈ strategyBox ι V n,
      y = Function.update x n f ∧
      GameTheory.IsBestResponseOn (strategyBox ι V) (gomaUtility V p ψ) n x f ∧
      expectedReward V p ψ x + ε < expectedReward V p ψ y

/-- Definitional equality for `IBRStepOn`. -/
theorem ibrStepOn_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ ε : ℝ) :
    IBRStepOn V p ψ ε = fun x y ↦
      x ∈ Set.pi Set.univ (strategyBox ι V) ∧
        ∃ n, ∃ f ∈ strategyBox ι V n,
          y = Function.update x n f ∧
          GameTheory.IsBestResponseOn (strategyBox ι V) (gomaUtility V p ψ) n x f ∧
          expectedReward V p ψ x + ε < expectedReward V p ψ y := by
  rfl

/-- Logical characterization of `IBRStepOn`. -/
@[simp, grind =]
theorem ibrStepOn_iff {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ} {x y : ι → ℝ → ℝ} :
    IBRStepOn V p ψ ε x y ↔
      x ∈ Set.pi Set.univ (strategyBox ι V) ∧
        ∃ n, ∃ f ∈ strategyBox ι V n,
          y = Function.update x n f ∧
          GameTheory.IsBestResponseOn (strategyBox ι V) (gomaUtility V p ψ) n x f ∧
          expectedReward V p ψ x + ε < expectedReward V p ψ y := by
  exact Iff.rfl

/-- Every `IBRStepOn` is an `EpsBetterResponseStepOn`. -/
theorem IBRStepOn.to_epsBetterResponseStepOn {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ}
    {x y : ι → ℝ → ℝ} (h : IBRStepOn V p ψ ε x y) :
    EpsBetterResponseStepOn V p ψ ε x y := by
  rcases h with ⟨hx, n, f, hf, hy, -, hlt⟩
  exact ⟨hx, n, f, hf, hy, hlt⟩

/-- Finite $\varepsilon$-improving best-response (IBR) path $(x^{(0)}, \dots, x^{(m)})$ of length
$m$ on `strategyBox ι V`: every vertex is feasible and each step is an `IBRStepOn`. -/
def IsIBRPathOn (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ ε : ℝ) {m : ℕ}
    (path : Fin (m + 1) → ι → ℝ → ℝ) : Prop :=
  (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ (strategyBox ι V)) ∧
    ∀ k : Fin m, IBRStepOn V p ψ ε (path k.castSucc) (path k.succ)

/-- Definitional equality for `IsIBRPathOn`. -/
theorem isIBRPathOn_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ ε : ℝ) {m : ℕ} :
    IsIBRPathOn V p ψ ε (m := m) = fun path ↦
      (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ (strategyBox ι V)) ∧
        ∀ k : Fin m, IBRStepOn V p ψ ε (path k.castSucc) (path k.succ) := by
  rfl

/-- Logical characterization of `IsIBRPathOn`. -/
@[simp, grind =]
theorem isIBRPathOn_iff {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ} {m : ℕ}
    {path : Fin (m + 1) → ι → ℝ → ℝ} :
    IsIBRPathOn V p ψ ε path ↔
      (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ (strategyBox ι V)) ∧
        ∀ k : Fin m, IBRStepOn V p ψ ε (path k.castSucc) (path k.succ) := by
  exact Iff.rfl

/-- Every `IsIBRPathOn` is an `IsEpsImprovementPathOn`. -/
theorem IsIBRPathOn.to_isEpsImprovementPathOn {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ} {m : ℕ}
    {path : Fin (m + 1) → ι → ℝ → ℝ} (hpath : IsIBRPathOn V p ψ ε path) :
    IsEpsImprovementPathOn V p ψ ε path :=
  ⟨hpath.1, fun k ↦ (hpath.2 k).to_epsBetterResponseStepOn⟩

/-- Explicit $O(1/\varepsilon)$ step bound for $\varepsilon$-improving best-response (IBR) paths
in terms of `Fintype.card ι`, `V_max`, `ψ`, and `ε`: every `IsIBRPathOn` has length at most
`⌊2 * (Fintype.card ι : ℝ) * (V_max + |ψ|) / ε⌋₊`. -/
theorem ibrPath_length_le_explicit {V : Finset ℝ} {p : ι → ℝ → ℝ}
    {ψ ε V_max : ℝ} (hε : 0 < ε)
    (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v) (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1)
    (hV_nonneg : 0 ≤ V_max) (hV : ∀ v ∈ V, |v| ≤ V_max)
    {m : ℕ} {path : Fin (m + 1) → ι → ℝ → ℝ}
    (hpath : IsIBRPathOn V p ψ ε path) :
    m ≤ Nat.floor (2 * (Fintype.card ι : ℝ) * (V_max + |ψ|) / ε) :=
  epsImprovementPath_length_le_explicit hε hp_nonneg hp_sum hV_nonneg hV
    hpath.to_isEpsImprovementPathOn

private lemma isIBRPathOn_snoc {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ ε : ℝ} {m : ℕ}
    {path : Fin (m + 1) → ι → ℝ → ℝ} (hpath : IsIBRPathOn V p ψ ε path)
    {z : ι → ℝ → ℝ} (hstep : IBRStepOn V p ψ ε (path (Fin.last m)) z) :
    IsIBRPathOn V p ψ ε (snocPath path z) := by
  rw [isIBRPathOn_iff] at hpath ⊢
  refine ⟨fun k ↦ Fin.lastCases ?_ (fun j ↦ ?_) k, fun k ↦ Fin.lastCases ?_ (fun j ↦ ?_) k⟩
  · simpa only [snocPath, Fin.snoc_last] using hstep.to_epsBetterResponseStepOn.right_mem
  · simpa only [snocPath, Fin.snoc_castSucc] using hpath.1 j
  · have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    simpa only [snocPath, Fin.snoc_castSucc, hsucc, Fin.snoc_last] using hstep
  · have h2 : j.castSucc.succ = j.succ.castSucc := (Fin.castSucc_succ j).symm
    simpa only [snocPath, Fin.snoc_castSucc, h2] using hpath.2 j

private lemma exists_ibrStepOn_of_not_isEpsNashEquilibriumOn {V : Finset ℝ}
    {p : ι → ℝ → ℝ} {ψ ε : ℝ}
    (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v) (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1)
    {x : ι → ℝ → ℝ} (hx : x ∈ Set.pi Set.univ (strategyBox ι V))
    (hnot_ne : ¬ GameTheory.IsEpsNashEquilibriumOn (strategyBox ι V) (gomaUtility V p ψ) ε x) :
    ∃ y, IBRStepOn V p ψ ε x y := by
  have hdev : ∃ n, ∃ g ∈ strategyBox ι V n,
      expectedReward V p ψ x + ε < expectedReward V p ψ (Function.update x n g) := by
    by_contra hno
    push Not at hno
    apply hnot_ne
    refine GameTheory.isEpsNashEquilibriumOn_iff.mpr ⟨fun i ↦ hx i trivial, fun n g hg ↦ ?_⟩
    simpa only [gomaUtility_apply] using hno n g hg
  obtain ⟨n, g, hg, hlt⟩ := hdev
  obtain ⟨θn, hbr0⟩ := exists_thresholdStrategy_isBestResponseOn ψ hp_nonneg hp_sum hx n
  have hbr : GameTheory.IsBestResponseOn (strategyBox ι V) (gomaUtility V p ψ) n x
      (thresholdStrategy θn) := by
    rw [gomaUtility_def]
    exact hbr0
  have hlt_br : expectedReward V p ψ x + ε <
      expectedReward V p ψ (Function.update x n (thresholdStrategy θn)) :=
    lt_of_lt_of_le hlt (hbr0.le hg)
  exact ⟨Function.update x n (thresholdStrategy θn),
    ibrStepOn_iff.mpr ⟨hx, n, thresholdStrategy θn, hbr.mem, rfl, hbr, hlt_br⟩⟩

/-- **Theorem 1 (`th:nash_discrete`) via actual $\varepsilon$-improving best-response (IBR)
dynamics**: for every `0 < ε`, valid PMF family `p`, bounded value set `V`, and feasible initial
profile `x₀ ∈ Set.pi Set.univ (strategyBox ι V)`, there exists an `IsIBRPathOn` of length
`m ≤ Nat.floor (2 * (Fintype.card ι : ℝ) * (V_max + |ψ|) / ε)` starting at `x₀` whose terminal
profile `path (Fin.last m)` is a constrained `ε`-Nash equilibrium on `strategyBox ι V`. -/
theorem exists_epsNashEquilibriumOn_of_maximal_ibrPath {V : Finset ℝ}
    {p : ι → ℝ → ℝ} {ψ ε V_max : ℝ} (hε : 0 < ε)
    (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v) (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1)
    (hV_nonneg : 0 ≤ V_max) (hV : ∀ v ∈ V, |v| ≤ V_max)
    {x₀ : ι → ℝ → ℝ} (hx₀ : x₀ ∈ Set.pi Set.univ (strategyBox ι V)) :
    ∃ (m : ℕ) (path : Fin (m + 1) → ι → ℝ → ℝ),
      m ≤ Nat.floor (2 * (Fintype.card ι : ℝ) * (V_max + |ψ|) / ε) ∧
      path 0 = x₀ ∧
      IsIBRPathOn V p ψ ε path ∧
      GameTheory.IsEpsNashEquilibriumOn (strategyBox ι V) (gomaUtility V p ψ) ε
        (path (Fin.last m)) := by
  by_contra hall
  push Not at hall
  have hbuild : ∀ k : ℕ, ∃ (path : Fin (k + 1) → ι → ℝ → ℝ),
      path 0 = x₀ ∧ IsIBRPathOn V p ψ ε path := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ ↦ x₀, rfl, isIBRPathOn_iff.mpr ⟨fun _ ↦ hx₀, fun j ↦ Fin.elim0 j⟩⟩
    | succ k ih =>
      obtain ⟨path, h0, hpath⟩ := ih
      have hk_le : k ≤ Nat.floor (2 * (Fintype.card ι : ℝ) * (V_max + |ψ|) / ε) :=
        ibrPath_length_le_explicit hε hp_nonneg hp_sum hV_nonneg hV hpath
      have hnot_ne := hall k path hk_le h0 hpath
      have hx_last : path (Fin.last k) ∈ Set.pi Set.univ (strategyBox ι V) :=
        (isIBRPathOn_iff.mp hpath).1 (Fin.last k)
      obtain ⟨z, hz⟩ :=
        exists_ibrStepOn_of_not_isEpsNashEquilibriumOn hp_nonneg hp_sum hx_last hnot_ne
      refine ⟨snocPath path z, ?_, isIBRPathOn_snoc hpath hz⟩
      have h0_eq : snocPath path z 0 = snocPath path z ((0 : Fin (k + 1)).castSucc) := rfl
      rw [h0_eq]
      dsimp only [snocPath]
      rw [Fin.snoc_castSucc, h0]
  obtain ⟨path, -, hpath⟩ :=
    hbuild (Nat.floor (2 * (Fintype.card ι : ℝ) * (V_max + |ψ|) / ε) + 1)
  have hle := ibrPath_length_le_explicit hε hp_nonneg hp_sum hV_nonneg hV hpath
  omega

/-- Counterexample showing that an $\varepsilon$-Nash equilibrium
(`GameTheory.IsEpsNashEquilibriumOn`) need not have expected reward within $\varepsilon$ of any
exact Nash equilibrium, contra the prose gloss in Section III (`th:nash_discrete`, line 285): on
`Fin 4` with `V = {1}`, `p _ 1 = 1`, `ψ = 1 / 100`, and `ε = 1 / 50`, the profile `x ≡ 99 / 100`
is a constrained `ε`-Nash equilibrium with `expectedReward V p ψ x < -ε`, whereas every exact
constrained Nash equilibrium `y` satisfies `0 ≤ expectedReward V p ψ y`, so
`ε < expectedReward V p ψ y - expectedReward V p ψ x`. -/
theorem exists_epsNashEquilibrium_far_reward_from_ne :
    ∃ (V : Finset ℝ) (p : Fin 4 → ℝ → ℝ) (ψ ε : ℝ) (x : Fin 4 → ℝ → ℝ),
      (∀ v ∈ V, 0 < v) ∧
      0 < ψ ∧
      (∀ m, ∀ v ∈ V, 0 ≤ p m v) ∧
      (∀ m, ∑ v ∈ V, p m v = 1) ∧
      0 < ε ∧
      GameTheory.IsEpsNashEquilibriumOn (strategyBox (Fin 4) V) (gomaUtility V p ψ) ε x ∧
      expectedReward V p ψ x < -ε ∧
      ∀ y, GameTheory.IsNashEquilibriumOn (strategyBox (Fin 4) V) (gomaUtility V p ψ) y →
        0 ≤ expectedReward V p ψ y ∧
        ε < expectedReward V p ψ y - expectedReward V p ψ x := by
  let V : Finset ℝ := {1}
  let p : Fin 4 → ℝ → ℝ := fun _ v ↦ if v = 1 then (1 : ℝ) else 0
  let ψ : ℝ := 1 / 100
  let ε : ℝ := 1 / 50
  let x : Fin 4 → ℝ → ℝ := fun _ _ ↦ 99 / 100
  have hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v := fun _ v hv ↦ by
    simp only [V, Finset.mem_singleton] at hv
    subst hv
    norm_num [p]
  have hp_sum : ∀ m, ∑ v ∈ V, p m v = 1 := fun _ ↦ by
    simp [V, p]
  have htx : ∀ (l : Fin 4) (g : ℝ → ℝ), expectedTxProb V (p l) g = g 1 :=
    fun l g ↦ by simp [expectedTxProb_def, V, p]
  have hsil : ∀ (y : Fin 4 → ℝ → ℝ) (n : Fin 4),
      otherSilenceProb V p y n = ∏ l ∈ Finset.univ.erase n, (1 - y l 1) := fun y n ↦ by
    simp [otherSilenceProb_def, htx]
  have hrew : ∀ y : Fin 4 → ℝ → ℝ,
      expectedReward V p ψ y = ∑ n : Fin 4, y n 1 * (otherSilenceProb V p y n - ψ) := by
    intro y
    rw [expectedReward_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [htx n (y n)]
    simp only [V, Finset.sum_singleton, p, ↓reduceIte, one_mul, mul_one]
    ring
  have hsil_x : ∀ n : Fin 4, otherSilenceProb V p x n = (1 / 100 : ℝ) ^ 3 := fun n ↦ by
    rw [hsil x n]
    have hprod : ∏ l ∈ Finset.univ.erase n, (1 - x l 1) =
        ∏ _l ∈ Finset.univ.erase n, (1 / 100 : ℝ) :=
      Finset.prod_congr rfl fun l _ ↦ by simp only [x]; norm_num
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ n),
      Finset.card_univ, Fintype.card_fin]
  have hrew_x : expectedReward V p ψ x = 4 * ((99 / 100 : ℝ) * ((1 / 100 : ℝ) ^ 3 - ψ)) := by
    rw [hrew x]
    have hterm : ∀ n : Fin 4, x n 1 * (otherSilenceProb V p x n - ψ) =
        (99 / 100 : ℝ) * ((1 / 100 : ℝ) ^ 3 - ψ) := fun n ↦ by
      rw [hsil_x n]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hx_lt : expectedReward V p ψ x < -ε := by
    rw [hrew_x]
    norm_num [ψ, ε]
  have hx_eps :
      GameTheory.IsEpsNashEquilibriumOn (strategyBox (Fin 4) V) (gomaUtility V p ψ) ε x := by
    refine ⟨fun i v _ ↦ by simp only [x]; norm_num, fun i f hf ↦ ?_⟩
    simp only [gomaUtility_apply]
    have hf1 : 0 ≤ f 1 ∧ f 1 ≤ 1 := hf 1 (Finset.mem_singleton_self 1)
    have hsil_upd_self :
        otherSilenceProb V p (Function.update x i f) i = (1 / 100 : ℝ) ^ 3 := by
      rw [otherSilenceProb_update_self, hsil_x i]
    have hsil_upd_ne : ∀ {n : Fin 4}, n ≠ i →
        otherSilenceProb V p (Function.update x i f) n = (1 - f 1) * (1 / 100 : ℝ) ^ 2 := by
      intro n hni
      rw [otherSilenceProb_update_of_ne V p x hni f, htx i f]
      have hprod : ∏ l ∈ (Finset.univ.erase n).erase i, (1 - expectedTxProb V (p l) (x l)) =
          ∏ _l ∈ (Finset.univ.erase n).erase i, (1 / 100 : ℝ) :=
        Finset.prod_congr rfl fun l _ ↦ by rw [htx l (x l)]; simp only [x]; norm_num
      have hi_mem : i ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hni.symm, Finset.mem_univ i⟩
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem hi_mem,
        Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin]
    have hrew_upd : expectedReward V p ψ (Function.update x i f) =
        f 1 * ((1 / 100 : ℝ) ^ 3 - ψ) +
          3 * ((99 / 100 : ℝ) * ((1 - f 1) * (1 / 100 : ℝ) ^ 2 - ψ)) := by
      rw [hrew (Function.update x i f), ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self, hsil_upd_self]
      congr 1
      have hother : ∑ n ∈ Finset.univ.erase i,
          Function.update x i f n 1 *
            (otherSilenceProb V p (Function.update x i f) n - ψ) =
          ∑ _n ∈ Finset.univ.erase i,
            (99 / 100 : ℝ) * ((1 - f 1) * (1 / 100 : ℝ) ^ 2 - ψ) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hni : n ≠ i := Finset.ne_of_mem_erase hn
        rw [Function.update_of_ne hni, hsil_upd_ne hni]
      rw [hother, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hrew_upd, hrew_x]
    dsimp only [ψ, ε]
    linarith [hf1.1, hf1.2]
  have hne_ge : ∀ y,
      GameTheory.IsNashEquilibriumOn (strategyBox (Fin 4) V) (gomaUtility V p ψ) y →
        0 ≤ expectedReward V p ψ y := by
    intro y hy
    rw [hrew y]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hy_mem : ∀ l : Fin 4, 0 ≤ y l 1 ∧ y l 1 ≤ 1 := fun l ↦
      hy.mem l 1 (Finset.mem_singleton_self 1)
    let f₀ : ℝ → ℝ := fun _ ↦ 0
    have hf₀ : f₀ ∈ strategyBox (Fin 4) V i := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
    have hdev : expectedReward V p ψ (Function.update y i f₀) ≤ expectedReward V p ψ y := by
      simpa only [gomaUtility_apply] using hy.le hf₀
    let A : ℝ := ∑ m ∈ Finset.univ.erase i, ∑ u ∈ V,
      u * (∏ l ∈ (Finset.univ.erase m).erase i, (1 - expectedTxProb V (p l) (y l))) *
        p m u * y m u
    have hA : 0 ≤ A := by
      refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun u hu ↦ ?_
      simp only [V, Finset.mem_singleton] at hu
      subst hu
      have hprod : 0 ≤ ∏ l ∈ (Finset.univ.erase m).erase i,
          (1 - expectedTxProb V (p l) (y l)) :=
        Finset.prod_nonneg fun l _ ↦
          sub_nonneg.mpr (expectedTxProb_le_one (hp_nonneg l) (hp_sum l) (hy.mem l))
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_one hprod)
        (hp_nonneg m 1 (Finset.mem_singleton_self 1))) (hy_mem m).1
    have hdiff : expectedReward V p ψ y - expectedReward V p ψ (Function.update y i f₀) =
        y i 1 * (otherSilenceProb V p y i - ψ) - y i 1 * A := by
      have hy_eq : expectedReward V p ψ y =
          expectedReward V p ψ (Function.update y i (y i)) := by
        rw [Function.update_eq_self]
      rw [hy_eq, expectedReward_update_eq, expectedReward_update_eq, add_sub_add_left_eq_sub]
      dsimp only [A]
      simp only [V, Finset.sum_singleton, p, ↓reduceIte, mul_one, f₀, mul_zero, sub_zero]
      ring
    have hyi_nonneg : 0 ≤ y i 1 := (hy_mem i).1
    have hyiA : 0 ≤ y i 1 * A := mul_nonneg hyi_nonneg hA
    linarith
  refine ⟨V, p, ψ, ε, x, fun v hv ↦ ?_, by norm_num [ψ], hp_nonneg, hp_sum, by norm_num [ε],
    hx_eps, hx_lt, fun y hy ↦ ⟨hne_ge y hy, by linarith [hne_ge y hy]⟩⟩
  simp only [V, Finset.mem_singleton] at hv
  subst hv
  norm_num

/-- Finite best-response property on finite threshold grids: restricted to the finite threshold
policy set `S_thresh i = thresholdStrategy '' ({θ₀} ∪ V)`, every strict better-response path has
length strictly less than `(V.card + 1) ^ Fintype.card ι` and there exists a pure-strategy Nash
equilibrium on the grid. -/
theorem finite_best_response_property_threshold_grid (V : Finset ℝ) (p : ι → ℝ → ℝ)
    (ψ θ₀ : ℝ) :
    let S_thresh : ι → Set (ℝ → ℝ) := fun _ ↦ thresholdStrategy '' ({θ₀} ∪ (V : Set ℝ))
    (∀ {m : ℕ} {path : Fin (m + 1) → ι → ℝ → ℝ},
      GameTheory.IsImprovementPathOn S_thresh (gomaUtility V p ψ) path →
        m < (V.card + 1) ^ Fintype.card ι) ∧
    (∃ x, GameTheory.IsNashEquilibriumOn S_thresh (gomaUtility V p ψ) x) := by
  classical
  intro S_thresh
  let grid : Set ℝ := {θ₀} ∪ (V : Set ℝ)
  have hgrid_fin : grid.Finite := (Set.finite_singleton θ₀).union V.finite_toSet
  have hgrid_ne : grid.Nonempty := ⟨θ₀, Or.inl rfl⟩
  have hgrid_card : hgrid_fin.toFinset.card ≤ V.card + 1 := by
    have hsub : hgrid_fin.toFinset ⊆ insert θ₀ V := by
      intro x hx
      rw [hgrid_fin.mem_toFinset] at hx
      rcases hx with hx0 | hxV
      · rw [Set.mem_singleton_iff] at hx0; subst hx0; exact Finset.mem_insert_self x V
      · exact Finset.mem_insert_of_mem hxV
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le θ₀ V)
  have hS_fin : ∀ i, (S_thresh i).Finite := fun _ ↦ hgrid_fin.image thresholdStrategy
  have hS_ne : ∀ i, (S_thresh i).Nonempty := fun _ ↦ hgrid_ne.image thresholdStrategy
  have hS_card : ∀ i, (hS_fin i).toFinset.card ≤ V.card + 1 := fun i ↦ by
    have hsub : (hS_fin i).toFinset ⊆ hgrid_fin.toFinset.image thresholdStrategy := by
      intro f hf
      rcases (hS_fin i).mem_toFinset.mp hf with ⟨θ, hθ, rfl⟩
      exact Finset.mem_image_of_mem _ (hgrid_fin.mem_toFinset.mpr hθ)
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hgrid_card
  have hpi_fin : (Set.pi Set.univ S_thresh).Finite := Set.Finite.pi hS_fin
  have hpi_ne : (Set.pi Set.univ S_thresh).Nonempty :=
    ⟨fun i ↦ (hS_ne i).choose, fun i _ ↦ (hS_ne i).choose_spec⟩
  have hpi_card : hpi_fin.toFinset.card ≤ (V.card + 1) ^ Fintype.card ι := by
    have heq : hpi_fin.toFinset = Fintype.piFinset (fun i ↦ (hS_fin i).toFinset) := by
      ext x; simp [Set.mem_pi]
    rw [heq, Fintype.card_piFinset]
    have hprod_le : ∀ s : Finset ι,
        ∏ i ∈ s, (hS_fin i).toFinset.card ≤ ∏ _i ∈ s, (V.card + 1) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact Nat.mul_le_mul (hS_card a) ih
    exact (hprod_le Finset.univ).trans_eq (by rw [Finset.prod_const, Finset.card_univ])
  have hpot : GameTheory.IsOrdinalPotentialOn S_thresh (gomaUtility V p ψ)
      (expectedReward V p ψ) :=
    ((isExactPotential_gomaUtility V p ψ).isExactPotentialOn S_thresh).isOrdinalPotentialOn
  exact ⟨fun hpath ↦ (hpot.improvementPath_length_lt hpi_fin hpath).trans_le hpi_card,
    GameTheory.exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite hpi_fin hpi_ne hpot⟩

end EquilibriumAndConvergence

end Papers.arxiv_2508_19141
