module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Mohammad Amin Zarrabian, Parastoo
   Sadeghi, "$\alpha$-leakage by R\'{e}nyi Divergence and Sibson Mutual Information",
   arXiv:2405.00423 (v1), https://arxiv.org/abs/2405.00423. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00423.ExistingAlphaLeakage

import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Counterexamples, Unboundedness Refutations, and Non-Vacuity Witnesses

This module formalizes Parts 4–5 of the Markov-constrained Section IV-A analysis of Ni Ding,
Mohammad Amin Zarrabian, and Parastoo Sadeghi, *$\alpha$-leakage by Rényi Divergence and Sibson
Mutual Information* (`arXiv:2405.00423v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Concrete distributions on `Bool`**: `uniformBoolPMF`, `biasedBoolPMF`, and
   `fourFifthsBoolPMF` together with their pointwise real-mass and finite-support APIs.
2. **Public standard-Lean-axioms counterexamples to `ITW2024.tex:390,392` across
   $\alpha \in [0, 1) \cup (1, \infty)$**:
   * At $\alpha = 0$, $\alpha = 1/2$, and $\alpha = 2$, genuine finite Markov chains $U - X - Y$ on
     `Bool` with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$ strictly exceed
     $I_\alpha^{\mathrm{S}}(\mathbf{P}_X, \mathbf{P}_{Y|X})$ (`ITW2024.tex:390`) and
     $D_\alpha(\mathbf{P}_{X|Y=\mathrm{true}} \Vert \mathbf{P}_X)$ (`ITW2024.tex:392`, including
     at $\alpha = 0$ via `counterexample_markov_scaled_pmfRenyiDiv_zero`).
   * At $\alpha = 0$ and for every $\alpha \in (0, 1) \cup (1, \infty)$, the Markov-constrained
     scaled $Y$-elementary Rényi divergence
     $D_\alpha(\mathbf{P}_{U_\alpha | Y=\mathrm{true}} \Vert \mathbf{P}_{U_\alpha})$ is not
     bounded above in $\mathbb{R}$ (`not_bddAbove_markov_scaled_pmfRenyiDiv_zero`,
     `not_bddAbove_markov_scaled_pmfRenyiDiv`) and has `EReal` supremum equal to $\top$
     (`iSup_markov_scaled_pmfRenyiDiv_zero_ereal_eq_top`,
     `iSup_markov_scaled_pmfRenyiDiv_ereal_eq_top`), refuting the equality in `ITW2024.tex:392`
     across every order $\alpha \in [0, 1) \cup (1, \infty)$
     (`not_csSup_markov_scaled_pmfRenyiDiv_eq_zero`, `not_iSup_markov_scaled_pmfRenyiDiv_ereal_eq`).
3. **Joint intended-domain non-vacuity witnesses on `Bool`** verifying Proposition 1, Theorem 1,
   Corollary 1, and Arimoto $\alpha$-leakage on genuine non-degenerate distributions.

## Main declarations

* `Papers.arxiv_2405_00423.uniformBoolPMF`, `Papers.arxiv_2405_00423.biasedBoolPMF`,
  `Papers.arxiv_2405_00423.fourFifthsBoolPMF`: concrete `Bool` probability mass functions.
* `Papers.arxiv_2405_00423.counterexample_markov_arimotoAlphaLeakage_zero`,
  `Papers.arxiv_2405_00423.not_csSup_markov_arimotoAlphaLeakage_eq_sibson_zero`,
  `Papers.arxiv_2405_00423.counterexample_markov_scaled_pmfRenyiDiv_zero`,
  `Papers.arxiv_2405_00423.unbounded_markov_scaled_pmfRenyiDiv_zero`,
  `Papers.arxiv_2405_00423.not_bddAbove_markov_scaled_pmfRenyiDiv_zero`,
  `Papers.arxiv_2405_00423.not_csSup_markov_scaled_pmfRenyiDiv_eq_zero`,
  `Papers.arxiv_2405_00423.iSup_markov_scaled_pmfRenyiDiv_zero_ereal_eq_top`,
  `Papers.arxiv_2405_00423.not_iSup_markov_scaled_pmfRenyiDiv_ereal_eq`,
  `Papers.arxiv_2405_00423.counterexample_markov_arimotoAlphaLeakage_two`,
  `Papers.arxiv_2405_00423.counterexample_markov_arimotoAlphaLeakage_half`,
  `Papers.arxiv_2405_00423.not_csSup_markov_arimotoAlphaLeakage_eq_sibson_two`,
  `Papers.arxiv_2405_00423.not_csSup_markov_arimotoAlphaLeakage_eq_sibson_half`: counterexamples
  and refutations across $\alpha \in [0, 1) \cup (1, \infty)$ to `ITW2024.tex:390,392`.
* `Papers.arxiv_2405_00423.unbounded_markov_scaled_pmfRenyiDiv`,
  `Papers.arxiv_2405_00423.not_bddAbove_markov_scaled_pmfRenyiDiv`,
  `Papers.arxiv_2405_00423.iSup_markov_scaled_pmfRenyiDiv_ereal_eq_top`: unboundedness and
  `EReal` supremum $\top$ for `ITW2024.tex:392` across $\alpha \in (0, 1) \cup (1, \infty)$.
* `Papers.arxiv_2405_00423.exists_bool_nontrivial_alphaLeakage_witness`: joint intended-domain
  non-vacuity witness on `Bool`.

## Source correspondence

* Section IV-A (`ITW2024.tex`, lines 390–392): refutations of the
  unrepaired Markov-constrained equality claims at $\alpha \in [0, 1) \cup (1, \infty)$.

## Formalization notes

See `Papers/arxiv_2405_00423/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the Markov-constrained discrepancy at `ITW2024.tex:390,392`
($\alpha \in [0, 1) \cup (1, \infty)$), refuted here and sharply repaired in
`Papers.arxiv_2405_00423.ExistingAlphaLeakage`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_00423

/-! ### Part 4 & Part 5: `Bool` Distributions, Counterexamples to `ITW2024.tex:390,392`, and
Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses

/-- Uniform prior $\mathbf{P}_X(b) = 1/2$ on `Bool`. -/
def uniformBoolPMF : PMF Bool :=
  mkNormalizedPMF (fun _ : Bool ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) ⟨true, zero_lt_one⟩

/-- Definitional unfolding of `uniformBoolPMF`. -/
theorem uniformBoolPMF_def :
    uniformBoolPMF =
      mkNormalizedPMF (fun _ : Bool ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) ⟨true, zero_lt_one⟩ := (rfl)

@[simp]
theorem uniformBoolPMF_toReal (b : Bool) : (uniformBoolPMF b).toReal = 2⁻¹ := by
  rw [uniformBoolPMF_def, mkNormalizedPMF_toReal, Fintype.sum_bool]; norm_num

@[simp]
theorem suppFinset_uniformBoolPMF : suppFinset uniformBoolPMF = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro b; rw [mem_suppFinset_iff_toReal_pos, uniformBoolPMF_toReal]; norm_num

/-- Biased distribution $\mathbf{P}_X(\mathrm{true}) = 3/4$, $\mathbf{P}_X(\mathrm{false}) = 1/4$
on `Bool`. -/
def biasedBoolPMF : PMF Bool :=
  mkNormalizedPMF (fun b : Bool ↦ if b then (3 : ℝ) else 1)
    (fun b ↦ by cases b <;> norm_num) ⟨true, by norm_num⟩

/-- Definitional unfolding of `biasedBoolPMF`. -/
theorem biasedBoolPMF_def :
    biasedBoolPMF =
      mkNormalizedPMF (fun b : Bool ↦ if b then (3 : ℝ) else 1)
        (fun b ↦ by cases b <;> norm_num) ⟨true, by norm_num⟩ := (rfl)

@[simp]
theorem biasedBoolPMF_toReal_true : (biasedBoolPMF true).toReal = 3 / 4 := by
  rw [biasedBoolPMF_def, mkNormalizedPMF_toReal, Fintype.sum_bool]; norm_num

@[simp]
theorem biasedBoolPMF_toReal_false : (biasedBoolPMF false).toReal = 1 / 4 := by
  rw [biasedBoolPMF_def, mkNormalizedPMF_toReal, Fintype.sum_bool]; norm_num

@[simp]
theorem suppFinset_biasedBoolPMF : suppFinset biasedBoolPMF = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro b; rw [mem_suppFinset_iff_toReal_pos]; cases b <;> simp

/-- Biased distribution $\mathbf{P}_X(\mathrm{true}) = 4/5$, $\mathbf{P}_X(\mathrm{false}) = 1/5$
on `Bool`, yielding rational Sibson partition sums at both $\alpha = 2$ and $\alpha = 1/2$. -/
def fourFifthsBoolPMF : PMF Bool :=
  mkNormalizedPMF (fun b : Bool ↦ if b then (4 : ℝ) else 1)
    (fun b ↦ by cases b <;> norm_num) ⟨true, by norm_num⟩

/-- Definitional unfolding of `fourFifthsBoolPMF`. -/
theorem fourFifthsBoolPMF_def :
    fourFifthsBoolPMF =
      mkNormalizedPMF (fun b : Bool ↦ if b then (4 : ℝ) else 1)
        (fun b ↦ by cases b <;> norm_num) ⟨true, by norm_num⟩ := (rfl)

@[simp]
theorem fourFifthsBoolPMF_toReal_true : (fourFifthsBoolPMF true).toReal = 4 / 5 := by
  rw [fourFifthsBoolPMF_def, mkNormalizedPMF_toReal, Fintype.sum_bool]; norm_num

@[simp]
theorem fourFifthsBoolPMF_toReal_false : (fourFifthsBoolPMF false).toReal = 1 / 5 := by
  rw [fourFifthsBoolPMF_def, mkNormalizedPMF_toReal, Fintype.sum_bool]; norm_num

@[simp]
theorem suppFinset_fourFifthsBoolPMF : suppFinset fourFifthsBoolPMF = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro b; rw [mem_suppFinset_iff_toReal_pos]; cases b <;> simp

private lemma pmf_map_equiv_apply {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    (p.map e) b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (by subst h; simp)
    simp [hne]

private lemma scaledPMF_zero_toReal_of_full_support {U : Type*} [Fintype U] {P_U : PMF U}
    (hfull : ∀ u : U, P_U u ≠ 0) (u : U) :
    (scaledPMF 0 P_U u).toReal = (Fintype.card U : ℝ)⁻¹ := by
  have hsupp : suppFinset P_U = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun u' ↦ mem_suppFinset_iff.2 (hfull u')
  rw [scaledPMF_zero_toReal, ite_eq_left (hfull u), hsupp, Finset.card_univ, one_div]

private lemma posteriorPMF_pure {X : Type*} [Fintype X] (P : PMF X) {x : X} (hx : P x ≠ 0) :
    posteriorPMF P PMF.pure x = PMF.pure x := by
  have hout : channelOutputPMF P PMF.pure = P := PMF.bind_pure P
  have hx_pos : 0 < (P x).toReal := ENNReal.toReal_pos hx (P.apply_ne_top x)
  ext z
  rw [← ENNReal.toReal_eq_toReal_iff' ((posteriorPMF P PMF.pure x).apply_ne_top z)
    ((PMF.pure x).apply_ne_top z), posteriorPMF_toReal_of_ne_zero (hout.symm ▸ hx) z, hout]
  by_cases hzx : z = x
  · subst hzx; simp [div_self hx_pos.ne']
  · simp [PMF.pure_apply, hzx, Ne.symm hzx]

private lemma suppFinset_pure {X : Type*} [Fintype X] (x : X) :
    suppFinset (PMF.pure x) = {x} := by
  ext z; simp [mem_suppFinset_iff, PMF.pure_apply]

private lemma pmfRenyiDiv_zero_posteriorPMF_pure {X : Type*} [Fintype X] (P : PMF X) {x : X}
    (hx : P x ≠ 0) :
    pmfRenyiDiv 0 (posteriorPMF P PMF.pure x) P = -Real.log (P x).toReal := by
  rw [posteriorPMF_pure P hx, pmfRenyiDiv_zero, suppFinset_pure, Finset.sum_singleton]

private lemma pmfRenyiDiv_posteriorPMF_pure {X : Type*} [Fintype X] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) (P : PMF X) {x : X} (hx : P x ≠ 0) :
    pmfRenyiDiv (ENNReal.ofReal α) (posteriorPMF P PMF.pure x) P = -Real.log (P x).toReal := by
  have hx_pos : 0 < (P x).toReal := ENNReal.toReal_pos hx (P.apply_ne_top x)
  have hsupp : (PMF.pure x).support ⊆ P.support := by
    intro z hz; rw [PMF.support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact (P.mem_support_iff z).2 hx
  rw [posteriorPMF_pure P hx, pmfRenyiDiv_ofReal_eq_log_sum_rpow hα₀ hα₁ (PMF.pure x) P hsupp,
    suppFinset_pure, Finset.sum_singleton, PMF.pure_apply_self, ENNReal.toReal_one, Real.one_rpow,
    one_mul, Real.log_rpow hx_pos, show 1 - α = -(α - 1) by ring]
  field_simp [sub_ne_zero.2 hα₁]

private lemma channelSibsonMutualInfo_bool_pure {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (P : PMF Bool) :
    channelSibsonMutualInfo (ENNReal.ofReal α) P PMF.pure =
      α / (α - 1) * Real.log ((P true).toReal ^ α⁻¹ + (P false).toReal ^ α⁻¹) := by
  rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁, sibsonPartitionSum_def,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp [PMF.pure_apply, Real.zero_rpow hα₀.ne']

private lemma channelSibsonMutualInfo_two_uniformBool_pure :
    channelSibsonMutualInfo (ENNReal.ofReal 2) uniformBoolPMF PMF.pure = Real.log 2 := by
  rw [channelSibsonMutualInfo_bool_pure zero_lt_two (by norm_num), uniformBoolPMF_toReal,
    uniformBoolPMF_toReal]
  have hsq : (2 * ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ))) ^ 2 = 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsum : (2⁻¹ : ℝ) ^ (2⁻¹ : ℝ) + (2⁻¹ : ℝ) ^ (2⁻¹ : ℝ) = Real.sqrt 2 := by
    rw [← two_mul, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ))), hsq]
  rw [hsum, Real.log_sqrt zero_le_two]; ring

private lemma channelSibsonMutualInfo_two_fourFifthsBool_pure :
    channelSibsonMutualInfo (ENNReal.ofReal 2) fourFifthsBoolPMF PMF.pure = Real.log (9 / 5) := by
  rw [channelSibsonMutualInfo_bool_pure zero_lt_two (by norm_num), fourFifthsBoolPMF_toReal_true,
    fourFifthsBoolPMF_toReal_false]
  have h45 : ((4 / 5 : ℝ) ^ (2⁻¹ : ℝ)) = 2 * ((1 / 5 : ℝ) ^ (2⁻¹ : ℝ)) := by
    have h4 : (4 : ℝ) ^ (2⁻¹ : ℝ) = 2 := by
      rw [← one_div, ← Real.sqrt_eq_rpow, show (4 : ℝ) =
        2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [show (4 / 5 : ℝ) = 4 * (1 / 5) by norm_num, Real.mul_rpow (by norm_num) (by norm_num), h4]
  have hsq : (3 * ((1 / 5 : ℝ) ^ (2⁻¹ : ℝ))) ^ 2 = 9 / 5 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 5 : ℝ) ^ (2⁻¹ : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsum : (4 / 5 : ℝ) ^ (2⁻¹ : ℝ) + (1 / 5 : ℝ) ^ (2⁻¹ : ℝ) = Real.sqrt (9 / 5) := by
    rw [h45, show 2 * ((1 / 5 : ℝ) ^ (2⁻¹ : ℝ)) + (1 / 5 : ℝ) ^ (2⁻¹ : ℝ) =
      3 * ((1 / 5 : ℝ) ^ (2⁻¹ : ℝ)) by ring,
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * ((1 / 5 : ℝ) ^ (2⁻¹ : ℝ))), hsq]
  rw [hsum, Real.log_sqrt (by norm_num)]; ring

private lemma channelSibsonMutualInfo_zero_bool_pure (P : PMF Bool) :
    channelSibsonMutualInfo 0 P PMF.pure = -Real.log (max (P true).toReal (P false).toReal) := by
  rw [channelSibsonMutualInfo_zero_eq]; congr 2
  refine le_antisymm (ciSup_le fun y ↦ ?_) (max_le ?_ ?_)
  · rw [channelZeroWeight_def, Finset.sum_filter, Fintype.sum_bool]
    cases y <;> simp [PMF.pure_apply]
  · have h : channelZeroWeight P PMF.pure true = (P true).toReal := by
      rw [channelZeroWeight_def, Finset.sum_filter, Fintype.sum_bool]; simp [PMF.pure_apply]
    rw [← h]; exact le_ciSup (Finite.bddAbove_range _) true
  · have h : channelZeroWeight P PMF.pure false = (P false).toReal := by
      rw [channelZeroWeight_def, Finset.sum_filter, Fintype.sum_bool]; simp [PMF.pure_apply]
    rw [← h]; exact le_ciSup (Finite.bddAbove_range _) false

/-- **Counterexample at $\alpha = 0$ to `ITW2024.tex:390` under the true Markov constraint**:
for $\mathbf{P}_X = \mathrm{fourFifthsBoolPMF}$ and noiseless $W = \mathrm{PMF.pure}$ on `Bool`,
the bijective Markov source $s = \langle 2, \mathbf{P}_X.\mathrm{map}\ e^{-1},
\mathrm{PMF.pure} \circ e \rangle$ satisfies $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} =
\mathbf{P}_X$ and $\mathcal{L}_0(U \to Y) = \log 2 > \log(5/4) =
I_0^{\mathrm{S}}(\mathbf{P}_X, W)$. -/
theorem counterexample_markov_arimotoAlphaLeakage_zero :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool) (s : FiniteMarkovSource Bool),
      s.2.1.bind s.2.2 = P_X ∧
      channelSibsonMutualInfo 0 P_X W <
        arimotoAlphaLeakage 0 s.2.1 (markovChannel s.2.2 W) := by
  let e : Fin 2 ≃ Bool := (Fintype.equivFin Bool).symm
  let P_U : PMF (Fin 2) := fourFifthsBoolPMF.map e.symm
  let K : DiscreteChannel (Fin 2) Bool := fun u ↦ PMF.pure (e u)
  have hUX : P_U.bind K = fourFifthsBoolPMF := by
    ext b; rw [PMF.bind_map]; simp [K]
  have hPU_ne : ∀ u : Fin 2, P_U u ≠ 0 := fun u ↦ by
    have hmap : P_U u = fourFifthsBoolPMF (e u) := by
      dsimp only [P_U]; rw [pmf_map_equiv_apply]; simp
    rw [hmap]
    exact mem_suppFinset_iff.1 (suppFinset_fourFifthsBoolPMF ▸ Finset.mem_univ (e u))
  have hsc_map : (scaledPMF 0 P_U).map e = uniformBoolPMF := by
    ext b
    rw [← ENNReal.toReal_eq_toReal_iff'
      (((scaledPMF 0 P_U).map e).apply_ne_top b) (uniformBoolPMF.apply_ne_top b),
      pmf_map_equiv_apply e (scaledPMF 0 P_U) b,
      scaledPMF_zero_toReal_of_full_support hPU_ne, uniformBoolPMF_toReal]
    norm_num
  refine ⟨fourFifthsBoolPMF, PMF.pure, ⟨2, P_U, K⟩, hUX, ?_⟩
  dsimp only
  rw [arimotoAlphaLeakage_zero,
    channelSibsonMutualInfo_markovChannel_pure 0 (scaledPMF 0 P_U) e PMF.pure, hsc_map,
    channelSibsonMutualInfo_zero_bool_pure, channelSibsonMutualInfo_zero_bool_pure]
  simp only [fourFifthsBoolPMF_toReal_true, fourFifthsBoolPMF_toReal_false, uniformBoolPMF_toReal]
  have h1 : -Real.log (max (4 / 5 : ℝ) (1 / 5)) = Real.log (5 / 4) := by
    rw [max_eq_left (by norm_num), ← Real.log_inv]; norm_num
  have h2 : -Real.log (max (2⁻¹ : ℝ) 2⁻¹) = Real.log 2 := by
    rw [max_self, ← Real.log_inv, inv_inv]
  rw [h1, h2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Explicit refutation of the `sSup` equality at $\alpha = 0$ (`ITW2024.tex:390`) under the true
Markov constraint $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$. -/
theorem not_csSup_markov_arimotoAlphaLeakage_eq_sibson_zero :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool),
      sSup ((fun s : FiniteMarkovSource Bool ↦
        arimotoAlphaLeakage 0 s.2.1 (markovChannel s.2.2 W)) ''
          {s : FiniteMarkovSource Bool | s.2.1.bind s.2.2 = P_X}) ≠
        channelSibsonMutualInfo 0 P_X W := by
  obtain ⟨P_X, W, s, hs, hlt⟩ := counterexample_markov_arimotoAlphaLeakage_zero
  refine ⟨P_X, W, ne_of_gt ?_⟩
  have hbdd : BddAbove ((fun t : FiniteMarkovSource Bool ↦
      arimotoAlphaLeakage 0 t.2.1 (markovChannel t.2.2 W)) ''
        {t : FiniteMarkovSource Bool | t.2.1.bind t.2.2 = P_X}) :=
    ⟨Real.log (Fintype.card Bool), by
      rintro _ ⟨t, ht, rfl⟩
      exact (arimotoAlphaLeakage_zero_markov_le W ht).2.trans
        (channelSibsonMutualInfo_le_log_card_right 0 _ W)⟩
  exact hlt.trans_le (le_csSup hbdd ⟨s, hs, rfl⟩)

/-- **Counterexample at $\alpha = 0$ to `ITW2024.tex:392` under the true Markov constraint**:
for $\mathbf{P}_X = \mathrm{fourFifthsBoolPMF}$ and noiseless $W = \mathrm{PMF.pure}$ on `Bool`,
the bijective Markov source $s = \langle 2, \mathbf{P}_X.\mathrm{map}\ e^{-1},
\mathrm{PMF.pure} \circ e \rangle$ satisfies $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} =
\mathbf{P}_X$ and $D_0(\mathbf{P}_{X|Y=\mathrm{true}} \Vert \mathbf{P}_X) = \log(5/4) < \log 2 =
D_0(\mathbf{P}_{U_0|Y=\mathrm{true}} \Vert \mathbf{P}_{U_0})$. -/
theorem counterexample_markov_scaled_pmfRenyiDiv_zero :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool) (s : FiniteMarkovSource Bool),
      s.2.1.bind s.2.2 = P_X ∧
      pmfRenyiDiv 0 (posteriorPMF P_X W true) P_X <
        pmfRenyiDiv 0 (posteriorPMF (scaledPMF 0 s.2.1) (markovChannel s.2.2 W) true)
          (scaledPMF 0 s.2.1) := by
  let e : Fin 2 ≃ Bool := (Fintype.equivFin Bool).symm
  let P_U : PMF (Fin 2) := fourFifthsBoolPMF.map e.symm
  let K : DiscreteChannel (Fin 2) Bool := fun u ↦ PMF.pure (e u)
  have hUX : P_U.bind K = fourFifthsBoolPMF := by
    ext b; rw [PMF.bind_map]; simp [K]
  have hPU_ne : ∀ u : Fin 2, P_U u ≠ 0 := fun u ↦ by
    have hmap : P_U u = fourFifthsBoolPMF (e u) := by
      dsimp only [P_U]; rw [pmf_map_equiv_apply]; simp
    rw [hmap]
    exact mem_suppFinset_iff.1 (suppFinset_fourFifthsBoolPMF ▸ Finset.mem_univ (e u))
  have hsc_map : (scaledPMF 0 P_U).map e = uniformBoolPMF := by
    ext b
    rw [← ENNReal.toReal_eq_toReal_iff'
      (((scaledPMF 0 P_U).map e).apply_ne_top b) (uniformBoolPMF.apply_ne_top b),
      pmf_map_equiv_apply e (scaledPMF 0 P_U) b,
      scaledPMF_zero_toReal_of_full_support hPU_ne, uniformBoolPMF_toReal]
    norm_num
  refine ⟨fourFifthsBoolPMF, PMF.pure, ⟨2, P_U, K⟩, hUX, ?_⟩
  dsimp only
  rw [pmfRenyiDiv_posteriorPMF_markovChannel_pure 0 (scaledPMF 0 P_U) e PMF.pure true, hsc_map,
    pmfRenyiDiv_zero_posteriorPMF_pure fourFifthsBoolPMF (mem_suppFinset_iff.1 (by simp)),
    pmfRenyiDiv_zero_posteriorPMF_pure uniformBoolPMF (mem_suppFinset_iff.1 (by simp)),
    fourFifthsBoolPMF_toReal_true, uniformBoolPMF_toReal]
  have h1 : -Real.log (4 / 5 : ℝ) = Real.log (5 / 4) := by
    rw [← Real.log_inv]; norm_num
  have h2 : -Real.log (2⁻¹ : ℝ) = Real.log 2 := by
    rw [← Real.log_inv, inv_inv]
  rw [h1, h2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma counterexample_bool_posterior_lt {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) {n : ℕ}
    {P_U : PMF (Fin n)} {f : Fin n → Bool}
    (hQX : (scaledPMF α P_U).bind (fun u ↦ PMF.pure (f u)) = uniformBoolPMF) :
    pmfRenyiDiv (ENNReal.ofReal α) (posteriorPMF fourFifthsBoolPMF PMF.pure true)
      fourFifthsBoolPMF <
      pmfRenyiDiv (ENNReal.ofReal α)
        (posteriorPMF (scaledPMF α P_U) (markovChannel (fun u ↦ PMF.pure (f u)) PMF.pure) true)
        (scaledPMF α P_U) := by
  rw [pmfRenyiDiv_posteriorPMF_markovChannel_pure (ENNReal.ofReal α) (scaledPMF α P_U) f
    PMF.pure true]
  change pmfRenyiDiv (ENNReal.ofReal α) (posteriorPMF fourFifthsBoolPMF PMF.pure true)
      fourFifthsBoolPMF <
    pmfRenyiDiv (ENNReal.ofReal α)
      (posteriorPMF ((scaledPMF α P_U).bind (fun u ↦ PMF.pure (f u))) PMF.pure true)
      ((scaledPMF α P_U).bind (fun u ↦ PMF.pure (f u)))
  rw [hQX,
    pmfRenyiDiv_posteriorPMF_pure hα₀ hα₁ fourFifthsBoolPMF (mem_suppFinset_iff.1 (by simp)),
    pmfRenyiDiv_posteriorPMF_pure hα₀ hα₁ uniformBoolPMF (mem_suppFinset_iff.1 (by simp)),
    fourFifthsBoolPMF_toReal_true, uniformBoolPMF_toReal]
  exact neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))

private lemma not_csSup_markov_arimotoAlphaLeakage_of_lt {α : ℝ} (hα₀ : 0 < α)
    (hex : ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool) (s : FiniteMarkovSource Bool),
      s.2.1.bind s.2.2 = P_X ∧
      channelSibsonMutualInfo (ENNReal.ofReal α) P_X W <
        arimotoAlphaLeakage (ENNReal.ofReal α) s.2.1 (markovChannel s.2.2 W)) :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool),
      sSup ((fun s : FiniteMarkovSource Bool ↦
        arimotoAlphaLeakage (ENNReal.ofReal α) s.2.1 (markovChannel s.2.2 W)) ''
          {s : FiniteMarkovSource Bool | s.2.1.bind s.2.2 = P_X}) ≠
        channelSibsonMutualInfo (ENNReal.ofReal α) P_X W := by
  obtain ⟨P_X, W, s, hs, hlt⟩ := hex
  refine ⟨P_X, W, ne_of_gt ?_⟩
  have hbdd : BddAbove ((fun t : FiniteMarkovSource Bool ↦
      arimotoAlphaLeakage (ENNReal.ofReal α) t.2.1 (markovChannel t.2.2 W)) ''
        {t : FiniteMarkovSource Bool | t.2.1.bind t.2.2 = P_X}) :=
    ⟨Real.log (Fintype.card Bool), by
      rintro _ ⟨t, ht, rfl⟩
      exact (arimotoAlphaLeakage_markov_le hα₀ W ht).2.trans
        (channelSibsonMutualInfo_le_log_card_right (ENNReal.ofReal α) _ W)⟩
  exact hlt.trans_le (le_csSup hbdd ⟨s, hs, rfl⟩)

/-- **Counterexample at $\alpha = 2$ to `ITW2024.tex:390,392` under the true Markov constraint**:
for $\mathbf{P}_X = \mathrm{fourFifthsBoolPMF}$ and noiseless $W = \mathrm{PMF.pure}$ on `Bool`,
there exists a genuine finite Markov source $s$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U}
= \mathbf{P}_X$ strictly exceeding both $I_2^{\mathrm{S}}(\mathbf{P}_X, W)$ and
$D_2(\mathbf{P}_{X|Y=\mathrm{true}} \Vert \mathbf{P}_X)$. -/
theorem counterexample_markov_arimotoAlphaLeakage_two :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool) (s : FiniteMarkovSource Bool),
      s.2.1.bind s.2.2 = P_X ∧
      channelSibsonMutualInfo (ENNReal.ofReal 2) P_X W <
        arimotoAlphaLeakage (ENNReal.ofReal 2) s.2.1 (markovChannel s.2.2 W) ∧
      pmfRenyiDiv (ENNReal.ofReal 2) (posteriorPMF P_X W true) P_X <
        pmfRenyiDiv (ENNReal.ofReal 2)
          (posteriorPMF (scaledPMF 2 s.2.1) (markovChannel s.2.2 W) true)
          (scaledPMF 2 s.2.1) := by
  have hsupp : uniformBoolPMF.support = fourFifthsBoolPMF.support := by
    rw [← coe_suppFinset, ← coe_suppFinset, suppFinset_uniformBoolPMF,
      suppFinset_fourFifthsBoolPMF]
  obtain ⟨n, P_U, f, hUX, hQX⟩ := exists_finiteMarkovSource_scaled_bind_eq
    (α := 2) zero_lt_two (by norm_num) fourFifthsBoolPMF uniformBoolPMF hsupp
  refine ⟨fourFifthsBoolPMF, PMF.pure, ⟨n, P_U, fun u ↦ PMF.pure (f u)⟩, hUX, ?_,
    counterexample_bool_posterior_lt zero_lt_two (by norm_num) hQX⟩
  rw [arimotoAlphaLeakage_ofReal zero_lt_two,
    channelSibsonMutualInfo_markovChannel_pure (ENNReal.ofReal 2) (scaledPMF 2 P_U) f PMF.pure]
  change channelSibsonMutualInfo (ENNReal.ofReal 2) fourFifthsBoolPMF PMF.pure <
    channelSibsonMutualInfo (ENNReal.ofReal 2)
      ((scaledPMF 2 P_U).bind (fun u ↦ PMF.pure (f u))) PMF.pure
  rw [hQX, channelSibsonMutualInfo_two_fourFifthsBool_pure,
    channelSibsonMutualInfo_two_uniformBool_pure]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **Counterexample at $\alpha = 1/2$ to `ITW2024.tex:390,392` under the true Markov constraint**:
for $\mathbf{P}_X = \mathrm{fourFifthsBoolPMF}$ and noiseless $W = \mathrm{PMF.pure}$ on `Bool`,
there exists a genuine finite Markov source $s$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U}
= \mathbf{P}_X$ strictly exceeding both $I_{1/2}^{\mathrm{S}}(\mathbf{P}_X, W)$ and
$D_{1/2}(\mathbf{P}_{X|Y=\mathrm{true}} \Vert \mathbf{P}_X)$. -/
theorem counterexample_markov_arimotoAlphaLeakage_half :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool) (s : FiniteMarkovSource Bool),
      s.2.1.bind s.2.2 = P_X ∧
      channelSibsonMutualInfo (ENNReal.ofReal (1 / 2)) P_X W <
        arimotoAlphaLeakage (ENNReal.ofReal (1 / 2)) s.2.1 (markovChannel s.2.2 W) ∧
      pmfRenyiDiv (ENNReal.ofReal (1 / 2)) (posteriorPMF P_X W true) P_X <
        pmfRenyiDiv (ENNReal.ofReal (1 / 2))
          (posteriorPMF (scaledPMF (1 / 2) s.2.1) (markovChannel s.2.2 W) true)
          (scaledPMF (1 / 2) s.2.1) := by
  have hsupp : uniformBoolPMF.support = fourFifthsBoolPMF.support := by
    rw [← coe_suppFinset, ← coe_suppFinset, suppFinset_uniformBoolPMF,
      suppFinset_fourFifthsBoolPMF]
  obtain ⟨n, P_U, f, hUX, hQX⟩ := exists_finiteMarkovSource_scaled_bind_eq
    (α := 1 / 2) (by norm_num) (by norm_num) fourFifthsBoolPMF uniformBoolPMF hsupp
  refine ⟨fourFifthsBoolPMF, PMF.pure, ⟨n, P_U, fun u ↦ PMF.pure (f u)⟩, hUX, ?_,
    counterexample_bool_posterior_lt (by norm_num) (by norm_num) hQX⟩
  rw [arimotoAlphaLeakage_ofReal (by norm_num),
    channelSibsonMutualInfo_markovChannel_pure (ENNReal.ofReal (1 / 2))
      (scaledPMF (1 / 2) P_U) f PMF.pure]
  change channelSibsonMutualInfo (ENNReal.ofReal (1 / 2)) fourFifthsBoolPMF PMF.pure <
    channelSibsonMutualInfo (ENNReal.ofReal (1 / 2))
      ((scaledPMF (1 / 2) P_U).bind (fun u ↦ PMF.pure (f u))) PMF.pure
  rw [hQX, channelSibsonMutualInfo_bool_pure (by norm_num) (by norm_num),
    channelSibsonMutualInfo_bool_pure (by norm_num) (by norm_num),
    fourFifthsBoolPMF_toReal_true, fourFifthsBoolPMF_toReal_false, uniformBoolPMF_toReal,
    uniformBoolPMF_toReal]
  have h1 : (4 / 5 : ℝ) ^ (1 / 2 : ℝ)⁻¹ + (1 / 5 : ℝ) ^ (1 / 2 : ℝ)⁻¹ = (25 / 17 : ℝ)⁻¹ := by
    norm_num
  have h2 : (2⁻¹ : ℝ) ^ (1 / 2 : ℝ)⁻¹ + (2⁻¹ : ℝ) ^ (1 / 2 : ℝ)⁻¹ = 2⁻¹ := by norm_num
  rw [h1, h2, Real.log_inv, Real.log_inv]
  have hlt : Real.log (25 / 17) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Explicit refutation of the `sSup` equality at $\alpha = 2$ (`ITW2024.tex:390`) under the true
Markov constraint $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$. -/
theorem not_csSup_markov_arimotoAlphaLeakage_eq_sibson_two :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool),
      sSup ((fun s : FiniteMarkovSource Bool ↦
        arimotoAlphaLeakage (ENNReal.ofReal 2) s.2.1 (markovChannel s.2.2 W)) ''
          {s : FiniteMarkovSource Bool | s.2.1.bind s.2.2 = P_X}) ≠
        channelSibsonMutualInfo (ENNReal.ofReal 2) P_X W :=
  not_csSup_markov_arimotoAlphaLeakage_of_lt zero_lt_two
    (let ⟨P_X, W, s, hs, hlt, _⟩ := counterexample_markov_arimotoAlphaLeakage_two
     ⟨P_X, W, s, hs, hlt⟩)

/-- Explicit refutation of the `sSup` equality at $\alpha = 1/2$ (`ITW2024.tex:390`) under the true
Markov constraint $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$. -/
theorem not_csSup_markov_arimotoAlphaLeakage_eq_sibson_half :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool),
      sSup ((fun s : FiniteMarkovSource Bool ↦
        arimotoAlphaLeakage (ENNReal.ofReal (1 / 2)) s.2.1 (markovChannel s.2.2 W)) ''
          {s : FiniteMarkovSource Bool | s.2.1.bind s.2.2 = P_X}) ≠
        channelSibsonMutualInfo (ENNReal.ofReal (1 / 2)) P_X W :=
  not_csSup_markov_arimotoAlphaLeakage_of_lt (by norm_num)
    (let ⟨P_X, W, s, hs, hlt, _⟩ := counterexample_markov_arimotoAlphaLeakage_half
     ⟨P_X, W, s, hs, hlt⟩)

/-- **Unboundedness of Markov-constrained scaled $Y$-elementary Rényi divergence**: for every
$\alpha \in (0, 1) \cup (1, \infty)$ and every real bound $M$, there exists a finite Markov source
$s$ on `Bool` with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathrm{uniformBoolPMF}$ such
that $D_\alpha(\mathbf{P}_{U_\alpha | Y=\mathrm{true}} \Vert \mathbf{P}_{U_\alpha}) > M$. -/
theorem unbounded_markov_scaled_pmfRenyiDiv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (M : ℝ) :
    ∃ s : FiniteMarkovSource Bool,
      s.2.1.bind s.2.2 = uniformBoolPMF ∧
      M < pmfRenyiDiv (ENNReal.ofReal α)
        (posteriorPMF (scaledPMF α s.2.1) (markovChannel s.2.2 PMF.pure) true)
        (scaledPMF α s.2.1) := by
  let p : ℝ := min (1 / 2) (Real.exp (-M - 1))
  have hp_pos : 0 < p := lt_min (by norm_num) (Real.exp_pos _)
  have hp_lt1 : p < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let Q : PMF Bool := mkNormalizedPMF (fun b : Bool ↦ if b then p else 1 - p)
    (fun b ↦ by cases b <;> [exact sub_nonneg.2 hp_lt1.le; exact hp_pos.le])
    ⟨true, by simpa using hp_pos⟩
  have hQ_true : (Q true).toReal = p := by
    rw [mkNormalizedPMF_toReal, Fintype.sum_bool]; simp
  have hQ_supp : Q.support = uniformBoolPMF.support := by
    rw [← coe_suppFinset uniformBoolPMF, suppFinset_uniformBoolPMF, Finset.coe_univ]
    ext b; dsimp only [Q]; rw [mem_support_mkNormalizedPMF_iff]
    cases b <;> simp [sub_pos.2 hp_lt1, hp_pos]
  obtain ⟨s, hs, hEq⟩ := exists_markov_scaled_pmfRenyiDiv_eq hα₀ hα₁ uniformBoolPMF Q hQ_supp
    PMF.pure
  refine ⟨s, hs, ?_⟩
  have hQt_ne : Q true ≠ 0 := (Q.mem_support_iff true).1
    (hQ_supp.symm ▸ (by rw [← coe_suppFinset, suppFinset_uniformBoolPMF]; simp))
  rw [hEq true, pmfRenyiDiv_posteriorPMF_pure hα₀ hα₁ Q hQt_ne, hQ_true]
  linarith [Real.log_le_log hp_pos (min_le_right (1 / 2) (Real.exp (-M - 1))),
    Real.log_exp (-M - 1)]

/-- **Non-boundedness above of Markov-constrained scaled $Y$-elementary Rényi divergence**:
for every $\alpha \in (0, 1) \cup (1, \infty)$, the image of
$D_\alpha(\mathbf{P}_{U_\alpha | Y=\mathrm{true}} \Vert \mathbf{P}_{U_\alpha})$ over all
finite Markov chains $U - X - Y$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} =
\mathrm{uniformBoolPMF}$ is not bounded above in $\mathbb{R}$. -/
theorem not_bddAbove_markov_scaled_pmfRenyiDiv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    ¬ BddAbove ((fun s : FiniteMarkovSource Bool ↦
      pmfRenyiDiv (ENNReal.ofReal α)
        (posteriorPMF (scaledPMF α s.2.1) (markovChannel s.2.2 PMF.pure) true)
        (scaledPMF α s.2.1)) ''
        {s : FiniteMarkovSource Bool | s.2.1.bind s.2.2 = uniformBoolPMF}) := by
  rintro ⟨M, hM⟩
  obtain ⟨s, hs, hlt⟩ := unbounded_markov_scaled_pmfRenyiDiv hα₀ hα₁ M
  exact not_le_of_gt hlt (hM ⟨s, hs, rfl⟩)

/-- **Extended-real supremum of Markov-constrained scaled $Y$-elementary Rényi divergence**:
for every $\alpha \in (0, 1) \cup (1, \infty)$, the `EReal` supremum of
$D_\alpha(\mathbf{P}_{U_\alpha | Y=\mathrm{true}} \Vert \mathbf{P}_{U_\alpha})$ over all
finite Markov chains $U - X - Y$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} =
\mathrm{uniformBoolPMF}$ equals $\top$, strictly exceeding
$D_\alpha(\mathbf{P}_{X | Y=\mathrm{true}} \Vert \mathbf{P}_X) = \log 2$ (`ITW2024.tex:392`). -/
theorem iSup_markov_scaled_pmfRenyiDiv_ereal_eq_top {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    (⨆ s : {s : FiniteMarkovSource Bool // s.2.1.bind s.2.2 = uniformBoolPMF},
      (pmfRenyiDiv (ENNReal.ofReal α)
        (posteriorPMF (scaledPMF α s.1.2.1) (markovChannel s.1.2.2 PMF.pure) true)
        (scaledPMF α s.1.2.1) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  obtain ⟨s, hs, hlt⟩ := unbounded_markov_scaled_pmfRenyiDiv hα₀ hα₁ M
  exact (EReal.coe_lt_coe_iff.2 hlt).trans_le
    (le_iSup (fun t : {s : FiniteMarkovSource Bool // s.2.1.bind s.2.2 = uniformBoolPMF} ↦
      (pmfRenyiDiv (ENNReal.ofReal α)
        (posteriorPMF (scaledPMF α t.1.2.1) (markovChannel t.1.2.2 PMF.pure) true)
        (scaledPMF α t.1.2.1) : EReal)) ⟨s, hs⟩)

/-- **Unboundedness at $\alpha = 0$ of Markov-constrained scaled $Y$-elementary Rényi
divergence**: for every real bound $M$, there exists a finite Markov source $s$ on `Bool` with
$\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathrm{fourFifthsBoolPMF}$ such that
$D_0(\mathbf{P}_{U_0 | Y=\mathrm{true}} \Vert \mathbf{P}_{U_0}) > M$. -/
theorem unbounded_markov_scaled_pmfRenyiDiv_zero (M : ℝ) :
    ∃ s : FiniteMarkovSource Bool,
      s.2.1.bind s.2.2 = fourFifthsBoolPMF ∧
      M < pmfRenyiDiv 0
        (posteriorPMF (scaledPMF 0 s.2.1) (markovChannel s.2.2 PMF.pure) true)
        (scaledPMF 0 s.2.1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (Real.exp M))
  have hN_gt1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN_pos : (0 : ℝ) < N := zero_lt_one.trans hN_gt1
  have hExp_lt : Real.exp M < N := (le_max_right _ _).trans_lt hN
  let w : Fin (N + 1) → ℝ := Fin.cons (4 / 5) (fun _ : Fin N ↦ (1 / 5 : ℝ) / (N : ℝ))
  let f : Fin (N + 1) → Bool := Fin.cons true (fun _ : Fin N ↦ false)
  have hw_pos : ∀ u : Fin (N + 1), 0 < w u := fun u ↦
    Fin.cases (by dsimp [w]; norm_num)
      (fun _ ↦ by dsimp [w]; exact div_pos (by norm_num) hN_pos) u
  have hw_sum : ∑ u : Fin (N + 1), w u = 1 := by
    rw [Fin.sum_univ_succ]
    simp [w, mul_div_cancel₀ _ hN_pos.ne']
    norm_num
  let P_U : PMF (Fin (N + 1)) :=
    mkNormalizedPMF w (fun u ↦ (hw_pos u).le) ⟨0, hw_pos 0⟩
  have hPU_toReal : ∀ u : Fin (N + 1), (P_U u).toReal = w u := fun u ↦ by
    rw [mkNormalizedPMF_toReal, hw_sum, div_one]
  have hPU_ne : ∀ u : Fin (N + 1), P_U u ≠ 0 := fun u ↦
    (P_U.mem_support_iff u).1 ((mem_support_mkNormalizedPMF_iff w _ _ u).2 (hw_pos u))
  have hUX : P_U.bind (fun u ↦ PMF.pure (f u)) = fourFifthsBoolPMF := by
    ext b
    rw [← ENNReal.toReal_eq_toReal_iff'
      ((P_U.bind (fun u ↦ PMF.pure (f u))).apply_ne_top b) (fourFifthsBoolPMF.apply_ne_top b)]
    change (channelOutputPMF P_U (fun u ↦ PMF.pure (f u)) b).toReal =
      (fourFifthsBoolPMF b).toReal
    rw [toReal_channelOutputPMF_apply]
    simp_rw [hPU_toReal]
    rw [Fin.sum_univ_succ]
    cases b <;> simp [w, f, mul_div_cancel₀ _ hN_pos.ne']
  refine ⟨⟨N + 1, P_U, fun u ↦ PMF.pure (f u)⟩, hUX, ?_⟩
  dsimp only
  have hmc : markovChannel (fun u ↦ PMF.pure (f u)) PMF.pure = fun u ↦ PMF.pure (f u) := by
    ext u b; simp [markovChannel_def]
  rw [hmc]
  let Q_U := scaledPMF 0 P_U
  have hQU_ne : ∀ u : Fin (N + 1), Q_U u ≠ 0 := fun u ↦
    (Q_U.mem_support_iff u).1
      (by rw [support_scaledPMF]; exact (P_U.mem_support_iff u).2 (hPU_ne u))
  have hout_real : (channelOutputPMF Q_U (fun u ↦ PMF.pure (f u)) true).toReal =
      (Q_U 0).toReal := by
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_succ]
    simp [f]
  have hout_ne : channelOutputPMF Q_U (fun u ↦ PMF.pure (f u)) true ≠ 0 := by
    rw [ne_eq, channelOutputPMF_eq_zero_iff, not_forall]
    refine ⟨0, ?_⟩
    simp [f, hQU_ne 0]
  have hpost : posteriorPMF Q_U (fun u ↦ PMF.pure (f u)) true = PMF.pure 0 := by
    ext u
    rw [← ENNReal.toReal_eq_toReal_iff'
      ((posteriorPMF Q_U (fun u ↦ PMF.pure (f u)) true).apply_ne_top u)
      ((PMF.pure (0 : Fin (N + 1))).apply_ne_top u),
      posteriorPMF_toReal_of_ne_zero hout_ne u, hout_real]
    have hQU0_ne : (Q_U 0).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hQU_ne 0, Q_U.apply_ne_top 0⟩
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩
    · simp [f, div_self hQU0_ne]
    · simp [f, Fin.succ_ne_zero i]
  rw [hpost, pmfRenyiDiv_zero, suppFinset_pure, Finset.sum_singleton]
  change M < -Real.log (scaledPMF 0 P_U 0).toReal
  rw [scaledPMF_zero_toReal_of_full_support hPU_ne 0, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    Real.log_inv, neg_neg, ← Real.log_exp M]
  exact Real.log_lt_log (Real.exp_pos M) (hExp_lt.trans (lt_add_one (N : ℝ)))

/-- **Non-boundedness above at $\alpha = 0$ of Markov-constrained scaled $Y$-elementary Rényi
divergence**: the image of $D_0(\mathbf{P}_{U_0 | Y=\mathrm{true}} \Vert \mathbf{P}_{U_0})$ over
all finite Markov chains $U - X - Y$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} =
\mathrm{fourFifthsBoolPMF}$ is not bounded above in $\mathbb{R}$. -/
theorem not_bddAbove_markov_scaled_pmfRenyiDiv_zero :
    ¬ BddAbove ((fun s : FiniteMarkovSource Bool ↦
      pmfRenyiDiv 0 (posteriorPMF (scaledPMF 0 s.2.1) (markovChannel s.2.2 PMF.pure) true)
        (scaledPMF 0 s.2.1)) ''
        {s : FiniteMarkovSource Bool | s.2.1.bind s.2.2 = fourFifthsBoolPMF}) := by
  rintro ⟨M, hM⟩
  obtain ⟨s, hs, hlt⟩ := unbounded_markov_scaled_pmfRenyiDiv_zero M
  exact not_le_of_gt hlt (hM ⟨s, hs, rfl⟩)

/-- **Explicit refutation of the `sSup` equality at $\alpha = 0$ (`ITW2024.tex:392`)**: under
the true Markov constraint $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$, the
real `sSup` of $D_0(\mathbf{P}_{U_0 | Y=\mathrm{true}} \Vert \mathbf{P}_{U_0})$ equals `0` by
unboundedness above, strictly differing from
$D_0(\mathbf{P}_{X | Y=\mathrm{true}} \Vert \mathbf{P}_X) = \log(5/4)$. -/
theorem not_csSup_markov_scaled_pmfRenyiDiv_eq_zero :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool),
      sSup ((fun s : FiniteMarkovSource Bool ↦
        pmfRenyiDiv 0 (posteriorPMF (scaledPMF 0 s.2.1) (markovChannel s.2.2 W) true)
          (scaledPMF 0 s.2.1)) ''
          {s : FiniteMarkovSource Bool | s.2.1.bind s.2.2 = P_X}) ≠
        pmfRenyiDiv 0 (posteriorPMF P_X W true) P_X := by
  refine ⟨fourFifthsBoolPMF, PMF.pure, ?_⟩
  rw [Real.sSup_of_not_bddAbove not_bddAbove_markov_scaled_pmfRenyiDiv_zero,
    pmfRenyiDiv_zero_posteriorPMF_pure fourFifthsBoolPMF (mem_suppFinset_iff.1 (by simp)),
    fourFifthsBoolPMF_toReal_true,
    show -Real.log (4 / 5 : ℝ) = Real.log (5 / 4) by rw [← Real.log_inv]; norm_num]
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4)).ne

/-- **Extended-real supremum at $\alpha = 0$ of Markov-constrained scaled $Y$-elementary Rényi
divergence**: the `EReal` supremum of
$D_0(\mathbf{P}_{U_0 | Y=\mathrm{true}} \Vert \mathbf{P}_{U_0})$ over all finite Markov chains
$U - X - Y$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathrm{fourFifthsBoolPMF}$
equals $\top$, strictly exceeding
$D_0(\mathbf{P}_{X | Y=\mathrm{true}} \Vert \mathbf{P}_X) = \log(5/4)$ (`ITW2024.tex:392`). -/
theorem iSup_markov_scaled_pmfRenyiDiv_zero_ereal_eq_top :
    (⨆ s : {s : FiniteMarkovSource Bool // s.2.1.bind s.2.2 = fourFifthsBoolPMF},
      (pmfRenyiDiv 0 (posteriorPMF (scaledPMF 0 s.1.2.1) (markovChannel s.1.2.2 PMF.pure) true)
        (scaledPMF 0 s.1.2.1) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  obtain ⟨s, hs, hlt⟩ := unbounded_markov_scaled_pmfRenyiDiv_zero M
  exact (EReal.coe_lt_coe_iff.2 hlt).trans_le
    (le_iSup (fun t : {s : FiniteMarkovSource Bool // s.2.1.bind s.2.2 = fourFifthsBoolPMF} ↦
      (pmfRenyiDiv 0 (posteriorPMF (scaledPMF 0 t.1.2.1) (markovChannel t.1.2.2 PMF.pure) true)
        (scaledPMF 0 t.1.2.1) : EReal)) ⟨s, hs⟩)

/-- **Unified `EReal` supremum refutation of `ITW2024.tex:392` across all orders
$\alpha \in [0, 1) \cup (1, \infty)$**: for every $\alpha = 0$ or $0 < \alpha \ne 1$, there exist
$\mathbf{P}_X \in \triangle_{\mathrm{Bool}}$ and channel $W$ such that the `EReal` supremum of
$D_\alpha(\mathbf{P}_{U_\alpha | Y=\mathrm{true}} \Vert \mathbf{P}_{U_\alpha})$ over all finite
Markov chains $U - X - Y$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$
equals $\top$, strictly differing from
$D_\alpha(\mathbf{P}_{X | Y=\mathrm{true}} \Vert \mathbf{P}_X)$. -/
theorem not_iSup_markov_scaled_pmfRenyiDiv_ereal_eq {α : ℝ} (hα : α = 0 ∨ (0 < α ∧ α ≠ 1)) :
    ∃ (P_X : PMF Bool) (W : DiscreteChannel Bool Bool),
      (⨆ s : {s : FiniteMarkovSource Bool // s.2.1.bind s.2.2 = P_X},
        (pmfRenyiDiv (ENNReal.ofReal α)
          (posteriorPMF (scaledPMF α s.1.2.1) (markovChannel s.1.2.2 W) true)
          (scaledPMF α s.1.2.1) : EReal)) ≠
        (pmfRenyiDiv (ENNReal.ofReal α) (posteriorPMF P_X W true) P_X : EReal) := by
  rcases hα with rfl | ⟨hα₀, hα₁⟩
  · refine ⟨fourFifthsBoolPMF, PMF.pure, ?_⟩
    simp only [ENNReal.ofReal_zero]
    rw [iSup_markov_scaled_pmfRenyiDiv_zero_ereal_eq_top]
    exact EReal.top_ne_coe _
  · refine ⟨uniformBoolPMF, PMF.pure, ?_⟩
    rw [iSup_markov_scaled_pmfRenyiDiv_ereal_eq_top hα₀ hα₁]
    exact EReal.top_ne_coe _

/-- Concrete joint intended-domain non-vacuity witness on `Bool` for Proposition 1, Theorem 1,
Corollary 1,
and Arimoto $\alpha$-leakage:
1. For distinct distributions $P = \mathrm{biasedBoolPMF}$ and $Q = \mathrm{uniformBoolPMF}$ on
   `Bool` at order $\alpha = 2$, $D_2(P \Vert Q) = \log(5/4) > 0$, the optimal tilted distribution
   $\boldsymbol{\Phi}_X^*$ satisfies $\boldsymbol{\Phi}_X^* \ne P$ and
   $\boldsymbol{\Phi}_X^* \ne Q$, and
   $\tilde{D}_2(\boldsymbol{\Phi}_X^* \Vert Q \mid P) = D_2(P \Vert Q) > 0$.
2. Under the noiseless channel $W = \mathrm{PMF.pure}$ with uniform prior
   $\mathbf{P}_X = \mathrm{uniformBoolPMF}$ on `Bool` at order $\alpha = 2$, the Sibson mutual
   information, Arimoto $\alpha$-leakage, and maximum joint $\tilde{f}$-mean information gain all
   equal $\log 2 > 0$. -/
theorem exists_bool_nontrivial_alphaLeakage_witness :
    ∃ (P Q : PMF Bool) (hPQ : P.support ⊆ Q.support) (W : DiscreteChannel Bool Bool),
      P ≠ Q ∧
      optimalTiltedPMF (ENNReal.ofReal 2) P Q hPQ ≠ P ∧
      optimalTiltedPMF (ENNReal.ofReal 2) P Q hPQ ≠ Q ∧
      0 < fTildeInfoGain (ENNReal.ofReal 2)
        (optimalTiltedPMF (ENNReal.ofReal 2) P Q hPQ) Q P ∧
      fTildeInfoGain (ENNReal.ofReal 2)
        (optimalTiltedPMF (ENNReal.ofReal 2) P Q hPQ) Q P =
        pmfRenyiDiv (ENNReal.ofReal 2) P Q ∧
      channelSibsonMutualInfo (ENNReal.ofReal 2) Q W = Real.log 2 ∧
      arimotoAlphaLeakage (ENNReal.ofReal 2) Q W = Real.log 2 ∧
      0 < jointFTildeInfoGain (ENNReal.ofReal 2)
        (optimalSoftDecision (ENNReal.ofReal 2) Q W) Q W := by
  have hPQ : biasedBoolPMF.support ⊆ uniformBoolPMF.support := by
    rw [support_subset_iff_suppFinset_subset, suppFinset_biasedBoolPMF, suppFinset_uniformBoolPMF]
  have h2_pos : (0 : ℝ) < 2 := zero_lt_two
  have hΦ_true :
      (optimalTiltedPMF (ENNReal.ofReal 2) biasedBoolPMF uniformBoolPMF hPQ true).toReal =
        9 / 10 := by
    rw [optimalTiltedPMF_ofReal_toReal h2_pos, Fintype.sum_bool]; simp; norm_num
  have hne_of_true : ∀ {R₁ R₂ : PMF Bool}, (R₁ true).toReal ≠ (R₂ true).toReal → R₁ ≠ R₂ :=
    fun hne h ↦ hne (congrArg (fun R : PMF Bool ↦ (R true).toReal) h)
  have hD2 : pmfRenyiDiv (ENNReal.ofReal 2) biasedBoolPMF uniformBoolPMF = Real.log (5 / 4) := by
    rw [pmfRenyiDiv_ofReal_eq_log_sum_rpow h2_pos (by norm_num) _ _ hPQ, suppFinset_biasedBoolPMF,
      Fintype.sum_bool]
    simp only [biasedBoolPMF_toReal_true, biasedBoolPMF_toReal_false, uniformBoolPMF_toReal]
    rw [show (1 - 2 : ℝ) = -1 by ring, Real.rpow_neg_one, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]; norm_num
  have hsc_unif : scaledPMF 2 uniformBoolPMF = uniformBoolPMF := by
    ext b; rw [← ENNReal.toReal_eq_toReal_iff' ((scaledPMF 2 uniformBoolPMF).apply_ne_top b)
      (uniformBoolPMF.apply_ne_top b), scaledPMF_toReal h2_pos, Fintype.sum_bool]; simp; norm_num
  refine ⟨biasedBoolPMF, uniformBoolPMF, hPQ, PMF.pure,
    hne_of_true (by simp; norm_num), hne_of_true (by rw [hΦ_true]; simp; norm_num),
    hne_of_true (by rw [hΦ_true]; simp; norm_num),
    by rw [fTildeInfoGain_optimalTiltedPMF, hD2]; exact Real.log_pos (by norm_num),
    fTildeInfoGain_optimalTiltedPMF (ENNReal.ofReal 2) biasedBoolPMF uniformBoolPMF hPQ,
    channelSibsonMutualInfo_two_uniformBool_pure,
    by rw [arimotoAlphaLeakage_ofReal h2_pos, hsc_unif,
      channelSibsonMutualInfo_two_uniformBool_pure],
    by rw [jointFTildeInfoGain_optimalSoftDecision,
      channelSibsonMutualInfo_two_uniformBool_pure]; exact Real.log_pos one_lt_two⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2405_00423
