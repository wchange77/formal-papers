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

public import Papers.arxiv_2405_00423.PostProcessing

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Order.IntermediateValue

/-!
# Markov-Constrained Arimoto $\alpha$-Leakage and Sharp Repairs

This module formalizes Parts 1–3 of the Markov-constrained Section IV-A claims of Ni Ding,
Mohammad Amin Zarrabian, and Parastoo Sadeghi, *$\alpha$-leakage by Rényi Divergence and Sibson
Mutual Information* (`arXiv:2405.00423v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) (with Parts 4–5—concrete `Bool` distributions, counterexamples
and unboundedness refutations for `ITW2024.tex:390,392`, and joint intended-domain non-vacuity
witnesses—moved to `Papers.arxiv_2405_00423.MarkovCounterexamples`):

1. **Boundary-order exact equalities ($\alpha \in \{1, \infty\}$)**: under the true Markov
   constraint $U - X - Y$ ($\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$),
   $\sup_{U - X - Y} \mathcal{L}_\alpha(U \to Y) =
     I_\alpha^{\mathrm{S}}(\mathbf{P}_X, \mathbf{P}_{Y|X})$ holds exactly at
   $\alpha \in \{1, \infty\}$ (Issa–Wagner–Kamath 2020, Theorem 1; Liao et al. 2019, Theorem 2),
   and $\sup_{U - X - Y} D_1(\mathbf{P}_{U_1 | Y=y} \Vert \mathbf{P}_{U_1}) =
     D_1(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X)$.
2. **Deterministic-channel invariance and fiber-splitting realization**: for any deterministic
   map $f : U \to X$, both $I_\beta^{\mathrm{S}}$ and $D_\beta(\mathbf{P}_{U|Y=y} \Vert
   \mathbf{P}_U)$ are invariant under pushing forward through $f$; conversely, for any
   $\alpha \in (0, 1) \cup (1, \infty)$ and any $\mathbf{Q} \in \triangle_X$ with
   $\mathrm{supp}(\mathbf{Q}) = \mathrm{supp}(\mathbf{P}_X)$, a finite alphabet
   $U = \mathrm{Fin}\ n$ and deterministic map $f : U \to X$ simultaneously satisfy
   $\mathbf{P}_U.\mathrm{map}\ f = \mathbf{P}_X$ and
   $\mathbf{P}_{U_\alpha}.\mathrm{map}\ f = \mathbf{Q}$.
3. **Sharp repairs for $\alpha \in [0, 1) \cup (1, \infty)$ (Liao et al. 2019, Theorem 2)**:
   under the true Markov constraint $U - X - Y$, for every $\alpha \in [0, 1) \cup (1, \infty)$,
   $$\sup_{U - X - Y} \mathcal{L}_\alpha(U \to Y) =
     \sup_{\mathrm{supp}(\mathbf{Q}) \subseteq \mathrm{supp}(\mathbf{P}_X)}
       I_\alpha^{\mathrm{S}}(\mathbf{Q}, \mathbf{P}_{Y|X}),$$
   and for $\alpha \in (0, 1) \cup (1, \infty)$, every $\mathbf{Q}$ with
   $\mathrm{supp}(\mathbf{Q}) = \mathrm{supp}(\mathbf{P}_X)$ is realized simultaneously across
   all $y \in Y$ for $D_\alpha(\mathbf{P}_{U_\alpha | Y=y} \Vert \mathbf{P}_{U_\alpha})$.

## Main declarations

* `Papers.arxiv_2405_00423.isGreatest_markov_arimotoAlphaLeakage_one`,
  `Papers.arxiv_2405_00423.csSup_markov_arimotoAlphaLeakage_one`,
  `Papers.arxiv_2405_00423.isGreatest_markov_arimotoAlphaLeakage_top`,
  `Papers.arxiv_2405_00423.csSup_markov_arimotoAlphaLeakage_top`,
  `Papers.arxiv_2405_00423.isGreatest_markov_scaled_pmfRenyiDiv_one`,
  `Papers.arxiv_2405_00423.csSup_markov_scaled_pmfRenyiDiv_one`: boundary-order exact
  equalities at $\alpha \in \{1, \infty\}$.
* `Papers.arxiv_2405_00423.pmfRenyiDiv_posteriorPMF_markovChannel_pure`,
  `Papers.arxiv_2405_00423.channelSibsonMutualInfo_markovChannel_pure`,
  `Papers.arxiv_2405_00423.exists_finiteMarkovSource_scaled_bind_eq`: deterministic-channel
  invariance and fiber-splitting realization.
* `Papers.arxiv_2405_00423.support_scaledPMF_bind`,
  `Papers.arxiv_2405_00423.arimotoAlphaLeakage_zero_markov_le`,
  `Papers.arxiv_2405_00423.csSup_markov_arimotoAlphaLeakage_zero`,
  `Papers.arxiv_2405_00423.arimotoAlphaLeakage_markov_le`,
  `Papers.arxiv_2405_00423.csSup_markov_arimotoAlphaLeakage_eq_sup_support_eq`,
  `Papers.arxiv_2405_00423.csSup_markov_arimotoAlphaLeakage_eq_sup_support_subset`,
  `Papers.arxiv_2405_00423.pmfRenyiDiv_markov_scaled_le`,
  `Papers.arxiv_2405_00423.exists_markov_scaled_pmfRenyiDiv_eq`: sharp repairs of
  `ITW2024.tex:390,392` for $\alpha \in [0, 1) \cup (1, \infty)$.

## Source correspondence

* Section IV-A (`ITW2024.tex`, lines 374–393): boundary-order
  Markov equalities ($\alpha \in \{1, \infty\}$) and sharp Markov-constrained characterizations for
  $\alpha \in [0, 1) \cup (1, \infty)$. See `Papers.arxiv_2405_00423.MarkovCounterexamples` for
  counterexamples and unboundedness refutations for lines 390 and 392.

## Formalization notes

See `Papers/arxiv_2405_00423/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the Markov-constrained discrepancy at `ITW2024.tex:390,392`
($\alpha \in [0, 1) \cup (1, \infty)$), sharply repaired here by
`csSup_markov_arimotoAlphaLeakage_zero`,
`csSup_markov_arimotoAlphaLeakage_eq_sup_support_subset`,
`pmfRenyiDiv_markov_scaled_le`, and `exists_markov_scaled_pmfRenyiDiv_eq`, and refuted in
`Papers.arxiv_2405_00423.MarkovCounterexamples`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_00423

private lemma sigmaFiberPMF_bind_pure {X : Type*} [Fintype X] (P_X : PMF X)
    (m : suppFinset P_X → ℕ) (mass : (Σ x : suppFinset P_X, Fin (m x)) → ℝ)
    (hmass_nn : ∀ u, 0 ≤ mass u) (hmass_pos : ∃ u, 0 < mass u)
    (hfiber : ∀ x : suppFinset P_X, ∑ i : Fin (m x), mass ⟨x, i⟩ = (P_X x.1).toReal) :
    let U := Σ x : suppFinset P_X, Fin (m x)
    let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
    let P_U := mkNormalizedPMF (fun j ↦ mass (e j)) (fun j ↦ hmass_nn (e j))
      ⟨e.symm hmass_pos.choose, by rw [Equiv.apply_symm_apply]; exact hmass_pos.choose_spec⟩
    P_U.bind (fun j ↦ PMF.pure (e j).1.1) = P_X := by
  intro U e P_U
  have hsum : ∑ u : U, mass u = 1 := by
    rw [Fintype.sum_sigma]; simp_rw [hfiber]
    rw [Finset.univ_eq_attach, Finset.sum_attach (suppFinset P_X) (fun x ↦ (P_X x).toReal)]
    exact sum_suppFinset_toReal P_X
  have hPU_toReal : ∀ j, (P_U j).toReal = mass (e j) := fun j ↦ by
    rw [mkNormalizedPMF_toReal, Equiv.sum_comp e mass, hsum, div_one]
  ext x
  rw [← ENNReal.toReal_eq_toReal_iff'
    ((P_U.bind (fun j ↦ PMF.pure (e j).1.1)).apply_ne_top x) (P_X.apply_ne_top x),
    ← channelOutputPMF_def, toReal_channelOutputPMF_apply]
  simp_rw [hPU_toReal]
  rw [Equiv.sum_comp e (fun u ↦ mass u * (PMF.pure u.1.1 x).toReal), Fintype.sum_sigma]
  have hinner : ∀ y : suppFinset P_X, ∑ i : Fin (m y), mass ⟨y, i⟩ * (PMF.pure y.1 x).toReal =
      (P_X y.1).toReal * (PMF.pure y.1 x).toReal := fun y ↦ by
    rw [← Finset.sum_mul, hfiber y]
  simp_rw [hinner, Finset.univ_eq_attach,
    Finset.sum_attach (suppFinset P_X) (fun y ↦ (P_X y).toReal * (PMF.pure y x).toReal)]
  by_cases hx : x ∈ suppFinset P_X
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [PMF.pure_apply, Ne.symm hyx]
    · intro h; exact absurd hx h
  · rw [toReal_eq_zero_of_notMem_suppFinset hx]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    simp [PMF.pure_apply, show x ≠ y from fun h ↦ hx (h ▸ hy)]

/-! ### Part 1: Boundary-Order Exact Equalities ($\alpha \in \{1, \infty\}$) -/

section BoundaryOrders

variable {X Y : Type*}

/-- At $\alpha = 1$, $I_1^{\mathrm{S}}(\mathbf{P}_X, \mathbf{P}_{Y|X})$ is the greatest value of
Arimoto $1$-leakage over all finite Markov chains $U - X - Y$ with
$\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$. -/
theorem isGreatest_markov_arimotoAlphaLeakage_one [Finite X] [Fintype Y] (P_X : PMF X)
    (W : DiscreteChannel X Y) :
    IsGreatest ((fun s : FiniteMarkovSource X ↦
      arimotoAlphaLeakage 1 s.2.1 (markovChannel s.2.2 W)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X})
      (channelSibsonMutualInfo 1 P_X W) := by
  have hfn : (fun s : FiniteMarkovSource X ↦
      arimotoAlphaLeakage 1 s.2.1 (markovChannel s.2.2 W)) =
      fun s : FiniteMarkovSource X ↦ channelSibsonMutualInfo 1 s.2.1 (markovChannel s.2.2 W) := by
    ext s; exact arimotoAlphaLeakage_one s.2.1 (markovChannel s.2.2 W)
  rw [hfn]
  exact isGreatest_postProcess_channelSibsonMutualInfo 1 P_X W

/-- At $\alpha = 1$, $\sup_{U - X - Y} \mathcal{L}_1(U \to Y) =
I_1^{\mathrm{S}}(\mathbf{P}_X, \mathbf{P}_{Y|X})$. -/
theorem csSup_markov_arimotoAlphaLeakage_one [Finite X] [Fintype Y] (P_X : PMF X)
    (W : DiscreteChannel X Y) :
    sSup ((fun s : FiniteMarkovSource X ↦
      arimotoAlphaLeakage 1 s.2.1 (markovChannel s.2.2 W)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}) =
      channelSibsonMutualInfo 1 P_X W :=
  (isGreatest_markov_arimotoAlphaLeakage_one P_X W).csSup_eq

private lemma arimotoAlphaLeakage_top_markov_le [Finite X] [Fintype Y] {P_X : PMF X}
    (W : DiscreteChannel X Y) {s : FiniteMarkovSource X} (hs : s.2.1.bind s.2.2 = P_X) :
    arimotoAlphaLeakage ∞ s.2.1 (markovChannel s.2.2 W) ≤
      channelSibsonMutualInfo ∞ P_X W := by
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨n, P_U, K⟩ := s
  change P_U.bind K = P_X at hs
  rw [arimotoAlphaLeakage_top, show (∞ : ℝ≥0∞) = ⊤ from rfl, channelSibsonMutualInfo_top_eq_sup']
  set S_U := suppFinset P_U
  have hS_U := suppFinset_nonempty P_U
  set M_U : ℝ := S_U.sup' hS_U fun u ↦ (P_U u).toReal
  obtain ⟨u₁, hu₁, hMU_eq⟩ := Finset.exists_mem_eq_sup' hS_U fun u ↦ (P_U u).toReal
  have hMU_val : M_U = (P_U u₁).toReal := hMU_eq
  have hMU_pos : 0 < M_U := hMU_val.symm ▸ toReal_pos_of_mem_suppFinset hu₁
  have hnum_ge : M_U ≤ ∑ y : Y, S_U.sup' hS_U
      fun u ↦ (P_U u).toReal * (markovChannel K W u y).toReal := by
    calc M_U = (P_U u₁).toReal * ∑ y : Y, (markovChannel K W u₁ y).toReal := by
          rw [hMU_val, (markovChannel K W u₁).sum_toReal_eq_one, mul_one]
      _ = ∑ y : Y, (P_U u₁).toReal * (markovChannel K W u₁ y).toReal := Finset.mul_sum _ _ _
      _ ≤ ∑ y : Y, S_U.sup' hS_U fun u ↦ (P_U u).toReal * (markovChannel K W u y).toReal :=
          Finset.sum_le_sum fun y _ ↦
            Finset.le_sup' (fun u ↦ (P_U u).toReal * (markovChannel K W u y).toReal) hu₁
  have hquot_pos : 0 < (∑ y : Y, S_U.sup' hS_U
      fun u ↦ (P_U u).toReal * (markovChannel K W u y).toReal) / M_U :=
    div_pos (hMU_pos.trans_le hnum_ge) hMU_pos
  refine Real.log_le_log hquot_pos ?_
  rw [div_le_iff₀' hMU_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ Finset.sup'_le _ _ fun u hu ↦ ?_
  set supX : ℝ := (Set.toFinite P_X.support).toFinset.sup' _ fun x ↦ (W x y).toReal
  have hW_le : (markovChannel K W u y).toReal ≤ supX := by
    rw [markovChannel_def, ← channelOutputPMF_def (K u) W, toReal_channelOutputPMF_apply]
    calc ∑ x : X, (K u x).toReal * (W x y).toReal
        ≤ ∑ x : X, (K u x).toReal * supX := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hK : K u x = 0
          · simp [hK]
          · have hx_supp : x ∈ (Set.toFinite P_X.support).toFinset := by
              rw [Set.Finite.mem_toFinset, ← hs, PMF.mem_support_bind_iff]
              exact ⟨u, (PMF.mem_support_iff P_U u).2 (mem_suppFinset_iff.1 hu),
                (PMF.mem_support_iff (K u) x).2 hK⟩
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun x' ↦ (W x' y).toReal) hx_supp) ENNReal.toReal_nonneg
      _ = supX := by rw [← Finset.sum_mul, (K u).sum_toReal_eq_one, one_mul]
  exact mul_le_mul (Finset.le_sup' (fun u' ↦ (P_U u').toReal) hu) hW_le
    ENNReal.toReal_nonneg hMU_pos.le

/-- At $\alpha = \infty$, $I_\infty^{\mathrm{S}}(\mathbf{P}_X, \mathbf{P}_{Y|X})$ is the greatest
value of Arimoto $\infty$-leakage (min-entropy leakage) over all finite Markov chains $U - X - Y$
with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$ (Issa–Wagner–Kamath 2020,
Theorem 1; Liao et al. 2019, Theorem 2). -/
theorem isGreatest_markov_arimotoAlphaLeakage_top [Finite X] [Fintype Y] (P_X : PMF X)
    (W : DiscreteChannel X Y) :
    IsGreatest ((fun s : FiniteMarkovSource X ↦
      arimotoAlphaLeakage ∞ s.2.1 (markovChannel s.2.2 W)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X})
      (channelSibsonMutualInfo ∞ P_X W) := by
  refine ⟨?_, ?_⟩
  · let _ : Fintype X := Fintype.ofFinite X
    let S := suppFinset P_X
    have hS := suppFinset_nonempty P_X
    let m : ℝ := S.inf' hS fun x ↦ (P_X x).toReal
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hS).2 fun _ hx ↦ toReal_pos_of_mem_suppFinset hx
    have hm_le : ∀ x ∈ S, m ≤ (P_X x).toReal := fun _ hx ↦ Finset.inf'_le _ hx
    let k : S → ℕ := fun x ↦ Nat.floor ((P_X x.1).toReal / m)
    let r : S → ℝ := fun x ↦ (P_X x.1).toReal - (k x : ℝ) * m
    have hk_pos : ∀ x : S, 0 < k x := fun x ↦
      Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Nat.le_floor (by exact_mod_cast (one_le_div hm_pos).2 (hm_le x.1 x.2)))
    have hr_nn : ∀ x : S, 0 ≤ r x := fun x ↦
      sub_nonneg.2 ((le_div_iff₀ hm_pos).1
        (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hm_pos.le)))
    have hr_lt : ∀ x : S, r x < m := fun x ↦ by
      have hlt : (P_X x.1).toReal / m < (k x : ℝ) + 1 :=
        Nat.lt_floor_add_one ((P_X x.1).toReal / m)
      have hlt' := (div_lt_iff₀ hm_pos).1 hlt
      dsimp only [r]; linarith
    let U := Σ x : S, Fin (k x + 1)
    let mass : U → ℝ := fun u ↦ if (u.2 : ℕ) < k u.1 then m else r u.1
    have hmass_nn : ∀ u : U, 0 ≤ mass u := fun u ↦ by
      dsimp only [mass]; split_ifs
      · exact hm_pos.le
      · exact hr_nn u.1
    have hmass_le : ∀ u : U, mass u ≤ m := fun u ↦ by
      dsimp only [mass]; split_ifs
      · exact le_rfl
      · exact (hr_lt u.1).le
    have hmass_fiber : ∀ x : S, ∑ i : Fin (k x + 1), mass ⟨x, i⟩ = (P_X x.1).toReal := fun x ↦ by
      rw [Fin.sum_univ_castSucc]
      have hinit : ∑ i : Fin (k x), mass ⟨x, i.castSucc⟩ = (k x : ℝ) * m := by
        have hterm : ∀ i : Fin (k x), mass ⟨x, i.castSucc⟩ = m := fun i ↦ by
          dsimp only [mass]; simp [i.2]
        simp [hterm]
      have hlast : mass ⟨x, Fin.last (k x)⟩ = r x := by dsimp only [mass]; simp
      rw [hinit, hlast]; dsimp only [r]; ring
    have hmass_sum : ∑ u : U, mass u = 1 := by
      rw [Fintype.sum_sigma]
      simp_rw [hmass_fiber]
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun x ↦ (P_X x).toReal)]
      exact sum_suppFinset_toReal P_X
    have hmass_head : ∀ x : S, mass ⟨x, ⟨0, Nat.succ_pos _⟩⟩ = m := fun x ↦ by
      dsimp only [mass]; simp [hk_pos x]
    let n : ℕ := Fintype.card U
    let e : Fin n ≃ U := (Fintype.equivFin U).symm
    obtain ⟨x₀, hx₀⟩ := hS
    let u₀ : U := ⟨⟨x₀, hx₀⟩, ⟨0, Nat.succ_pos _⟩⟩
    let P_U : PMF (Fin n) := mkNormalizedPMF (fun j : Fin n ↦ mass (e j))
      (fun j ↦ hmass_nn (e j))
      ⟨e.symm u₀, by
        rw [Equiv.apply_symm_apply]
        exact (hmass_head ⟨x₀, hx₀⟩).symm ▸ hm_pos⟩
    let f : Fin n → X := fun j ↦ (e j).1.1
    let K : DiscreteChannel (Fin n) X := fun j ↦ PMF.pure (f j)
    have hPU_toReal : ∀ j : Fin n, (P_U j).toReal = mass (e j) := fun j ↦ by
      rw [mkNormalizedPMF_toReal, Equiv.sum_comp e mass, hmass_sum, div_one]
    have hUX : P_U.bind K = P_X :=
      sigmaFiberPMF_bind_pure P_X (fun x ↦ k x + 1) mass hmass_nn
        ⟨u₀, (hmass_head ⟨x₀, hx₀⟩).symm ▸ hm_pos⟩ hmass_fiber
    have hden : (suppFinset P_U).sup' (suppFinset_nonempty P_U) (fun j ↦ (P_U j).toReal) = m := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · rw [hPU_toReal]; exact hmass_le (e j)
      · have hj₀ : e.symm u₀ ∈ suppFinset P_U := by
          rw [mem_suppFinset_iff_toReal_pos, hPU_toReal, Equiv.apply_symm_apply, hmass_head]
          exact hm_pos
        calc m = (P_U (e.symm u₀)).toReal := by
              rw [hPU_toReal, Equiv.apply_symm_apply, hmass_head]
          _ ≤ (suppFinset P_U).sup' (suppFinset_nonempty P_U) (fun j ↦ (P_U j).toReal) :=
              Finset.le_sup' (fun j ↦ (P_U j).toReal) hj₀
    let hfin_ne : (Set.toFinite P_X.support).toFinset.Nonempty :=
      (Set.toFinite P_X.support).toFinset_nonempty.2 P_X.support_nonempty
    have hnum : ∀ y : Y, (suppFinset P_U).sup' (suppFinset_nonempty P_U)
        (fun j ↦ (P_U j).toReal * (markovChannel K W j y).toReal) =
        m * (Set.toFinite P_X.support).toFinset.sup' hfin_ne (fun x ↦ (W x y).toReal) :=
      fun y ↦ by
        have hW_j : ∀ j : Fin n, (markovChannel K W j y).toReal = (W (f j) y).toReal :=
          fun j ↦ by simp [markovChannel_def, K]
        simp_rw [hW_j]
        refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
        · rw [hPU_toReal]
          have hfj : f j ∈ (Set.toFinite P_X.support).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact (PMF.mem_support_iff P_X _).2 (mem_suppFinset_iff.1 (e j).1.2)
          exact mul_le_mul (hmass_le (e j))
            (Finset.le_sup' (fun x ↦ (W x y).toReal) hfj) ENNReal.toReal_nonneg hm_pos.le
        · obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ :=
            Finset.exists_mem_eq_sup' hfin_ne (fun x ↦ (W x y).toReal)
          have hx₁_S : x₁ ∈ S := mem_suppFinset_iff.2
            ((PMF.mem_support_iff P_X x₁).1 ((Set.Finite.mem_toFinset _).1 hx₁_mem))
          let j₁ : Fin n := e.symm ⟨⟨x₁, hx₁_S⟩, ⟨0, Nat.succ_pos _⟩⟩
          have hj₁_supp : j₁ ∈ suppFinset P_U := by
            rw [mem_suppFinset_iff_toReal_pos, hPU_toReal, Equiv.apply_symm_apply, hmass_head]
            exact hm_pos
          have hj₁_val : (P_U j₁).toReal * (W (f j₁) y).toReal = m * (W x₁ y).toReal := by
            rw [hPU_toReal]; dsimp only [j₁, f]; rw [Equiv.apply_symm_apply, hmass_head]
          rw [hx₁_eq, ← hj₁_val]
          exact Finset.le_sup' (fun j ↦ (P_U j).toReal * (W (f j) y).toReal) hj₁_supp
    refine ⟨⟨n, P_U, K⟩, hUX, ?_⟩
    dsimp only
    rw [arimotoAlphaLeakage_top, show (∞ : ℝ≥0∞) = ⊤ from rfl,
      channelSibsonMutualInfo_top_eq_sup', hden]
    congr 1
    simp_rw [hnum]
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hm_pos.ne']
  · rintro _ ⟨s, hs, rfl⟩
    exact arimotoAlphaLeakage_top_markov_le W hs

/-- At $\alpha = \infty$, $\sup_{U - X - Y} \mathcal{L}_\infty(U \to Y) =
I_\infty^{\mathrm{S}}(\mathbf{P}_X, \mathbf{P}_{Y|X})$. -/
theorem csSup_markov_arimotoAlphaLeakage_top [Finite X] [Fintype Y] (P_X : PMF X)
    (W : DiscreteChannel X Y) :
    sSup ((fun s : FiniteMarkovSource X ↦
      arimotoAlphaLeakage ∞ s.2.1 (markovChannel s.2.2 W)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}) =
      channelSibsonMutualInfo ∞ P_X W :=
  (isGreatest_markov_arimotoAlphaLeakage_top P_X W).csSup_eq

/-- At $\alpha = 1$, $D_1(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X)$ is the greatest value of
$D_1(\mathbf{P}_{U_1 | Y=y} \Vert \mathbf{P}_{U_1})$ over all finite Markov chains $U - X - Y$
with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$. -/
theorem isGreatest_markov_scaled_pmfRenyiDiv_one [Fintype X] (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    IsGreatest ((fun s : FiniteMarkovSource X ↦
      pmfRenyiDiv 1 (posteriorPMF (scaledPMF 1 s.2.1) (markovChannel s.2.2 W) y)
        (scaledPMF 1 s.2.1)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X})
      (pmfRenyiDiv 1 (posteriorPMF P_X W y) P_X) := by
  have hfn : (fun s : FiniteMarkovSource X ↦
      pmfRenyiDiv 1 (posteriorPMF (scaledPMF 1 s.2.1) (markovChannel s.2.2 W) y)
        (scaledPMF 1 s.2.1)) =
      fun s : FiniteMarkovSource X ↦
        pmfRenyiDiv 1 (posteriorPMF s.2.1 (markovChannel s.2.2 W) y) s.2.1 := by
    ext s; rw [scaledPMF_one]
  rw [hfn]
  exact isGreatest_postProcess_pmfRenyiDiv 1 P_X W y

/-- At $\alpha = 1$, $\sup_{U - X - Y} D_1(\mathbf{P}_{U_1 | Y=y} \Vert \mathbf{P}_{U_1}) =
D_1(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X)$. -/
theorem csSup_markov_scaled_pmfRenyiDiv_one [Fintype X] (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    sSup ((fun s : FiniteMarkovSource X ↦
      pmfRenyiDiv 1 (posteriorPMF (scaledPMF 1 s.2.1) (markovChannel s.2.2 W) y)
        (scaledPMF 1 s.2.1)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}) =
      pmfRenyiDiv 1 (posteriorPMF P_X W y) P_X :=
  (isGreatest_markov_scaled_pmfRenyiDiv_one P_X W y).csSup_eq

end BoundaryOrders

/-! ### Part 2: Deterministic-Channel Invariance and Fiber-Splitting Realization -/

section DeterministicInvarianceAndFiberSplitting

variable {U X Y : Type*}

private lemma bind_pure_eq_map (P_U : PMF U) (f : U → X) :
    P_U.bind (fun u ↦ PMF.pure (f u)) = P_U.map f := rfl

private lemma posteriorPMF_markovChannel_pure_bind [Fintype U] [Fintype X] (P_U : PMF U)
    (f : U → X) (W : DiscreteChannel X Y) (y : Y) :
    (posteriorPMF P_U (markovChannel (fun u ↦ PMF.pure (f u)) W) y).bind
      (fun u ↦ PMF.pure (f u)) = posteriorPMF (P_U.map f) W y := by
  let K : DiscreteChannel U X := fun u ↦ PMF.pure (f u)
  have hUX : P_U.bind K = P_U.map f := bind_pure_eq_map P_U f
  have hout : channelOutputPMF P_U (markovChannel K W) = channelOutputPMF (P_U.map f) W :=
    channelOutputPMF_markovChannel hUX W
  by_cases hy : channelOutputPMF (P_U.map f) W y ≠ 0
  · have hy' : channelOutputPMF P_U (markovChannel K W) y ≠ 0 := by rwa [hout]
    ext x
    rw [← ENNReal.toReal_eq_toReal_iff'
      (((posteriorPMF P_U (markovChannel K W) y).bind K).apply_ne_top x)
      ((posteriorPMF (P_U.map f) W y).apply_ne_top x)]
    change (channelOutputPMF (posteriorPMF P_U (markovChannel K W) y) K x).toReal =
      (posteriorPMF (P_U.map f) W y x).toReal
    rw [toReal_channelOutputPMF_apply, posteriorPMF_toReal_of_ne_zero hy x]
    have hmap : ((P_U.map f) x).toReal = ∑ u : U, (P_U u).toReal * (K u x).toReal := by
      rw [← hUX]; exact toReal_channelOutputPMF_apply P_U K x
    rw [hmap, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [posteriorPMF_toReal_of_ne_zero hy' u, hout]
    have hW : markovChannel K W u y = W (f u) y := by simp [markovChannel_def, K]
    rw [hW]
    by_cases hfx : x = f u
    · subst hfx; simp [K]
    · have hK0 : K u x = 0 := by simp [K, PMF.pure_apply, hfx]
      simp [hK0]
  · push Not at hy
    have hy' : channelOutputPMF P_U (markovChannel K W) y = 0 := by rwa [hout]
    rw [posteriorPMF_of_eq_zero hy, posteriorPMF_of_eq_zero hy', hUX]

/-- **Deterministic-channel invariance for posterior Rényi divergence**: for any finite alphabets
$U, X$, prior $\mathbf{P}_U$, deterministic map $f : U \to X$, channel $W : X \to \triangle_Y$,
extended order $\beta \in [0, \infty]$, and output $y \in Y$,
$$D_\beta(\mathbf{P}_{U | Y=y} \Vert \mathbf{P}_U) =
  D_\beta(\mathbf{P}_{f(U) | Y=y} \Vert \mathbf{P}_{f(U)}).$$ -/
theorem pmfRenyiDiv_posteriorPMF_markovChannel_pure [Fintype U] [Fintype X] (β : ℝ≥0∞)
    (P_U : PMF U) (f : U → X) (W : DiscreteChannel X Y) (y : Y) :
    pmfRenyiDiv β (posteriorPMF P_U (markovChannel (fun u ↦ PMF.pure (f u)) W) y) P_U =
      pmfRenyiDiv β (posteriorPMF (P_U.map f) W y) (P_U.map f) := by
  have hUX : P_U.bind (fun u ↦ PMF.pure (f u)) = P_U.map f := bind_pure_eq_map P_U f
  refine le_antisymm (pmfRenyiDiv_markov_posterior_le β hUX W y) ?_
  have hle := pmfRenyiDiv_bind_le β
    (posteriorPMF P_U (markovChannel (fun u ↦ PMF.pure (f u)) W) y) P_U
    (posteriorPMF_support_subset P_U (markovChannel (fun u ↦ PMF.pure (f u)) W) y)
    (fun u ↦ PMF.pure (f u))
  rwa [posteriorPMF_markovChannel_pure_bind P_U f W y, hUX] at hle

/-- **Deterministic-channel invariance for Sibson mutual information**: for any finite alphabets
$U, X, Y$, prior $\mathbf{P}_U$, deterministic map $f : U \to X$, channel $W : X \to \triangle_Y$,
and extended order $\beta \in [0, \infty]$,
$$I_\beta^{\mathrm{S}}(\mathbf{P}_U, W \circ f) =
  I_\beta^{\mathrm{S}}(\mathbf{P}_U.\mathrm{map}\ f, W).$$ -/
theorem channelSibsonMutualInfo_markovChannel_pure [Finite U] [Finite X] [Finite Y] (β : ℝ≥0∞)
    (P_U : PMF U) (f : U → X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo β P_U (markovChannel (fun u ↦ PMF.pure (f u)) W) =
      channelSibsonMutualInfo β (P_U.map f) W := by
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  have hUX : P_U.bind (fun u ↦ PMF.pure (f u)) = P_U.map f := bind_pure_eq_map P_U f
  have hout : channelOutputPMF P_U (markovChannel (fun u ↦ PMF.pure (f u)) W) =
      channelOutputPMF (P_U.map f) W := channelOutputPMF_markovChannel hUX W
  have hpt : ∀ y : Y,
      pmfRenyiDiv β (posteriorPMF P_U (markovChannel (fun u ↦ PMF.pure (f u)) W) y) P_U =
        pmfRenyiDiv β (posteriorPMF (P_U.map f) W y) (P_U.map f) :=
    pmfRenyiDiv_posteriorPMF_markovChannel_pure β P_U f W
  by_cases h0 : β = 0
  · subst h0; simp only [channelSibsonMutualInfo_zero_eq_inf_posterior, hout, hpt]
  by_cases h1 : β = 1
  · subst h1; simp only [channelSibsonMutualInfo_one_eq_sum_posterior, hout, hpt]
  by_cases htop : β = ∞
  · subst htop; simp only [channelSibsonMutualInfo_top_eq_log_sum_posterior, hout, hpt]
  · set r : ℝ := β.toReal
    have hr₀ : 0 < r := ENNReal.toReal_pos h0 htop
    have hr₁ : r ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff β).1 h)
    have hβ_eq : β = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
    rw [hβ_eq] at hpt ⊢
    rw [channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior hr₀ hr₁ P_U
        (markovChannel (fun u ↦ PMF.pure (f u)) W),
      channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior hr₀ hr₁ (P_U.map f) W]
    simp only [hout, hpt]

/-- One-dimensional fiber-weight lemma via the intermediate value theorem: for $\alpha > 0$
($\alpha \ne 1$) and $r$ in the achievable range ($(0, 1]$ for $\alpha > 1$, $[1, \infty)$ for
$0 < \alpha < 1$), there exist $m > 0$ and strictly positive weights $w : \mathrm{Fin}\ m \to
\mathbb{R}$ summing to $1$ with $\sum_i w_i^\alpha = r$. -/
private lemma exists_fiber_weights {α r : ℝ} (hα₀ : 0 < α)
    (hr : (1 < α ∧ 0 < r ∧ r ≤ 1) ∨ (α < 1 ∧ 1 ≤ r)) :
    ∃ (m : ℕ) (w : Fin m → ℝ),
      0 < m ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∑ i, (w i) ^ α = r) := by
  by_cases hr1 : r = 1
  · subst hr1; exact ⟨1, fun _ ↦ 1, Nat.zero_lt_one, fun _ ↦ zero_lt_one, by simp, by simp⟩
  · have hkt : ∃ (k : ℕ) (t : ℝ), 0 < k ∧ 0 < t ∧ t < 1 ∧
        (1 - t) ^ α + (k : ℝ) ^ (1 - α) * t ^ α = r := by
      have hg_cont : ∀ k : ℕ, Continuous (fun t : ℝ ↦ (1 - t) ^ α + (k : ℝ) ^ (1 - α) * t ^ α) :=
        fun k ↦ ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα₀.le).add
          (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα₀.le))
      have hg0 : ∀ k : ℕ, (1 - (0 : ℝ)) ^ α + (k : ℝ) ^ (1 - α) * (0 : ℝ) ^ α = 1 :=
        fun k ↦ by simp [Real.zero_rpow hα₀.ne']
      have hg1 : ∀ k : ℕ, (1 - (1 : ℝ)) ^ α + (k : ℝ) ^ (1 - α) * (1 : ℝ) ^ α =
          (k : ℝ) ^ (1 - α) := fun k ↦ by simp [Real.zero_rpow hα₀.ne']
      rcases hr with ⟨hα1, hr_pos, hr_le⟩ | ⟨hα1, hr_ge⟩
      · have h1mα : 1 - α < 0 := sub_neg.2 hα1
        obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℝ) (r ^ (1 - α)⁻¹))
        have hk_pos : 0 < k := by exact_mod_cast (zero_lt_one.trans ((le_max_left _ _).trans_lt hk))
        have hgk1 : (k : ℝ) ^ (1 - α) < r := by
          have hpow := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hr_pos _)
            ((le_max_right _ _).trans_lt hk) h1mα
          rwa [← Real.rpow_mul hr_pos.le, inv_mul_cancel₀ h1mα.ne, Real.rpow_one] at hpow
        obtain ⟨t, ⟨ht0, ht1⟩, hgt⟩ := intermediate_value_Icc' zero_le_one (hg_cont k).continuousOn
          (by rw [hg0, hg1]; exact ⟨hgk1.le, hr_le⟩)
        dsimp only at hgt
        exact ⟨k, t, hk_pos,
          lt_of_le_of_ne ht0 (fun h ↦ hr1 (by subst h; rw [hg0] at hgt; exact hgt.symm)),
          lt_of_le_of_ne ht1 (fun h ↦ hgk1.ne (by subst h; rw [hg1] at hgt; exact hgt)), hgt⟩
      · have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
        have h1mα : 0 < 1 - α := sub_pos.2 hα1
        obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℝ) (r ^ (1 - α)⁻¹))
        have hk_pos : 0 < k := by exact_mod_cast (zero_lt_one.trans ((le_max_left _ _).trans_lt hk))
        have hgk1 : r < (k : ℝ) ^ (1 - α) := by
          have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hr_pos _).le
            ((le_max_right _ _).trans_lt hk) h1mα
          rwa [← Real.rpow_mul hr_pos.le, inv_mul_cancel₀ h1mα.ne', Real.rpow_one] at hpow
        obtain ⟨t, ⟨ht0, ht1⟩, hgt⟩ := intermediate_value_Icc zero_le_one (hg_cont k).continuousOn
          (by rw [hg0, hg1]; exact ⟨hr_ge, hgk1.le⟩)
        dsimp only at hgt
        exact ⟨k, t, hk_pos,
          lt_of_le_of_ne ht0 (fun h ↦ hr1 (by subst h; rw [hg0] at hgt; exact hgt.symm)),
          lt_of_le_of_ne ht1 (fun h ↦ hgk1.ne' (by subst h; rw [hg1] at hgt; exact hgt)), hgt⟩
    obtain ⟨k, t, hk_pos, ht0, ht1, hgt⟩ := hkt
    have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
    refine ⟨k + 1, Fin.cons (1 - t) (fun _ : Fin k ↦ t / (k : ℝ)), Nat.succ_pos k,
      fun i ↦ Fin.cases (by simp [sub_pos.2 ht1]) (fun _ ↦ by simp [div_pos ht0 hk_rpos]) i,
      by rw [Fin.sum_univ_succ]; simp [mul_div_cancel₀ _ hk_rpos.ne'], ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hterm : (k : ℝ) * (t / (k : ℝ)) ^ α = (k : ℝ) ^ (1 - α) * t ^ α := by
      rw [Real.div_rpow ht0.le hk_rpos.le, Real.rpow_sub hk_rpos, Real.rpow_one]; ring
    rw [hterm, hgt]

/-- **Fiber-splitting realization theorem**: for any finite alphabet $X$, order
$\alpha \in (0, 1) \cup (1, \infty)$, and distributions $\mathbf{P}_X, \mathbf{Q} \in \triangle_X$
with $\mathrm{supp}(\mathbf{Q}) = \mathrm{supp}(\mathbf{P}_X)$, there exist a finite alphabet
$U = \mathrm{Fin}\ n$, a prior $\mathbf{P}_U \in \triangle_U$, and a deterministic map
$f : \mathrm{Fin}\ n \to X$ such that
$$\mathbf{P}_U.\mathrm{bind}\ (\mathrm{PMF.pure} \circ f) = \mathbf{P}_X
  \quad\text{and}\quad
  \mathbf{P}_{U_\alpha}.\mathrm{bind}\ (\mathrm{PMF.pure} \circ f) = \mathbf{Q}.$$ -/
theorem exists_finiteMarkovSource_scaled_bind_eq [Finite X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (P_X Q : PMF X) (hsupp : Q.support = P_X.support) :
    ∃ (n : ℕ) (P_U : PMF (Fin n)) (f : Fin n → X),
      P_U.bind (fun u ↦ PMF.pure (f u)) = P_X ∧
      (scaledPMF α P_U).bind (fun u ↦ PMF.pure (f u)) = Q := by
  let _ : Fintype X := Fintype.ofFinite X
  let S : Finset X := suppFinset P_X
  have hS : S.Nonempty := suppFinset_nonempty P_X
  have hsuppQ : suppFinset Q = S := by
    rw [← Finset.coe_inj, coe_suppFinset, coe_suppFinset, hsupp]
  have hQ_pos : ∀ x ∈ S, 0 < (Q x).toReal := fun _ hx ↦
    toReal_pos_of_mem_suppFinset (hsuppQ.symm ▸ hx)
  have hP_pos : ∀ x ∈ S, 0 < (P_X x).toReal := fun _ hx ↦ toReal_pos_of_mem_suppFinset hx
  have hc_ex : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S,
      (1 < α ∧ 0 < c * (Q x).toReal / (P_X x).toReal ^ α ∧
        c * (Q x).toReal / (P_X x).toReal ^ α ≤ 1) ∨
      (α < 1 ∧ 1 ≤ c * (Q x).toReal / (P_X x).toReal ^ α) := by
    rcases lt_or_gt_of_ne hα₁ with hαlt | hαgt
    · obtain ⟨x₀, hx₀⟩ := hS
      refine ⟨S.sup' (suppFinset_nonempty P_X) (fun x ↦ (P_X x).toReal ^ α / (Q x).toReal),
        (div_pos (Real.rpow_pos_of_pos (hP_pos x₀ hx₀) α) (hQ_pos x₀ hx₀)).trans_le
          (Finset.le_sup' (fun x ↦ (P_X x).toReal ^ α / (Q x).toReal) hx₀),
        fun x hx ↦ Or.inr ⟨hαlt, ?_⟩⟩
      rw [one_le_div (Real.rpow_pos_of_pos (hP_pos x hx) α)]
      exact (div_le_iff₀ (hQ_pos x hx)).1
        (Finset.le_sup' (fun x ↦ (P_X x).toReal ^ α / (Q x).toReal) hx)
    · have hc_pos : 0 < S.inf' hS (fun x ↦ (P_X x).toReal ^ α / (Q x).toReal) :=
        (Finset.lt_inf'_iff hS).2 fun x hx ↦
          div_pos (Real.rpow_pos_of_pos (hP_pos x hx) α) (hQ_pos x hx)
      refine ⟨S.inf' hS (fun x ↦ (P_X x).toReal ^ α / (Q x).toReal), hc_pos,
        fun x hx ↦ Or.inl ⟨hαgt,
          div_pos (mul_pos hc_pos (hQ_pos x hx)) (Real.rpow_pos_of_pos (hP_pos x hx) α), ?_⟩⟩
      rw [div_le_one (Real.rpow_pos_of_pos (hP_pos x hx) α)]
      exact (le_div_iff₀ (hQ_pos x hx)).1
        (Finset.inf'_le (fun x ↦ (P_X x).toReal ^ α / (Q x).toReal) hx)
  obtain ⟨c, hc_pos, hc_prop⟩ := hc_ex
  have hfib : ∀ x : S, ∃ (m : ℕ) (w : Fin m → ℝ),
      0 < m ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∑ i, (w i) ^ α = c * (Q x.1).toReal / (P_X x.1).toReal ^ α) :=
    fun x ↦ exists_fiber_weights hα₀ (hc_prop x.1 x.2)
  let m : S → ℕ := fun x ↦ (hfib x).choose
  let w : (x : S) → Fin (m x) → ℝ := fun x ↦ (hfib x).choose_spec.choose
  have hm_pos : ∀ x : S, 0 < m x := fun x ↦ (hfib x).choose_spec.choose_spec.1
  have hw_pos : ∀ (x : S) (i : Fin (m x)), 0 < w x i :=
    fun x ↦ (hfib x).choose_spec.choose_spec.2.1
  have hw_sum : ∀ x : S, ∑ i : Fin (m x), w x i = 1 :=
    fun x ↦ (hfib x).choose_spec.choose_spec.2.2.1
  have hw_rpow : ∀ x : S, ∑ i : Fin (m x), (w x i) ^ α =
      c * (Q x.1).toReal / (P_X x.1).toReal ^ α :=
    fun x ↦ (hfib x).choose_spec.choose_spec.2.2.2
  let U := Σ x : S, Fin (m x)
  let mass : U → ℝ := fun u ↦ (P_X u.1.1).toReal * w u.1 u.2
  have hmass_pos : ∀ u : U, 0 < mass u := fun u ↦ mul_pos (hP_pos u.1.1 u.1.2) (hw_pos u.1 u.2)
  have hmass_sum : ∑ u : U, mass u = 1 := by
    rw [Fintype.sum_sigma]
    simp_rw [mass, ← Finset.mul_sum, hw_sum, mul_one]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun x ↦ (P_X x).toReal)]
    exact sum_suppFinset_toReal P_X
  have hfiber_rpow : ∀ y : S, ∑ i : Fin (m y), (mass ⟨y, i⟩) ^ α = c * (Q y.1).toReal :=
    fun y ↦ by
      simp_rw [mass, Real.mul_rpow (hP_pos y.1 y.2).le (hw_pos y _).le]
      rw [← Finset.mul_sum, hw_rpow y, mul_div_cancel₀ _
        (Real.rpow_pos_of_pos (hP_pos y.1 y.2) α).ne']
  have hmass_rpow_sum : ∑ u : U, (mass u) ^ α = c := by
    rw [Fintype.sum_sigma]; simp_rw [hfiber_rpow]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun x ↦ c * (Q x).toReal), ← Finset.mul_sum,
      ← hsuppQ, sum_suppFinset_toReal Q, mul_one]
  let n : ℕ := Fintype.card U
  let e : Fin n ≃ U := (Fintype.equivFin U).symm
  obtain ⟨x₀, hx₀⟩ := hS
  let u₀ : U := ⟨⟨x₀, hx₀⟩, ⟨0, hm_pos ⟨x₀, hx₀⟩⟩⟩
  let P_U : PMF (Fin n) :=
    mkNormalizedPMF (fun j ↦ mass (e j)) (fun j ↦ (hmass_pos (e j)).le)
      ⟨e.symm u₀, by simpa using hmass_pos u₀⟩
  let f : Fin n → X := fun j ↦ (e j).1.1
  have hPU_toReal : ∀ j : Fin n, (P_U j).toReal = mass (e j) := fun j ↦ by
    rw [mkNormalizedPMF_toReal, Equiv.sum_comp e mass, hmass_sum, div_one]
  have hZ : ∑ j : Fin n, (P_U j).toReal ^ α = c := by
    simp_rw [hPU_toReal]; rw [Equiv.sum_comp e (fun u ↦ (mass u) ^ α), hmass_rpow_sum]
  refine ⟨n, P_U, f,
    sigmaFiberPMF_bind_pure P_X m mass (fun u ↦ (hmass_pos u).le) ⟨u₀, hmass_pos u₀⟩
      (fun x ↦ by simp_rw [mass, ← Finset.mul_sum, hw_sum x, mul_one]), ?_⟩
  ext x
  rw [← ENNReal.toReal_eq_toReal_iff'
    (((scaledPMF α P_U).bind (fun j ↦ PMF.pure (f j))).apply_ne_top x) (Q.apply_ne_top x),
    ← channelOutputPMF_def, toReal_channelOutputPMF_apply]
  simp_rw [scaledPMF_toReal hα₀, hZ, hPU_toReal]
  rw [Equiv.sum_comp e (fun u ↦ (mass u) ^ α / c * (PMF.pure u.1.1 x).toReal), Fintype.sum_sigma]
  have hinner : ∀ y : S, ∑ i : Fin (m y), (mass ⟨y, i⟩) ^ α / c * (PMF.pure y.1 x).toReal =
      (Q y.1).toReal * (PMF.pure y.1 x).toReal := fun y ↦ by
    rw [← Finset.sum_mul, ← Finset.sum_div, hfiber_rpow y, mul_div_cancel_left₀ _ hc_pos.ne']
  simp_rw [hinner, Finset.univ_eq_attach,
    Finset.sum_attach S (fun y ↦ (Q y).toReal * (PMF.pure y x).toReal)]
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [PMF.pure_apply, Ne.symm hyx]
    · intro h; exact absurd hx h
  · have hxQ : x ∉ suppFinset Q := by rwa [hsuppQ]
    rw [toReal_eq_zero_of_notMem_suppFinset hxQ]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    simp [PMF.pure_apply, show x ≠ y from fun h ↦ hx (h ▸ hy)]

end DeterministicInvarianceAndFiberSplitting

/-! ### Part 3: Sharp Repairs of `ITW2024.tex:390,392` (Liao et al. 2019, Theorem 2) -/

section SharpRepairs

variable {U X Y : Type*}

/-- Pushing forward a scaled prior $\mathbf{P}_{U_\alpha}$ through a channel $\mathbf{P}_{X|U}$
preserves the marginal support $\mathrm{supp}(\mathbf{P}_X)$. -/
theorem support_scaledPMF_bind [Fintype U] (α : ℝ) {P_U : PMF U}
    {P_X_given_U : DiscreteChannel U X} {P_X : PMF X} (hUX : P_U.bind P_X_given_U = P_X) :
    ((scaledPMF α P_U).bind P_X_given_U).support = P_X.support := by
  rw [← hUX]
  exact Set.Subset.antisymm
    (bind_support_subset (support_scaledPMF α P_U).subset P_X_given_U)
    (bind_support_subset (support_scaledPMF α P_U).symm.subset P_X_given_U)

/-- **Sharp upper bound for Markov-constrained Arimoto $0$-leakage**: for every finite Markov chain
$U - X - Y$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$, setting
$\mathbf{Q} := \mathbf{P}_{U_0}.\mathrm{bind}\ \mathbf{P}_{X|U}$, we have
$\mathrm{supp}(\mathbf{Q}) = \mathrm{supp}(\mathbf{P}_X)$ and
$\mathcal{L}_0(U \to Y) \le I_0^{\mathrm{S}}(\mathbf{Q}, \mathbf{P}_{Y|X})$. -/
theorem arimotoAlphaLeakage_zero_markov_le [Finite X] [Fintype Y]
    {P_X : PMF X} (W : DiscreteChannel X Y) {s : FiniteMarkovSource X}
    (hs : s.2.1.bind s.2.2 = P_X) :
    ((scaledPMF 0 s.2.1).bind s.2.2).support = P_X.support ∧
      arimotoAlphaLeakage 0 s.2.1 (markovChannel s.2.2 W) ≤
        channelSibsonMutualInfo 0 ((scaledPMF 0 s.2.1).bind s.2.2) W := by
  refine ⟨support_scaledPMF_bind 0 hs, ?_⟩
  rw [arimotoAlphaLeakage_zero]
  exact channelSibsonMutualInfo_markov_le 0 rfl W

private lemma pmf_map_equiv_apply {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    (p.map e) b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (by subst h; simp)
    simp [hne]

private lemma scaledPMF_zero_toReal_of_full_support [Fintype U] {P_U : PMF U}
    (hfull : ∀ u : U, P_U u ≠ 0) (u : U) :
    (scaledPMF 0 P_U u).toReal = (Fintype.card U : ℝ)⁻¹ := by
  have hsupp : suppFinset P_U = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun u' ↦ mem_suppFinset_iff.2 (hfull u')
  rw [scaledPMF_zero_toReal, ite_eq_left (hfull u), hsupp, Finset.card_univ, one_div]

/-- **Sharp repair of `ITW2024.tex:390` at $\alpha = 0$**: under the true Markov constraint
$U - X - Y$,
$$\sup_{U - X - Y} \mathcal{L}_0(U \to Y) =
  \sup_{\mathrm{supp}(\mathbf{Q}) \subseteq \mathrm{supp}(\mathbf{P}_X)}
    I_0^{\mathrm{S}}(\mathbf{Q}, \mathbf{P}_{Y|X}).$$ -/
theorem csSup_markov_arimotoAlphaLeakage_zero [Finite X] [Fintype Y] (P_X : PMF X)
    (W : DiscreteChannel X Y) :
    sSup ((fun s : FiniteMarkovSource X ↦
      arimotoAlphaLeakage 0 s.2.1 (markovChannel s.2.2 W)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}) =
      sSup ((fun Q : PMF X ↦ channelSibsonMutualInfo 0 Q W) ''
        {Q : PMF X | Q.support ⊆ P_X.support}) := by
  let _ : Fintype X := Fintype.ofFinite X
  classical
  set S₁ := (fun s : FiniteMarkovSource X ↦
    arimotoAlphaLeakage 0 s.2.1 (markovChannel s.2.2 W)) ''
      {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}
  set S₂ := (fun Q : PMF X ↦ channelSibsonMutualInfo 0 Q W) ''
      {Q : PMF X | Q.support ⊆ P_X.support}
  have hS₂_ne : S₂.Nonempty := ⟨channelSibsonMutualInfo 0 P_X W, P_X, Subset.rfl, rfl⟩
  have hS₂_bdd : BddAbove S₂ := ⟨Real.log (Fintype.card Y), by
    rintro _ ⟨Q, _, rfl⟩; exact channelSibsonMutualInfo_le_log_card_right 0 Q W⟩
  have hS₁_bdd : BddAbove S₁ := ⟨Real.log (Fintype.card Y), by
    rintro _ ⟨s, hs, rfl⟩
    exact (arimotoAlphaLeakage_zero_markov_le W hs).2.trans
      (channelSibsonMutualInfo_le_log_card_right 0 _ W)⟩
  have hS₁_ne : S₁.Nonempty := by
    let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    refine ⟨_, ⟨Fintype.card X, P_X.map e.symm, fun u ↦ PMF.pure (e u)⟩, ?_, rfl⟩
    ext x; rw [PMF.bind_map]; simp
  refine le_antisymm (csSup_le hS₁_ne ?_) (csSup_le hS₂_ne ?_)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hsupp, hle⟩ := arimotoAlphaLeakage_zero_markov_le W hs
    exact hle.trans (le_csSup hS₂_bdd ⟨(scaledPMF 0 s.2.1).bind s.2.2, hsupp.subset, rfl⟩)
  · rintro _ ⟨Q, hQ, rfl⟩
    let S := suppFinset P_X
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P_X
    let m : ℕ → S → ℕ := fun N x ↦ Nat.floor (((N : ℝ) + 1) * (Q x.1).toReal) + 1
    let U : ℕ → Type _ := fun N ↦ Σ x : S, Fin (m N x)
    let mass : (N : ℕ) → U N → ℝ := fun N u ↦ (P_X u.1.1).toReal / (m N u.1 : ℝ)
    have hmass_pos : ∀ (N : ℕ) (u : U N), 0 < mass N u := fun N u ↦
      div_pos (toReal_pos_of_mem_suppFinset u.1.2) (Nat.cast_pos.2 (Nat.succ_pos _))
    have hfiber : ∀ (N : ℕ) (x : S), ∑ _ : Fin (m N x), mass N ⟨x, ‹_›⟩ = (P_X x.1).toReal :=
      fun N x ↦ by
        simp only [mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    let n : ℕ → ℕ := fun N ↦ Fintype.card (U N)
    let e : (N : ℕ) → Fin (n N) ≃ U N := fun N ↦ (Fintype.equivFin (U N)).symm
    let P_U : (N : ℕ) → PMF (Fin (n N)) := fun N ↦
      mkNormalizedPMF (fun j ↦ mass N (e N j)) (fun j ↦ (hmass_pos N (e N j)).le)
        ⟨(e N).symm ⟨⟨x₀, hx₀⟩, ⟨0, Nat.succ_pos _⟩⟩,
          by rw [Equiv.apply_symm_apply]; exact hmass_pos N _⟩
    let f : (N : ℕ) → Fin (n N) → X := fun N j ↦ (e N j).1.1
    have hPU_toReal : ∀ (N : ℕ) (j : Fin (n N)), (P_U N j).toReal = mass N (e N j) := fun N j ↦ by
      have hmass_sum : ∑ u : U N, mass N u = 1 := by
        rw [Fintype.sum_sigma]; simp_rw [hfiber N]
        rw [Finset.univ_eq_attach, Finset.sum_attach S (fun x ↦ (P_X x).toReal)]
        exact sum_suppFinset_toReal P_X
      rw [mkNormalizedPMF_toReal, Equiv.sum_comp (e N) (mass N), hmass_sum, div_one]
    have hPU_ne : ∀ (N : ℕ) (j : Fin (n N)), P_U N j ≠ 0 := fun N j ↦
      mem_suppFinset_iff.1 (mem_suppFinset_iff_toReal_pos.2 (hPU_toReal N j ▸ hmass_pos N (e N j)))
    have hUX : ∀ N : ℕ, (P_U N).bind (fun j ↦ PMF.pure (f N j)) = P_X := fun N ↦
      sigmaFiberPMF_bind_pure P_X (m N) (mass N) (fun u ↦ (hmass_pos N u).le)
        ⟨⟨⟨x₀, hx₀⟩, ⟨0, Nat.succ_pos _⟩⟩, hmass_pos N _⟩ (hfiber N)
    let QN : ℕ → PMF X := fun N ↦ (scaledPMF 0 (P_U N)).bind (fun j ↦ PMF.pure (f N j))
    have hn_eq : ∀ N : ℕ, (n N : ℝ) = ∑ y : S, (m N y : ℝ) := fun N ↦ by
      dsimp only [n, U]; rw [Fintype.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by simp
    have hQN_toReal : ∀ (N : ℕ) (x : X), (QN N x).toReal =
        (∑ y : S, if y.1 = x then (m N y : ℝ) else 0) / (n N : ℝ) := fun N x ↦ by
      dsimp only [QN]
      rw [← channelOutputPMF_def, toReal_channelOutputPMF_apply]
      have hsc : ∀ j : Fin (n N), (scaledPMF 0 (P_U N) j).toReal = (n N : ℝ)⁻¹ := fun j ↦ by
        simpa using scaledPMF_zero_toReal_of_full_support (hPU_ne N) j
      simp_rw [hsc]
      rw [Equiv.sum_comp (e N) (fun u ↦ (n N : ℝ)⁻¹ * (PMF.pure u.1.1 x).toReal), Fintype.sum_sigma]
      have hinner : ∀ y : S, ∑ _ : Fin (m N y), (n N : ℝ)⁻¹ * (PMF.pure y.1 x).toReal =
          (if y.1 = x then (m N y : ℝ) else 0) / (n N : ℝ) := fun y ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          PMF.pure_apply]
        by_cases hyx : y.1 = x <;> simp [hyx, Ne.symm, div_eq_mul_inv]
      simp_rw [hinner, Finset.sum_div]
    have hQN_le : ∀ N : ℕ, channelSibsonMutualInfo 0 (QN N) W ≤ sSup S₁ := fun N ↦ by
      refine le_csSup hS₁_bdd ⟨⟨n N, P_U N, fun j ↦ PMF.pure (f N j)⟩, hUX N, ?_⟩
      dsimp only
      rw [arimotoAlphaLeakage_zero,
        channelSibsonMutualInfo_markovChannel_pure 0 (scaledPMF 0 (P_U N)) (f N) W]; rfl
    have hm_low : ∀ (N : ℕ) (y : S), ((N : ℝ) + 1) * (Q y.1).toReal ≤ (m N y : ℝ) := fun N y ↦ by
      dsimp only [m]; push_cast; exact (Nat.lt_floor_add_one (((N : ℝ) + 1) * (Q y.1).toReal)).le
    have hm_high : ∀ (N : ℕ) (y : S),
        (m N y : ℝ) ≤ ((N : ℝ) + 1) * (Q y.1).toReal + 1 := fun N y ↦ by
      dsimp only [m]; push_cast
      linarith [Nat.floor_le (mul_nonneg (Nat.cast_add_one_pos N).le
        (ENNReal.toReal_nonneg : 0 ≤ (Q y.1).toReal))]
    have hQ_sum_S : ∑ y : S, (Q y.1).toReal = 1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun x ↦ (Q x).toReal),
        Finset.sum_subset (Finset.subset_univ S), Q.sum_toReal_eq_one]
      intro x _ hxS
      have hxQ : x ∉ Q.support := fun hxQ ↦
        hxS (mem_suppFinset_iff.2 ((PMF.mem_support_iff P_X x).1 (hQ hxQ)))
      rw [PMF.mem_support_iff, Classical.not_not] at hxQ; simp [hxQ]
    have hinv_tendsto : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hn_ratio_tendsto : Tendsto (fun N : ℕ ↦ (n N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (hinv_tendsto.const_mul (S.card : ℝ)))
        (fun N ↦ ?_) (fun N ↦ ?_)
      · rw [one_le_div (Nat.cast_add_one_pos N), hn_eq N]
        calc (N : ℝ) + 1 = ((N : ℝ) + 1) * ∑ y : S, (Q y.1).toReal := by rw [hQ_sum_S, mul_one]
          _ = ∑ y : S, ((N : ℝ) + 1) * (Q y.1).toReal := Finset.mul_sum _ _ _
          _ ≤ ∑ y : S, (m N y : ℝ) := Finset.sum_le_sum fun y _ ↦ hm_low N y
      · rw [div_le_iff₀ (Nat.cast_add_one_pos N), hn_eq N]
        calc ∑ y : S, (m N y : ℝ)
            ≤ ∑ y : S, (((N : ℝ) + 1) * (Q y.1).toReal + 1) :=
              Finset.sum_le_sum fun y _ ↦ hm_high N y
          _ = ((N : ℝ) + 1) * ∑ y : S, (Q y.1).toReal + (S.card : ℝ) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum]
          _ = (1 + (S.card : ℝ) * ((N : ℝ) + 1)⁻¹) * ((N : ℝ) + 1) := by
              rw [hQ_sum_S, mul_one, add_mul, one_mul, mul_assoc (S.card : ℝ),
                inv_mul_cancel₀ (Nat.cast_add_one_pos N).ne', mul_one]
    have hQN_tendsto : Tendsto (fun N : ℕ ↦ fun x : X ↦ (QN N x).toReal)
        atTop (𝓝 (fun x : X ↦ (Q x).toReal)) := by
      rw [tendsto_pi_nhds]; intro x
      by_cases hx : x ∈ S
      · have hsum_x : ∀ N : ℕ, (∑ y : S, if y.1 = x then (m N y : ℝ) else 0) =
            (m N ⟨x, hx⟩ : ℝ) := fun N ↦ by
          rw [Finset.sum_eq_single ⟨x, hx⟩]
          · simp
          · intro y _ hyx; simp [show y.1 ≠ x from fun h ↦ hyx (Subtype.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hnum_tendsto : Tendsto (fun N : ℕ ↦ (m N ⟨x, hx⟩ : ℝ) / ((N : ℝ) + 1))
            atTop (𝓝 (Q x).toReal) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using tendsto_const_nhds.add hinv_tendsto) (fun N ↦ ?_) (fun N ↦ ?_)
          · rw [le_div_iff₀ (Nat.cast_add_one_pos N), mul_comm]; exact hm_low N ⟨x, hx⟩
          · rw [div_le_iff₀ (Nat.cast_add_one_pos N), add_mul,
              inv_mul_cancel₀ (Nat.cast_add_one_pos N).ne', mul_comm]
            exact hm_high N ⟨x, hx⟩
        have hdiv := hnum_tendsto.div hn_ratio_tendsto one_ne_zero
        rw [div_one] at hdiv
        refine hdiv.congr fun N ↦ ?_
        dsimp only [Pi.div_apply]
        rw [hQN_toReal N x, hsum_x N, div_div_div_cancel_right₀ (Nat.cast_add_one_pos N).ne']
      · have hxQ : (Q x).toReal = 0 := by
          have hxQ' : x ∉ Q.support := fun hxQ' ↦
            hx (mem_suppFinset_iff.2 ((PMF.mem_support_iff P_X x).1 (hQ hxQ')))
          rw [PMF.mem_support_iff, Classical.not_not] at hxQ'; simp only [hxQ', ENNReal.toReal_zero]
        rw [hxQ]
        refine tendsto_const_nhds.congr fun N ↦ ?_
        rw [hQN_toReal N x, Finset.sum_eq_zero
          (fun y _ ↦ by simp [show y.1 ≠ x from fun h ↦ hx (h ▸ y.2)]), zero_div]
    have hΦ_eq : ∀ R : PMF X, channelSibsonMutualInfo 0 R W =
        -Real.log (⨆ y : Y, ∑ x with 0 < (W x) y, (R x).toReal) := fun _ ↦ by
      simp only [channelSibsonMutualInfo_zero_eq, channelZeroWeight_def]
    simp_rw [hΦ_eq] at hQN_le ⊢
    exact le_of_tendsto
      (((InformationTheory.continuousOn_channelSibsonMutualInfo_zero W).continuousWithinAt
        ⟨fun _ ↦ ENNReal.toReal_nonneg, Q.sum_toReal_eq_one⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hQN_tendsto
          (Eventually.of_forall fun N ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, (QN N).sum_toReal_eq_one⟩)))
      (Eventually.of_forall hQN_le)

/-- **Sharp upper bound for Markov-constrained Arimoto $\alpha$-leakage**: for every finite Markov
chain $U - X - Y$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$ and every
$\alpha > 0$, setting $\mathbf{Q} := \mathbf{P}_{U_\alpha}.\mathrm{bind}\ \mathbf{P}_{X|U}$, we
have $\mathrm{supp}(\mathbf{Q}) = \mathrm{supp}(\mathbf{P}_X)$ and
$\mathcal{L}_\alpha(U \to Y) \le I_\alpha^{\mathrm{S}}(\mathbf{Q}, \mathbf{P}_{Y|X})$. -/
theorem arimotoAlphaLeakage_markov_le [Finite X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    {P_X : PMF X} (W : DiscreteChannel X Y) {s : FiniteMarkovSource X}
    (hs : s.2.1.bind s.2.2 = P_X) :
    ((scaledPMF α s.2.1).bind s.2.2).support = P_X.support ∧
      arimotoAlphaLeakage (ENNReal.ofReal α) s.2.1 (markovChannel s.2.2 W) ≤
        channelSibsonMutualInfo (ENNReal.ofReal α) ((scaledPMF α s.2.1).bind s.2.2) W := by
  refine ⟨support_scaledPMF_bind α hs, ?_⟩
  rw [arimotoAlphaLeakage_ofReal hα₀]
  exact channelSibsonMutualInfo_markov_le (ENNReal.ofReal α) rfl W

/-- **Exact support-equality characterization of Markov-constrained Arimoto $\alpha$-leakage**:
for $\alpha \in (0, 1) \cup (1, \infty)$,
$$\sup_{U - X - Y} \mathcal{L}_\alpha(U \to Y) =
  \sup_{\mathrm{supp}(\mathbf{Q}) = \mathrm{supp}(\mathbf{P}_X)}
    I_\alpha^{\mathrm{S}}(\mathbf{Q}, \mathbf{P}_{Y|X}).$$ -/
theorem csSup_markov_arimotoAlphaLeakage_eq_sup_support_eq [Finite X] [Fintype Y] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (P_X : PMF X) (W : DiscreteChannel X Y) :
    sSup ((fun s : FiniteMarkovSource X ↦
      arimotoAlphaLeakage (ENNReal.ofReal α) s.2.1 (markovChannel s.2.2 W)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}) =
      sSup ((fun Q : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) Q W) ''
        {Q : PMF X | Q.support = P_X.support}) := by
  set S₁ := (fun s : FiniteMarkovSource X ↦
    arimotoAlphaLeakage (ENNReal.ofReal α) s.2.1 (markovChannel s.2.2 W)) ''
      {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}
  set S₂ := (fun Q : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) Q W) ''
      {Q : PMF X | Q.support = P_X.support}
  have hS₂_ne : S₂.Nonempty := ⟨channelSibsonMutualInfo (ENNReal.ofReal α) P_X W, P_X, rfl, rfl⟩
  have hS₂_bdd : BddAbove S₂ := ⟨Real.log (Fintype.card Y), by
    rintro _ ⟨Q, _, rfl⟩
    exact channelSibsonMutualInfo_le_log_card_right (ENNReal.ofReal α) Q W⟩
  have hS₁_bdd : BddAbove S₁ := ⟨Real.log (Fintype.card Y), by
    rintro _ ⟨s, hs, rfl⟩
    exact (arimotoAlphaLeakage_markov_le hα₀ W hs).2.trans
      (channelSibsonMutualInfo_le_log_card_right (ENNReal.ofReal α) _ W)⟩
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨n, P_U, f, hUX, _⟩ := exists_finiteMarkovSource_scaled_bind_eq hα₀ hα₁ P_X P_X rfl
    exact ⟨_, ⟨n, P_U, fun u ↦ PMF.pure (f u)⟩, hUX, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hS₁_ne ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hsupp, hle⟩ := arimotoAlphaLeakage_markov_le hα₀ W hs
    exact hle.trans (le_csSup hS₂_bdd ⟨(scaledPMF α s.2.1).bind s.2.2, hsupp, rfl⟩)
  · refine csSup_le hS₂_ne ?_
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨n, P_U, f, hUX, hQX⟩ := exists_finiteMarkovSource_scaled_bind_eq hα₀ hα₁ P_X Q hQ
    have hmem : channelSibsonMutualInfo (ENNReal.ofReal α) Q W ∈ S₁ := by
      refine ⟨⟨n, P_U, fun u ↦ PMF.pure (f u)⟩, hUX, ?_⟩
      dsimp only
      rw [arimotoAlphaLeakage_ofReal hα₀,
        channelSibsonMutualInfo_markovChannel_pure (ENNReal.ofReal α) (scaledPMF α P_U) f W]
      change channelSibsonMutualInfo (ENNReal.ofReal α)
        ((scaledPMF α P_U).bind (fun u ↦ PMF.pure (f u))) W = _
      rw [hQX]
    exact le_csSup hS₁_bdd hmem

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun u ↦ ∑ i ∈ s, g i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfn : (fun u ↦ ∑ i ∈ insert a s, g i u) = fun u ↦ g a u + ∑ i ∈ s, g i u := by
      ext u; exact Finset.sum_insert ha
    rw [hfn]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Sharp repair of `ITW2024.tex:390` (Liao et al. 2019, Theorem 2)**: for
$\alpha \in (0, 1) \cup (1, \infty)$,
$$\sup_{U - X - Y} \mathcal{L}_\alpha(U \to Y) =
  \sup_{\mathrm{supp}(\mathbf{Q}) \subseteq \mathrm{supp}(\mathbf{P}_X)}
    I_\alpha^{\mathrm{S}}(\mathbf{Q}, \mathbf{P}_{Y|X}).$$ -/
theorem csSup_markov_arimotoAlphaLeakage_eq_sup_support_subset [Finite X] [Fintype Y] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (P_X : PMF X) (W : DiscreteChannel X Y) :
    sSup ((fun s : FiniteMarkovSource X ↦
      arimotoAlphaLeakage (ENNReal.ofReal α) s.2.1 (markovChannel s.2.2 W)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}) =
      sSup ((fun Q : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) Q W) ''
        {Q : PMF X | Q.support ⊆ P_X.support}) := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [csSup_markov_arimotoAlphaLeakage_eq_sup_support_eq hα₀ hα₁ P_X W]
  set S₂ := (fun Q : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) Q W) ''
      {Q : PMF X | Q.support = P_X.support}
  set S₃ := (fun Q : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) Q W) ''
      {Q : PMF X | Q.support ⊆ P_X.support}
  have hS₂_ne : S₂.Nonempty := ⟨channelSibsonMutualInfo (ENNReal.ofReal α) P_X W, P_X, rfl, rfl⟩
  have hS₃_ne : S₃.Nonempty :=
    ⟨channelSibsonMutualInfo (ENNReal.ofReal α) P_X W, P_X, Subset.rfl, rfl⟩
  have hS₂_bdd : BddAbove S₂ := ⟨Real.log (Fintype.card Y), by
    rintro _ ⟨Q, _, rfl⟩; exact channelSibsonMutualInfo_le_log_card_right _ Q W⟩
  have hS₃_bdd : BddAbove S₃ := ⟨Real.log (Fintype.card Y), by
    rintro _ ⟨Q, _, rfl⟩; exact channelSibsonMutualInfo_le_log_card_right _ Q W⟩
  refine le_antisymm
    (csSup_le_csSup hS₃_bdd hS₂_ne (Set.image_mono fun _ h ↦ h.subset)) (csSup_le hS₃_ne ?_)
  rintro _ ⟨Q, hQ, rfl⟩
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.2 (by positivity)
  have ht_lt1 : ∀ n : ℕ, t n < 1 := fun n ↦
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let w : ℕ → X → ℝ := fun n x ↦ (1 - t n) * (Q x).toReal + t n * (P_X x).toReal
  have hw_nn : ∀ n x, 0 ≤ w n x := fun n x ↦
    add_nonneg (mul_nonneg (sub_nonneg.2 (ht_lt1 n).le) ENNReal.toReal_nonneg)
      (mul_nonneg (ht_pos n).le ENNReal.toReal_nonneg)
  have hw_sum : ∀ n, ∑ x : X, w n x = 1 := fun n ↦ by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, Q.sum_toReal_eq_one,
      P_X.sum_toReal_eq_one]; ring
  have hw_pos : ∀ n, ∃ x : X, 0 < w n x := fun n ↦ by
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P_X
    exact ⟨x₀, add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (ht_lt1 n).le) ENNReal.toReal_nonneg)
      (mul_pos (ht_pos n) (toReal_pos_of_mem_suppFinset hx₀))⟩
  let Qn : ℕ → PMF X := fun n ↦ mkNormalizedPMF (w n) (hw_nn n) (hw_pos n)
  have hQn_toReal : ∀ n x, (Qn n x).toReal = w n x := fun n x ↦ by
    rw [mkNormalizedPMF_toReal, hw_sum n, div_one]
  have hQn_supp : ∀ n, (Qn n).support = P_X.support := fun n ↦ by
    ext x; rw [mem_support_mkNormalizedPMF_iff, PMF.mem_support_iff]
    refine ⟨fun h hx0 ↦ ?_, fun hx ↦ add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (ht_lt1 n).le) ENNReal.toReal_nonneg)
      (mul_pos (ht_pos n) (ENNReal.toReal_pos hx (P_X.apply_ne_top x)))⟩
    have hQx0 : Q x = 0 := by
      by_contra hQne; exact ((P_X.mem_support_iff x).1 (hQ ((Q.mem_support_iff x).2 hQne))) hx0
    simp [w, hx0, hQx0] at h
  let F : ℝ → ℝ := fun u ↦ α / (α - 1) * Real.log (∑ y : Y, (∑ x : X,
    ((1 - u) * (Q x).toReal + u * (P_X x).toReal) * (W x y).toReal ^ α) ^ α⁻¹)
  have hF_zero : F 0 = channelSibsonMutualInfo (ENNReal.ofReal α) Q W := by
    rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁, sibsonPartitionSum_def]; simp [F]
  have hF_n : ∀ n, F (t n) = channelSibsonMutualInfo (ENNReal.ofReal α) (Qn n) W := fun n ↦ by
    rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁, sibsonPartitionSum_def]
    simp only [F, hQn_toReal, w]
  have hF_cont : ContinuousAt F 0 := by
    have hsum_cont : Continuous (fun u : ℝ ↦ ∑ y : Y, (∑ x : X,
        ((1 - u) * (Q x).toReal + u * (P_X x).toReal) * (W x y).toReal ^ α) ^ α⁻¹) :=
      continuous_finset_sum_real Finset.univ _ fun y _ ↦
        (continuous_finset_sum_real Finset.univ _ fun x _ ↦
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)).mul continuous_const).rpow_const
          fun _ ↦ Or.inr (inv_pos.2 hα₀).le
    have hsum0 : (∑ y : Y, (∑ x : X,
        ((1 - (0 : ℝ)) * (Q x).toReal + (0 : ℝ) * (P_X x).toReal) *
          (W x y).toReal ^ α) ^ α⁻¹) ≠ 0 := by
      simpa [sibsonPartitionSum_def] using (sibsonPartitionSum_pos α Q W).ne'
    exact continuousAt_const.mul (hsum_cont.continuousAt.log hsum0)
  have ht_tendsto : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hQn_le : ∀ n, F (t n) ≤ sSup S₂ := fun n ↦
    (hF_n n).symm ▸ le_csSup hS₂_bdd ⟨Qn n, hQn_supp n, rfl⟩
  dsimp only
  rw [← hF_zero]
  exact le_of_tendsto (hF_cont.tendsto.comp ht_tendsto) (Eventually.of_forall hQn_le)

/-- **Sharp upper bound for Markov-constrained scaled $Y$-elementary Rényi divergence**: for every
finite Markov chain $U - X - Y$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$,
every $\alpha > 0$, and every $y \in Y$, setting
$\mathbf{Q} := \mathbf{P}_{U_\alpha}.\mathrm{bind}\ \mathbf{P}_{X|U}$, we have
$\mathrm{supp}(\mathbf{Q}) = \mathrm{supp}(\mathbf{P}_X)$ and
$D_\alpha(\mathbf{P}_{U_\alpha | Y=y} \Vert \mathbf{P}_{U_\alpha}) \le
  D_\alpha(\mathbf{P}_{Q | Y=y} \Vert \mathbf{Q})$. -/
theorem pmfRenyiDiv_markov_scaled_le [Fintype X] {α : ℝ} {P_X : PMF X}
    (W : DiscreteChannel X Y) {s : FiniteMarkovSource X} (hs : s.2.1.bind s.2.2 = P_X) (y : Y) :
    ((scaledPMF α s.2.1).bind s.2.2).support = P_X.support ∧
      pmfRenyiDiv (ENNReal.ofReal α)
        (posteriorPMF (scaledPMF α s.2.1) (markovChannel s.2.2 W) y) (scaledPMF α s.2.1) ≤
        pmfRenyiDiv (ENNReal.ofReal α)
          (posteriorPMF ((scaledPMF α s.2.1).bind s.2.2) W y) ((scaledPMF α s.2.1).bind s.2.2) :=
  ⟨support_scaledPMF_bind α hs,
    pmfRenyiDiv_markov_posterior_le (ENNReal.ofReal α) rfl W y⟩

/-- **Simultaneous achievability for scaled $Y$-elementary Rényi divergence**: for any
$\alpha \in (0, 1) \cup (1, \infty)$ and any $\mathbf{Q} \in \triangle_X$ with
$\mathrm{supp}(\mathbf{Q}) = \mathrm{supp}(\mathbf{P}_X)$, there exists a finite Markov source
$s$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$ achieving exact equality
$D_\alpha(\mathbf{P}_{U_\alpha | Y=y} \Vert \mathbf{P}_{U_\alpha}) =
  D_\alpha(\mathbf{P}_{Q | Y=y} \Vert \mathbf{Q})$ simultaneously for all $y \in Y$. -/
theorem exists_markov_scaled_pmfRenyiDiv_eq [Fintype X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (P_X Q : PMF X) (hsupp : Q.support = P_X.support) (W : DiscreteChannel X Y) :
    ∃ s : FiniteMarkovSource X,
      s.2.1.bind s.2.2 = P_X ∧
      ∀ y : Y, pmfRenyiDiv (ENNReal.ofReal α)
        (posteriorPMF (scaledPMF α s.2.1) (markovChannel s.2.2 W) y) (scaledPMF α s.2.1) =
        pmfRenyiDiv (ENNReal.ofReal α) (posteriorPMF Q W y) Q := by
  obtain ⟨n, P_U, f, hUX, hQX⟩ := exists_finiteMarkovSource_scaled_bind_eq hα₀ hα₁ P_X Q hsupp
  refine ⟨⟨n, P_U, fun u ↦ PMF.pure (f u)⟩, hUX, fun y ↦ ?_⟩
  rw [pmfRenyiDiv_posteriorPMF_markovChannel_pure (ENNReal.ofReal α) (scaledPMF α P_U) f W y]
  change pmfRenyiDiv (ENNReal.ofReal α)
    (posteriorPMF ((scaledPMF α P_U).bind (fun u ↦ PMF.pure (f u))) W y)
    ((scaledPMF α P_U).bind (fun u ↦ PMF.pure (f u))) = _
  rw [hQX]

end SharpRepairs

end Papers.arxiv_2405_00423

