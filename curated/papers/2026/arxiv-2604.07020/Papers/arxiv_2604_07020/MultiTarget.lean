module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
"Top-P Sensor Selection for Target Localization", arXiv:2604.07020 (v2),
https://arxiv.org/abs/2604.07020. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_07020.MultiTargetGrid
public import Papers.arxiv_2604_07020.BayesianSelection

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multi-Target Bayesian Sensor Selection and Evaluation (`arXiv:2604.07020`, Section IV-C)

Formalizes the joint uniform-prior Bayesian posterior, multi-target sensor list construction
procedure (Section IV-C, *Localizing Multiple Targets*, Algorithm 2 `\label{alg:multi_km}`),
multi-target containment accuracy criterion, and a concrete 2D intended-domain witness under
standard Lean axioms from Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and
Christina Fragouli, *Top-P Sensor Selection for Target Localization* (`arXiv:2604.07020v2`).

## Main declarations

* `Papers.«arxiv-2604.07020».multiJointLikelihood`,
  `Papers.«arxiv-2604.07020».multiBayesPosterior`: product likelihood over sensors and normalized
  uniform-prior joint posterior over reduced Cartesian-product local hypothesis grids, with
  positivity, unit-sum normalization, uniform-prior Bayes rule identity, and `topKBy`
  normalization invariance (`topKBy_multiBayesPosterior_eq_topKBy_multiJointLikelihood`).
* `Papers.«arxiv-2604.07020».multiBayesianSensorList`: multi-target recommended sensor set
  `\bigcup_{r=1}^N \bigcup_{\bar{h} \in \mathrm{TopK}} \mathrm{BottomM}_i \|s_i - h^{(r)}\|`
  with boundary cases, worst-case cardinality bounds `<= min k |G| * N * min m s <= k * N * m`,
  monotonicity in `(k, m)`, and spline-superposition posterior normalization
  (`sum_multiBayesPosterior_spline_eq_one`).
* `Papers.«arxiv-2604.07020».multiBayesianSuccess`,
  `Papers.«arxiv-2604.07020».multiEmpiricalAccuracy`: multi-target containment event
  `\bigcup_r K^{(r)}(\ell_t^{(r)}) \subseteq \widehat{\mathcal{S}}` and empirical success fraction
  over `T` steps, with `[0, 1]` bounds, exact value `1` under universal success, and monotonicity.
* `Papers.«arxiv-2604.07020».exists_nondegenerate_multiTarget_localization`: concrete 2D,
  2-target, 3-sensor witness with `H.card = 4`, `t_{\mathrm{sync}} = 3`, `t_{\mathrm{inc}} = 2`,
  synchronized local subgrids strictly smaller than `H.card ^ 2`, positive Gaussian superposition
  likelihoods, normalized posterior, strict overlap `< k * N * m + 1`, and `multiBayesianSuccess`.

## Source correspondence

* Section IV-C, Algorithm 2 (`\label{alg:multi_km}`): `multiJointLikelihood`,
  `multiBayesPosterior`, `multiBayesianSensorList`, `card_multiBayesianSensorList_le_min`,
  `card_multiBayesianSensorList_le`, `multiBayesianSuccess`, `multiEmpiricalAccuracy`,
  `multiEmpiricalAccuracy_eq_one_of_forall`.
* Section IV-B (`\label{subsec:spline}`) and Section IV-C / Appendix C.3 (`\label{tab:table3}`):
  `sum_multiBayesPosterior_spline_eq_one`, `exists_nondegenerate_multiTarget_localization`.

-/

public section

namespace Papers.arxiv_2604_07020

open ProbabilityTheory

/-! ### Joint Likelihood and Uniform-Prior Multi-Target Posterior -/

section MultiPosterior

/-- Joint per-sensor likelihood `∏ i, lik hBar (z i) i` for joint target hypothesis `hBar`. -/
noncomputable def multiJointLikelihood {d s N : ℕ}
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin s, lik hBar (z i) i

/-- Definitional equation for `multiJointLikelihood`. -/
theorem multiJointLikelihood_def {d s N : ℕ}
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) :
    multiJointLikelihood lik z hBar = ∏ i : Fin s, lik hBar (z i) i := by rfl

/-- Nonnegativity of `multiJointLikelihood` when all per-sensor likelihoods are nonnegative. -/
theorem multiJointLikelihood_nonneg {d s N : ℕ}
    {lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ}
    {z : Fin s → ℝ} {hBar : Fin N → EuclideanSpace ℝ (Fin d)}
    (hnonneg : ∀ i, 0 ≤ lik hBar (z i) i) :
    0 ≤ multiJointLikelihood lik z hBar :=
  multiJointLikelihood_def lik z hBar ▸ Finset.prod_nonneg fun i _ => hnonneg i

/-- Strict positivity of `multiJointLikelihood` when all per-sensor likelihoods are positive. -/
theorem multiJointLikelihood_pos {d s N : ℕ}
    {lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ}
    {z : Fin s → ℝ} {hBar : Fin N → EuclideanSpace ℝ (Fin d)}
    (hpos : ∀ i, 0 < lik hBar (z i) i) :
    0 < multiJointLikelihood lik z hBar :=
  multiJointLikelihood_def lik z hBar ▸ Finset.prod_pos fun i _ => hpos i

/-- Strict positivity of the normalizing sum of `multiJointLikelihood` over a nonempty joint
grid when all per-sensor likelihoods are positive on the grid. -/
theorem sum_multiJointLikelihood_pos {d s N : ℕ}
    {jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d))} (hG : jointGrid.Nonempty)
    {lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ} {z : Fin s → ℝ}
    (hpos : ∀ hBar ∈ jointGrid, ∀ i, 0 < lik hBar (z i) i) :
    0 < ∑ hBar ∈ jointGrid, multiJointLikelihood lik z hBar :=
  Finset.sum_pos (fun hBar hh => multiJointLikelihood_pos (hpos hBar hh)) hG

/-- Uniform-prior joint Bayesian posterior over `jointGrid`, returning `0` outside `jointGrid`. -/
noncomputable def multiBayesPosterior {d s N : ℕ}
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hBar ∈ jointGrid then
    multiJointLikelihood lik z hBar / ∑ h' ∈ jointGrid, multiJointLikelihood lik z h'
  else 0

/-- Definitional equation for `multiBayesPosterior`. -/
theorem multiBayesPosterior_def {d s N : ℕ}
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) :
    multiBayesPosterior jointGrid lik z hBar =
      (by
        classical
        exact if hBar ∈ jointGrid then
          multiJointLikelihood lik z hBar / ∑ h' ∈ jointGrid, multiJointLikelihood lik z h'
        else 0) := by
  rfl

/-- Outside `jointGrid`, `multiBayesPosterior` vanishes. -/
@[simp]
theorem multiBayesPosterior_of_notMem {d s N : ℕ}
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {hBar : Fin N → EuclideanSpace ℝ (Fin d)} (hh : hBar ∉ jointGrid) :
    multiBayesPosterior jointGrid lik z hBar = 0 := by
  rw [multiBayesPosterior_def]; exact ite_eq_right_iff.mpr fun hmem => absurd hmem hh

/-- On `jointGrid`, `multiBayesPosterior` equals the normalized joint likelihood. -/
theorem multiBayesPosterior_of_mem {d s N : ℕ}
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {hBar : Fin N → EuclideanSpace ℝ (Fin d)} (hh : hBar ∈ jointGrid) :
    multiBayesPosterior jointGrid lik z hBar =
      multiJointLikelihood lik z hBar / ∑ h' ∈ jointGrid, multiJointLikelihood lik z h' := by
  rw [multiBayesPosterior_def]; exact ite_eq_left_iff.mpr fun hnmem => absurd hh hnmem

/-- Nonnegativity of `multiBayesPosterior` when per-sensor likelihoods on `jointGrid` are
nonnegative. -/
theorem multiBayesPosterior_nonneg {d s N : ℕ}
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (hBar : Fin N → EuclideanSpace ℝ (Fin d))
    (hnonneg : ∀ h' ∈ jointGrid, ∀ i, 0 ≤ lik h' (z i) i) :
    0 ≤ multiBayesPosterior jointGrid lik z hBar := by
  classical
  by_cases hh : hBar ∈ jointGrid
  · rw [multiBayesPosterior_of_mem jointGrid lik z hh]
    exact div_nonneg (multiJointLikelihood_nonneg (hnonneg hBar hh))
      (Finset.sum_nonneg fun h' hh' => multiJointLikelihood_nonneg (hnonneg h' hh'))
  · rw [multiBayesPosterior_of_notMem jointGrid lik z hh]

/-- Strict positivity of `multiBayesPosterior` at `hBar ∈ jointGrid` when per-sensor likelihoods
are positive on `jointGrid`. -/
theorem multiBayesPosterior_pos {d s N : ℕ}
    {jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d))}
    {lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ}
    {z : Fin s → ℝ} {hBar : Fin N → EuclideanSpace ℝ (Fin d)} (hh : hBar ∈ jointGrid)
    (hpos : ∀ h' ∈ jointGrid, ∀ i, 0 < lik h' (z i) i) :
    0 < multiBayesPosterior jointGrid lik z hBar := by
  rw [multiBayesPosterior_of_mem jointGrid lik z hh]
  exact div_pos (multiJointLikelihood_pos (hpos hBar hh))
    (sum_multiJointLikelihood_pos ⟨hBar, hh⟩ hpos)

/-- The joint posterior probabilities over `jointGrid` sum to `1` whenever the total joint
likelihood is positive. -/
theorem sum_multiBayesPosterior_eq_one {d s N : ℕ}
    {jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d))}
    {lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ} {z : Fin s → ℝ}
    (hsum : 0 < ∑ h' ∈ jointGrid, multiJointLikelihood lik z h') :
    ∑ hBar ∈ jointGrid, multiBayesPosterior jointGrid lik z hBar = 1 := by
  have hcongr : ∑ hBar ∈ jointGrid, multiBayesPosterior jointGrid lik z hBar =
      ∑ hBar ∈ jointGrid,
        multiJointLikelihood lik z hBar / ∑ h' ∈ jointGrid, multiJointLikelihood lik z h' :=
    Finset.sum_congr rfl fun hBar hh => multiBayesPosterior_of_mem jointGrid lik z hh
  rw [hcongr, ← Finset.sum_div, div_self hsum.ne']

/-- Under the uniform prior `p₀ = (jointGrid.card : ℝ)⁻¹` over `jointGrid`, Bayes' rule yields
`multiBayesPosterior`. -/
theorem multiBayesPosterior_eq_uniform_prior {d s N : ℕ}
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {hBar : Fin N → EuclideanSpace ℝ (Fin d)} (hh : hBar ∈ jointGrid) :
    ((jointGrid.card : ℝ)⁻¹ * multiJointLikelihood lik z hBar) /
        (∑ h' ∈ jointGrid, (jointGrid.card : ℝ)⁻¹ * multiJointLikelihood lik z h') =
      multiBayesPosterior jointGrid lik z hBar := by
  have hp₀ : (0 : ℝ) < (jointGrid.card : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨hBar, hh⟩))
  rw [multiBayesPosterior_of_mem jointGrid lik z hh, ← Finset.mul_sum,
    mul_div_mul_left _ _ hp₀.ne']

private lemma topKBy_congr {α : Type*} {S : Finset α} {f g : α → ℝ} (k : ℕ)
    (hfg : ∀ x ∈ S, f x = g x) : topKBy S f k = topKBy S g k := by
  rw [topKBy_def, topKBy_def, bottomKBy_def, bottomKBy_def]
  have hfun : (fun i : Fin S.card => -f (S.equivFin.symm i).1) =
      (fun i : Fin S.card => -g (S.equivFin.symm i).1) :=
    funext fun i => congrArg Neg.neg (hfg _ (S.equivFin.symm i).2)
  simp only [hfun]

/-- Selecting the top-`k` joint hypotheses by posterior agrees with selecting them by the
unnormalized joint likelihood whenever the normalizing sum is positive. -/
theorem topKBy_multiBayesPosterior_eq_topKBy_multiJointLikelihood {d s N : ℕ}
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ) (z : Fin s → ℝ) (k : ℕ)
    (hsum : 0 < ∑ h' ∈ jointGrid, multiJointLikelihood lik z h') :
    topKBy jointGrid (multiBayesPosterior jointGrid lik z) k =
      topKBy jointGrid (multiJointLikelihood lik z) k := by
  set Z : ℝ := ∑ h' ∈ jointGrid, multiJointLikelihood lik z h'
  rw [topKBy_congr k fun hBar hh => multiBayesPosterior_of_mem jointGrid lik z hh]
  exact topKBy_congr_strictMono jointGrid (multiJointLikelihood lik z) (fun x => x / Z) k
    fun _ _ _ _ hxy => div_lt_div_of_pos_right hxy hsum

end MultiPosterior

/-! ### Multi-Target Sensor List Construction and Evaluation -/

section MultiAlgorithm

/-- Multi-target Bayesian sensor list: union over the top-`k` joint posterior hypotheses and all
`N` target components of their `m` closest sensors. -/
noncomputable def multiBayesianSensorList {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m : ℕ) : Finset (Fin s) :=
  (topKBy jointGrid (multiBayesPosterior jointGrid lik z) k).biUnion fun hBar =>
    Finset.univ.biUnion fun r => closestSensors sensorPos (hBar r) m

/-- Definitional equation for `multiBayesianSensorList`. -/
theorem multiBayesianSensorList_def {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ) (z : Fin s → ℝ) (k m : ℕ) :
    multiBayesianSensorList sensorPos jointGrid lik z k m =
      (topKBy jointGrid (multiBayesPosterior jointGrid lik z) k).biUnion fun hBar =>
        Finset.univ.biUnion fun r => closestSensors sensorPos (hBar r) m := by rfl

/-- Selecting `0` joint hypotheses produces an empty multi-target sensor list. -/
@[simp]
theorem multiBayesianSensorList_zero_left {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ) (z : Fin s → ℝ) (m : ℕ) :
    multiBayesianSensorList sensorPos jointGrid lik z 0 m = ∅ := by
  rw [multiBayesianSensorList_def, topKBy_zero, Finset.biUnion_empty]

/-- Selecting `0` sensors per target component produces an empty multi-target sensor list. -/
@[simp]
theorem multiBayesianSensorList_zero_right {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ) (z : Fin s → ℝ) (k : ℕ) :
    multiBayesianSensorList sensorPos jointGrid lik z k 0 = ∅ := by
  rw [multiBayesianSensorList_def, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨hBar, _, hir⟩
  rcases Finset.mem_biUnion.mp hir with ⟨r, _, him⟩
  have hempty : closestSensors sensorPos (hBar r) 0 = ∅ := by
    rw [← Finset.card_eq_zero, card_closestSensors, Nat.zero_min]
  exact Finset.notMem_empty i (hempty ▸ him)

/-- Tighter cardinality upper bound for `multiBayesianSensorList` accounting for joint grid size
and sensor count. -/
theorem card_multiBayesianSensorList_le_min {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ) (z : Fin s → ℝ) (k m : ℕ) :
    (multiBayesianSensorList sensorPos jointGrid lik z k m).card ≤
      min k jointGrid.card * N * min m s := by
  rw [multiBayesianSensorList_def]
  calc
    ((topKBy jointGrid (multiBayesPosterior jointGrid lik z) k).biUnion fun hBar =>
        Finset.univ.biUnion fun r => closestSensors sensorPos (hBar r) m).card
      ≤ ∑ hBar ∈ topKBy jointGrid (multiBayesPosterior jointGrid lik z) k,
          ∑ r : Fin N, (closestSensors sensorPos (hBar r) m).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    _ = ∑ _hBar ∈ topKBy jointGrid (multiBayesPosterior jointGrid lik z) k, N * min m s :=
        Finset.sum_congr rfl fun _ _ => by simp [card_closestSensors]
    _ = min k jointGrid.card * N * min m s := by
        rw [Finset.sum_const, smul_eq_mul, card_topKBy, Nat.mul_assoc]

/-- Worst-case cardinality upper bound `k * N * m` on `multiBayesianSensorList`. -/
theorem card_multiBayesianSensorList_le {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ) (z : Fin s → ℝ) (k m : ℕ) :
    (multiBayesianSensorList sensorPos jointGrid lik z k m).card ≤ k * N * m :=
  (card_multiBayesianSensorList_le_min sensorPos jointGrid lik z k m).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right N (Nat.min_le_left k jointGrid.card))
      (Nat.min_le_left m s))

/-- Monotonicity of `multiBayesianSensorList` in the hypothesis budget `k` and per-target
sensor budget `m`. -/
theorem multiBayesianSensorList_subset_of_le {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {k₁ k₂ m₁ m₂ : ℕ} (hk : k₁ ≤ k₂) (hm : m₁ ≤ m₂) :
    multiBayesianSensorList sensorPos jointGrid lik z k₁ m₁ ⊆
      multiBayesianSensorList sensorPos jointGrid lik z k₂ m₂ := by
  intro i hi
  rw [multiBayesianSensorList_def, Finset.mem_biUnion] at hi ⊢
  rcases hi with ⟨hBar, hhBar, hir⟩
  rcases Finset.mem_biUnion.mp hir with ⟨r, hr, him⟩
  exact ⟨hBar, topKBy_subset_of_le jointGrid (multiBayesPosterior jointGrid lik z) hk hhBar,
    Finset.mem_biUnion.mpr ⟨r, hr, closestSensors_subset_of_le sensorPos (hBar r) hm him⟩⟩

/-- Under `splineMultiTargetLikelihood` with positive sensor noise standard deviations `0 < σ i`
on a nonempty joint grid, the multi-target Bayesian posterior probabilities sum to `1`. -/
theorem sum_multiBayesPosterior_spline_eq_one {d s N L : ℕ} (hL : 0 < L)
    (sp : Fin s → Fin N → LogLinearSpline L) (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    {σ : Fin s → ℝ} (hσ : ∀ i, 0 < σ i)
    {jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d))} (hG : jointGrid.Nonempty)
    (z : Fin s → ℝ) :
    ∑ hBar ∈ jointGrid,
      multiBayesPosterior jointGrid (splineMultiTargetLikelihood hL sp sensorPos σ) z hBar = 1 :=
  sum_multiBayesPosterior_eq_one
    (sum_multiJointLikelihood_pos hG fun hBar _ i =>
      splineMultiTargetLikelihood_pos hL sp sensorPos σ hBar (z i) (hσ i))

/-- Multi-target recommendation success criterion: the union of the `p` closest sensors to
every true target location `trueLocs r` is contained in `multiBayesianSensorList`. -/
def multiBayesianSuccess {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (trueLocs : Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m p : ℕ) : Prop :=
  (Finset.univ.biUnion fun r => closestSensors sensorPos (trueLocs r) p) ⊆
    multiBayesianSensorList sensorPos jointGrid lik z k m

/-- Definitional equation for `multiBayesianSuccess`. -/
theorem multiBayesianSuccess_def {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (trueLocs : Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ) (z : Fin s → ℝ) (k m p : ℕ) :
    multiBayesianSuccess sensorPos trueLocs jointGrid lik z k m p =
      ((Finset.univ.biUnion fun r => closestSensors sensorPos (trueLocs r) p) ⊆
        multiBayesianSensorList sensorPos jointGrid lik z k m) := by rfl

/-- Targetwise characterization of `multiBayesianSuccess`. -/
theorem multiBayesianSuccess_iff_forall {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (trueLocs : Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ) (z : Fin s → ℝ) (k m p : ℕ) :
    multiBayesianSuccess sensorPos trueLocs jointGrid lik z k m p ↔
      ∀ r : Fin N, closestSensors sensorPos (trueLocs r) p ⊆
        multiBayesianSensorList sensorPos jointGrid lik z k m := by
  rw [multiBayesianSuccess_def, Finset.biUnion_subset_iff_forall_subset]; simp

/-- Multi-target recommendation success holds trivially when `p = 0`. -/
@[simp]
theorem multiBayesianSuccess_zero {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (trueLocs : Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ) (z : Fin s → ℝ) (k m : ℕ) :
    multiBayesianSuccess sensorPos trueLocs jointGrid lik z k m 0 := by
  rw [multiBayesianSuccess_iff_forall]; intro r
  have hempty : closestSensors sensorPos (trueLocs r) 0 = ∅ := by
    rw [← Finset.card_eq_zero, card_closestSensors, Nat.zero_min]
  exact hempty ▸ Finset.empty_subset _

/-- `multiBayesianSuccess` is monotone in `(k, m)` and antitone in `p`. -/
theorem multiBayesianSuccess_mono {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (trueLocs : Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrid : Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {k₁ k₂ m₁ m₂ p₁ p₂ : ℕ} (hk : k₁ ≤ k₂) (hm : m₁ ≤ m₂) (hp : p₂ ≤ p₁)
    (h : multiBayesianSuccess sensorPos trueLocs jointGrid lik z k₁ m₁ p₁) :
    multiBayesianSuccess sensorPos trueLocs jointGrid lik z k₂ m₂ p₂ := by
  rw [multiBayesianSuccess_iff_forall] at h ⊢
  exact fun r => (closestSensors_subset_of_le sensorPos (trueLocs r) hp).trans
    ((h r).trans (multiBayesianSensorList_subset_of_le sensorPos jointGrid lik z hk hm))

/-- Empirical accuracy over `T` time steps: fraction of steps satisfying `multiBayesianSuccess`. -/
noncomputable def multiEmpiricalAccuracy {d s N T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrids : Fin T → Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun t =>
    multiBayesianSuccess sensorPos (trueLocs t) (jointGrids t) lik (zs t) k m p).card : ℝ) / (T : ℝ)

/-- Definitional equation for `multiEmpiricalAccuracy`. -/
theorem multiEmpiricalAccuracy_def {d s N T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrids : Fin T → Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ) :
    multiEmpiricalAccuracy sensorPos trueLocs jointGrids lik zs k m p =
      (by
        classical
        exact ((Finset.univ.filter fun t =>
          multiBayesianSuccess sensorPos (trueLocs t) (jointGrids t) lik (zs t)
            k m p).card : ℝ) / (T : ℝ)) := by
  rfl

/-- With zero evaluation steps, `multiEmpiricalAccuracy` equals `0`. -/
@[simp]
theorem multiEmpiricalAccuracy_zero_steps {d s N : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin 0 → Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrids : Fin 0 → Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (zs : Fin 0 → Fin s → ℝ) (k m p : ℕ) :
    multiEmpiricalAccuracy sensorPos trueLocs jointGrids lik zs k m p = 0 := by
  rw [multiEmpiricalAccuracy_def]; simp

/-- Nonnegativity of `multiEmpiricalAccuracy`. -/
theorem multiEmpiricalAccuracy_nonneg {d s N T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrids : Fin T → Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ) :
    0 ≤ multiEmpiricalAccuracy sensorPos trueLocs jointGrids lik zs k m p :=
  multiEmpiricalAccuracy_def sensorPos trueLocs jointGrids lik zs k m p ▸
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `multiEmpiricalAccuracy ≤ 1`. -/
theorem multiEmpiricalAccuracy_le_one {d s N T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrids : Fin T → Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ) :
    multiEmpiricalAccuracy sensorPos trueLocs jointGrids lik zs k m p ≤ 1 := by
  classical
  rw [multiEmpiricalAccuracy_def]
  refine div_le_one_of_le₀ (Nat.cast_le.mpr ?_) (Nat.cast_nonneg T)
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin T))
    (fun t => multiBayesianSuccess sensorPos (trueLocs t) (jointGrids t) lik (zs t) k m p)

/-- `multiEmpiricalAccuracy` is monotone in `(k, m)` and antitone in `p`. -/
theorem multiEmpiricalAccuracy_mono {d s N T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrids : Fin T → Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) {k₁ k₂ m₁ m₂ p₁ p₂ : ℕ}
    (hk : k₁ ≤ k₂) (hm : m₁ ≤ m₂) (hp : p₂ ≤ p₁) :
    multiEmpiricalAccuracy sensorPos trueLocs jointGrids lik zs k₁ m₁ p₁ ≤
      multiEmpiricalAccuracy sensorPos trueLocs jointGrids lik zs k₂ m₂ p₂ := by
  classical
  rw [multiEmpiricalAccuracy_def, multiEmpiricalAccuracy_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun t ht => ?_))
    (Nat.cast_nonneg T)
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, multiBayesianSuccess_mono sensorPos (trueLocs t) (jointGrids t) lik (zs t)
    hk hm hp ht.2⟩

/-- When every step out of a positive horizon `0 < T` achieves `multiBayesianSuccess`,
`multiEmpiricalAccuracy` equals `1`. -/
theorem multiEmpiricalAccuracy_eq_one_of_forall {d s N T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → Fin N → EuclideanSpace ℝ (Fin d))
    (jointGrids : Fin T → Finset (Fin N → EuclideanSpace ℝ (Fin d)))
    (lik : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ) (hT : 0 < T)
    (hall : ∀ t : Fin T,
      multiBayesianSuccess sensorPos (trueLocs t) (jointGrids t) lik (zs t) k m p) :
    multiEmpiricalAccuracy sensorPos trueLocs jointGrids lik zs k m p = 1 := by
  classical
  rw [multiEmpiricalAccuracy_def, Finset.filter_true_of_mem fun t _ => hall t, Finset.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hT.ne')

end MultiAlgorithm

/-! ### Intended-Domain Two-Target Witness -/

section Witness

private lemma real_logb_ten_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : Real.logb 10 a = Real.logb 10 b) : a = b := by
  have h10 : Real.log (10 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [Real.logb, Real.logb, div_eq_div_iff h10 h10, mul_eq_mul_right_iff] at hab
  exact (Real.log_injOn_pos ha hb) (hab.resolve_right h10)

/-- Concrete 2-target (`N = 2`), 2D (`d = 2`) intended-domain witness with `H.card = 4`, `3`
sensors, `tSync = 3`, `tInc = 2`, synchronized local subgrids with joint cardinality strictly
smaller than `H.card ^ 2`, positive Gaussian superposition likelihoods, normalized posterior, and
`multiBayesianSuccess` for true targets outside the grid. -/
theorem exists_nondegenerate_multiTarget_localization :
    ∃ (sensorPos : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (traj : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2))
      (H : Finset (EuclideanSpace ℝ (Fin 2))) (B : ℕ → ℝ)
      (μ : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (σ : Fin 3 → ℝ) (z : Fin 3 → ℝ),
      let tSync := 3
      let tInc := 2
      let t := 4
      let Hloc : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2)) := fun r =>
        localSquareSubgrid H (traj r (syncTime tSync t))
          (stepGridSide B tInc (elapsedSinceSync tSync t))
      let jointGrid := jointLocalGrid Hloc
      let lik := multiTargetGaussianLikelihood μ σ
      H.card = 4 ∧ Monotone B ∧ (∀ r, Hloc r ⊆ H) ∧ (∀ r, 1 < (Hloc r).card) ∧
      jointGrid.Nonempty ∧ jointGrid.card < H.card ^ 2 ∧ (∀ i, 0 < σ i) ∧
      (∀ hBar r i, 0 < lik hBar r i) ∧
      (∑ hBar ∈ jointGrid, multiBayesPosterior jointGrid lik z hBar = 1) ∧
      (multiBayesianSensorList sensorPos jointGrid lik z 1 1).card < 3 ∧
      multiBayesianSuccess sensorPos (fun r => traj r t) jointGrid lik z 1 1 1 := by
  let s0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let s1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
  let s2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, -2]
  let sensorPos : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![s0, s1, s2]
  let h00 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let h10 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let h01 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let h11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let H : Finset (EuclideanSpace ℝ (Fin 2)) := {h00, h10, h01, h11}
  let c0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let true0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let true1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 4, 7 / 4]
  let traj : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun r n => if r = 0 then (if n = 3 then c0 else true0) else (if n = 3 then c1 else true1)
  let B : ℕ → ℝ := fun u => (u : ℝ) + 1
  let μ : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i _ h => 10 * Real.logb 10 ((1 + ‖h - sensorPos i‖ ^ 2)⁻¹)
  let σ : Fin 3 → ℝ := fun _ => 1
  let pairStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![h00, h11]
  let z : Fin 3 → ℝ := fun i => multiTargetMean μ i pairStar
  have hnorm_sq : ∀ (x y : EuclideanSpace ℝ (Fin 2)),
      ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hne_coord : ∀ {x y : EuclideanSpace ℝ (Fin 2)} (a : Fin 2), x a ≠ y a → x ≠ y :=
    fun a h heq => h (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v a) heq)
  have h00_ne_h10 : h00 ≠ h10 := hne_coord 0 (by norm_num [h00, h10])
  have h00_ne_h01 : h00 ≠ h01 := hne_coord 1 (by norm_num [h00, h01])
  have h00_ne_h11 : h00 ≠ h11 := hne_coord 0 (by norm_num [h00, h11])
  have h10_ne_h01 : h10 ≠ h01 := hne_coord 0 (by norm_num [h10, h01])
  have h10_ne_h11 : h10 ≠ h11 := hne_coord 1 (by norm_num [h10, h11])
  have h01_ne_h11 : h01 ≠ h11 := hne_coord 0 (by norm_num [h01, h11])
  have hH_card : H.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h00_ne_h10, h00_ne_h01, h00_ne_h11]),
      Finset.card_insert_of_notMem (by simp [h10_ne_h01, h10_ne_h11]),
      Finset.card_insert_of_notMem (by simp [h01_ne_h11]), Finset.card_singleton]
  have hB_mono : Monotone B := fun _ _ hab => add_le_add_left (Nat.cast_le.mpr hab) 1
  have hsync : syncTime 3 4 = 3 := by rw [syncTime_def]
  have helapsed : elapsedSinceSync 3 4 = 1 := by rw [elapsedSinceSync_def]
  have hside : stepGridSide B 2 1 = 1 := by rw [stepGridSide_def]; norm_num [B]
  let Hloc : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2)) := fun r =>
    localSquareSubgrid H (traj r (syncTime 3 4)) (stepGridSide B 2 (elapsedSinceSync 3 4))
  have hHloc0_eq : Hloc 0 = {h00, h10} := by
    ext x; rw [mem_localSquareSubgrid]
    simp only [H, hsync, helapsed, hside, traj, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hbox⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have h1 := hbox 1; norm_num [h01, c0] at h1
      · have h1 := hbox 1; norm_num [h11, c0] at h1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, fun a => by fin_cases a <;> norm_num [h00, c0]⟩
      · exact ⟨Or.inr (Or.inl rfl), fun a => by fin_cases a <;> norm_num [h10, c0]⟩
  have hHloc1_eq : Hloc 1 = {h01, h11} := by
    ext x; rw [mem_localSquareSubgrid]
    simp only [H, hsync, helapsed, hside, traj, one_ne_zero, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hbox⟩
      · have h1 := hbox 1; norm_num [h00, c1] at h1
      · have h1 := hbox 1; norm_num [h10, c1] at h1
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun a => by fin_cases a <;> norm_num [h01, c1]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun a => by fin_cases a <;> norm_num [h11, c1]⟩
  have hHloc_sub : ∀ r, Hloc r ⊆ H := fun _ => localSquareSubgrid_subset _ _ _
  have hHloc0_card : (Hloc 0).card = 2 := by rw [hHloc0_eq, Finset.card_pair h00_ne_h10]
  have hHloc1_card : (Hloc 1).card = 2 := by rw [hHloc1_eq, Finset.card_pair h01_ne_h11]
  have hHloc_card : ∀ r, 1 < (Hloc r).card := fun r => by
    fin_cases r
    · simp [hHloc0_card]
    · simp [hHloc1_card]
  have hHloc_ne : ∀ r, (Hloc r).Nonempty := fun r =>
    Finset.card_pos.mp (lt_trans Nat.zero_lt_one (hHloc_card r))
  have hjoint_ne : (jointLocalGrid Hloc).Nonempty := jointLocalGrid_nonempty hHloc_ne
  have hjoint_card : (jointLocalGrid Hloc).card = 4 := by
    rw [card_jointLocalGrid, Fin.prod_univ_two, hHloc0_card, hHloc1_card]; norm_num
  have hjoint_lt : (jointLocalGrid Hloc).card < H.card ^ 2 := by
    rw [hjoint_card, hH_card]; norm_num
  have hσ_pos : ∀ i, 0 < σ i := fun _ => one_pos
  have hlik_pos : ∀ hBar r i, 0 < multiTargetGaussianLikelihood μ σ hBar r i :=
    fun hBar r i => multiTargetGaussianLikelihood_pos μ σ hBar r (hσ_pos i)
  have hsum_pos : 0 < ∑ h' ∈ jointLocalGrid Hloc,
      multiJointLikelihood (multiTargetGaussianLikelihood μ σ) z h' :=
    sum_multiJointLikelihood_pos hjoint_ne fun hBar _ i => hlik_pos hBar (z i) i
  have hsum_eq_one : ∑ hBar ∈ jointLocalGrid Hloc,
      multiBayesPosterior (jointLocalGrid Hloc) (multiTargetGaussianLikelihood μ σ) z hBar = 1 :=
    sum_multiBayesPosterior_eq_one hsum_pos
  have hpow_eq : ∀ i r h, scalarTargetPower μ i r h = (1 + ‖h - sensorPos i‖ ^ 2)⁻¹ := by
    intro i r h; rw [scalarTargetPower_def]
    have hpos : 0 < (1 + ‖h - sensorPos i‖ ^ 2)⁻¹ := by positivity
    have hmul : 10 * Real.logb 10 ((1 + ‖h - sensorPos i‖ ^ 2)⁻¹) / 10 =
        Real.logb 10 ((1 + ‖h - sensorPos i‖ ^ 2)⁻¹) := by ring
    simp only [μ, hmul]; exact Real.rpow_logb (by norm_num) (by norm_num) hpos
  have hpair_mem : pairStar ∈ jointLocalGrid Hloc := by
    rw [mem_jointLocalGrid_iff]; intro r; fin_cases r
    · simp [pairStar, hHloc0_eq]
    · simp [pairStar, hHloc1_eq]
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hjoint_eq : ∀ hBar : Fin 2 → EuclideanSpace ℝ (Fin 2),
      multiJointLikelihood (multiTargetGaussianLikelihood μ σ) z hBar =
        c ^ 3 * Real.exp (-(∑ i : Fin 3, (z i - multiTargetMean μ i hBar) ^ 2) / 2) := by
    intro hBar
    have hpdf : ∀ i : Fin 3, multiTargetGaussianLikelihood μ σ hBar (z i) i =
        c * Real.exp (-(z i - multiTargetMean μ i hBar) ^ 2 / 2) := fun i => by
      rw [multiTargetGaussianLikelihood_def]
      let v : NNReal := ⟨σ i ^ 2, sq_nonneg _⟩
      change gaussianPDFReal (multiTargetMean μ i hBar) v (z i) = _
      have hv : v = 1 := Subtype.ext (by simp [v, σ])
      rw [hv, gaussianPDFReal_def]; simp [c]
    rw [multiJointLikelihood_def, Finset.prod_congr rfl fun i _ => hpdf i,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
      ← Finset.sum_div, Finset.sum_neg_distrib]
  have hlik_lt : ∀ hBar ∈ jointLocalGrid Hloc, hBar ≠ pairStar →
      multiJointLikelihood (multiTargetGaussianLikelihood μ σ) z hBar <
        multiJointLikelihood (multiTargetGaussianLikelihood μ σ) z pairStar := by
    intro hBar hhBar hne
    rw [hjoint_eq hBar, hjoint_eq pairStar]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (pow_pos hc_pos 3)
    have hz_star : (∑ i : Fin 3, (z i - multiTargetMean μ i pairStar) ^ 2) = 0 := by simp [z]
    rw [hz_star, neg_zero, zero_div]
    refine div_neg_of_neg_of_pos (neg_lt_zero.mpr ?_) (by norm_num)
    have hmean_ne : multiTargetMean μ 0 hBar ≠ multiTargetMean μ 0 pairStar := by
      rw [multiTargetMean_def, multiTargetMean_def]; intro heq
      have hsum_eq := real_logb_ten_inj (sum_scalarTargetPower_pos (by decide) μ 0 hBar)
        (sum_scalarTargetPower_pos (by decide) μ 0 pairStar) (by linarith)
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hpow_eq, hpow_eq, hpow_eq, hpow_eq] at hsum_eq
      rw [mem_jointLocalGrid_iff] at hhBar
      have hh0 : hBar 0 = h00 ∨ hBar 0 = h10 := by simpa [hHloc0_eq] using hhBar 0
      have hh1 : hBar 1 = h01 ∨ hBar 1 = h11 := by simpa [hHloc1_eq] using hhBar 1
      rcases hh0 with h0_eq | h0_eq <;> rcases hh1 with h1_eq | h1_eq
      · rw [h0_eq, h1_eq] at hsum_eq
        norm_num [pairStar, hnorm_sq, h00, h01, h11, sensorPos, s0] at hsum_eq
      · refine hne (funext fun r => ?_)
        fin_cases r
        · simp [pairStar, h0_eq]
        · simp [pairStar, h1_eq]
      · rw [h0_eq, h1_eq] at hsum_eq
        norm_num [pairStar, hnorm_sq, h00, h10, h01, h11, sensorPos, s0] at hsum_eq
      · rw [h0_eq, h1_eq] at hsum_eq
        norm_num [pairStar, hnorm_sq, h00, h10, h11, sensorPos, s0] at hsum_eq
    have h0_pos : 0 < (z 0 - multiTargetMean μ 0 hBar) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hmean_ne))
    have h_nn : ∀ i : Fin 3, 0 ≤ (z i - multiTargetMean μ i hBar) ^ 2 := fun _ => sq_nonneg _
    rw [Fin.sum_univ_three]; linarith [h_nn 1, h_nn 2]
  have htop1 : topKBy (jointLocalGrid Hloc)
      (multiBayesPosterior (jointLocalGrid Hloc) (multiTargetGaussianLikelihood μ σ) z) 1 =
      {pairStar} := by
    rw [topKBy_multiBayesPosterior_eq_topKBy_multiJointLikelihood (jointLocalGrid Hloc)
      (multiTargetGaussianLikelihood μ σ) z 1 hsum_pos]
    refine topKBy_eq_of_forall_lt (Finset.singleton_subset_iff.mpr hpair_mem)
      (by rw [Finset.card_singleton, hjoint_card]; norm_num) fun x hx y hy hyK => ?_
    rw [Finset.mem_singleton] at hx hyK; subst hx; exact hlik_lt y hy hyK
  have hcs_singleton : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i₀ : Fin 3),
      (∀ j : Fin 3, j ≠ i₀ → ‖x - sensorPos i₀‖ ^ 2 < ‖x - sensorPos j‖ ^ 2) →
      closestSensors sensorPos x 1 = {i₀} := by
    intro x i₀ hlt; rw [closestSensors_def]
    have htop_eq : bottomKBy Finset.univ (fun i => ‖x - sensorPos i‖) 1 =
        topKBy Finset.univ (fun i => -‖x - sensorPos i‖) 1 := by
      rw [topKBy_def]; simp only [neg_neg]
    rw [htop_eq]
    refine topKBy_eq_of_forall_lt (Finset.subset_univ _) (by simp) fun i hi j _ hj => ?_
    rw [Finset.mem_singleton] at hi hj; rw [hi]
    exact neg_lt_neg (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hlt j hj))
  have hcs_h00 : closestSensors sensorPos h00 1 = {0} :=
    hcs_singleton h00 0 fun j hj => by
      fin_cases j <;> simp at hj <;> norm_num [hnorm_sq, h00, sensorPos, s0, s1, s2]
  have hcs_h11 : closestSensors sensorPos h11 1 = {1} :=
    hcs_singleton h11 1 fun j hj => by
      fin_cases j <;> simp at hj <;> norm_num [hnorm_sq, h11, sensorPos, s0, s1, s2]
  have hcs_true0 : closestSensors sensorPos (traj 0 4) 1 = {0} :=
    hcs_singleton (traj 0 4) 0 fun j hj => by
      fin_cases j <;> simp at hj <;> norm_num [hnorm_sq, traj, true0, sensorPos, s0, s1, s2]
  have hcs_true1 : closestSensors sensorPos (traj 1 4) 1 = {1} :=
    hcs_singleton (traj 1 4) 1 fun j hj => by
      fin_cases j <;> simp at hj <;> norm_num [hnorm_sq, traj, true1, sensorPos, s0, s1, s2]
  have hlist : multiBayesianSensorList sensorPos (jointLocalGrid Hloc)
      (multiTargetGaussianLikelihood μ σ) z 1 1 = {0, 1} := by
    have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [multiBayesianSensorList_def, htop1, Finset.singleton_biUnion, huniv2,
      Finset.biUnion_insert, Finset.singleton_biUnion]
    change closestSensors sensorPos h00 1 ∪ closestSensors sensorPos h11 1 = {0, 1}
    rw [hcs_h00, hcs_h11]; decide
  have hlist_card : (multiBayesianSensorList sensorPos (jointLocalGrid Hloc)
      (multiTargetGaussianLikelihood μ σ) z 1 1).card < 3 := by rw [hlist]; decide
  have hsucc : multiBayesianSuccess sensorPos (fun r => traj r 4) (jointLocalGrid Hloc)
      (multiTargetGaussianLikelihood μ σ) z 1 1 1 := by
    rw [multiBayesianSuccess_iff_forall, hlist]; intro r; fin_cases r
    · change closestSensors sensorPos (traj 0 4) 1 ⊆ {0, 1}; rw [hcs_true0]; decide
    · change closestSensors sensorPos (traj 1 4) 1 ⊆ {0, 1}; rw [hcs_true1]; decide
  exact ⟨sensorPos, traj, H, B, μ, σ, z, hH_card, hB_mono, hHloc_sub, hHloc_card, hjoint_ne,
    hjoint_lt, hσ_pos, hlik_pos, hsum_eq_one, hlist_card, hsucc⟩

end Witness

end Papers.arxiv_2604_07020
