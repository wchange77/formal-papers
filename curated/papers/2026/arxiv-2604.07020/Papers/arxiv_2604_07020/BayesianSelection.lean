module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
"Top-P Sensor Selection for Target Localization", arXiv:2604.07020 (v2),
https://arxiv.org/abs/2604.07020. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_07020.Selection
public import Papers.arxiv_2604_07020.SplineModel

/-!
# Bayesian Sensor List Selection and Empirical Accuracy (`arXiv:2604.07020`, Section IV-A)

Formalizes the Bayesian-estimation sensor list construction algorithm (Section IV-A,
`\label{subsec:km-alg}`, Algorithm 1 `\label{alg:k_m_alg}`) and its evaluation criterion under
standard Lean axioms from Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and
Christina Fragouli, *Top-P Sensor Selection for Target Localization* (`arXiv:2604.07020v2`).

## Main declarations

* `Papers.«arxiv-2604.07020».jointSensorLikelihood`,
  `Papers.«arxiv-2604.07020».bayesPosterior`: product sensor likelihood `∏ i, p(z_i ∣ h)` and
  renormalized uniform-prior posterior `p(h ∣ {z_i})` over the discrete hypothesis grid `H`, with
  nonnegativity, positivity, normalization, uniform-prior Bayes rule invariance, and `topKBy`
  invariance under posterior normalization.
* `Papers.«arxiv-2604.07020».bayesianSensorList`: output set `⋃ h ∈ TopK(H), BottomM(‖h - s_i‖)`
  with worst-case cardinality bounds `≤ min k H.card * min m s ≤ k * m` and monotonicity in
  `(k, m)`.
* `Papers.«arxiv-2604.07020».bayesianSuccess`, `Papers.«arxiv-2604.07020».empiricalAccuracy`:
  per-step containment criterion `K(ℓ_t) ⊆ \widehat{S}` and empirical success fraction over `T`
  steps, with `[0, 1]` bounds, exact value `1` under universal success, and monotonicity.
* `Papers.«arxiv-2604.07020».splineBayesianSensorList`,
  `Papers.«arxiv-2604.07020».sum_bayesPosterior_spline_eq_one`,
  `Papers.«arxiv-2604.07020».exists_nondegenerate_bayesianSensorList`: spline-model instantiation
  and a concrete 2D, 3-sensor, 3-hypothesis overlap witness.

## Source correspondence

* Section IV-A (`\label{subsec:km-alg}`, `\label{alg:k_m_alg}`): `jointSensorLikelihood`,
  `bayesPosterior`, `bayesianSensorList`, `card_bayesianSensorList_le`, `bayesianSuccess`,
  `empiricalAccuracy`.
* Section IV-B (`\label{subsec:spline}`): `splineBayesianSensorList`,
  `sum_bayesPosterior_spline_eq_one`.

-/

public section

namespace Papers.arxiv_2604_07020

open ProbabilityTheory

/-! ### Joint Likelihood and Uniform-Prior Bayesian Posterior -/

section Posterior

/-- Joint per-sensor conditional likelihood `∏ i, lik h (z i) i` given measurements `z` and
candidate location `h`. -/
noncomputable def jointSensorLikelihood {d s : ℕ}
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin s, lik h (z i) i

/-- Definitional equation for `jointSensorLikelihood`. -/
theorem jointSensorLikelihood_def {d s : ℕ}
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    jointSensorLikelihood lik z h = ∏ i : Fin s, lik h (z i) i := by
  rfl

/-- Nonnegativity of `jointSensorLikelihood` when each per-sensor likelihood is nonnegative. -/
theorem jointSensorLikelihood_nonneg {d s : ℕ}
    {lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ}
    {z : Fin s → ℝ} {h : EuclideanSpace ℝ (Fin d)}
    (hnonneg : ∀ i, 0 ≤ lik h (z i) i) :
    0 ≤ jointSensorLikelihood lik z h := by
  rw [jointSensorLikelihood_def]
  exact Finset.prod_nonneg fun i _ => hnonneg i

/-- Strict positivity of `jointSensorLikelihood` when each per-sensor likelihood is positive. -/
theorem jointSensorLikelihood_pos {d s : ℕ}
    {lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ}
    {z : Fin s → ℝ} {h : EuclideanSpace ℝ (Fin d)}
    (hpos : ∀ i, 0 < lik h (z i) i) :
    0 < jointSensorLikelihood lik z h := by
  rw [jointSensorLikelihood_def]
  exact Finset.prod_pos fun i _ => hpos i

/-- Strict positivity of the normalizing sum of `jointSensorLikelihood` over a nonempty grid `H`
when all per-sensor likelihoods on `H` are positive. -/
theorem sum_jointSensorLikelihood_pos {d s : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))} (hH : H.Nonempty)
    {lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ} {z : Fin s → ℝ}
    (hpos : ∀ h ∈ H, ∀ i, 0 < lik h (z i) i) :
    0 < ∑ h ∈ H, jointSensorLikelihood lik z h :=
  Finset.sum_pos (fun h hh => jointSensorLikelihood_pos (hpos h hh)) hH

/-- Uniform-prior Bayesian posterior probability over hypothesis grid `H` given sensor
measurements `z`, returning `0` outside `H`. -/
noncomputable def bayesPosterior {d s : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (h : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if h ∈ H then
    jointSensorLikelihood lik z h / ∑ h' ∈ H, jointSensorLikelihood lik z h'
  else
    0

/-- Definitional equation for `bayesPosterior`. -/
theorem bayesPosterior_def {d s : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    bayesPosterior H lik z h =
      (by
        classical
        exact if h ∈ H then
          jointSensorLikelihood lik z h / ∑ h' ∈ H, jointSensorLikelihood lik z h'
        else
          0) := by
  rfl

/-- Outside the hypothesis grid `H`, `bayesPosterior` vanishes. -/
@[simp]
theorem bayesPosterior_of_notMem {d s : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {h : EuclideanSpace ℝ (Fin d)} (hh : h ∉ H) :
    bayesPosterior H lik z h = 0 := by
  rw [bayesPosterior_def]
  exact ite_eq_right_iff.mpr fun hmem => absurd hmem hh

/-- On the hypothesis grid `H`, `bayesPosterior` is the normalized joint likelihood. -/
theorem bayesPosterior_of_mem {d s : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ H) :
    bayesPosterior H lik z h =
      jointSensorLikelihood lik z h / ∑ h' ∈ H, jointSensorLikelihood lik z h' := by
  rw [bayesPosterior_def]
  exact ite_eq_left_iff.mpr fun hnmem => absurd hh hnmem

/-- Nonnegativity of `bayesPosterior` when per-sensor likelihoods on `H` are nonnegative. -/
theorem bayesPosterior_nonneg {d s : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (h : EuclideanSpace ℝ (Fin d))
    (hnonneg : ∀ h' ∈ H, ∀ i, 0 ≤ lik h' (z i) i) :
    0 ≤ bayesPosterior H lik z h := by
  classical
  by_cases hh : h ∈ H
  · rw [bayesPosterior_of_mem H lik z hh]
    exact div_nonneg (jointSensorLikelihood_nonneg (hnonneg h hh))
      (Finset.sum_nonneg fun h' hh' => jointSensorLikelihood_nonneg (hnonneg h' hh'))
  · rw [bayesPosterior_of_notMem H lik z hh]

/-- Positivity of `bayesPosterior` at `h ∈ H` when both the numerator and normalizing sum of
`jointSensorLikelihood` are positive. -/
theorem bayesPosterior_pos_of_sum_pos {d s : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))}
    {lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ}
    {z : Fin s → ℝ} {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ H)
    (hlik : 0 < jointSensorLikelihood lik z h)
    (hsum : 0 < ∑ h' ∈ H, jointSensorLikelihood lik z h') :
    0 < bayesPosterior H lik z h := by
  rw [bayesPosterior_of_mem H lik z hh]
  exact div_pos hlik hsum

/-- Positivity of `bayesPosterior` at `h ∈ H` when per-sensor likelihoods are positive on `H`. -/
theorem bayesPosterior_pos {d s : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))}
    {lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ}
    {z : Fin s → ℝ} {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ H)
    (hpos : ∀ h' ∈ H, ∀ i, 0 < lik h' (z i) i) :
    0 < bayesPosterior H lik z h :=
  bayesPosterior_pos_of_sum_pos hh (jointSensorLikelihood_pos (hpos h hh))
    (sum_jointSensorLikelihood_pos ⟨h, hh⟩ hpos)

/-- The posterior probabilities over `H` sum to `1` whenever the total joint likelihood over `H`
is positive. -/
theorem sum_bayesPosterior_eq_one {d s : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))}
    {lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ} {z : Fin s → ℝ}
    (hsum : 0 < ∑ h' ∈ H, jointSensorLikelihood lik z h') :
    ∑ h ∈ H, bayesPosterior H lik z h = 1 := by
  calc
    ∑ h ∈ H, bayesPosterior H lik z h
      = ∑ h ∈ H, jointSensorLikelihood lik z h / ∑ h' ∈ H, jointSensorLikelihood lik z h' := by
        refine Finset.sum_congr rfl fun h hh => ?_
        exact bayesPosterior_of_mem H lik z hh
    _ = (∑ h ∈ H, jointSensorLikelihood lik z h) / ∑ h' ∈ H, jointSensorLikelihood lik z h' := by
        rw [Finset.sum_div]
    _ = 1 := div_self hsum.ne'

/-- The posterior probabilities over a nonempty grid `H` sum to `1` when all per-sensor
likelihoods on `H` are positive. -/
theorem sum_bayesPosterior_eq_one_of_pos {d s : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))} (hH : H.Nonempty)
    {lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ} {z : Fin s → ℝ}
    (hpos : ∀ h ∈ H, ∀ i, 0 < lik h (z i) i) :
    ∑ h ∈ H, bayesPosterior H lik z h = 1 :=
  sum_bayesPosterior_eq_one (sum_jointSensorLikelihood_pos hH hpos)

/-- Under any strictly positive uniform prior weight `p₀`, Bayes' rule yields `bayesPosterior`. -/
theorem bayesPosterior_eq_uniform_bayes_rule {d s : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ H)
    {p₀ : ℝ} (hp₀ : 0 < p₀) :
    (p₀ * jointSensorLikelihood lik z h) /
        (∑ h' ∈ H, p₀ * jointSensorLikelihood lik z h') =
      bayesPosterior H lik z h := by
  rw [bayesPosterior_of_mem H lik z hh, ← Finset.mul_sum,
    mul_div_mul_left _ _ hp₀.ne']

/-- Specialization of `bayesPosterior_eq_uniform_bayes_rule` to the discrete uniform prior
`p₀ = (H.card : ℝ)⁻¹`. -/
theorem bayesPosterior_eq_uniform_prior {d s : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ H) :
    ((H.card : ℝ)⁻¹ * jointSensorLikelihood lik z h) /
        (∑ h' ∈ H, (H.card : ℝ)⁻¹ * jointSensorLikelihood lik z h') =
      bayesPosterior H lik z h :=
  bayesPosterior_eq_uniform_bayes_rule H lik z hh
    (inv_pos.mpr (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨h, hh⟩)))

private lemma topKBy_congr {α : Type*} {S : Finset α} {f g : α → ℝ} (k : ℕ)
    (hfg : ∀ x ∈ S, f x = g x) :
    topKBy S f k = topKBy S g k := by
  rw [topKBy_def, topKBy_def, bottomKBy_def, bottomKBy_def]
  have hfun : (fun i : Fin S.card => -f (S.equivFin.symm i).1) =
      (fun i : Fin S.card => -g (S.equivFin.symm i).1) := by
    ext i
    rw [hfg _ (S.equivFin.symm i).2]
  simp only [hfun]

/-- Selecting the top-`k` hypotheses by posterior probability agrees with selecting them by the
unnormalized joint likelihood whenever the normalizing sum is positive. -/
theorem topKBy_bayesPosterior_eq_topKBy_jointSensorLikelihood {d s : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k : ℕ)
    (hsum : 0 < ∑ h' ∈ H, jointSensorLikelihood lik z h') :
    topKBy H (bayesPosterior H lik z) k = topKBy H (jointSensorLikelihood lik z) k := by
  set Z : ℝ := ∑ h' ∈ H, jointSensorLikelihood lik z h'
  have hcongr : topKBy H (bayesPosterior H lik z) k =
      topKBy H (fun h => jointSensorLikelihood lik z h / Z) k :=
    topKBy_congr k fun h hh => bayesPosterior_of_mem H lik z hh
  rw [hcongr]
  refine topKBy_congr_strictMono H (jointSensorLikelihood lik z) (fun x => x / Z) k ?_
  intro x _ y _ hxy
  exact div_lt_div_of_pos_right hxy hsum

end Posterior

/-! ### Bayesian Sensor List Construction -/

section Algorithm

/-- Sensor list constructed by taking the `k` highest-posterior hypotheses in `H` and uniting
their respective `m` closest sensors. -/
noncomputable def bayesianSensorList {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m : ℕ) : Finset (Fin s) :=
  (topKBy H (bayesPosterior H lik z) k).biUnion fun h => closestSensors sensorPos h m

/-- Definitional equation for `bayesianSensorList`. -/
theorem bayesianSensorList_def {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m : ℕ) :
    bayesianSensorList sensorPos H lik z k m =
      (topKBy H (bayesPosterior H lik z) k).biUnion fun h => closestSensors sensorPos h m := by
  rfl

/-- Selecting `0` hypotheses produces an empty sensor list. -/
@[simp]
theorem bayesianSensorList_zero_left {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (m : ℕ) :
    bayesianSensorList sensorPos H lik z 0 m = ∅ := by
  rw [bayesianSensorList_def, topKBy_zero, Finset.biUnion_empty]

/-- Selecting `0` sensors per hypothesis produces an empty sensor list. -/
@[simp]
theorem bayesianSensorList_zero_right {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k : ℕ) :
    bayesianSensorList sensorPos H lik z k 0 = ∅ := by
  rw [bayesianSensorList_def, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [Finset.mem_biUnion] at hi
  rcases hi with ⟨h, _, him⟩
  have hempty : closestSensors sensorPos h 0 = ∅ := by
    rw [← Finset.card_eq_zero, card_closestSensors, Nat.zero_min]
  rw [hempty] at him
  exact Finset.notMem_empty i him

/-- When the normalizing likelihood sum over `H` is positive, `bayesianSensorList` can be
computed directly from the unnormalized joint likelihoods. -/
theorem bayesianSensorList_eq_biUnion_jointSensorLikelihood {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m : ℕ)
    (hsum : 0 < ∑ h' ∈ H, jointSensorLikelihood lik z h') :
    bayesianSensorList sensorPos H lik z k m =
      (topKBy H (jointSensorLikelihood lik z) k).biUnion
        fun h => closestSensors sensorPos h m := by
  rw [bayesianSensorList_def, topKBy_bayesPosterior_eq_topKBy_jointSensorLikelihood H lik z k hsum]

/-- Tighter cardinality bound for `bayesianSensorList` accounting for grid size and sensor
count. -/
theorem card_bayesianSensorList_le_min {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m : ℕ) :
    (bayesianSensorList sensorPos H lik z k m).card ≤ min k H.card * min m s := by
  rw [bayesianSensorList_def]
  calc
    ((topKBy H (bayesPosterior H lik z) k).biUnion
        fun h => closestSensors sensorPos h m).card
      ≤ ∑ h ∈ topKBy H (bayesPosterior H lik z) k, (closestSensors sensorPos h m).card :=
        Finset.card_biUnion_le
    _ = ∑ _h ∈ topKBy H (bayesPosterior H lik z) k, min m s :=
        Finset.sum_congr rfl fun h _ => card_closestSensors sensorPos h m
    _ = (topKBy H (bayesPosterior H lik z) k).card * min m s := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = min k H.card * min m s := by
        rw [card_topKBy]

/-- Worst-case cardinality upper bound `k * m` on `bayesianSensorList`. -/
theorem card_bayesianSensorList_le {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m : ℕ) :
    (bayesianSensorList sensorPos H lik z k m).card ≤ k * m :=
  (card_bayesianSensorList_le_min sensorPos H lik z k m).trans
    (Nat.mul_le_mul (Nat.min_le_left k H.card) (Nat.min_le_left m s))

/-- Increasing either the number of candidate hypotheses `k` or the per-hypothesis sensor budget
`m` yields a larger sensor list by set inclusion. -/
theorem bayesianSensorList_subset_of_le {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {k₁ k₂ m₁ m₂ : ℕ} (hk : k₁ ≤ k₂) (hm : m₁ ≤ m₂) :
    bayesianSensorList sensorPos H lik z k₁ m₁ ⊆ bayesianSensorList sensorPos H lik z k₂ m₂ := by
  intro i hi
  rw [bayesianSensorList_def, Finset.mem_biUnion] at hi ⊢
  rcases hi with ⟨h, hh, him⟩
  exact ⟨h, topKBy_subset_of_le H (bayesPosterior H lik z) hk hh,
    closestSensors_subset_of_le sensorPos h hm him⟩

end Algorithm

/-! ### Evaluation Criterion and Empirical Accuracy -/

section Evaluation

/-- Successful recommendation event: the true `p` closest sensors to `trueLoc` are contained in
the Bayesian sensor list. -/
def bayesianSuccess {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLoc : EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m p : ℕ) : Prop :=
  closestSensors sensorPos trueLoc p ⊆ bayesianSensorList sensorPos H lik z k m

/-- Definitional equation for `bayesianSuccess`. -/
theorem bayesianSuccess_def {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLoc : EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m p : ℕ) :
    bayesianSuccess sensorPos trueLoc H lik z k m p =
      (closestSensors sensorPos trueLoc p ⊆ bayesianSensorList sensorPos H lik z k m) := by
  rfl

/-- Recommendation success holds trivially when `p = 0`. -/
@[simp]
theorem bayesianSuccess_zero {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLoc : EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) (k m : ℕ) :
    bayesianSuccess sensorPos trueLoc H lik z k m 0 := by
  rw [bayesianSuccess_def]
  have hempty : closestSensors sensorPos trueLoc 0 = ∅ := by
    rw [← Finset.card_eq_zero, card_closestSensors, Nat.zero_min]
  rw [hempty]
  exact Finset.empty_subset _

/-- `bayesianSuccess` is monotone in `(k, m)` and antitone in `p`. -/
theorem bayesianSuccess_mono {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLoc : EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (z : Fin s → ℝ) {k₁ k₂ m₁ m₂ p₁ p₂ : ℕ}
    (hk : k₁ ≤ k₂) (hm : m₁ ≤ m₂) (hp : p₂ ≤ p₁)
    (h : bayesianSuccess sensorPos trueLoc H lik z k₁ m₁ p₁) :
    bayesianSuccess sensorPos trueLoc H lik z k₂ m₂ p₂ := by
  rw [bayesianSuccess_def] at h ⊢
  exact (closestSensors_subset_of_le sensorPos trueLoc hp).trans
    (h.trans (bayesianSensorList_subset_of_le sensorPos H lik z hk hm))

/-- Empirical accuracy over `T` time steps: fraction of steps satisfying `bayesianSuccess`. -/
noncomputable def empiricalAccuracy {d s T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun t =>
    bayesianSuccess sensorPos (trueLocs t) H lik (zs t) k m p).card : ℝ) / (T : ℝ)

/-- Definitional equation for `empiricalAccuracy`. -/
theorem empiricalAccuracy_def {d s T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ) :
    empiricalAccuracy sensorPos trueLocs H lik zs k m p =
      (by
        classical
        exact ((Finset.univ.filter fun t =>
          bayesianSuccess sensorPos (trueLocs t) H lik (zs t) k m p).card : ℝ) / (T : ℝ)) := by
  rfl

/-- With zero evaluation steps, `empiricalAccuracy` equals `0`. -/
@[simp]
theorem empiricalAccuracy_zero_steps {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin 0 → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (zs : Fin 0 → Fin s → ℝ) (k m p : ℕ) :
    empiricalAccuracy sensorPos trueLocs H lik zs k m p = 0 := by
  rw [empiricalAccuracy_def]
  simp

/-- Nonnegativity of `empiricalAccuracy`. -/
theorem empiricalAccuracy_nonneg {d s T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ) :
    0 ≤ empiricalAccuracy sensorPos trueLocs H lik zs k m p := by
  rw [empiricalAccuracy_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `empiricalAccuracy ≤ 1`. -/
theorem empiricalAccuracy_le_one {d s T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ) :
    empiricalAccuracy sensorPos trueLocs H lik zs k m p ≤ 1 := by
  classical
  rw [empiricalAccuracy_def]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg T)
  exact Nat.cast_le.mpr (by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin T))
      (fun t => bayesianSuccess sensorPos (trueLocs t) H lik (zs t) k m p))

/-- `empiricalAccuracy` is monotone in `(k, m)` and antitone in `p`. -/
theorem empiricalAccuracy_mono {d s T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) {k₁ k₂ m₁ m₂ p₁ p₂ : ℕ}
    (hk : k₁ ≤ k₂) (hm : m₁ ≤ m₂) (hp : p₂ ≤ p₁) :
    empiricalAccuracy sensorPos trueLocs H lik zs k₁ m₁ p₁ ≤
      empiricalAccuracy sensorPos trueLocs H lik zs k₂ m₂ p₂ := by
  classical
  rw [empiricalAccuracy_def, empiricalAccuracy_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, bayesianSuccess_mono sensorPos (trueLocs t) H lik (zs t) hk hm hp ht.2⟩

/-- When every step out of a positive horizon `0 < T` achieves `bayesianSuccess`,
`empiricalAccuracy` equals `1`. -/
theorem empiricalAccuracy_eq_one_of_forall {d s T : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (trueLocs : Fin T → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (lik : EuclideanSpace ℝ (Fin d) → ℝ → Fin s → ℝ)
    (zs : Fin T → Fin s → ℝ) (k m p : ℕ)
    (hT : 0 < T)
    (hall : ∀ t : Fin T, bayesianSuccess sensorPos (trueLocs t) H lik (zs t) k m p) :
    empiricalAccuracy sensorPos trueLocs H lik zs k m p = 1 := by
  classical
  rw [empiricalAccuracy_def, Finset.filter_true_of_mem fun t _ => hall t, Finset.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hT.ne')

end Evaluation

/-! ### Spline Likelihood Instantiation and Intended-Domain Witness -/

section SplineAndWitness

/-- Instantiation of `bayesianSensorList` using the online piecewise-linear log-distance spline
Gaussian likelihood `splineGaussianLikelihood`. -/
noncomputable def splineBayesianSensorList {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (z : Fin s → ℝ) (k m : ℕ) : Finset (Fin s) :=
  bayesianSensorList sensorPos H (fun h r i => splineGaussianLikelihood hL sp sensorPos h r i)
    z k m

/-- Definitional equation for `splineBayesianSensorList`. -/
theorem splineBayesianSensorList_def {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (z : Fin s → ℝ) (k m : ℕ) :
    splineBayesianSensorList hL sp sensorPos H z k m =
      bayesianSensorList sensorPos H (fun h r i => splineGaussianLikelihood hL sp sensorPos h r i)
        z k m := by
  rfl

/-- Worst-case cardinality bound for `splineBayesianSensorList`. -/
theorem card_splineBayesianSensorList_le {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (z : Fin s → ℝ) (k m : ℕ) :
    (splineBayesianSensorList hL sp sensorPos H z k m).card ≤ k * m :=
  card_bayesianSensorList_le sensorPos H _ z k m

/-- Under the spline Gaussian likelihood on a nonempty grid `H`, the Bayesian posterior
probabilities sum to `1`. -/
theorem sum_bayesPosterior_spline_eq_one {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    {H : Finset (EuclideanSpace ℝ (Fin d))} (hH : H.Nonempty) (z : Fin s → ℝ) :
    ∑ h ∈ H, bayesPosterior H (fun h' r i => splineGaussianLikelihood hL sp sensorPos h' r i)
      z h = 1 :=
  sum_bayesPosterior_eq_one_of_pos hH fun h _ i =>
    splineGaussianLikelihood_pos hL sp sensorPos h (z i) i

/-- Concrete 2D, 3-sensor, 3-hypothesis non-degenerate witness with `k = 2, m = 2, p = 2`,
where the top-2 posterior hypotheses share their `2` closest sensors (`card < k * m`), the
posterior sums to `1`, and `bayesianSuccess` holds for a true target outside the grid. -/
theorem exists_nondegenerate_bayesianSensorList :
    ∃ (sensorPos : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (trueLoc : EuclideanSpace ℝ (Fin 2))
      (H : Finset (EuclideanSpace ℝ (Fin 2)))
      (lik : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 3 → ℝ)
      (z : Fin 3 → ℝ),
      H.card = 3 ∧
      (∀ h r i, 0 < lik h r i) ∧
      (∑ h ∈ H, bayesPosterior H lik z h = 1) ∧
      (bayesianSensorList sensorPos H lik z 2 2).card < 2 * 2 ∧
      (∃ h₁ ∈ topKBy H (bayesPosterior H lik z) 2,
        ∃ h₂ ∈ topKBy H (bayesPosterior H lik z) 2,
          h₁ ≠ h₂ ∧ (closestSensors sensorPos h₁ 2 ∩ closestSensors sensorPos h₂ 2).Nonempty) ∧
      bayesianSuccess sensorPos trueLoc H lik z 2 2 2 := by
  let s0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let s1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let s2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
  let sensorPos : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![s0, s1, s2]
  let h0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let h1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let h2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 1]
  let trueLoc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  let H : Finset (EuclideanSpace ℝ (Fin 2)) := {h0, h1, h2}
  let lik : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 3 → ℝ :=
    fun h r i => gaussianPDFReal (-‖h - sensorPos i‖ ^ 2) 1 r
  let z : Fin 3 → ℝ := ![-1, -5, -37]
  have hnorm_sq : ∀ (x y : EuclideanSpace ℝ (Fin 2)),
      ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have h0_ne_h1 : h0 ≠ h1 := by
    intro heq
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
    norm_num [h0, h1] at this
  have h0_ne_h2 : h0 ≠ h2 := by
    intro heq
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
    norm_num [h0, h2] at this
  have h1_ne_h2 : h1 ≠ h2 := by
    intro heq
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
    norm_num [h1, h2] at this
  have hH_card : H.card = 3 := by
    have h0_nmem : h0 ∉ ({h1, h2} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp [h0_ne_h1, h0_ne_h2]
    have h1_nmem : h1 ∉ ({h2} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp [h1_ne_h2]
    rw [Finset.card_insert_of_notMem h0_nmem, Finset.card_insert_of_notMem h1_nmem,
      Finset.card_singleton]
  have hlik_pos : ∀ h r i, 0 < lik h r i := fun h r i =>
    gaussianPDFReal_pos _ _ _ one_ne_zero
  have hH_ne : H.Nonempty := ⟨h0, Finset.mem_insert_self _ _⟩
  have hsum_pos : 0 < ∑ h' ∈ H, jointSensorLikelihood lik z h' :=
    sum_jointSensorLikelihood_pos hH_ne fun h _ i => hlik_pos h (z i) i
  have hsum_eq_one : ∑ h ∈ H, bayesPosterior H lik z h = 1 :=
    sum_bayesPosterior_eq_one hsum_pos
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hjoint_eq : ∀ h : EuclideanSpace ℝ (Fin 2),
      jointSensorLikelihood lik z h =
        c ^ 3 * Real.exp (-(∑ i : Fin 3, (z i + ‖h - sensorPos i‖ ^ 2) ^ 2) / 2) := by
    intro h
    rw [jointSensorLikelihood_def]
    simp_rw [lik, gaussianPDFReal_def, NNReal.coe_one, mul_one]
    calc
      ∏ i : Fin 3, c * Real.exp (-(z i - -‖h - sensorPos i‖ ^ 2) ^ 2 / 2)
        = (∏ _i : Fin 3, c) *
            ∏ i : Fin 3, Real.exp (-(z i + ‖h - sensorPos i‖ ^ 2) ^ 2 / 2) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          ring_nf
      _ = c ^ 3 * Real.exp (∑ i : Fin 3, -(z i + ‖h - sensorPos i‖ ^ 2) ^ 2 / 2) := by
          rw [Finset.prod_const, Finset.card_fin, Real.exp_sum]
      _ = c ^ 3 * Real.exp (-(∑ i : Fin 3, (z i + ‖h - sensorPos i‖ ^ 2) ^ 2) / 2) := by
          congr 2
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hdist_lt_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i j : Fin 3,
      ‖x - sensorPos i‖ ^ 2 < ‖x - sensorPos j‖ ^ 2 →
        ‖x - sensorPos i‖ < ‖x - sensorPos j‖ := fun x i j hsq =>
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hcs_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x - sensorPos 0‖ ^ 2 < ‖x - sensorPos 2‖ ^ 2 →
      ‖x - sensorPos 1‖ ^ 2 < ‖x - sensorPos 2‖ ^ 2 →
      closestSensors sensorPos x 2 = {0, 1} := by
    intro x hx0 hx1
    rw [closestSensors_def]
    have htop_eq : bottomKBy Finset.univ (fun i => ‖x - sensorPos i‖) 2 =
        topKBy Finset.univ (fun i => -‖x - sensorPos i‖) 2 := by
      rw [topKBy_def]
      simp only [neg_neg]
    rw [htop_eq]
    have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    refine topKBy_eq_of_forall_lt (S := Finset.univ) (K := {0, 1})
      (score := fun i => -‖x - sensorPos i‖) (k := 2) (Finset.subset_univ _)
      (by simp [h01]) ?_
    intro i hi j _ hj
    have hj2 : j = 2 := by
      fin_cases j <;> simp at hj
      rfl
    subst hj2
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · exact neg_lt_neg (hdist_lt_sq x 0 2 hx0)
    · rw [Finset.mem_singleton] at hi1
      subst hi1
      exact neg_lt_neg (hdist_lt_sq x 1 2 hx1)
  have hcs_h0 : closestSensors sensorPos h0 2 = {0, 1} := by
    refine hcs_eq h0 ?_ ?_ <;>
      norm_num [hnorm_sq, h0, sensorPos, s0, s1, s2]
  have hcs_h1 : closestSensors sensorPos h1 2 = {0, 1} := by
    refine hcs_eq h1 ?_ ?_ <;>
      norm_num [hnorm_sq, h1, sensorPos, s0, s1, s2]
  have hcs_true : closestSensors sensorPos trueLoc 2 = {0, 1} := by
    refine hcs_eq trueLoc ?_ ?_ <;>
      norm_num [hnorm_sq, trueLoc, sensorPos, s0, s1, s2]
  have hlik_h2_lt_h0 : jointSensorLikelihood lik z h2 < jointSensorLikelihood lik z h0 := by
    rw [hjoint_eq h2, hjoint_eq h0]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (pow_pos hc_pos 3)
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [hnorm_sq, h0, h2, z, sensorPos, s0, s1, s2]
  have hlik_h2_lt_h1 : jointSensorLikelihood lik z h2 < jointSensorLikelihood lik z h1 := by
    rw [hjoint_eq h2, hjoint_eq h1]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (pow_pos hc_pos 3)
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [hnorm_sq, h1, h2, z, sensorPos, s0, s1, s2]
  have htop2 : topKBy H (bayesPosterior H lik z) 2 = {h0, h1} := by
    rw [topKBy_bayesPosterior_eq_topKBy_jointSensorLikelihood H lik z 2 hsum_pos]
    have hK_card : ({h0, h1} : Finset (EuclideanSpace ℝ (Fin 2))).card = 2 := by
      rw [Finset.card_pair h0_ne_h1]
    refine topKBy_eq_of_forall_lt ?_ (by rw [hK_card, hH_card]; norm_num) ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton] at hx1
        subst hx1
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · intro x hx y hy hyK
      have hy2 : y = h2 := by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd (Finset.mem_insert_self _ _) hyK
        · rcases Finset.mem_insert.mp hy' with rfl | hy''
          · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hyK
          · exact Finset.mem_singleton.mp hy''
      subst hy2
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hlik_h2_lt_h0
      · rw [Finset.mem_singleton] at hx1
        subst hx1
        exact hlik_h2_lt_h1
  have hlist : bayesianSensorList sensorPos H lik z 2 2 = {0, 1} := by
    simp [bayesianSensorList_def, htop2, hcs_h0, hcs_h1]
  have hcard_lt : (bayesianSensorList sensorPos H lik z 2 2).card < 2 * 2 := by
    rw [hlist]
    decide
  have hoverlap :
      ∃ h₁ ∈ topKBy H (bayesPosterior H lik z) 2,
        ∃ h₂ ∈ topKBy H (bayesPosterior H lik z) 2,
          h₁ ≠ h₂ ∧ (closestSensors sensorPos h₁ 2 ∩ closestSensors sensorPos h₂ 2).Nonempty := by
    refine ⟨h0, ?_, h1, ?_, h0_ne_h1, ?_⟩
    · rw [htop2]
      exact Finset.mem_insert_self _ _
    · rw [htop2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [hcs_h0, hcs_h1, Finset.inter_self]
      exact ⟨0, Finset.mem_insert_self _ _⟩
  have hsucc : bayesianSuccess sensorPos trueLoc H lik z 2 2 2 := by
    rw [bayesianSuccess_def, hcs_true, hlist]
  exact ⟨sensorPos, trueLoc, H, lik, z, hH_card, hlik_pos, hsum_eq_one,
    hcard_lt, hoverlap, hsucc⟩

end SplineAndWitness

end Papers.arxiv_2604_07020
