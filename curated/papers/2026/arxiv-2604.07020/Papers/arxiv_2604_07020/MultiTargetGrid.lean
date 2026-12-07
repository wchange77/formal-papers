module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
"Top-P Sensor Selection for Target Localization", arXiv:2604.07020 (v2),
https://arxiv.org/abs/2604.07020. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_07020.SplineModel

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Synchronized Local Grids and Multi-Target RSS Superposition (`arXiv:2604.07020`)

Formalizes the synchronized time-varying local square hypothesis subgrids, step-expanded side
lengths, reduced Cartesian-product joint hypothesis space, and scalar-domain received signal
strength (RSS) superposition likelihood model (including its log-linear spline instantiation) from
Section IV-C (*Localizing Multiple Targets*, Algorithm 2 `\label{alg:multi_km}`) and Appendix C.3
(*Multiple Vehicle Experiment*, Table III `\label{tab:table3}`) under standard Lean axioms from
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
*Top-P Sensor Selection for Target Localization* (`arXiv:2604.07020v2`).

## Main declarations

* `Papers.«arxiv-2604.07020».syncTime`, `Papers.«arxiv-2604.07020».elapsedSinceSync`,
  `Papers.«arxiv-2604.07020».stepGridSide`: periodic synchronization schedule, elapsed step index
  `q = t mod t_{\mathrm{sync}}` (with non-synchronization step transitions
  `syncTime_succ_of_not_dvd` and `elapsedSinceSync_succ_of_not_dvd`), and discrete step-expanded
  side schedule `B_q = B_{\lfloor q / t_{\mathrm{inc}} \rfloor}` with initial-interval constancy
  and period-step advancement (`stepGridSide_eq_of_lt`, `stepGridSide_add_tInc`,
  `stepGridSide_mono`).
* `Papers.«arxiv-2604.07020».localSquareSubgrid`, `Papers.«arxiv-2604.07020».jointLocalGrid`:
  per-target square subgrids `\mathcal{H}_r(t) \subseteq \mathcal{H}` and reduced joint hypothesis
  grid `\mathcal{H}_1(t) \times \dots \times \mathcal{H}_N(t)` with exact product cardinality,
  `|\mathcal{H}|^N` upper bound, monotonicity, and nonemptiness.
* `Papers.«arxiv-2604.07020».scalarTargetPower`, `Papers.«arxiv-2604.07020».multiTargetMean`,
  `Papers.«arxiv-2604.07020».multiTargetGaussianLikelihood`: scalar-domain power
  `P_{i,r}(h) = 10^{\mu_{i,r}(h)/10}`, superposed dB mean
  `10 \log_{10}(\sum_r P_{i,r}(h^{(r)}))` with positivity of total power
  (`sum_scalarTargetPower_pos`), single-target consistency (`multiTargetMean_single`), strict
  multi-target power-gain dominance for `N >= 2` (`lt_multiTargetMean_of_two_le`), and Gaussian
  per-sensor likelihood.
* `Papers.«arxiv-2604.07020».splineMultiTargetMean`,
  `Papers.«arxiv-2604.07020».splineMultiTargetLikelihood`: instantiation of multi-target RSS
  superposition with per-sensor, per-target continuous `LogLinearSpline` models.

## Source correspondence

* Section IV-C, Algorithm 2 (`\label{alg:multi_km}`): `syncTime`, `elapsedSinceSync`,
  `syncTime_succ_of_not_dvd`, `elapsedSinceSync_succ_of_not_dvd`, `localSquareSubgrid`,
  `jointLocalGrid`, `scalarTargetPower`, `sum_scalarTargetPower_pos`, `multiTargetMean`,
  `multiTargetMean_single`, `lt_multiTargetMean_of_two_le`, `multiTargetGaussianLikelihood`.
* Section IV-B (`\label{subsec:spline}`) and Section IV-C / Appendix C.3 (`\label{tab:table3}`):
  `stepGridSide`, `stepGridSide_eq_of_lt`, `stepGridSide_add_tInc`, `stepGridSide_mono`,
  `splineMultiTargetMean`, `splineMultiTargetLikelihood`, `splineMultiTargetLikelihood_pos`.

-/

public section

namespace Papers.arxiv_2604_07020

open ProbabilityTheory

/-! ### Synchronization Schedule and Local Square Subgrids -/

section LocalGrids

/-- Most recent synchronization time `⌊t / tSync⌋ * tSync` at step `t`. -/
def syncTime (tSync t : ℕ) : ℕ :=
  (t / tSync) * tSync

/-- Definitional equation for `syncTime`. -/
theorem syncTime_def (tSync t : ℕ) :
    syncTime tSync t = (t / tSync) * tSync := by
  rfl

/-- At step `0`, the synchronization time is `0`. -/
@[simp]
theorem syncTime_zero_right (tSync : ℕ) :
    syncTime tSync 0 = 0 := by
  rw [syncTime_def, Nat.zero_div, Nat.zero_mul]

/-- The most recent synchronization time never exceeds `t`. -/
theorem syncTime_le (tSync t : ℕ) :
    syncTime tSync t ≤ t := by
  rw [syncTime_def]
  exact Nat.div_mul_le_self t tSync

/-- Every synchronization time is congruent to `0` modulo `tSync`. -/
theorem syncTime_mod_eq_zero (tSync t : ℕ) :
    syncTime tSync t % tSync = 0 := by
  rw [syncTime_def]
  exact Nat.mul_mod_left (t / tSync) tSync

/-- At exact multiples of `tSync`, `syncTime tSync t` equals `t`. -/
theorem syncTime_eq_self_of_dvd {tSync t : ℕ} (h : tSync ∣ t) :
    syncTime tSync t = t := by
  rw [syncTime_def]
  exact Nat.div_mul_cancel h

/-- Elapsed steps `q = t mod tSync` since the most recent synchronization time. -/
def elapsedSinceSync (tSync t : ℕ) : ℕ :=
  t % tSync

/-- Definitional equation for `elapsedSinceSync`. -/
theorem elapsedSinceSync_def (tSync t : ℕ) :
    elapsedSinceSync tSync t = t % tSync := by
  rfl

/-- At step `0`, `elapsedSinceSync` vanishes. -/
@[simp]
theorem elapsedSinceSync_zero_right (tSync : ℕ) :
    elapsedSinceSync tSync 0 = 0 := by
  rw [elapsedSinceSync_def, Nat.zero_mod]

/-- Between synchronizations, `elapsedSinceSync` lies strictly below `tSync`. -/
theorem elapsedSinceSync_lt (tSync t : ℕ) (ht : 0 < tSync) :
    elapsedSinceSync tSync t < tSync := by
  rw [elapsedSinceSync_def]
  exact Nat.mod_lt t ht

/-- Decomposition of step `t` into the last synchronization time plus elapsed steps. -/
theorem syncTime_add_elapsedSinceSync (tSync t : ℕ) :
    syncTime tSync t + elapsedSinceSync tSync t = t := by
  rw [syncTime_def, elapsedSinceSync_def]
  exact Nat.div_add_mod' t tSync

/-- `elapsedSinceSync` vanishes if and only if `tSync` divides `t`. -/
theorem elapsedSinceSync_eq_zero_iff (tSync t : ℕ) :
    elapsedSinceSync tSync t = 0 ↔ tSync ∣ t := by
  rw [elapsedSinceSync_def, Nat.dvd_iff_mod_eq_zero, eq_comm]

/-- Between synchronization times (`¬ tSync ∣ t + 1`), the synchronization anchor `syncTime`
remains unchanged when advancing from `t` to `t + 1` (Algorithm 2). -/
theorem syncTime_succ_of_not_dvd {tSync t : ℕ} (hndvd : ¬ tSync ∣ t + 1) :
    syncTime tSync (t + 1) = syncTime tSync t := by
  rcases Nat.eq_zero_or_pos tSync with rfl | ht
  · simp [syncTime_def]
  · rw [syncTime_def, syncTime_def]
    have hmod : t % tSync + 1 < tSync := by
      have hlt : t % tSync < tSync := Nat.mod_lt t ht
      refine lt_of_le_of_ne (Nat.succ_le_of_lt hlt) (fun heq => hndvd ?_)
      refine ⟨t / tSync + 1, ?_⟩
      have hdiv := Nat.div_add_mod t tSync
      linarith
    have heq : t + 1 = (t % tSync + 1) + tSync * (t / tSync) := by
      have hdiv := Nat.div_add_mod t tSync
      linarith
    rw [heq, Nat.add_mul_div_left (t % tSync + 1) (t / tSync) ht, Nat.div_eq_of_lt hmod, zero_add]

/-- Between synchronization times (`¬ tSync ∣ t + 1`), the elapsed counter `elapsedSinceSync`
increments by `1` when advancing from `t` to `t + 1` (Algorithm 2). -/
theorem elapsedSinceSync_succ_of_not_dvd {tSync t : ℕ} (hndvd : ¬ tSync ∣ t + 1) :
    elapsedSinceSync tSync (t + 1) = elapsedSinceSync tSync t + 1 := by
  have h1 := syncTime_add_elapsedSinceSync tSync (t + 1)
  have h2 := syncTime_add_elapsedSinceSync tSync t
  rw [syncTime_succ_of_not_dvd hndvd] at h1
  omega

/-- Step-expanded local subgrid side parameter `B_q = B_{⌊q / tInc⌋}`. -/
def stepGridSide (B : ℕ → ℝ) (tInc q : ℕ) : ℝ :=
  B (q / tInc)

/-- Definitional equation for `stepGridSide`. -/
theorem stepGridSide_def (B : ℕ → ℝ) (tInc q : ℕ) :
    stepGridSide B tInc q = B (q / tInc) := by
  rfl

/-- At elapsed index `q = 0`, `stepGridSide` returns the initial side parameter `B 0`. -/
@[simp]
theorem stepGridSide_zero (B : ℕ → ℝ) (tInc : ℕ) :
    stepGridSide B tInc 0 = B 0 := by
  rw [stepGridSide_def, Nat.zero_div]

/-- Before the first expansion threshold `q < tInc`, `stepGridSide` remains equal to `B 0`. -/
theorem stepGridSide_eq_of_lt (B : ℕ → ℝ) {tInc q : ℕ} (hq : q < tInc) :
    stepGridSide B tInc q = B 0 := by
  rw [stepGridSide_def, Nat.div_eq_of_lt hq]

/-- Advancing elapsed steps by `tInc > 0` advances the expansion index by one step. -/
theorem stepGridSide_add_tInc (B : ℕ → ℝ) {tInc : ℕ} (ht : 0 < tInc) (q : ℕ) :
    stepGridSide B tInc (q + tInc) = B (q / tInc + 1) := by
  rw [stepGridSide_def, Nat.add_div_right q ht]

/-- When the schedule `B` is monotone, `stepGridSide B tInc` is monotone in `q`. -/
theorem stepGridSide_mono {B : ℕ → ℝ} (hB : Monotone B) (tInc : ℕ)
    {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    stepGridSide B tInc q₁ ≤ stepGridSide B tInc q₂ := by
  rw [stepGridSide_def, stepGridSide_def]
  exact hB (Nat.div_le_div_right hq)

/-- Square local subgrid of `H` centered at `center` with coordinate half-width `halfWidth`. -/
noncomputable def localSquareSubgrid {d : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (center : EuclideanSpace ℝ (Fin d)) (halfWidth : ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact H.filter fun h => ∀ a : Fin d, |h a - center a| ≤ halfWidth

/-- Definitional equation for `localSquareSubgrid`. -/
theorem localSquareSubgrid_def {d : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (center : EuclideanSpace ℝ (Fin d)) (halfWidth : ℝ) :
    localSquareSubgrid H center halfWidth =
      (by
        classical
        exact H.filter fun h => ∀ a : Fin d, |h a - center a| ≤ halfWidth) := by
  rfl

/-- Membership characterization for `localSquareSubgrid`. -/
@[simp]
theorem mem_localSquareSubgrid {d : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))}
    {center h : EuclideanSpace ℝ (Fin d)} {halfWidth : ℝ} :
    h ∈ localSquareSubgrid H center halfWidth ↔
      h ∈ H ∧ ∀ a : Fin d, |h a - center a| ≤ halfWidth := by
  rw [localSquareSubgrid_def, Finset.mem_filter]

/-- Every local square subgrid is a subset of the global grid `H`. -/
@[simp]
theorem localSquareSubgrid_subset {d : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (center : EuclideanSpace ℝ (Fin d)) (halfWidth : ℝ) :
    localSquareSubgrid H center halfWidth ⊆ H := by
  intro h hh
  exact (mem_localSquareSubgrid.mp hh).1

/-- When `center ∈ H` and `0 ≤ halfWidth`, `center` belongs to `localSquareSubgrid`. -/
theorem mem_localSquareSubgrid_of_center {d : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))}
    {center : EuclideanSpace ℝ (Fin d)} {halfWidth : ℝ}
    (hc : center ∈ H) (hw : 0 ≤ halfWidth) :
    center ∈ localSquareSubgrid H center halfWidth := by
  refine mem_localSquareSubgrid.mpr ⟨hc, fun a => ?_⟩
  simpa [sub_self, abs_zero] using hw

/-- Increasing `halfWidth` enlarges `localSquareSubgrid` by set inclusion. -/
theorem localSquareSubgrid_mono {d : ℕ}
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    (center : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    localSquareSubgrid H center r₁ ⊆ localSquareSubgrid H center r₂ := by
  intro h hh
  rcases mem_localSquareSubgrid.mp hh with ⟨hH, hbox⟩
  exact mem_localSquareSubgrid.mpr ⟨hH, fun a => (hbox a).trans hr⟩

/-- Reduced Cartesian-product joint hypothesis grid `H_1 × ... × H_N` formed from
per-target local subgrids `Hloc`. -/
noncomputable def jointLocalGrid {d N : ℕ}
    (Hloc : Fin N → Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (Fin N → EuclideanSpace ℝ (Fin d)) :=
  let e : (∀ r ∈ (Finset.univ : Finset (Fin N)), EuclideanSpace ℝ (Fin d)) ≃
      (Fin N → EuclideanSpace ℝ (Fin d)) :=
    ⟨fun f r => f r (Finset.mem_univ r), fun f r _ => f r, fun _ => rfl, fun _ => rfl⟩
  (Finset.univ.pi Hloc).map e.toEmbedding

/-- Definitional equation for `jointLocalGrid`. -/
theorem jointLocalGrid_def {d N : ℕ}
    (Hloc : Fin N → Finset (EuclideanSpace ℝ (Fin d))) :
    jointLocalGrid Hloc =
      let e : (∀ r ∈ (Finset.univ : Finset (Fin N)), EuclideanSpace ℝ (Fin d)) ≃
          (Fin N → EuclideanSpace ℝ (Fin d)) :=
        ⟨fun f r => f r (Finset.mem_univ r), fun f r _ => f r, fun _ => rfl, fun _ => rfl⟩
      (Finset.univ.pi Hloc).map e.toEmbedding := by
  rfl

/-- Membership in `jointLocalGrid Hloc` holds componentwise. -/
@[simp]
theorem mem_jointLocalGrid_iff {d N : ℕ}
    (Hloc : Fin N → Finset (EuclideanSpace ℝ (Fin d)))
    {hBar : Fin N → EuclideanSpace ℝ (Fin d)} :
    hBar ∈ jointLocalGrid Hloc ↔ ∀ r : Fin N, hBar r ∈ Hloc r := by
  rw [jointLocalGrid_def]
  constructor
  · intro hm r
    rcases Finset.mem_map.mp hm with ⟨f, hf, rfl⟩
    exact (Finset.mem_pi.mp hf) r (Finset.mem_univ r)
  · intro hh
    refine Finset.mem_map.mpr ⟨fun r _ => hBar r, Finset.mem_pi.mpr fun r _ => hh r, rfl⟩

/-- Componentwise inclusion of local subgrids induces inclusion of `jointLocalGrid`. -/
theorem jointLocalGrid_mono {d N : ℕ}
    {Hloc₁ Hloc₂ : Fin N → Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ r : Fin N, Hloc₁ r ⊆ Hloc₂ r) :
    jointLocalGrid Hloc₁ ⊆ jointLocalGrid Hloc₂ := by
  intro hBar hhBar
  rw [mem_jointLocalGrid_iff] at hhBar ⊢
  exact fun r => hsub r (hhBar r)

/-- Exact cardinality of `jointLocalGrid Hloc` as the product of per-target subgrid sizes. -/
@[simp]
theorem card_jointLocalGrid {d N : ℕ}
    (Hloc : Fin N → Finset (EuclideanSpace ℝ (Fin d))) :
    (jointLocalGrid Hloc).card = ∏ r : Fin N, (Hloc r).card := by
  rw [jointLocalGrid_def, Finset.card_map, Finset.card_pi]

/-- When every local subgrid lies in `H`, `jointLocalGrid Hloc` has size at most `H.card ^ N`. -/
theorem card_jointLocalGrid_le_pow {d N : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))}
    (Hloc : Fin N → Finset (EuclideanSpace ℝ (Fin d)))
    (hsub : ∀ r : Fin N, Hloc r ⊆ H) :
    (jointLocalGrid Hloc).card ≤ H.card ^ N := by
  rw [card_jointLocalGrid]
  calc
    ∏ r : Fin N, (Hloc r).card ≤ ∏ _r : Fin N, H.card :=
      Finset.prod_le_prod fun r _ => Finset.card_le_card (hsub r)
    _ = H.card ^ N := by simp

/-- If every per-target subgrid is nonempty, `jointLocalGrid Hloc` is nonempty. -/
theorem jointLocalGrid_nonempty {d N : ℕ}
    {Hloc : Fin N → Finset (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ r : Fin N, (Hloc r).Nonempty) :
    (jointLocalGrid Hloc).Nonempty := by
  choose f hf using hne
  exact ⟨f, (mem_jointLocalGrid_iff Hloc).mpr hf⟩

end LocalGrids

/-! ### Scalar-Domain RSS Superposition and Spline Instantiation -/

section SuperpositionModel

/-- Scalar-domain mean RSS `P_{i,r}(h) = 10^{\mu_{i,r}(h) / 10}` for sensor `i` and target `r`
at candidate location `h`. -/
noncomputable def scalarTargetPower {d s N : ℕ}
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (r : Fin N) (h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (10 : ℝ) ^ (μ i r h / 10)

/-- Definitional equation for `scalarTargetPower`. -/
theorem scalarTargetPower_def {d s N : ℕ}
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (r : Fin N) (h : EuclideanSpace ℝ (Fin d)) :
    scalarTargetPower μ i r h = (10 : ℝ) ^ (μ i r h / 10) := by
  rfl

/-- Strict positivity of the scalar-domain mean RSS `scalarTargetPower`. -/
theorem scalarTargetPower_pos {d s N : ℕ}
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (r : Fin N) (h : EuclideanSpace ℝ (Fin d)) :
    0 < scalarTargetPower μ i r h := by
  rw [scalarTargetPower_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- For `0 < N` targets, the total scalar-domain received power across all targets is strictly
positive, ensuring `Real.logb 10` in `multiTargetMean` is evaluated strictly on `(0, ∞)`. -/
theorem sum_scalarTargetPower_pos {d s N : ℕ} (hN : 0 < N)
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 < ∑ r : Fin N, scalarTargetPower μ i r (hBar r) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun r _ => scalarTargetPower_pos μ i r (hBar r)) hne

/-- Multi-target superposed mean RSS in dB at sensor `i` for joint hypothesis `hBar`:
`10 * log₁₀(∑ r, P_{i,r}(h^{(r)}))`. -/
noncomputable def multiTargetMean {d s N : ℕ}
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  10 * Real.logb 10 (∑ r : Fin N, scalarTargetPower μ i r (hBar r))

/-- Definitional equation for `multiTargetMean`. -/
theorem multiTargetMean_def {d s N : ℕ}
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) :
    multiTargetMean μ i hBar =
      10 * Real.logb 10 (∑ r : Fin N, scalarTargetPower μ i r (hBar r)) := by
  rfl

/-- For a single target (`N = 1`), `multiTargetMean` reduces identically to the single-target
mean RSS `μ i 0 (hBar 0)`. -/
@[simp]
theorem multiTargetMean_single {d s : ℕ}
    (μ : Fin s → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (hBar : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    multiTargetMean μ i hBar = μ i 0 (hBar 0) := by
  rw [multiTargetMean_def, Fin.sum_univ_one, scalarTargetPower_def]
  have h10 : Real.log (10 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [Real.logb, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ h10]
  ring

/-- With at least two targets (`2 ≤ N`), the superposed multi-target dB mean strictly exceeds
every individual target's standalone dB mean `μ i r₀ (hBar r₀)`. -/
theorem lt_multiTargetMean_of_two_le {d s N : ℕ} (hN : 2 ≤ N)
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) (r₀ : Fin N) :
    μ i r₀ (hBar r₀) < multiTargetMean μ i hBar := by
  let r₁ : Fin N := if r₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hr₁_ne : r₁ ≠ r₀ := by
    intro heq
    have hval : r₁.1 = r₀.1 := congr_arg Fin.val heq
    by_cases h0 : r₀.1 = 0 <;> simp [r₁, h0, eq_comm] at hval
  have hpair_le :
      scalarTargetPower μ i r₀ (hBar r₀) + scalarTargetPower μ i r₁ (hBar r₁) ≤
        ∑ r : Fin N, scalarTargetPower μ i r (hBar r) := by
    rw [← Finset.sum_pair (f := fun r => scalarTargetPower μ i r (hBar r)) hr₁_ne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun r _ _ => (scalarTargetPower_pos μ i r (hBar r)).le
  have hpow_lt :
      scalarTargetPower μ i r₀ (hBar r₀) < ∑ r : Fin N, scalarTargetPower μ i r (hBar r) :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (scalarTargetPower_pos μ i r₁ (hBar r₁))) hpair_le
  have hlog10 : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  have hμ_eq : μ i r₀ (hBar r₀) = 10 * Real.logb 10 (scalarTargetPower μ i r₀ (hBar r₀)) := by
    rw [scalarTargetPower_def, Real.logb, Real.log_rpow (by norm_num),
      mul_div_cancel_right₀ _ hlog10.ne']
    ring
  rw [hμ_eq, multiTargetMean_def]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  rw [Real.logb, Real.logb]
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (scalarTargetPower_pos μ i r₀ (hBar r₀)) hpow_lt) hlog10

/-- Multi-target Gaussian per-sensor likelihood `N(z; multiTargetMean μ i hBar, σ_i^2)` under
scalar-domain RSS superposition. -/
noncomputable def multiTargetGaussianLikelihood {d s N : ℕ}
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : Fin s → ℝ) (hBar : Fin N → EuclideanSpace ℝ (Fin d))
    (z : ℝ) (i : Fin s) : ℝ :=
  gaussianPDFReal (multiTargetMean μ i hBar) ⟨σ i ^ 2, sq_nonneg _⟩ z

/-- Definitional equation for `multiTargetGaussianLikelihood`. -/
theorem multiTargetGaussianLikelihood_def {d s N : ℕ}
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : Fin s → ℝ) (hBar : Fin N → EuclideanSpace ℝ (Fin d))
    (z : ℝ) (i : Fin s) :
    multiTargetGaussianLikelihood μ σ hBar z i =
      gaussianPDFReal (multiTargetMean μ i hBar) ⟨σ i ^ 2, sq_nonneg _⟩ z := by
  rfl

/-- Strict positivity of `multiTargetGaussianLikelihood` whenever `0 < σ i`. -/
theorem multiTargetGaussianLikelihood_pos {d s N : ℕ}
    (μ : Fin s → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : Fin s → ℝ) (hBar : Fin N → EuclideanSpace ℝ (Fin d))
    (z : ℝ) {i : Fin s} (hσ : 0 < σ i) :
    0 < multiTargetGaussianLikelihood μ σ hBar z i := by
  rw [multiTargetGaussianLikelihood_def]
  exact gaussianPDFReal_pos _ _ _ (Subtype.coe_ne_coe.mp (sq_pos_of_pos hσ).ne')

/-- Multi-target superposed mean RSS in dB at sensor `i` when each per-sensor, per-target
propagation model is given by an `L`-bin continuous `LogLinearSpline` evaluated at Euclidean
distance `‖h - sensorPos i‖`. -/
noncomputable def splineMultiTargetMean {d s N L : ℕ} (hL : 0 < L)
    (sp : Fin s → Fin N → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (i : Fin s) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  multiTargetMean (fun j r h => splineEval hL (sp j r) ‖h - sensorPos j‖) i hBar

/-- Definitional equation for `splineMultiTargetMean`. -/
theorem splineMultiTargetMean_def {d s N L : ℕ} (hL : 0 < L)
    (sp : Fin s → Fin N → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (i : Fin s) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) :
    splineMultiTargetMean hL sp sensorPos i hBar =
      multiTargetMean (fun j r h => splineEval hL (sp j r) ‖h - sensorPos j‖) i hBar := by
  rfl

/-- For a single target (`N = 1`), `splineMultiTargetMean` reduces to `splineEval` at distance
`‖hBar 0 - sensorPos i‖`. -/
@[simp]
theorem splineMultiTargetMean_single {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → Fin 1 → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (i : Fin s) (hBar : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    splineMultiTargetMean hL sp sensorPos i hBar =
      splineEval hL (sp i 0) ‖hBar 0 - sensorPos i‖ := by
  rw [splineMultiTargetMean_def, multiTargetMean_single]

/-- With at least two targets (`2 ≤ N`), `splineMultiTargetMean` strictly exceeds every
individual target's standalone spline dB mean. -/
theorem lt_splineMultiTargetMean_of_two_le {d s N L : ℕ} (hL : 0 < L) (hN : 2 ≤ N)
    (sp : Fin s → Fin N → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (i : Fin s) (hBar : Fin N → EuclideanSpace ℝ (Fin d)) (r₀ : Fin N) :
    splineEval hL (sp i r₀) ‖hBar r₀ - sensorPos i‖ <
      splineMultiTargetMean hL sp sensorPos i hBar := by
  rw [splineMultiTargetMean_def]
  exact lt_multiTargetMean_of_two_le hN
    (fun j r h => splineEval hL (sp j r) ‖h - sensorPos j‖) i hBar r₀

/-- Multi-target Gaussian per-sensor likelihood under fitted log-linear splines `sp` and sensor
noise standard deviations `σ`. -/
noncomputable def splineMultiTargetLikelihood {d s N L : ℕ} (hL : 0 < L)
    (sp : Fin s → Fin N → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (σ : Fin s → ℝ)
    (hBar : Fin N → EuclideanSpace ℝ (Fin d)) (z : ℝ) (i : Fin s) : ℝ :=
  multiTargetGaussianLikelihood
    (fun j r h => splineEval hL (sp j r) ‖h - sensorPos j‖) σ hBar z i

/-- Definitional equation for `splineMultiTargetLikelihood`. -/
theorem splineMultiTargetLikelihood_def {d s N L : ℕ} (hL : 0 < L)
    (sp : Fin s → Fin N → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (σ : Fin s → ℝ)
    (hBar : Fin N → EuclideanSpace ℝ (Fin d)) (z : ℝ) (i : Fin s) :
    splineMultiTargetLikelihood hL sp sensorPos σ hBar z i =
      multiTargetGaussianLikelihood
        (fun j r h => splineEval hL (sp j r) ‖h - sensorPos j‖) σ hBar z i := by
  rfl

/-- Strict positivity of `splineMultiTargetLikelihood` whenever `0 < σ i`. -/
theorem splineMultiTargetLikelihood_pos {d s N L : ℕ} (hL : 0 < L)
    (sp : Fin s → Fin N → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (σ : Fin s → ℝ)
    (hBar : Fin N → EuclideanSpace ℝ (Fin d)) (z : ℝ) {i : Fin s} (hσ : 0 < σ i) :
    0 < splineMultiTargetLikelihood hL sp sensorPos σ hBar z i := by
  rw [splineMultiTargetLikelihood_def]
  exact multiTargetGaussianLikelihood_pos _ σ hBar z hσ

end SuperpositionModel

end Papers.arxiv_2604_07020
