module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Moseley, Heather Newman, Kirk
   Pruhs, Rudy Zhou, "Robust Gittins for Stochastic Scheduling", arXiv:2504.10743 (v1),
   https://arxiv.org/abs/2504.10743v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10743.GittinsOptimality

/-!
# Lower Bound on Non-Robustness of GIPP under Alpha-Close Errors (`thm: lower`)

This module formalizes Theorem `thm: lower` (`arxiv-main.tex:235-239`, `lower-arxiv.tex:15-46`):
for every `α > 1` and `n ≥ 2`, there exist finitely-supported nonnegative job-size instances
`μ_true` (depending on `α` and `n`) and `μ_pred` (depending only on `n`) whose marginals are
pairwise `α`-close, yet running the Gittins Index Priority Policy (`GIPP`) calibrated to `μ_pred`
on true instance `μ_true` incurs expected total completion time `Ω(n)` times the optimal
expected cost `GIPP(μ_true, μ_true)`.

## Main declarations

- `lbPredDist` and `lbTrueDist`: predicted and true two-point distributions for `n` jobs.
- `alphaClose_lbTrueDist_lbPredDist`: pairwise `α`-closeness of `lbTrueDist α n` and
  `lbPredDist n` for `1 < α` and `2 ≤ n`.
- `jobQuantumPairs_lbPredDist`: exact Gittins quanta `[(0, 1), (1, (n : ℝ) ^ 2 - 1)]` of
  `lbPredDist n`.
- `gippCost_lbTrueDist_lbPredDist_ge`:
  `ENNReal.ofReal ((n : ℝ) ^ 3 / 6) ≤ gippCost μ_true μ_pred`.
- `gippCost_lbTrueDist_le`: `gippCost μ_true μ_true ≤ ENNReal.ofReal (5 * (n : ℝ) ^ 2)`.
- `gipp_not_robust` and `thm_lower`: headline `Ω(n)` competitive-ratio lower bound (`thm: lower`).

## Source correspondence

Corresponds to `arxiv-main.tex` (`arXiv:2504.10743v1`) and
`lower-arxiv.tex`:

- `\label{thm: lower}` (`arxiv-main.tex:235-239`): `gipp_not_robust`, `thm_lower`.
- `lower-arxiv.tex:15-27` (`α`-close two-point instances): `lbPredDist`, `lbTrueDist`,
  `alphaClose_lbTrueDist_lbPredDist`.
- `lower-arxiv.tex:29-35` (Gittins quanta of `lbPredDist n`): `jobQuantumPairs_lbPredDist`,
  `maxRank_lbPredDist_one_lt_zero`.
- `lower-arxiv.tex:37` (lower bound on `GIPP(I*, Ihat)`): `gippCost_lbTrueDist_lbPredDist_ge`.
- `lower-arxiv.tex:39-45` (upper bound on `OPT(I*)`): `gippCost_lbTrueDist_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set ENNReal

namespace Papers.arxiv_2504_10743

/-! ### Two-point lower-bound distributions (`lower-arxiv.tex:15-27`) -/

/-- Predicted two-point distribution `\hat{\mathcal{D}}_j(n)` giving mass `1 - 1/n` to `1` and
mass `1/n` to `n^2` (`lower-arxiv.tex:21-25`, independent of `α`). -/
@[expose]
def lbPredDist (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac 1 +
    ENNReal.ofReal (1 / (n : ℝ)) • Measure.dirac ((n : ℝ) ^ 2)

lemma lbPredDist_def (n : ℕ) :
    lbPredDist n = ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac 1 +
      ENNReal.ofReal (1 / (n : ℝ)) • Measure.dirac ((n : ℝ) ^ 2) := rfl

/-- True two-point distribution `\mathcal{D}^*_j(α, n)` giving mass `1 - 1/n` to
`1 + min ((α - 1) / 2) (1 / 2)` and mass `1/n` to `n^2` (`lower-arxiv.tex:17-20`). -/
@[expose]
def lbTrueDist (α : ℝ) (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac (1 + min ((α - 1) / 2) (1 / 2)) +
    ENNReal.ofReal (1 / (n : ℝ)) • Measure.dirac ((n : ℝ) ^ 2)

lemma lbTrueDist_def (α : ℝ) (n : ℕ) :
    lbTrueDist α n =
      ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac (1 + min ((α - 1) / 2) (1 / 2)) +
        ENNReal.ofReal (1 / (n : ℝ)) • Measure.dirac ((n : ℝ) ^ 2) := rfl

private def twoAtomDist (p a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b

private lemma lbPredDist_eq_twoAtomDist (n : ℕ) :
    lbPredDist n = twoAtomDist (1 / (n : ℝ)) 1 ((n : ℝ) ^ 2) := rfl

private lemma lbTrueDist_eq_twoAtomDist (α : ℝ) (n : ℕ) :
    lbTrueDist α n =
      twoAtomDist (1 / (n : ℝ)) (1 + min ((α - 1) / 2) (1 / 2)) ((n : ℝ) ^ 2) := rfl

private lemma isFiniteSupportNonnegDist_twoAtomDist {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 ≤ a) (hab : a < b) : IsFiniteSupportNonnegDist (twoAtomDist p a b) := by
  have hprob : IsProbabilityMeasure (twoAtomDist p a b) := by
    refine ⟨?_⟩
    have hadd : twoAtomDist p a b univ =
        ENNReal.ofReal (1 - p) * Measure.dirac a univ +
          ENNReal.ofReal p * Measure.dirac b univ := rfl
    rw [hadd, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (by linarith) hp0.le]
    norm_num
  have hnonneg : IsNonnegDist (twoAtomDist p a b) := by
    refine ⟨hprob, ?_⟩
    have hadd : twoAtomDist p a b (Iio 0) =
        ENNReal.ofReal (1 - p) * Measure.dirac a (Iio 0) +
          ENNReal.ofReal p * Measure.dirac b (Iio 0) := rfl
    rw [hadd, Measure.dirac_apply' _ measurableSet_Iio,
      Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (not_lt.mpr ha),
      Set.indicator_of_notMem (not_lt.mpr (ha.trans hab.le))]
    simp
  refine ⟨hnonneg, {a, b}, ?_⟩
  have hmeas : MeasurableSet (({a, b} : Finset ℝ) : Set ℝ)ᶜ := (Finset.measurableSet _).compl
  have hadd : twoAtomDist p a b (({a, b} : Finset ℝ) : Set ℝ)ᶜ =
      ENNReal.ofReal (1 - p) * Measure.dirac a (({a, b} : Finset ℝ) : Set ℝ)ᶜ +
        ENNReal.ofReal p * Measure.dirac b (({a, b} : Finset ℝ) : Set ℝ)ᶜ := rfl
  rw [hadd, Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas,
    Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp)]
  simp

private lemma twoAtomDist_singleton {p a b : ℝ} (hab : a < b) :
    twoAtomDist p a b {a} = ENNReal.ofReal (1 - p) ∧
      twoAtomDist p a b {b} = ENNReal.ofReal p := by
  have hadd : ∀ x : ℝ, twoAtomDist p a b {x} =
      ENNReal.ofReal (1 - p) * Measure.dirac a {x} +
        ENNReal.ofReal p * Measure.dirac b {x} := fun _ ↦ rfl
  constructor
  · rw [hadd a, Measure.dirac_apply' _ (measurableSet_singleton a),
      Measure.dirac_apply' _ (measurableSet_singleton a),
      Set.indicator_of_mem (Set.mem_singleton a),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hab.ne.symm)]
    simp
  · rw [hadd b, Measure.dirac_apply' _ (measurableSet_singleton b),
      Measure.dirac_apply' _ (measurableSet_singleton b),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hab.ne),
      Set.indicator_of_mem (Set.mem_singleton b)]
    simp

private lemma twoAtomDist_real_singleton {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hab : a < b) :
    (twoAtomDist p a b).real {a} = 1 - p ∧ (twoAtomDist p a b).real {b} = p := by
  obtain ⟨ha, hb⟩ := twoAtomDist_singleton (p := p) hab
  rw [measureReal_def, measureReal_def, ha, hb,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0.le]
  exact ⟨rfl, rfl⟩

private lemma atoms_twoAtomDist {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 ≤ a) (hab : a < b) : atoms (twoAtomDist p a b) = {a, b} := by
  have hfin := isFiniteSupportNonnegDist_twoAtomDist hp0 hp1 ha hab
  ext x
  rw [mem_atoms_iff hfin]
  have hadd : twoAtomDist p a b {x} =
      ENNReal.ofReal (1 - p) * Measure.dirac a {x} +
        ENNReal.ofReal p * Measure.dirac b {x} := rfl
  rw [hadd, Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hxa : x = a
  · subst hxa; simp [hab.ne, ENNReal.ofReal_pos, sub_pos.mpr hp1]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa, ENNReal.ofReal_pos, hp0]
    · have hxa' : a ≠ x := Ne.symm hxa
      have hxb' : b ≠ x := Ne.symm hxb
      simp [hxa, hxb, hxa', hxb']

private lemma maxSupport_twoAtomDist {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 ≤ a) (hab : a < b) : maxSupport (twoAtomDist p a b) = b := by
  have hfin := isFiniteSupportNonnegDist_twoAtomDist hp0 hp1 ha hab
  have hatoms := atoms_twoAtomDist hp0 hp1 ha hab
  have hmem : maxSupport (twoAtomDist p a b) ∈ ({a, b} : Finset ℝ) :=
    hatoms ▸ mem_atoms_maxSupport hfin
  have hle : b ≤ maxSupport (twoAtomDist p a b) :=
    le_maxSupport_of_mem_atoms hfin (hatoms ▸ by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with ha_eq | hb_eq
  · linarith
  · exact hb_eq

private lemma twoAtomDist_real_Ioi {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 ≤ a) (hab : a < b) (x : ℝ) :
    (twoAtomDist p a b).real (Ioi x) =
      (if x < a then 1 - p else 0) + (if x < b then p else 0) := by
  have hfin := isFiniteSupportNonnegDist_twoAtomDist hp0 hp1 ha hab
  have hatoms := atoms_twoAtomDist hp0 hp1 ha hab
  obtain ⟨ha_real, hb_real⟩ := twoAtomDist_real_singleton hp0 hp1 hab
  rw [measureReal_Ioi_eq_sum_atoms hfin x, hatoms, Finset.sum_filter,
    Finset.sum_insert (Finset.notMem_singleton.mpr hab.ne), Finset.sum_singleton,
    ha_real, hb_real]

private lemma one_div_nat_bounds {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < 1 / (n : ℝ) ∧ 1 / (n : ℝ) < 1 ∧ (1 : ℝ) < (n : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith), by nlinarith⟩

private lemma eps_bounds {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    let ε := min ((α - 1) / 2) (1 / 2)
    0 < ε ∧ ε ≤ 1 / 2 ∧ 1 + ε ≤ α ∧ 1 + ε < (n : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : min ((α - 1) / 2) (1 / 2) ≤ (α - 1) / 2 := min_le_left _ _
  have h2 : min ((α - 1) / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  exact ⟨lt_min (by linarith) (by norm_num), h2, by linarith, by nlinarith⟩

theorem isFiniteSupportNonnegDist_lbPredDist {n : ℕ} (hn : 2 ≤ n) :
    IsFiniteSupportNonnegDist (lbPredDist n) := by
  obtain ⟨hp0, hp1, hsq⟩ := one_div_nat_bounds hn
  exact isFiniteSupportNonnegDist_twoAtomDist hp0 hp1 zero_le_one hsq

theorem isFiniteSupportNonnegDist_lbTrueDist {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsFiniteSupportNonnegDist (lbTrueDist α n) := by
  obtain ⟨hp0, hp1, _⟩ := one_div_nat_bounds hn
  obtain ⟨hε0, _, _, hlt_sq⟩ := eps_bounds hα hn
  exact isFiniteSupportNonnegDist_twoAtomDist hp0 hp1 (by linarith) hlt_sq

theorem atoms_lbPredDist {n : ℕ} (hn : 2 ≤ n) : atoms (lbPredDist n) = {1, (n : ℝ) ^ 2} := by
  obtain ⟨hp0, hp1, hsq⟩ := one_div_nat_bounds hn
  exact atoms_twoAtomDist hp0 hp1 zero_le_one hsq

theorem maxSupport_lbPredDist {n : ℕ} (hn : 2 ≤ n) :
    maxSupport (lbPredDist n) = (n : ℝ) ^ 2 := by
  obtain ⟨hp0, hp1, hsq⟩ := one_div_nat_bounds hn
  exact maxSupport_twoAtomDist hp0 hp1 zero_le_one hsq

theorem atoms_lbTrueDist {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    atoms (lbTrueDist α n) = {1 + min ((α - 1) / 2) (1 / 2), (n : ℝ) ^ 2} := by
  obtain ⟨hp0, hp1, _⟩ := one_div_nat_bounds hn
  obtain ⟨hε0, _, _, hlt_sq⟩ := eps_bounds hα hn
  exact atoms_twoAtomDist hp0 hp1 (by linarith) hlt_sq

theorem maxSupport_lbTrueDist {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    maxSupport (lbTrueDist α n) = (n : ℝ) ^ 2 := by
  obtain ⟨hp0, hp1, _⟩ := one_div_nat_bounds hn
  obtain ⟨hε0, _, _, hlt_sq⟩ := eps_bounds hα hn
  exact maxSupport_twoAtomDist hp0 hp1 (by linarith) hlt_sq

/-! ### Alpha-closeness of `lbTrueDist α n` and `lbPredDist n` (`lower-arxiv.tex:26-27`) -/

/-- For `1 < α` and `2 ≤ n`, `lbTrueDist α n` and `lbPredDist n` are `α`-close
(`lower-arxiv.tex:26-27`). -/
theorem alphaClose_lbTrueDist_lbPredDist {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    AlphaClose α (lbTrueDist α n) (lbPredDist n) := by
  obtain ⟨hp0, hp1, hsq⟩ := one_div_nat_bounds hn
  obtain ⟨hε0, _, hle_alpha, hlt_sq⟩ := eps_bounds hα hn
  let ε : ℝ := min ((α - 1) / 2) (1 / 2)
  let β : ℝ := 1 + ε
  have hβ1 : 1 ≤ β := by dsimp [β, ε]; linarith
  have hβ_pos : 0 < β := by linarith
  have : IsProbabilityMeasure (lbTrueDist α n) :=
    (isFiniteSupportNonnegDist_lbTrueDist hα hn).isProbabilityMeasure
  have hβ_close : AlphaClose β (lbTrueDist α n) (lbPredDist n) := by
    refine ⟨hβ1, fun x hx ↦ ⟨?_, ?_⟩⟩
    · have htail_le : (lbTrueDist α n).real (Ioi (β * x)) ≤ (lbPredDist n).real (Ioi x) := by
        rw [lbTrueDist_eq_twoAtomDist, twoAtomDist_real_Ioi hp0 hp1 (by linarith) hlt_sq,
          lbPredDist_eq_twoAtomDist, twoAtomDist_real_Ioi hp0 hp1 zero_le_one hsq]
        change (if β * x < β then 1 - 1 / (n : ℝ) else 0) +
            (if β * x < (n : ℝ) ^ 2 then 1 / (n : ℝ) else 0) ≤
          (if x < 1 then 1 - 1 / (n : ℝ) else 0) +
            (if x < (n : ℝ) ^ 2 then 1 / (n : ℝ) else 0)
        by_cases hx1 : x < 1
        · have hxβ : β * x < β := mul_lt_of_lt_one_right hβ_pos hx1
          have hxsq : x < (n : ℝ) ^ 2 := hx1.trans hsq
          simp only [hx1, hxβ, hxsq, ↓reduceIte]
          split_ifs <;> linarith
        · push Not at hx1
          have hxβ : ¬ β * x < β := not_lt.mpr (le_mul_of_one_le_right hβ_pos.le hx1)
          simp only [not_lt.mpr hx1, hxβ, ↓reduceIte, zero_add]
          by_cases hxsq : x < (n : ℝ) ^ 2
          · simp only [hxsq, ↓reduceIte]; split_ifs <;> linarith
          · push Not at hxsq
            have hβxsq : ¬ β * x < (n : ℝ) ^ 2 :=
              not_lt.mpr (hxsq.trans (le_mul_of_one_le_left (by positivity) hβ1))
            simp [not_lt.mpr hxsq, hβxsq]
      calc
        (1 / β) * (lbTrueDist α n).real (Ioi (β * x))
            ≤ 1 * (lbTrueDist α n).real (Ioi (β * x)) := by
              gcongr; exact div_le_one_of_le₀ hβ1 hβ_pos.le
        _ = (lbTrueDist α n).real (Ioi (β * x)) := one_mul _
        _ ≤ (lbPredDist n).real (Ioi x) := htail_le
    · have hpred_le_true : (lbPredDist n).real (Ioi x) ≤ (lbTrueDist α n).real (Ioi x) := by
        rw [lbPredDist_eq_twoAtomDist, twoAtomDist_real_Ioi hp0 hp1 zero_le_one hsq,
          lbTrueDist_eq_twoAtomDist, twoAtomDist_real_Ioi hp0 hp1 (by linarith) hlt_sq]
        change (if x < 1 then 1 - 1 / (n : ℝ) else 0) +
            (if x < (n : ℝ) ^ 2 then 1 / (n : ℝ) else 0) ≤
          (if x < β then 1 - 1 / (n : ℝ) else 0) +
            (if x < (n : ℝ) ^ 2 then 1 / (n : ℝ) else 0)
        by_cases hx1 : x < 1
        · simp [hx1, lt_of_lt_of_le hx1 hβ1]
        · simp only [hx1, ↓reduceIte, zero_add]; split_ifs <;> linarith
      have hanti : (lbTrueDist α n).real (Ioi x) ≤ (lbTrueDist α n).real (Ioi (x / β)) :=
        measureReal_Ioi_anti (lbTrueDist α n) (div_le_self hx hβ1)
      calc
        (lbPredDist n).real (Ioi x)
            ≤ (lbTrueDist α n).real (Ioi (x / β)) := hpred_le_true.trans hanti
        _ = 1 * (lbTrueDist α n).real (Ioi (x / β)) := (one_mul _).symm
        _ ≤ β * (lbTrueDist α n).real (Ioi (x / β)) := by gcongr
  exact alphaClose_mono hβ_close hle_alpha

theorem alphaCloseFamily_lbTrueDist_lbPredDist {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    AlphaCloseFamily α (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbPredDist n) :=
  fun _ ↦ alphaClose_lbTrueDist_lbPredDist hα hn

/-! ### Exact Gittins quanta and order for `lbPredDist n` (`lower-arxiv.tex:29-35`) -/

private lemma lbPredDist_real_atoms {n : ℕ} (hn : 2 ≤ n) :
    (lbPredDist n).real {1} = 1 - 1 / (n : ℝ) ∧
      (lbPredDist n).real {(n : ℝ) ^ 2} = 1 / (n : ℝ) := by
  obtain ⟨hp0, hp1, hsq⟩ := one_div_nat_bounds hn
  exact twoAtomDist_real_singleton hp0 hp1 hsq

theorem rank_lbPredDist_one_zero {n : ℕ} (hn : 2 ≤ n) :
    rank (lbPredDist n) 1 0 = 1 - 1 / (n : ℝ) := by
  have hfin := isFiniteSupportNonnegDist_lbPredDist hn
  have hsq := (one_div_nat_bounds hn).2.2
  have hatoms := atoms_lbPredDist hn
  obtain ⟨h1_real, hsq_real⟩ := lbPredDist_real_atoms hn
  have hIoc : (lbPredDist n).real (Ioc 0 (0 + 1)) = 1 - 1 / (n : ℝ) := by
    rw [measureReal_Ioc_eq_sum_atoms hfin, hatoms, Finset.sum_filter,
      Finset.sum_insert (Finset.notMem_singleton.mpr hsq.ne), Finset.sum_singleton,
      h1_real, hsq_real]
    have h1 : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 0 + 1 := ⟨zero_lt_one, by norm_num⟩
    have h2 : ¬ ((0 : ℝ) < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ 0 + 1) := fun h ↦ by linarith [h.2]
    rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd h1 hn'),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), add_zero]
  have hwg : workGain (lbPredDist n) 1 0 = 1 := by
    rw [workGain_eq_sum_atoms hfin, hatoms, Finset.sum_filter,
      Finset.sum_insert (Finset.notMem_singleton.mpr hsq.ne), Finset.sum_singleton,
      h1_real, hsq_real]
    have h1 : (1 : ℝ) > 0 := zero_lt_one
    have h2 : (n : ℝ) ^ 2 > 0 := by linarith
    rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd h1 hn'),
      ite_eq_left_iff.mpr (fun hn' ↦ absurd h2 hn')]
    simp only [sub_zero, min_self, min_eq_right hsq.le]
    ring
  rw [rank_eq_workGain_ratio hfin, hIoc, hwg, div_one]

theorem rank_lbPredDist_sq_zero {n : ℕ} (hn : 2 ≤ n) :
    rank (lbPredDist n) ((n : ℝ) ^ 2) 0 = 1 / (1 - 1 / (n : ℝ) + (n : ℝ)) := by
  have hfin := isFiniteSupportNonnegDist_lbPredDist hn
  have hsq := (one_div_nat_bounds hn).2.2
  have hatoms := atoms_lbPredDist hn
  obtain ⟨h1_real, hsq_real⟩ := lbPredDist_real_atoms hn
  have hIoc : (lbPredDist n).real (Ioc 0 (0 + (n : ℝ) ^ 2)) = 1 := by
    rw [measureReal_Ioc_eq_sum_atoms hfin, hatoms, Finset.sum_filter,
      Finset.sum_insert (Finset.notMem_singleton.mpr hsq.ne), Finset.sum_singleton,
      h1_real, hsq_real]
    have h1 : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 0 + (n : ℝ) ^ 2 := ⟨zero_lt_one, by linarith⟩
    have h2 : (0 : ℝ) < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ 0 + (n : ℝ) ^ 2 := ⟨by linarith, by linarith⟩
    rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd h1 hn'),
      ite_eq_left_iff.mpr (fun hn' ↦ absurd h2 hn')]
    ring
  have hwg : workGain (lbPredDist n) ((n : ℝ) ^ 2) 0 = 1 - 1 / (n : ℝ) + (n : ℝ) := by
    rw [workGain_eq_sum_atoms hfin, hatoms, Finset.sum_filter,
      Finset.sum_insert (Finset.notMem_singleton.mpr hsq.ne), Finset.sum_singleton,
      h1_real, hsq_real]
    have h1 : (1 : ℝ) > 0 := zero_lt_one
    have h2 : (n : ℝ) ^ 2 > 0 := by linarith
    rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd h1 hn'),
      ite_eq_left_iff.mpr (fun hn' ↦ absurd h2 hn')]
    simp only [sub_zero, min_self, min_eq_left hsq.le]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  rw [rank_eq_workGain_ratio hfin, hIoc, hwg]

private lemma rank_lbPredDist_sq_one {n : ℕ} (hn : 2 ≤ n) :
    rank (lbPredDist n) ((n : ℝ) ^ 2 - 1) 1 = 1 / ((n : ℝ) ^ 2 - 1) := by
  have hfin := isFiniteSupportNonnegDist_lbPredDist hn
  have hsq := (one_div_nat_bounds hn).2.2
  have hatoms := atoms_lbPredDist hn
  obtain ⟨h1_real, hsq_real⟩ := lbPredDist_real_atoms hn
  have hIoc : (lbPredDist n).real (Ioc 1 (1 + ((n : ℝ) ^ 2 - 1))) = 1 / (n : ℝ) := by
    rw [measureReal_Ioc_eq_sum_atoms hfin, hatoms, Finset.sum_filter,
      Finset.sum_insert (Finset.notMem_singleton.mpr hsq.ne), Finset.sum_singleton,
      h1_real, hsq_real]
    have h1 : ¬ ((1 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 + ((n : ℝ) ^ 2 - 1)) := fun h ↦ lt_irrefl 1 h.1
    have h2 : (1 : ℝ) < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ 1 + ((n : ℝ) ^ 2 - 1) := ⟨hsq, by linarith⟩
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
      ite_eq_left_iff.mpr (fun hn' ↦ absurd h2 hn'), zero_add]
  have hwg : workGain (lbPredDist n) ((n : ℝ) ^ 2 - 1) 1 = (1 / (n : ℝ)) * ((n : ℝ) ^ 2 - 1) := by
    rw [workGain_eq_sum_atoms hfin, hatoms, Finset.sum_filter,
      Finset.sum_insert (Finset.notMem_singleton.mpr hsq.ne), Finset.sum_singleton,
      h1_real, hsq_real]
    have h1 : ¬ ((1 : ℝ) > 1) := lt_irrefl 1
    have h2 : (n : ℝ) ^ 2 > 1 := hsq
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
      ite_eq_left_iff.mpr (fun hn' ↦ absurd h2 hn'), zero_add, min_self]
  rw [rank_eq_workGain_ratio hfin, hIoc, hwg]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hsub_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := by linarith
  field_simp [hn_ne, hsub_ne]

theorem rank_lbPredDist_sq_lt_one {n : ℕ} (hn : 2 ≤ n) :
    rank (lbPredDist n) ((n : ℝ) ^ 2) 0 < rank (lbPredDist n) 1 0 := by
  rw [rank_lbPredDist_sq_zero hn, rank_lbPredDist_one_zero hn]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hleft_ge : (1 : ℝ) / 2 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  exact (one_div_lt_one_div_of_lt (by norm_num) (by linarith)).trans_le hleft_ge

theorem jobQuantumPairs_lbPredDist {n : ℕ} (hn : 2 ≤ n) :
    jobQuantumPairs (lbPredDist n) = [(0, 1), (1, (n : ℝ) ^ 2 - 1)] := by
  have hfin := isFiniteSupportNonnegDist_lbPredDist hn
  have hatoms := atoms_lbPredDist hn
  have hmax := maxSupport_lbPredDist hn
  have hsq := (one_div_nat_bounds hn).2.2
  obtain ⟨hprops, hsum⟩ := jobQuantumPairs_support_and_complete hfin
  rw [hmax] at hsum
  cases hL : jobQuantumPairs (lbPredDist n) with
  | nil =>
    rw [hL] at hsum
    simp only [List.map_nil, List.sum_nil] at hsum
    linarith
  | cons yq0 L1 =>
    have hyq0_mem : yq0 ∈ jobQuantumPairs (lbPredDist n) := by simp [hL]
    have hyq0_start : yq0.1 = 0 := by
      have h0 := jobQuantumPairs_start_eq_sum hfin 0 (by simp [hL])
      simpa [hL] using h0
    obtain ⟨_, hyq0_atom, hyq0_max, _⟩ := hprops yq0 hyq0_mem
    rw [hyq0_start, zero_add, hatoms] at hyq0_atom
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyq0_atom
    have hyq0_len : yq0.2 = 1 := by
      rcases hyq0_atom with h1 | h2
      · exact h1
      · have hle := hyq0_max 1 zero_le_one
        rw [hyq0_start, h2] at hle
        exact absurd hle (not_le_of_gt (rank_lbPredDist_sq_lt_one hn))
    have hyq0_eq : yq0 = (0, 1) := Prod.ext hyq0_start hyq0_len
    rw [hL, hyq0_eq] at hsum
    rw [hyq0_eq] at hL
    cases hL1 : L1 with
    | nil =>
      rw [hL1] at hsum
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      linarith
    | cons yq1 L2 =>
      rw [hL1] at hL hsum
      have hyq1_mem : yq1 ∈ jobQuantumPairs (lbPredDist n) := by simp [hL]
      have hyq1_start : yq1.1 = 1 := by
        have h1 := jobQuantumPairs_start_eq_sum hfin 1 (by simp [hL])
        simpa [hL] using h1
      obtain ⟨_, hyq1_atom, _, _⟩ := hprops yq1 hyq1_mem
      rw [hyq1_start, hatoms] at hyq1_atom
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyq1_atom
      have hyq1_len : yq1.2 = (n : ℝ) ^ 2 - 1 := by rcases hyq1_atom with h1 | h2 <;> linarith
      have hyq1_eq : yq1 = (1, (n : ℝ) ^ 2 - 1) := Prod.ext hyq1_start hyq1_len
      rw [hyq1_eq] at hL hsum
      have hL2_sum : (L2.map Prod.snd).sum = 0 := by
        simp only [List.map_cons, List.sum_cons] at hsum
        linarith
      cases hL2 : L2 with
      | nil => rw [hyq0_eq, hyq1_eq]
      | cons yq2 L3 =>
        rw [hL2] at hL hL2_sum
        have hyq2_pos : 0 < yq2.2 := (hprops yq2 (by simp [hL])).1
        have hL3_nonneg : 0 ≤ (L3.map Prod.snd).sum := List.sum_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨yq, hyq, rfl⟩
          exact (hprops yq (by simp [hL, hyq])).1.le
        simp only [List.map_cons, List.sum_cons] at hL2_sum
        linarith

theorem maxRank_lbPredDist_one_lt_zero {n : ℕ} (hn : 2 ≤ n) :
    maxRank (lbPredDist n) 1 < maxRank (lbPredDist n) 0 := by
  have hfin := isFiniteSupportNonnegDist_lbPredDist hn
  have hpairs := jobQuantumPairs_lbPredDist hn
  obtain ⟨hprops, _⟩ := jobQuantumPairs_support_and_complete hfin
  have hr0 : rank (lbPredDist n) 1 0 = maxRank (lbPredDist n) 0 :=
    (hprops (0, 1) (by simp [hpairs])).2.2.2
  have hr1 : rank (lbPredDist n) ((n : ℝ) ^ 2 - 1) 1 = maxRank (lbPredDist n) 1 :=
    (hprops (1, (n : ℝ) ^ 2 - 1) (by simp [hpairs])).2.2.2
  rw [← hr0, ← hr1, rank_lbPredDist_one_zero hn, rank_lbPredDist_sq_one hn]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hleft_ge : (1 : ℝ) / 2 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  exact (one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)).trans_le hleft_ge

/-! ### Structure of `gippOrder` and `gippQuanta` on `fun _ : Fin n ↦ lbPredDist n` -/

private lemma gippOrder_lbPredDist_split {n : ℕ} (hn : 2 ≤ n) :
    let μ_pred : Fin n → Measure ℝ := fun _ ↦ lbPredDist n
    let L₁ := (gippOrder μ_pred).take n
    let L₂ := (gippOrder μ_pred).drop n
    gippOrder μ_pred = L₁ ++ L₂ ∧
      L₁.length = n ∧ L₂.length = n ∧
      (∀ iq ∈ L₁, iq.idx = 0 ∧ iq.len = 1) ∧
      (∀ iq ∈ L₂, iq.idx = 1 ∧ iq.len = (n : ℝ) ^ 2 - 1) ∧
      (L₁.map (·.job)).Perm (List.finRange n) ∧
      (L₂.map (·.job)).Perm (List.finRange n) := by
  have hfin : ∀ j : Fin n, IsFiniteSupportNonnegDist (lbPredDist n) :=
    fun _ ↦ isFiniteSupportNonnegDist_lbPredDist hn
  have hpairs := jobQuantumPairs_lbPredDist hn
  have hrank_lt := maxRank_lbPredDist_one_lt_zero hn
  let μ_pred : Fin n → Measure ℝ := fun _ ↦ lbPredDist n
  let q0 : Fin n → IndexedQuantum (Fin n) :=
    fun j ↦ { job := j, idx := 0, start := 0, len := 1, qRank := maxRank (lbPredDist n) 0 }
  let q1 : Fin n → IndexedQuantum (Fin n) :=
    fun j ↦
      { job := j, idx := 1, start := 1, len := (n : ℝ) ^ 2 - 1,
        qRank := maxRank (lbPredDist n) 1 }
  have hjobQuanta : ∀ j : Fin n, jobIndexedQuanta μ_pred j = [q0 j, q1 j] := fun j ↦ by
    rw [jobIndexedQuanta_def]
    change (jobQuantumPairs (lbPredDist n)).mapIdx _ = _
    rw [hpairs]
    simp [q0, q1, μ_pred]
  let finList : List (Fin n) := (List.finRange (Fintype.card (Fin n))).map
    (Fintype.equivFin (Fin n)).symm
  have hfinList_nd : finList.Nodup :=
    (List.nodup_finRange _).map (Fintype.equivFin (Fin n)).symm.injective
  have hfinList_perm : finList.Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup hfinList_nd (List.nodup_finRange n)).mpr fun j ↦ ?_
    simp only [finList, List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨Fintype.equivFin (Fin n) j, by simp⟩
  have hfinList_len : finList.length = n := by
    rw [hfinList_perm.length_eq, List.length_finRange]
  have hperm_raw : (gippOrder μ_pred).Perm (finList.flatMap fun j ↦ [q0 j, q1 j]) := by
    refine (gippOrder_perm_raw μ_pred).trans (List.Perm.of_eq ?_)
    congr 1
    exact funext hjobQuanta
  have hmem_cases : ∀ iq ∈ gippOrder μ_pred, iq = q0 iq.job ∨ iq = q1 iq.job := by
    intro iq hiq
    have hm := (mem_gippOrder_iff μ_pred iq).mp hiq
    rw [hjobQuanta iq.job] at hm
    simpa using hm
  have hlen_all : (gippOrder μ_pred).length = 2 * n := by
    rw [hperm_raw.length_eq]
    have hflat_len : ∀ L : List (Fin n),
        (L.flatMap fun j ↦ [q0 j, q1 j]).length = 2 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih => simp [ih]; omega
    rw [hflat_len, hfinList_len]
  have hcount_flat : ∀ (L : List (Fin n)) (k : ℕ), k = 0 ∨ k = 1 →
      (L.flatMap fun j ↦ [q0 j, q1 j]).countP (fun iq ↦ decide (iq.idx = k)) = L.length := by
    intro L k hk
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_nil,
        List.length_cons, ih]
      rcases hk with rfl | rfl <;> (simp [q0, q1]; omega)
  have hcount0 : (gippOrder μ_pred).countP (fun iq ↦ decide (iq.idx = 0)) = n := by
    rw [hperm_raw.countP_eq, hcount_flat finList 0 (Or.inl rfl), hfinList_len]
  have hcount1 : (gippOrder μ_pred).countP (fun iq ↦ decide (iq.idx = 1)) = n := by
    rw [hperm_raw.countP_eq, hcount_flat finList 1 (Or.inr rfl), hfinList_len]
  let L₁ := (gippOrder μ_pred).take n
  let L₂ := (gippOrder μ_pred).drop n
  have hsplit : gippOrder μ_pred = L₁ ++ L₂ := (List.take_append_drop n (gippOrder μ_pred)).symm
  have hL1_len : L₁.length = n := by simp [L₁, hlen_all]; omega
  have hL2_len : L₂.length = n := by simp [L₂, hlen_all]; omega
  have hpw := List.pairwise_iff_getElem.mp (gippOrder_sorted hfin)
  have hL1_idx0 : ∀ iq ∈ L₁, iq.idx = 0 := by
    intro iq hiq
    rcases hmem_cases iq ((List.take_sublist _ _).subset hiq) with hq0 | hq1
    · rw [hq0]
    · exfalso
      rw [List.mem_iff_getElem] at hiq
      rcases hiq with ⟨i, hi_len, hi_eq⟩
      have hi_n : i < n := hL1_len ▸ hi_len
      have hi_all : i < (gippOrder μ_pred).length := by omega
      have hget_i : (gippOrder μ_pred)[i]'hi_all = iq := by
        simpa [L₁, List.getElem_take] using hi_eq
      have hL2_all1 : ∀ b ∈ L₂, b.idx = 1 := by
        intro b hb
        rcases hmem_cases b ((List.drop_sublist _ _).subset hb) with hb0 | hb1
        · exfalso
          rw [List.mem_iff_getElem] at hb
          rcases hb with ⟨k, hk_len, hk_eq⟩
          have hk_n : k < n := hL2_len ▸ hk_len
          have hk_all : n + k < (gippOrder μ_pred).length := by omega
          have hget_k : (gippOrder μ_pred)[n + k]'hk_all = b := by
            simpa [L₂, List.getElem_drop] using hk_eq
          have hord := (hpw i (n + k) hi_all hk_all (by omega)).1
          rw [hget_i, hget_k, hq1, hb0] at hord
          dsimp [q0, q1] at hord
          linarith
        · rw [hb1]
      have hc2 : L₂.countP (fun x ↦ decide (x.idx = 1)) = n := by
        rw [List.countP_eq_length.mpr (fun x hx ↦ decide_eq_true (hL2_all1 x hx)), hL2_len]
      have hc1 : 1 ≤ L₁.countP (fun x ↦ decide (x.idx = 1)) := Nat.succ_le_of_lt <|
        List.countP_pos_iff.mpr ⟨iq, List.mem_iff_getElem.mpr ⟨i, hi_len, hi_eq⟩,
          decide_eq_true (by rw [hq1])⟩
      have htot : (gippOrder μ_pred).countP (fun x ↦ decide (x.idx = 1)) =
          L₁.countP (fun x ↦ decide (x.idx = 1)) +
            L₂.countP (fun x ↦ decide (x.idx = 1)) := by
        conv_lhs => rw [hsplit, List.countP_append]
      omega
  have hL2_idx1 : ∀ iq ∈ L₂, iq.idx = 1 := by
    have hc1 : L₁.countP (fun x ↦ decide (x.idx = 0)) = n := by
      rw [List.countP_eq_length.mpr (fun x hx ↦ decide_eq_true (hL1_idx0 x hx)), hL1_len]
    have hc2_0 : L₂.countP (fun x ↦ decide (x.idx = 0)) = 0 := by
      have htot : (gippOrder μ_pred).countP (fun x ↦ decide (x.idx = 0)) =
          L₁.countP (fun x ↦ decide (x.idx = 0)) +
            L₂.countP (fun x ↦ decide (x.idx = 0)) := by
        conv_lhs => rw [hsplit, List.countP_append]
      omega
    intro iq hiq
    have hne : iq.idx ≠ 0 := by
      simpa using List.countP_eq_zero.mp hc2_0 iq hiq
    rcases hmem_cases iq ((List.drop_sublist _ _).subset hiq) with h0 | h1
    · exact absurd (by rw [h0]) hne
    · rw [h1]
  have hL1_props : ∀ iq ∈ L₁, iq.idx = 0 ∧ iq.len = 1 := by
    intro iq hiq
    have hidx := hL1_idx0 iq hiq
    rcases hmem_cases iq ((List.take_sublist _ _).subset hiq) with h0 | h1
    · exact ⟨hidx, by rw [h0]⟩
    · exfalso; rw [h1] at hidx; exact one_ne_zero hidx
  have hL2_props : ∀ iq ∈ L₂, iq.idx = 1 ∧ iq.len = (n : ℝ) ^ 2 - 1 := by
    intro iq hiq
    have hidx := hL2_idx1 iq hiq
    rcases hmem_cases iq ((List.drop_sublist _ _).subset hiq) with h0 | h1
    · exfalso; rw [h0] at hidx; exact zero_ne_one hidx
    · exact ⟨hidx, by rw [h1]⟩
  have hfilt0 : (gippOrder μ_pred).filter (fun iq ↦ decide (iq.idx = 0)) = L₁ := by
    conv_lhs => rw [hsplit, List.filter_append]
    rw [List.filter_eq_self.mpr (fun iq hiq ↦ decide_eq_true (hL1_idx0 iq hiq)),
      List.filter_eq_nil_iff.mpr (fun iq hiq ↦ by simp [hL2_idx1 iq hiq]), List.append_nil]
  have hfilt1 : (gippOrder μ_pred).filter (fun iq ↦ decide (iq.idx = 1)) = L₂ := by
    conv_lhs => rw [hsplit, List.filter_append]
    rw [List.filter_eq_nil_iff.mpr (fun iq hiq ↦ by simp [hL1_idx0 iq hiq]),
      List.filter_eq_self.mpr (fun iq hiq ↦ decide_eq_true (hL2_idx1 iq hiq)), List.nil_append]
  have hraw_filt0 :
      (finList.flatMap fun j ↦ [q0 j, q1 j]).filter (fun iq ↦ decide (iq.idx = 0)) =
        finList.map q0 := by
    induction finList with | nil => simp | cons a as ih => simp [q0, q1, ih]
  have hraw_filt1 :
      (finList.flatMap fun j ↦ [q0 j, q1 j]).filter (fun iq ↦ decide (iq.idx = 1)) =
        finList.map q1 := by
    induction finList with | nil => simp | cons a as ih => simp [q0, q1, ih]
  have hL1_perm : (L₁.map (·.job)).Perm (List.finRange n) := by
    have hpf := (hperm_raw.filter (fun iq ↦ decide (iq.idx = 0)))
    rw [hfilt0, hraw_filt0] at hpf
    have hmj := hpf.map (·.job)
    have hmap_q0 : (finList.map q0).map (·.job) = finList := by
      rw [List.map_map]; exact List.map_id' _
    rw [hmap_q0] at hmj
    exact hmj.trans hfinList_perm
  have hL2_perm : (L₂.map (·.job)).Perm (List.finRange n) := by
    have hpf := (hperm_raw.filter (fun iq ↦ decide (iq.idx = 1)))
    rw [hfilt1, hraw_filt1] at hpf
    have hmj := hpf.map (·.job)
    have hmap_q1 : (finList.map q1).map (·.job) = finList := by
      rw [List.map_map]; exact List.map_id' _
    rw [hmap_q1] at hmj
    exact hmj.trans hfinList_perm
  exact ⟨hsplit, hL1_len, hL2_len, hL1_props, hL2_props, hL1_perm, hL2_perm⟩

/-! ### Phase-wise execution lemmas for `quantumRunTimeAux` -/

private lemma quantumRunTimeAux_eq_dec {J : Type*} (d₁ d₂ : DecidableEq J)
    (y : J → ℝ) (L : List (Quantum J)) (P : J → ℝ) (j : J) :
    @quantumRunTimeAux J d₁ y L P j = @quantumRunTimeAux J d₂ y L P j := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

private lemma quantumRunTimeAux_phase1 {J : Type*} [DecidableEq J] (c : ℝ) (hc : 0 ≤ c)
    (R T : List (Quantum J)) (y P : J → ℝ) (k : J)
    (hnd : (R.map (·.job)).Nodup)
    (hlen : ∀ q ∈ R, q.len = c)
    (hy_R : ∀ q ∈ R, y q.job = 0)
    (hP_R : ∀ q ∈ R, c ≤ P q.job)
    (hyk : y k ≤ c) (hPk : c < P k) :
    quantumRunTimeAux y (R ++ T) P k =
      (R.length : ℝ) * c +
        quantumRunTimeAux (fun j ↦ if j ∈ R.map (·.job) then c else y j) T P k := by
  induction R generalizing y with
  | nil => simp
  | cons q rs ih =>
    simp only [List.cons_append, quantumRunTimeAux_cons, List.length_cons, Nat.cast_succ]
    have hnot : ¬ (P k ≤ y k) := not_le.mpr (lt_of_le_of_lt hyk hPk)
    simp only [hnot, ↓reduceIte]
    have hq_mem : q ∈ q :: rs := List.mem_cons_self ..
    have hq_len : q.len = c := hlen q hq_mem
    have hyq : y q.job = 0 := hy_R q hq_mem
    have hPq : c ≤ P q.job := hP_R q hq_mem
    have havail : max 0 (min (P q.job - y q.job) (max 0 q.len)) = c := by
      rw [hyq, sub_zero, hq_len, max_eq_right hc, min_eq_right hPq, max_eq_right hc]
    rw [havail]
    set y' := Function.update y q.job (y q.job + c)
    have hnd_rs : (rs.map (·.job)).Nodup := (List.nodup_cons.mp (List.map_cons .. ▸ hnd)).2
    have hnot_q : q.job ∉ rs.map (·.job) := (List.nodup_cons.mp (List.map_cons .. ▸ hnd)).1
    have hy'_rs : ∀ q' ∈ rs, y' q'.job = 0 := fun q' hq' ↦ by
      have hne : q'.job ≠ q.job := fun h ↦ hnot_q (h ▸ List.mem_map_of_mem hq')
      dsimp [y']; rw [Function.update_of_ne hne]; exact hy_R q' (List.mem_cons_of_mem _ hq')
    have hy'k : y' k ≤ c := by
      by_cases hkq : k = q.job
      · subst hkq; simp [y', hyq]
      · dsimp [y']; rw [Function.update_of_ne hkq]; exact hyk
    rw [ih y' hnd_rs (fun q' hq' ↦ hlen q' (List.mem_cons_of_mem _ hq')) hy'_rs
      (fun q' hq' ↦ hP_R q' (List.mem_cons_of_mem _ hq')) hy'k]
    have hy'_eq : (fun j ↦ if j ∈ rs.map (·.job) then c else y' j) =
        fun j ↦ if j ∈ (q :: rs).map (·.job) then c else y j := by
      ext j
      by_cases hqj : j = q.job
      · subst hqj; simp [hnot_q, y', hyq]
      · simp only [List.map_cons, List.mem_cons, hqj, false_or, y', Function.update_of_ne hqj]
    rw [hy'_eq]
    ring

private lemma quantumRunTimeAux_phase2_ge {n : ℕ} (hn : 2 ≤ n)
    (R T : List (Quantum (Fin n))) (y P : Fin n → ℝ) (k : Fin n)
    (hnd : (R.map (·.job)).Nodup)
    (hk_not : k ∉ R.map (·.job))
    (hlen : ∀ q ∈ R, q.len = (n : ℝ) ^ 2 - 1)
    (hy_R : ∀ q ∈ R, y q.job = 1)
    (hyk : y k = 1) (hPk : 1 < P k)
    (hlong : ∃ q ∈ R, P q.job = (n : ℝ) ^ 2) :
    (n : ℝ) ^ 2 - 1 ≤ quantumRunTimeAux y (R ++ T) P k := by
  induction R generalizing y with
  | nil => rcases hlong with ⟨_, hmem, _⟩; simp at hmem
  | cons q rs ih =>
    simp only [List.cons_append, quantumRunTimeAux_cons]
    have hnot : ¬ (P k ≤ y k) := not_le.mpr (by linarith)
    simp only [hnot, ↓reduceIte]
    have hq_mem : q ∈ q :: rs := List.mem_cons_self ..
    have hq_len : q.len = (n : ℝ) ^ 2 - 1 := hlen q hq_mem
    have hyq : y q.job = 1 := hy_R q hq_mem
    have hsq := (one_div_nat_bounds hn).2.2
    have hsq1 : 0 ≤ (n : ℝ) ^ 2 - 1 := by linarith
    set avail := max 0 (min (P q.job - y q.job) (max 0 q.len))
    set y' := Function.update y q.job (y q.job + avail)
    have hnd_rs : (rs.map (·.job)).Nodup := (List.nodup_cons.mp (List.map_cons .. ▸ hnd)).2
    have hnot_q : q.job ∉ rs.map (·.job) := (List.nodup_cons.mp (List.map_cons .. ▸ hnd)).1
    have hk_rs : k ∉ rs.map (·.job) := fun hk ↦ hk_not (by simp [hk])
    have hk_ne : k ≠ q.job := fun hk ↦ hk_not (by simp [hk])
    by_cases hPq : P q.job = (n : ℝ) ^ 2
    · have havail : avail = (n : ℝ) ^ 2 - 1 := by
        dsimp [avail]; rw [hyq, hPq, hq_len, max_eq_right hsq1, min_self, max_eq_right hsq1]
      rw [havail]
      linarith [quantumRunTimeAux_nonneg y' (rs ++ T) P k]
    · have hlong_rs : ∃ q' ∈ rs, P q'.job = (n : ℝ) ^ 2 := by
        rcases hlong with ⟨q', hq', hPq'⟩
        rcases List.mem_cons.mp hq' with rfl | hq'_rs
        · exact absurd hPq' hPq
        · exact ⟨q', hq'_rs, hPq'⟩
      have hy'_rs : ∀ q' ∈ rs, y' q'.job = 1 := fun q' hq' ↦ by
        have hne : q'.job ≠ q.job := fun h ↦ hnot_q (h ▸ List.mem_map_of_mem hq')
        dsimp [y']; rw [Function.update_of_ne hne]; exact hy_R q' (List.mem_cons_of_mem _ hq')
      have hy'k : y' k = 1 := by dsimp [y']; rw [Function.update_of_ne hk_ne]; exact hyk
      have hih := ih y' hnd_rs hk_rs (fun q' hq' ↦ hlen q' (List.mem_cons_of_mem _ hq'))
        hy'_rs hy'k hlong_rs
      linarith [le_max_left (0 : ℝ) (min (P q.job - y q.job) (max 0 q.len))]

/-! ### Lower bound on `gippCost μ_true μ_pred` (`lower-arxiv.tex:37`) -/

private lemma bernoulli_prob_ge_third {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / 3 ≤ 1 - (1 - 1 / (n : ℝ)) ^ (n / 2) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm_nat : n - 1 ≤ 2 * (n / 2) := by omega
  have hm_real : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := by exact_mod_cast hm_nat
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
    push_cast at h1
    exact h1
  have hinv_pos : 0 ≤ 1 / ((n : ℝ) - 1) := by positivity
  have hbern : (3 : ℝ) / 2 ≤ (1 + 1 / ((n : ℝ) - 1)) ^ (n / 2) := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / ((n : ℝ) - 1)) (n / 2)
    have h2 : (1 : ℝ) / 2 ≤ ((n / 2 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1)) := by
      rw [mul_one_div, le_div_iff₀ hn1_pos]; linarith
    linarith
  have hbase_eq : 1 - 1 / (n : ℝ) = (1 + 1 / ((n : ℝ) - 1))⁻¹ := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    field_simp [hn_ne, hn1_ne]
    ring
  have hpow_le : (1 - 1 / (n : ℝ)) ^ (n / 2) ≤ 2 / 3 := by
    rw [hbase_eq, inv_pow]
    calc
      ((1 + 1 / ((n : ℝ) - 1)) ^ (n / 2))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbern
      _ = 2 / 3 := by norm_num
  linarith

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∑ i ∈ s, ∫⁻ x, f i x ∂μ) = ∫⁻ x, (∑ i ∈ s, f i x) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    simp_rw [Finset.sum_insert ha]
    exact (lintegral_add_left (hf a (Finset.mem_insert_self a s)) _).symm

private lemma isProbabilityMeasure_jobMeasure_lbTrueDist {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsProbabilityMeasure (jobMeasure (fun _ : Fin n ↦ lbTrueDist α n)) :=
  @isProbabilityMeasure_jobMeasure (Fin n) _ (fun _ ↦ lbTrueDist α n)
    (fun _ ↦ (isFiniteSupportNonnegDist_lbTrueDist hα hn).isProbabilityMeasure)

/-- Lower bound `ENNReal.ofReal ((n : ℝ) ^ 3 / 6) ≤ gippCost μ_true μ_pred`
(`lower-arxiv.tex:37`). -/
theorem gippCost_lbTrueDist_lbPredDist_ge {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal ((n : ℝ) ^ 3 / 6) ≤
      gippCost (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbPredDist n) := by
  let μ_pred : Fin n → Measure ℝ := fun _ ↦ lbPredDist n
  let μ_true : Fin n → Measure ℝ := fun _ ↦ lbTrueDist α n
  have hpred_fin : ∀ j : Fin n, IsFiniteSupportNonnegDist (μ_pred j) :=
    fun _ ↦ isFiniteSupportNonnegDist_lbPredDist hn
  have htrue_fin : ∀ j : Fin n, IsFiniteSupportNonnegDist (μ_true j) :=
    fun _ ↦ isFiniteSupportNonnegDist_lbTrueDist hα hn
  have : IsProbabilityMeasure (lbTrueDist α n) :=
    (isFiniteSupportNonnegDist_lbTrueDist hα hn).isProbabilityMeasure
  have : IsProbabilityMeasure (jobMeasure μ_true) :=
    isProbabilityMeasure_jobMeasure_lbTrueDist hα hn
  obtain ⟨hsplit, hL1_len, hL2_len, hL1_props, hL2_props, hL1_perm, hL2_perm⟩ :=
    gippOrder_lbPredDist_split hn
  let Q₁ := ((gippOrder μ_pred).take n).map (IndexedQuantum.toScaledQuantum 1)
  let Q₂ := ((gippOrder μ_pred).drop n).map (IndexedQuantum.toScaledQuantum 1)
  have hQ_eq : gippQuanta μ_pred = Q₁ ++ Q₂ := by
    rw [gippQuanta_def, scaledGippQuanta_def, hsplit, List.map_append]
  have hQ1_perm : (Q₁.map (·.job)).Perm (List.finRange n) := by
    simpa [Q₁, List.map_map, Function.comp_def] using hL1_perm
  have hQ2_perm : (Q₂.map (·.job)).Perm (List.finRange n) := by
    simpa [Q₂, List.map_map, Function.comp_def] using hL2_perm
  have hQ1_nd : (Q₁.map (·.job)).Nodup := hQ1_perm.nodup_iff.mpr (List.nodup_finRange n)
  have hQ2_nd : (Q₂.map (·.job)).Nodup := hQ2_perm.nodup_iff.mpr (List.nodup_finRange n)
  have hQ1_len : Q₁.length = n := by simpa [Q₁] using hL1_len
  have hQ2_len : Q₂.length = n := by simpa [Q₂] using hL2_len
  let m : ℕ := n / 2
  have hm_le : m ≤ n := Nat.div_le_self n 2
  have hQ2_head_len : (Q₂.take m).length = m := by simp [hQ2_len, hm_le]
  let S_first : Finset (Fin n) :=
    Finset.image (fun i : Fin m ↦ (Q₂[i.1]'(by omega)).job) Finset.univ
  have hS_inj : Function.Injective (fun i : Fin m ↦ (Q₂[i.1]'(by omega)).job) := by
    intro a b hab
    by_contra hne
    have hlt : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
    have hpw := List.pairwise_iff_getElem.mp hQ2_nd
    have ha_lt : a.1 < (Q₂.map (·.job)).length := by simp [hQ2_len]; omega
    have hb_lt : b.1 < (Q₂.map (·.job)).length := by simp [hQ2_len]; omega
    rcases Nat.lt_or_gt_of_ne hlt with h1 | h2
    · exact hpw a.1 b.1 ha_lt hb_lt h1 (by simpa using hab)
    · exact hpw b.1 a.1 hb_lt ha_lt h2 (by simpa using hab.symm)
  have hS_card : S_first.card = m := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]
  have hQ2_head_mem : ∀ j ∈ S_first, ∃ q ∈ Q₂.take m, q.job = j := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
    refine ⟨Q₂[i.1]'(by omega), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i.1, by rw [hQ2_head_len]; exact i.2, by simp [List.getElem_take]⟩
  have hQ2_head_not : ∀ k ∈ Finset.univ \ S_first, k ∉ (Q₂.take m).map (·.job) := by
    intro k hk hmem
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hk
    rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
    rw [List.mem_iff_getElem] at hq
    rcases hq with ⟨i, hi, hi_eq⟩
    have him : i < m := hQ2_head_len ▸ hi
    simp only [List.getElem_take] at hi_eq
    exact hk (Finset.mem_image.mpr ⟨⟨i, him⟩, Finset.mem_univ _, by simp [hi_eq]⟩)
  obtain ⟨hε0, hε_half, _, hlt_sq⟩ := eps_bounds hα hn
  let ε : ℝ := min ((α - 1) / 2) (1 / 2)
  have hpath_ge : ∀ P : Fin n → ℝ,
      (∀ j, P j ∈ atoms (lbTrueDist α n)) →
      (∃ j ∈ S_first, P j = (n : ℝ) ^ 2) →
      ENNReal.ofReal ((n : ℝ) ^ 3 / 2) ≤
        ∑ k : Fin n, completionTime (gippPolicy μ_pred).y P k := by
    intro P hP_atoms hlong
    have hP_ge1 : ∀ j, (1 : ℝ) < P j := fun j ↦ by
      have hj := hP_atoms j
      rw [atoms_lbTrueDist hα hn] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h1 | h2
      · change P j = 1 + ε at h1; linarith
      · linarith [(one_div_nat_bounds hn).2.2]
    have hP_le_sq : ∀ j, P j ≤ (n : ℝ) ^ 2 := fun j ↦ by
      have hj := hP_atoms j
      rw [atoms_lbTrueDist hα hn] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h1 | h2
      · change P j = 1 + ε at h1; linarith
      · linarith
    have htot : ∀ k : Fin n, totalQuantumLen (gippQuanta μ_pred) k = (n : ℝ) ^ 2 := fun k ↦ by
      rw [gippQuanta_def, totalQuantumLen_scaledGippQuanta hpred_fin zero_le_one k, one_mul]
      exact maxSupport_lbPredDist hn
    have hct_eq : ∀ k : Fin n, completionTime (gippPolicy μ_pred).y P k =
        ENNReal.ofReal (quantumRunTimeAux 0 (gippQuanta μ_pred) P k) := fun k ↦ by
      have hcap_k : P k ≤ totalQuantumLen (gippQuanta μ_pred) k :=
        (hP_le_sq k).trans_eq (htot k).symm
      rw [gippPolicy_def, completionTime_quantumPolicy_eq (gippQuanta μ_pred)
        (by linarith [hP_ge1 k]) hcap_k, quantumRunTimeAux_eq_dec _ (instDecidableEqFin n)]
    simp_rw [hct_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ quantumRunTimeAux_nonneg 0 _ P k)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_ge : ∀ k ∈ Finset.univ \ S_first,
        (n : ℝ) ^ 2 ≤ quantumRunTimeAux 0 (gippQuanta μ_pred) P k := by
      intro k hk
      rw [hQ_eq]
      have h1 : quantumRunTimeAux 0 (Q₁ ++ Q₂) P k =
          (Q₁.length : ℝ) * 1 + quantumRunTimeAux (fun _ ↦ 1) Q₂ P k := by
        have hph := quantumRunTimeAux_phase1 1 zero_le_one Q₁ Q₂ 0 P k hQ1_nd
          (fun q hq ↦ by
            rcases List.mem_map.mp hq with ⟨iq, hiq, rfl⟩; simp [(hL1_props iq hiq).2])
          (fun _ _ ↦ rfl) (fun q _ ↦ (hP_ge1 q.job).le) (by simp) (hP_ge1 k)
        have hif : (fun j ↦ if j ∈ Q₁.map (·.job) then (1 : ℝ) else (0 : Fin n → ℝ) j) =
            fun _ ↦ 1 := by
          ext j; simp [hQ1_perm.mem_iff.mpr (List.mem_finRange j)]
        rwa [hif] at hph
      have h2 : (n : ℝ) ^ 2 - 1 ≤ quantumRunTimeAux (fun _ ↦ 1) Q₂ P k := by
        rw [(List.take_append_drop m Q₂).symm]
        rcases hlong with ⟨j0, hj0, hPj0⟩
        obtain ⟨q0, hq0_mem, hq0_job⟩ := hQ2_head_mem j0 hj0
        refine quantumRunTimeAux_phase2_ge hn (Q₂.take m) (Q₂.drop m) (fun _ ↦ 1) P k
          ((List.take_sublist m Q₂ |>.map (·.job)).nodup hQ2_nd)
          (hQ2_head_not k hk)
          (fun q hq ↦ by
            have hq2 := (List.take_sublist m Q₂).subset hq
            rcases List.mem_map.mp hq2 with ⟨iq, hiq, rfl⟩; simp [(hL2_props iq hiq).2])
          (fun _ _ ↦ rfl) rfl (hP_ge1 k) ⟨q0, hq0_mem, hq0_job ▸ hPj0⟩
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [hQ1_len, mul_one] at h1
      linarith
    have hsum_sdiff : ∑ k ∈ Finset.univ \ S_first, (n : ℝ) ^ 2 ≤
        ∑ k : Fin n, quantumRunTimeAux 0 (gippQuanta μ_pred) P k :=
      (Finset.sum_le_sum hk_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun k _ _ ↦ quantumRunTimeAux_nonneg 0 _ P k))
    have hcard_ge : (n : ℝ) / 2 ≤ ((Finset.univ \ S_first : Finset (Fin n)).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S_first), Finset.card_univ,
        Fintype.card_fin, hS_card]
      have hnat : n ≤ 2 * (n - m) := by dsimp [m]; omega
      have hreal : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    calc
      (n : ℝ) ^ 3 / 2 = ((n : ℝ) / 2) * (n : ℝ) ^ 2 := by ring
      _ ≤ ((Finset.univ \ S_first : Finset (Fin n)).card : ℝ) * (n : ℝ) ^ 2 := by gcongr
      _ = ∑ k ∈ Finset.univ \ S_first, (n : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k : Fin n, quantumRunTimeAux 0 (gippQuanta μ_pred) P k := hsum_sdiff
  let bad : Set (Fin n → ℝ) := Set.univ.pi fun j ↦ if j ∈ S_first then {1 + ε} else Set.univ
  have hbad_meas : MeasurableSet bad := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.univ]
  have hbad_prob : jobMeasure μ_true bad = ENNReal.ofReal ((1 - 1 / (n : ℝ)) ^ m) := by
    rw [jobMeasure_def, Measure.pi_pi]
    have hsing_left : lbTrueDist α n {1 + ε} = ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
      rw [lbTrueDist_eq_twoAtomDist]
      exact (twoAtomDist_singleton (p := 1 / (n : ℝ)) hlt_sq).1
    have hprod : (∏ j : Fin n, (μ_true j) (if j ∈ S_first then {1 + ε} else Set.univ)) =
        ∏ j ∈ S_first, ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
      rw [← Finset.prod_mul_prod_compl S_first]
      have h1 : (∏ j ∈ S_first, (μ_true j) (if j ∈ S_first then {1 + ε} else Set.univ)) =
          ∏ j ∈ S_first, ENNReal.ofReal (1 - 1 / (n : ℝ)) :=
        Finset.prod_congr rfl fun j hj ↦ by simp only [hj, ↓reduceIte]; exact hsing_left
      have h2 : (∏ j ∈ S_firstᶜ, (μ_true j) (if j ∈ S_first then {1 + ε} else Set.univ)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          simp only [Finset.mem_compl.mp hj, ↓reduceIte]; exact measure_univ
      rw [h1, h2, mul_one]
    have h1n0 : 0 ≤ 1 - 1 / (n : ℝ) := by linarith [(one_div_nat_bounds hn).2.1]
    rw [hprod, Finset.prod_const, hS_card, ENNReal.ofReal_pow h1n0]
  have hgood_prob : ENNReal.ofReal (1 / 3) ≤ jobMeasure μ_true badᶜ := by
    rw [measure_compl hbad_meas (measure_ne_top _ _), measure_univ, hbad_prob,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _
        (pow_nonneg (by linarith [(one_div_nat_bounds hn).2.1]) _)]
    exact ENNReal.ofReal_le_ofReal (bernoulli_prob_ge_third hn)
  have hae_good : ∀ᵐ P ∂jobMeasure μ_true,
      P ∈ badᶜ → ENNReal.ofReal ((n : ℝ) ^ 3 / 2) ≤
        ∑ k : Fin n, completionTime (gippPolicy μ_pred).y P k := by
    filter_upwards [ae_mem_atoms_jobMeasure htrue_fin] with P hP_atoms hP_not_bad
    apply hpath_ge P hP_atoms
    by_contra hnone
    push Not at hnone
    apply hP_not_bad
    simp only [bad, Set.mem_pi, Set.mem_univ, forall_true_left]
    intro j
    split_ifs with hj
    · have hj_atom := hP_atoms j
      rw [atoms_lbTrueDist hα hn] at hj_atom
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj_atom
      rcases hj_atom with h1 | h2
      · exact Set.mem_singleton_iff.mpr h1
      · exact absurd h2 (hnone j hj)
    · exact Set.mem_univ _
  have hsum_meas : Measurable fun P : Fin n → ℝ ↦
      ∑ k : Fin n, completionTime (gippPolicy μ_pred).y P k :=
    Finset.measurable_sum _ fun k _ ↦ measurable_completionTime (gippPolicy μ_pred) k
  calc
    ENNReal.ofReal ((n : ℝ) ^ 3 / 6)
        = ENNReal.ofReal ((n : ℝ) ^ 3 / 2 * (1 / 3)) := by ring_nf
    _ = ENNReal.ofReal ((n : ℝ) ^ 3 / 2) * ENNReal.ofReal (1 / 3) :=
          ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ 3 / 2) * jobMeasure μ_true badᶜ := by gcongr
    _ = ∫⁻ _ in badᶜ, ENNReal.ofReal ((n : ℝ) ^ 3 / 2) ∂jobMeasure μ_true :=
          (setLIntegral_const badᶜ _).symm
    _ ≤ ∫⁻ P in badᶜ, ∑ k : Fin n, completionTime (gippPolicy μ_pred).y P k
          ∂jobMeasure μ_true :=
          setLIntegral_mono_ae hsum_meas.aemeasurable hae_good
    _ ≤ ∫⁻ P, ∑ k : Fin n, completionTime (gippPolicy μ_pred).y P k ∂jobMeasure μ_true :=
          setLIntegral_le_lintegral _ _
    _ = ∑ k : Fin n, ∫⁻ P, completionTime (gippPolicy μ_pred).y P k ∂jobMeasure μ_true :=
          (lintegral_finset_sum_meas Finset.univ _ fun k _ ↦
            measurable_completionTime (gippPolicy μ_pred) k).symm
    _ = gippCost μ_true μ_pred := rfl

/-! ### Upper bound on `gippCost μ_true μ_true` (`lower-arxiv.tex:39-45`) -/

private lemma quantumRunTimeAux_opt_short {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (R T : List (Quantum (Fin n))) (y P : Fin n → ℝ) (k : Fin n)
    (hnd : (R.map (·.job)).Nodup)
    (hk : k ∈ R.map (·.job))
    (hlen : ∀ q ∈ R, q.len = 1 + ε)
    (hy_R : ∀ q ∈ R, y q.job = 0)
    (hP_R : ∀ q ∈ R, 1 + ε ≤ P q.job)
    (hPk : P k = 1 + ε) :
    quantumRunTimeAux y (R ++ T) P k ≤ (R.length : ℝ) * (1 + ε) := by
  induction R generalizing y with
  | nil => simp at hk
  | cons q rs ih =>
    simp only [List.cons_append, quantumRunTimeAux_cons, List.length_cons, Nat.cast_succ]
    have hyk : y k = 0 := by
      rw [List.map_cons, List.mem_cons] at hk
      rcases hk with rfl | hk_rs
      · exact hy_R q (List.mem_cons_self ..)
      · rcases List.mem_map.mp hk_rs with ⟨q', hq', rfl⟩
        exact hy_R q' (List.mem_cons_of_mem _ hq')
    have hnot : ¬ (P k ≤ y k) := not_le.mpr (by linarith)
    simp only [hnot, ↓reduceIte]
    have hq_mem : q ∈ q :: rs := List.mem_cons_self ..
    have hq_len : q.len = 1 + ε := hlen q hq_mem
    have hyq : y q.job = 0 := hy_R q hq_mem
    have hPq : 1 + ε ≤ P q.job := hP_R q hq_mem
    have havail : max 0 (min (P q.job - y q.job) (max 0 q.len)) = 1 + ε := by
      have hmax0 : max 0 (1 + ε) = 1 + ε := max_eq_right (by linarith)
      rw [hyq, sub_zero, hq_len, hmax0, min_eq_right hPq, hmax0]
    rw [havail]
    set y' := Function.update y q.job (y q.job + (1 + ε))
    by_cases hqk : q.job = k
    · subst hqk
      have hy'k : P q.job ≤ y' q.job := by simp [y', hyq, hPk]
      have hrest0 : quantumRunTimeAux y' (rs ++ T) P q.job = 0 := by
        cases hrest : rs ++ T with
        | nil => simp [quantumRunTimeAux_nil]
        | cons r rs' => simp [quantumRunTimeAux_cons, hy'k]
      rw [hrest0, add_zero]
      have hlen1 : (1 : ℝ) ≤ (rs.length : ℝ) + 1 := by linarith
      nlinarith
    · have hnd_rs : (rs.map (·.job)).Nodup := (List.nodup_cons.mp (List.map_cons .. ▸ hnd)).2
      have hnot_q : q.job ∉ rs.map (·.job) := (List.nodup_cons.mp (List.map_cons .. ▸ hnd)).1
      have hk_rs : k ∈ rs.map (·.job) := by
        rw [List.map_cons, List.mem_cons] at hk
        exact hk.resolve_left (Ne.symm hqk)
      have hy'_rs : ∀ q' ∈ rs, y' q'.job = 0 := fun q' hq' ↦ by
        have hne : q'.job ≠ q.job := fun h ↦ hnot_q (h ▸ List.mem_map_of_mem hq')
        dsimp [y']; rw [Function.update_of_ne hne]; exact hy_R q' (List.mem_cons_of_mem _ hq')
      have hih := ih y' hnd_rs hk_rs (fun q' hq' ↦ hlen q' (List.mem_cons_of_mem _ hq'))
        hy'_rs (fun q' hq' ↦ hP_R q' (List.mem_cons_of_mem _ hq'))
      linarith

private lemma quantumRunTimeAux_opt_phase2 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (R : List (Quantum (Fin n))) (y P : Fin n → ℝ) (k : Fin n)
    (hnd : (R.map (·.job)).Nodup)
    (hlen : ∀ q ∈ R, q.len = (n : ℝ) ^ 2 - (1 + ε))
    (hy_R : ∀ q ∈ R, y q.job = 1 + ε)
    (hP_R : ∀ q ∈ R, P q.job = 1 + ε ∨ P q.job = (n : ℝ) ^ 2) :
    quantumRunTimeAux y R P k ≤
      (R.map fun q ↦ if P q.job = (n : ℝ) ^ 2 then (n : ℝ) ^ 2 else 0).sum := by
  induction R generalizing y with
  | nil => simp
  | cons q rs ih =>
    simp only [quantumRunTimeAux_cons, List.map_cons, List.sum_cons]
    by_cases hdone : P k ≤ y k
    · simp only [hdone, ↓reduceIte]
      refine add_nonneg (by split_ifs <;> positivity) (List.sum_nonneg fun r hr ↦ ?_)
      rcases List.mem_map.mp hr with ⟨q', _, rfl⟩
      split_ifs <;> positivity
    · simp only [hdone, ↓reduceIte]
      have hq_mem : q ∈ q :: rs := List.mem_cons_self ..
      have hq_len : q.len = (n : ℝ) ^ 2 - (1 + ε) := hlen q hq_mem
      have hyq : y q.job = 1 + ε := hy_R q hq_mem
      have hnd_rs : (rs.map (·.job)).Nodup := (List.nodup_cons.mp (List.map_cons .. ▸ hnd)).2
      have hnot_q : q.job ∉ rs.map (·.job) := (List.nodup_cons.mp (List.map_cons .. ▸ hnd)).1
      set avail := max 0 (min (P q.job - y q.job) (max 0 q.len))
      set y' := Function.update y q.job (y q.job + avail)
      have hy'_rs : ∀ q' ∈ rs, y' q'.job = 1 + ε := fun q' hq' ↦ by
        have hne : q'.job ≠ q.job := fun h ↦ hnot_q (h ▸ List.mem_map_of_mem hq')
        dsimp [y']; rw [Function.update_of_ne hne]; exact hy_R q' (List.mem_cons_of_mem _ hq')
      have havail_le : avail ≤ if P q.job = (n : ℝ) ^ 2 then (n : ℝ) ^ 2 else 0 := by
        have hsq_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        rcases hP_R q hq_mem with hshort | hlong
        · have hsub0 : P q.job - y q.job = 0 := by rw [hshort, hyq, sub_self]
          have hne : P q.job ≠ (n : ℝ) ^ 2 := by linarith
          dsimp [avail]
          rw [hsub0, min_eq_left (le_max_left _ _), max_self,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        · have hq0 : 0 ≤ (n : ℝ) ^ 2 - (1 + ε) := by linarith
          simp only [hlong, ↓reduceIte]
          dsimp [avail]
          rw [hq_len, max_eq_right hq0, hlong, hyq, min_self, max_eq_right hq0]
          linarith
      exact add_le_add havail_le (ih y' hnd_rs (fun q' hq' ↦ hlen q' (List.mem_cons_of_mem _ hq'))
        hy'_rs (fun q' hq' ↦ hP_R q' (List.mem_cons_of_mem _ hq')))

/-- Upper bound `gippCost μ_true μ_true ≤ ENNReal.ofReal (5 * (n : ℝ) ^ 2)`
(`lower-arxiv.tex:39-45`). -/
theorem gippCost_lbTrueDist_le {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    gippCost (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbTrueDist α n) ≤
      ENNReal.ofReal (5 * (n : ℝ) ^ 2) := by
  let μ_true : Fin n → Measure ℝ := fun _ ↦ lbTrueDist α n
  have htrue_fin : ∀ j : Fin n, IsFiniteSupportNonnegDist (μ_true j) :=
    fun _ ↦ isFiniteSupportNonnegDist_lbTrueDist hα hn
  have : IsProbabilityMeasure (lbTrueDist α n) :=
    (isFiniteSupportNonnegDist_lbTrueDist hα hn).isProbabilityMeasure
  have : IsProbabilityMeasure (jobMeasure μ_true) :=
    isProbabilityMeasure_jobMeasure_lbTrueDist hα hn
  obtain ⟨hε0, hε_half, _, hlt_sq⟩ := eps_bounds hα hn
  let ε : ℝ := min ((α - 1) / 2) (1 / 2)
  let Q1 : List (Quantum (Fin n)) := (List.finRange n).map fun j ↦ ⟨j, 1 + ε⟩
  let Q2 : List (Quantum (Fin n)) := (List.finRange n).map fun j ↦ ⟨j, (n : ℝ) ^ 2 - (1 + ε)⟩
  let L_opt : List (Quantum (Fin n)) := Q1 ++ Q2
  have hQ1_jobs : Q1.map (·.job) = List.finRange n := by rw [List.map_map]; exact List.map_id' _
  have hQ2_jobs : Q2.map (·.job) = List.finRange n := by rw [List.map_map]; exact List.map_id' _
  have hQ1_nd : (Q1.map (·.job)).Nodup := hQ1_jobs ▸ List.nodup_finRange n
  have hQ2_nd : (Q2.map (·.job)).Nodup := hQ2_jobs ▸ List.nodup_finRange n
  let longInd : Fin n → (Fin n → ℝ) → ℝ := fun j P ↦ if P j = (n : ℝ) ^ 2 then 1 else 0
  let longCnt : (Fin n → ℝ) → ℝ := fun P ↦ ∑ j : Fin n, longInd j P
  let G : (Fin n → ℝ) → ℝ := fun P ↦
    2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * longCnt P + (n : ℝ) ^ 2 * (longCnt P) ^ 2
  have hpath_le : ∀ P : Fin n → ℝ, (∀ j, P j ∈ atoms (lbTrueDist α n)) →
      (∑ k : Fin n, completionTime (quantumPolicy L_opt).y P k) ≤ ENNReal.ofReal (G P) := by
    intro P hP_atoms
    have hP_cases : ∀ j, P j = 1 + ε ∨ P j = (n : ℝ) ^ 2 := fun j ↦ by
      have hj := hP_atoms j
      rw [atoms_lbTrueDist hα hn] at hj
      simpa [ε] using hj
    have hP_ge : ∀ j, 1 + ε ≤ P j := fun j ↦ by
      rcases hP_cases j with h1 | h2
      · linarith
      · exact h2 ▸ hlt_sq.le
    have hP_le : ∀ j, P j ≤ (n : ℝ) ^ 2 := fun j ↦ by
      rcases hP_cases j with h1 | h2
      · exact h1 ▸ hlt_sq.le
      · exact h2.le
    have htot : ∀ k : Fin n, totalQuantumLen L_opt k = (n : ℝ) ^ 2 := fun k ↦ by
      have htot_list : ∀ L : List (Quantum (Fin n)),
          totalQuantumLen L k = (L.map fun q ↦ if q.job = k then max 0 q.len else 0).sum := by
        intro L
        induction L with
        | nil => simp
        | cons q qs ih =>
          by_cases hqk : q.job = k
          · rw [totalQuantumLen_cons_eq _ hqk, ih]; simp [hqk]
          · rw [totalQuantumLen_cons_ne _ hqk, ih]; simp [hqk]
      rw [htot_list, List.map_append, List.sum_append]
      have h1 : (Q1.map fun q ↦ if q.job = k then max 0 q.len else 0).sum = 1 + ε := by
        have hmap : (Q1.map fun q ↦ if q.job = k then max 0 q.len else 0) =
            (List.finRange n).map fun j ↦ if j = k then 1 + ε else 0 := by
          rw [List.map_map]
          exact List.map_congr_left fun j _ ↦ by dsimp; rw [max_eq_right (by linarith)]
        rw [hmap, ← Fin.sum_univ_def]; simp
      have h2 : (Q2.map fun q ↦ if q.job = k then max 0 q.len else 0).sum =
          (n : ℝ) ^ 2 - (1 + ε) := by
        have hmap : (Q2.map fun q ↦ if q.job = k then max 0 q.len else 0) =
            (List.finRange n).map fun j ↦ if j = k then (n : ℝ) ^ 2 - (1 + ε) else 0 := by
          rw [List.map_map]
          exact List.map_congr_left fun j _ ↦ by dsimp; rw [max_eq_right (by linarith)]
        rw [hmap, ← Fin.sum_univ_def]; simp
      rw [h1, h2]; ring
    have hct_eq : ∀ k : Fin n, completionTime (quantumPolicy L_opt).y P k =
        ENNReal.ofReal (quantumRunTimeAux 0 L_opt P k) := fun k ↦ by
      rw [completionTime_quantumPolicy_eq L_opt (by linarith [hP_ge k])
        ((hP_le k).trans_eq (htot k).symm), quantumRunTimeAux_eq_dec _ (instDecidableEqFin n)]
    simp_rw [hct_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ quantumRunTimeAux_nonneg 0 _ P k)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_short : ∀ k : Fin n, P k = 1 + ε →
        quantumRunTimeAux 0 L_opt P k ≤ 2 * (n : ℝ) := fun k hPk ↦ by
      have hbound := quantumRunTimeAux_opt_short hε0 Q1 Q2 0 P k hQ1_nd
        (hQ1_jobs ▸ List.mem_finRange k)
        (fun q hq ↦ by rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; rfl)
        (fun _ _ ↦ rfl) (fun q _ ↦ hP_ge q.job) hPk
      have hQ1_len : (Q1.length : ℝ) = (n : ℝ) := by simp [Q1]
      rw [hQ1_len] at hbound
      have h1e : 1 + ε ≤ 2 := by dsimp [ε]; linarith
      nlinarith
    have hk_long : ∀ k : Fin n, P k = (n : ℝ) ^ 2 →
        quantumRunTimeAux 0 L_opt P k ≤ 2 * (n : ℝ) + (n : ℝ) ^ 2 * longCnt P := fun k hPk ↦ by
      have hph := quantumRunTimeAux_phase1 (1 + ε) (by linarith) Q1 Q2 0 P k hQ1_nd
        (fun q hq ↦ by rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; rfl)
        (fun _ _ ↦ rfl) (fun q _ ↦ hP_ge q.job) (by simp; linarith) (hPk ▸ hlt_sq)
      have hif : (fun j ↦ if j ∈ Q1.map (·.job) then 1 + ε else (0 : Fin n → ℝ) j) =
          fun _ ↦ 1 + ε := by ext j; simp [hQ1_jobs ▸ List.mem_finRange j]
      rw [hif] at hph
      have hph2 := quantumRunTimeAux_opt_phase2 hn hε0 hε_half Q2 (fun _ ↦ 1 + ε) P k hQ2_nd
        (fun q hq ↦ by rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; rfl)
        (fun _ _ ↦ rfl) (fun q _ ↦ hP_cases q.job)
      have hsum_eq : (Q2.map fun q ↦ if P q.job = (n : ℝ) ^ 2 then (n : ℝ) ^ 2 else 0).sum =
          (n : ℝ) ^ 2 * longCnt P := by
        have hmap : (Q2.map fun q ↦ if P q.job = (n : ℝ) ^ 2 then (n : ℝ) ^ 2 else 0) =
            (List.finRange n).map fun j ↦ (n : ℝ) ^ 2 * longInd j P := by
          rw [List.map_map]
          exact List.map_congr_left fun j _ ↦ by dsimp [longInd]; split_ifs <;> ring
        rw [hmap, ← Fin.sum_univ_def, ← Finset.mul_sum]
      have hQ1_len : (Q1.length : ℝ) = (n : ℝ) := by simp [Q1]
      have h1e : 1 + ε ≤ 2 := by dsimp [ε]; linarith
      rw [hQ1_len] at hph
      nlinarith
    have hsplit_sum :
        (∑ k : Fin n, quantumRunTimeAux 0 L_opt P k) =
          (∑ k : Fin n, if P k = (n : ℝ) ^ 2 then quantumRunTimeAux 0 L_opt P k else 0) +
            ∑ k : Fin n, if P k = (n : ℝ) ^ 2 then 0 else quantumRunTimeAux 0 L_opt P k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hshort_sum :
        (∑ k : Fin n, if P k = (n : ℝ) ^ 2 then 0 else quantumRunTimeAux 0 L_opt P k) ≤
          2 * (n : ℝ) ^ 2 := by
      calc
        (∑ k : Fin n, if P k = (n : ℝ) ^ 2 then 0 else quantumRunTimeAux 0 L_opt P k)
            ≤ ∑ _k : Fin n, 2 * (n : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              by_cases hk : P k = (n : ℝ) ^ 2
              · simp [hk]
              · simp only [hk, ↓reduceIte]; exact hk_short k ((hP_cases k).resolve_right hk)
        _ = 2 * (n : ℝ) ^ 2 := by simp; ring
    have hlong_sum :
        (∑ k : Fin n, if P k = (n : ℝ) ^ 2 then quantumRunTimeAux 0 L_opt P k else 0) ≤
          2 * (n : ℝ) * longCnt P + (n : ℝ) ^ 2 * (longCnt P) ^ 2 := by
      calc
        (∑ k : Fin n, if P k = (n : ℝ) ^ 2 then quantumRunTimeAux 0 L_opt P k else 0)
            ≤ ∑ k : Fin n, longInd k P * (2 * (n : ℝ) + (n : ℝ) ^ 2 * longCnt P) :=
              Finset.sum_le_sum fun k _ ↦ by
                by_cases hk : P k = (n : ℝ) ^ 2
                · simp only [hk, ↓reduceIte, longInd, one_mul]; exact hk_long k hk
                · simp [longInd, hk]
        _ = longCnt P * (2 * (n : ℝ) + (n : ℝ) ^ 2 * longCnt P) := by rw [← Finset.sum_mul]
        _ = 2 * (n : ℝ) * longCnt P + (n : ℝ) ^ 2 * (longCnt P) ^ 2 := by ring
    linarith
  have hG_meas : Measurable G := by
    have hInd_meas : ∀ j : Fin n, Measurable (longInd j) := fun j ↦
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
        measurable_const measurable_const
    have hCnt_meas : Measurable longCnt := Finset.measurable_sum _ fun j _ ↦ hInd_meas j
    exact (measurable_const.add (measurable_const.mul hCnt_meas)).add
      (measurable_const.mul (hCnt_meas.pow_const 2))
  have hG_nonneg : ∀ P, 0 ≤ G P := fun P ↦ by
    have hcnt0 : 0 ≤ longCnt P := Finset.sum_nonneg fun j _ ↦ by
      dsimp [longInd]; split_ifs <;> norm_num
    positivity
  have hG_int : Integrable G (jobMeasure μ_true) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable
      (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 * (n : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun P ↦ ?_)
    have hcnt0 : 0 ≤ longCnt P := Finset.sum_nonneg fun j _ ↦ by
      dsimp [longInd]; split_ifs <;> norm_num
    have hcnt_le : longCnt P ≤ (n : ℝ) := by
      calc
        longCnt P ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          dsimp [longInd]; split_ifs <;> norm_num
        _ = (n : ℝ) := by simp
    rw [Real.norm_of_nonneg (hG_nonneg P)]
    have hsq_le : (longCnt P) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hcost_le_int : expectedCost μ_true (quantumPolicy L_opt) ≤
      ENNReal.ofReal (∫ P, G P ∂jobMeasure μ_true) := by
    rw [expectedCost_def, lintegral_finset_sum_meas Finset.univ _ fun k _ ↦
      measurable_completionTime (quantumPolicy L_opt) k,
      ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall hG_nonneg)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_atoms_jobMeasure htrue_fin] with P hP_atoms
    exact hpath_le P hP_atoms
  let Ω := Fintype.piFinset fun k : Fin n ↦ atoms (μ_true k)
  let prob : (Fin n → ℝ) → ℝ := fun P ↦ ∏ m : Fin n, (μ_true m).real {P m}
  have hprob_sum1 : ∑ P ∈ Ω, prob P = 1 := by
    let f : Fin n → ℝ → ℝ := fun m x ↦ (μ_true m).real {x}
    change ∑ P ∈ Fintype.piFinset fun k : Fin n ↦ atoms (μ_true k), ∏ m : Fin n, f m (P m) = 1
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun m _ ↦ sum_atoms_real (htrue_fin m)
  obtain ⟨hp0, hp1, _⟩ := one_div_nat_bounds hn
  have hsing_right : ∀ m : Fin n, (μ_true m).real {(n : ℝ) ^ 2} = 1 / (n : ℝ) := fun m ↦ by
    rw [show μ_true m = lbTrueDist α n from rfl, lbTrueDist_eq_twoAtomDist]
    exact (twoAtomDist_real_singleton hp0 hp1 hlt_sq).2
  have hne_sq : 1 + ε ≠ (n : ℝ) ^ 2 := hlt_sq.ne
  have hfirst_term : ∀ j : Fin n, ∑ P ∈ Ω, prob P * longInd j P = 1 / (n : ℝ) := fun j ↦ by
    let φ : Fin n → ℝ → ℝ := fun m x ↦
      (μ_true m).real {x} * (if m = j then (if x = (n : ℝ) ^ 2 then 1 else 0) else 1)
    have hterm : ∀ P : Fin n → ℝ, prob P * longInd j P = ∏ m : Fin n, φ m (P m) := fun P ↦ by
      dsimp [prob, φ, longInd]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    simp_rw [hterm]
    dsimp [Ω]
    rw [← Finset.prod_univ_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hrest : ∏ m ∈ Finset.univ.erase j, ∑ x ∈ atoms (μ_true m), φ m x = 1 :=
      Finset.prod_eq_one fun m hm ↦ by
        simp only [φ, (Finset.mem_erase.mp hm).1, ↓reduceIte, mul_one]
        exact sum_atoms_real (htrue_fin m)
    have hj_sum : ∑ x ∈ atoms (μ_true j), φ j x = 1 / (n : ℝ) := by
      have hat_j : atoms (μ_true j) = {1 + ε, (n : ℝ) ^ 2} := atoms_lbTrueDist hα hn
      simp only [φ, ↓reduceIte]
      rw [hat_j, Finset.sum_insert (Finset.notMem_singleton.mpr hne_sq), Finset.sum_singleton,
        hsing_right j, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_sq)]
      simp
    rw [hj_sum, hrest, mul_one]
  have hsecond_ne : ∀ i j : Fin n, i ≠ j →
      ∑ P ∈ Ω, prob P * (longInd i P * longInd j P) = (1 / (n : ℝ)) * (1 / (n : ℝ)) := by
    intro i j hij
    let φ : Fin n → ℝ → ℝ := fun m x ↦
      (μ_true m).real {x} *
        ((if m = i then (if x = (n : ℝ) ^ 2 then 1 else 0) else 1) *
         (if m = j then (if x = (n : ℝ) ^ 2 then 1 else 0) else 1))
    have hterm : ∀ P : Fin n → ℝ,
        prob P * (longInd i P * longInd j P) = ∏ m : Fin n, φ m (P m) := fun P ↦ by
      dsimp [prob, φ, longInd]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        Finset.prod_ite_eq']
      simp
    simp_rw [hterm]
    dsimp [Ω]
    rw [← Finset.prod_univ_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hj_mem]
    have hrest : ∏ m ∈ (Finset.univ.erase i).erase j, ∑ x ∈ atoms (μ_true m), φ m x = 1 :=
      Finset.prod_eq_one fun m hm ↦ by
        have hm1 := Finset.mem_erase.mp hm
        have hm2 := Finset.mem_erase.mp hm1.2
        simp only [φ, hm2.1, hm1.1, ↓reduceIte, mul_one]
        exact sum_atoms_real (htrue_fin m)
    have hi_sum : ∑ x ∈ atoms (μ_true i), φ i x = 1 / (n : ℝ) := by
      have hat_i : atoms (μ_true i) = {1 + ε, (n : ℝ) ^ 2} := atoms_lbTrueDist hα hn
      simp only [φ, ↓reduceIte, hij, mul_one]
      rw [hat_i, Finset.sum_insert (Finset.notMem_singleton.mpr hne_sq), Finset.sum_singleton,
        hsing_right i, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_sq)]
      simp
    have hj_sum : ∑ x ∈ atoms (μ_true j), φ j x = 1 / (n : ℝ) := by
      have hat_j : atoms (μ_true j) = {1 + ε, (n : ℝ) ^ 2} := atoms_lbTrueDist hα hn
      simp only [φ, ↓reduceIte, hij.symm, one_mul]
      rw [hat_j, Finset.sum_insert (Finset.notMem_singleton.mpr hne_sq), Finset.sum_singleton,
        hsing_right j, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_sq)]
      simp
    rw [hi_sum, hj_sum, hrest, mul_one]
  have hEL : ∑ P ∈ Ω, prob P * longCnt P = 1 := by
    simp_rw [longCnt, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hfirst_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  have hEL2 : ∑ P ∈ Ω, prob P * (longCnt P) ^ 2 ≤ 2 := by
    have hsq_expand : ∀ P : Fin n → ℝ, (longCnt P) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, longInd i P * longInd j P := fun P ↦ by
      dsimp [longCnt]
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        (∑ P ∈ Ω, ∑ j : Fin n, prob P * (longInd i P * longInd j P)) =
          1 / (n : ℝ) + ((n - 1 : ℕ) : ℝ) * ((1 / (n : ℝ)) * (1 / (n : ℝ))) := fun i ↦ by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · have hidem : ∀ P : Fin n → ℝ, longInd i P * longInd i P = longInd i P := fun P ↦ by
          dsimp [longInd]; split_ifs <;> norm_num
        simp_rw [hidem]
        exact hfirst_term i
      · have hconst : ∑ j ∈ Finset.univ.erase i, ∑ P ∈ Ω, prob P * (longInd i P * longInd j P) =
            ∑ _j ∈ Finset.univ.erase i, (1 / (n : ℝ)) * (1 / (n : ℝ)) :=
          Finset.sum_congr rfl fun j hj ↦ hsecond_ne i j (Finset.mem_erase.mp hj).1.symm
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcalc : (n : ℝ) * (1 / (n : ℝ) + ((n - 1 : ℕ) : ℝ) * ((1 / (n : ℝ)) * (1 / (n : ℝ)))) =
        2 - 1 / (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
      ring
    linarith [hp0]
  have hint_G : ∫ P, G P ∂jobMeasure μ_true ≤ 5 * (n : ℝ) ^ 2 := by
    rw [integral_jobMeasure_eq_sum_piFinset htrue_fin G]
    change ∑ P ∈ Ω, prob P * G P ≤ 5 * (n : ℝ) ^ 2
    have hexpand : (∑ P ∈ Ω, prob P * G P) =
        2 * (n : ℝ) ^ 2 * (∑ P ∈ Ω, prob P) +
          2 * (n : ℝ) * (∑ P ∈ Ω, prob P * longCnt P) +
          (n : ℝ) ^ 2 * (∑ P ∈ Ω, prob P * (longCnt P) ^ 2) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      dsimp [G]
      ring
    rw [hexpand, hprob_sum1, hEL, mul_one, mul_one]
    have hsq_mul : (n : ℝ) ^ 2 * (∑ P ∈ Ω, prob P * (longCnt P) ^ 2) ≤ (n : ℝ) ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hEL2 (by positivity)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2n : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith
  exact (gippCost_le_expectedCost htrue_fin (quantumPolicy L_opt)).trans
    (hcost_le_int.trans (ENNReal.ofReal_le_ofReal hint_G))

/-! ### Public lower-bound theorem (`thm: lower`, `arxiv-main.tex:235-239`) -/

private lemma lb_ratio_ineq {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal ((1 / 30 : ℝ) * (n : ℝ)) *
        gippCost (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbTrueDist α n) ≤
      gippCost (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbPredDist n) := by
  have hup := gippCost_lbTrueDist_le hα hn
  have hlo := gippCost_lbTrueDist_lbPredDist_ge hα hn
  calc
    ENNReal.ofReal ((1 / 30 : ℝ) * (n : ℝ)) *
        gippCost (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbTrueDist α n)
        ≤ ENNReal.ofReal ((1 / 30 : ℝ) * (n : ℝ)) * ENNReal.ofReal (5 * (n : ℝ) ^ 2) := by
          gcongr
    _ = ENNReal.ofReal (((1 / 30 : ℝ) * (n : ℝ)) * (5 * (n : ℝ) ^ 2)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal ((n : ℝ) ^ 3 / 6) := by ring_nf
    _ ≤ gippCost (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbPredDist n) := hlo

private lemma lb_true_pos {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    0 < gippCost (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbTrueDist α n) := by
  let μ_true : Fin n → Measure ℝ := fun _ ↦ lbTrueDist α n
  have : IsProbabilityMeasure (jobMeasure μ_true) :=
    isProbabilityMeasure_jobMeasure_lbTrueDist hα hn
  let j₀ : Fin n := ⟨0, by omega⟩
  have hae : (1 : (Fin n → ℝ) → ℝ≥0∞) ≤ᵐ[jobMeasure μ_true]
      fun P ↦ completionTime (gippPolicy μ_true).y P j₀ := by
    filter_upwards [ae_mem_atoms_jobMeasure (fun _ ↦ isFiniteSupportNonnegDist_lbTrueDist hα hn)]
      with P hP
    have hP1 : 1 ≤ P j₀ := by
      rcases Finset.mem_insert.mp (atoms_lbTrueDist hα hn ▸ hP j₀) with h1 | h2
      · linarith [(eps_bounds hα hn).1]
      · rw [Finset.mem_singleton] at h2; linarith [(one_div_nat_bounds hn).2.2]
    refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    have hlip := (gippPolicy μ_true).lip_job (NNReal.coe_nonneg t) P j₀
    rw [(gippPolicy μ_true).zero_left 0 le_rfl P j₀, sub_zero, sub_zero] at hlip
    simpa using ENNReal.ofReal_le_ofReal (hP1.trans (ht.trans hlip))
  calc (0 : ℝ≥0∞) < ∫⁻ _ : Fin n → ℝ, (1 : ℝ≥0∞) ∂jobMeasure μ_true := by simp
    _ ≤ ∫⁻ P, completionTime (gippPolicy μ_true).y P j₀ ∂jobMeasure μ_true :=
          lintegral_mono_ae hae
    _ ≤ gippCost μ_true μ_true := by
      rw [gippCost_def, expectedCost_def]
      exact Finset.single_le_sum (f := fun j ↦ ∫⁻ P, completionTime _ P j ∂_)
        (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)

private lemma lb_true_lt_top {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    gippCost (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbTrueDist α n) < ⊤ :=
  lt_of_le_of_lt (gippCost_lbTrueDist_le hα hn) ENNReal.ofReal_lt_top

private lemma lb_true_pred_lt_top {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    gippCost (fun _ : Fin n ↦ lbTrueDist α n) (fun _ ↦ lbPredDist n) < ⊤ := by
  rw [gippCost_def, gippPolicy_def, gippQuanta_def, expectedCost_scaledGipp_eq
    (fun _ ↦ isFiniteSupportNonnegDist_lbTrueDist hα hn)
    (fun _ ↦ isFiniteSupportNonnegDist_lbPredDist hn) zero_le_one
    (fun _ ↦ by rw [maxSupport_lbTrueDist hα hn, maxSupport_lbPredDist hn, one_mul])]
  exact ENNReal.ofReal_lt_top

/-- **Theorem (`thm: lower`)**: `GIPP` is not robust to `α`-close distributional errors. There
exists a universal constant `c > 0` (`c = 1 / 30`) such that for every `n ≥ 2` there exists a
predicted instance `μ_pred` (independent of `α`) and for every `α > 1` an `α`-close true
instance `μ_true` with positive finite expected costs satisfying
`c * n * GIPP(μ_true, μ_true) ≤ GIPP(μ_true, μ_pred)`. -/
theorem gipp_not_robust :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∃ μ_pred : Fin n → Measure ℝ, (∀ j, IsFiniteSupportNonnegDist (μ_pred j)) ∧
          ∀ {α : ℝ}, 1 < α →
            ∃ μ_true : Fin n → Measure ℝ,
              (∀ j, IsFiniteSupportNonnegDist (μ_true j)) ∧
              AlphaCloseFamily α μ_true μ_pred ∧
              0 < gippCost μ_true μ_true ∧
              gippCost μ_true μ_true < ⊤ ∧
              gippCost μ_true μ_pred < ⊤ ∧
              ENNReal.ofReal (c * (n : ℝ)) * gippCost μ_true μ_true ≤ gippCost μ_true μ_pred :=
  ⟨1 / 30, by norm_num, fun {n} hn ↦
    ⟨fun _ ↦ lbPredDist n, fun _ ↦ isFiniteSupportNonnegDist_lbPredDist hn,
      fun {α} hα ↦ ⟨fun _ ↦ lbTrueDist α n, fun _ ↦ isFiniteSupportNonnegDist_lbTrueDist hα hn,
        alphaCloseFamily_lbTrueDist_lbPredDist hα hn,
        lb_true_pos hα hn, lb_true_lt_top hα hn, lb_true_pred_lt_top hα hn,
        lb_ratio_ineq hα hn⟩⟩⟩

/-- Concrete-constant corollary of `gipp_not_robust` for fixed `α > 1` and `n ≥ 2` (`thm: lower`).
-/
theorem thm_lower {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    ∃ μ_true μ_pred : Fin n → Measure ℝ,
      (∀ j, IsFiniteSupportNonnegDist (μ_true j)) ∧
      (∀ j, IsFiniteSupportNonnegDist (μ_pred j)) ∧
      AlphaCloseFamily α μ_true μ_pred ∧
      0 < gippCost μ_true μ_true ∧
      gippCost μ_true μ_true < ⊤ ∧
      gippCost μ_true μ_pred < ⊤ ∧
      ENNReal.ofReal ((1 / 30 : ℝ) * (n : ℝ)) * gippCost μ_true μ_true ≤
        gippCost μ_true μ_pred :=
  ⟨fun _ ↦ lbTrueDist α n, fun _ ↦ lbPredDist n,
    fun _ ↦ isFiniteSupportNonnegDist_lbTrueDist hα hn,
    fun _ ↦ isFiniteSupportNonnegDist_lbPredDist hn,
    alphaCloseFamily_lbTrueDist_lbPredDist hα hn,
    lb_true_pos hα hn, lb_true_lt_top hα hn, lb_true_pred_lt_top hα hn,
    lb_ratio_ineq hα hn⟩

end Papers.arxiv_2504_10743
