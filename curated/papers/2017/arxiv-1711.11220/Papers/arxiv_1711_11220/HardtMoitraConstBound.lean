module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ery Arias-Castro, Jue Wang, "RANSAC
   Algorithms for Subspace Recovery and Subspace Clustering", arXiv:1711.11220v5,
   https://arxiv.org/abs/1711.11220. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_11220.Defs
import Papers.arxiv_1711_11220.HardtMoitraRecovery
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance

/-!
# Constant-Order Iteration Bound for Hardt–Moitra Subspace Recovery

Formalization of Corollary 1 in Section 2.2 (`paper-v5.tex:227-229`) of Arias-Castro and Wang,
*RANSAC Algorithms for Subspace Recovery and Subspace Clustering* (`arXiv:1711.11220v5`), proved
unconditionally under standard Lean axioms across all bounded-aspect-ratio regimes (`1 ≤ d`,
`d < p < n`, `m ≤ n`, `d / p ≤ m / n`, `d / p ≤ τ`, `p / n ≤ τ`).

## Main declarations

- `hardtMoitraRecoveryProb_const_lower_bound`: Uniform positive lower bound `c(τ) > 0` on the
  Hardt–Moitra per-iteration success probability `θ₂` and upper bound `c(τ)⁻¹` on the expected
  number of iterations in the regime `d / p ≤ m / n`, `d / p ≤ τ`, `p / n ≤ τ` (`1 ≤ d`,
  `τ < 1`).

## Source correspondence

- Section 2.2 (`paper-v5.tex:227-229`, Corollary 1 to Proposition 2):
  `hardtMoitraRecoveryProb_const_lower_bound`.

## Formalization notes

The statement of Corollary 1 in `paper-v5.tex:227-229` omits `1 ≤ d` (at `d = 0, m = 0`, all
stated hypotheses hold while `θ₂ = 0`); see `README.md` (`## Formalization Notes`) and
`Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_1711_11220

open MeasureTheory ProbabilityTheory TauCeti.Probability

private lemma finset_real_sum_singletons (μ : Measure ℕ) [IsProbabilityMeasure μ] (S : Finset ℕ) :
    ∑ k ∈ S, μ.real {k} = μ.real (S : Set ℕ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.coe_insert, ← Set.singleton_union,
      measureReal_union (Set.disjoint_singleton_left.mpr ha)
        (Finset.measurableSet s) (measure_ne_top _ _) (measure_ne_top _ _)]

private lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos : 0 < 1 + 2 * x := by linarith
  have hinv : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos hexp
  have halg : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  exact hinv.trans halg

private lemma hypergeometric_variance_le_mean {n m p : ℕ} (hp : p < n) (hm : m ≤ n) :
    variance id ((hypergeometricMeasure n m p).map (Nat.cast : ℕ → ℝ)) ≤
      (p : ℝ) * ((m : ℝ) / (n : ℝ)) := by
  rw [variance_id_map_cast_hypergeometricMeasure hm hp.le]
  by_cases hn1 : n ≤ 1
  · have hp0 : p = 0 := by omega
    simp [hp0]
  by_cases hp0 : p = 0
  · simp [hp0]
  set μ : ℝ := (p : ℝ) * ((m : ℝ) / (n : ℝ))
  have hmn_le1 : 1 - (m : ℝ) / (n : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have hmn_sub_nn : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := by
    have : (m : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (show 0 < n by omega))]
      exact Nat.cast_le.mpr hm
    linarith
  have hnp_nn : 0 ≤ ((n : ℝ) - (p : ℝ)) / ((n : ℝ) - 1) := by
    have : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp.le
    have : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (show 1 < n by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hnp_le1 : ((n : ℝ) - (p : ℝ)) / ((n : ℝ) - 1) ≤ 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (show 1 ≤ p by omega)
    have : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (show 1 < n by omega)
    rw [div_le_one (by linarith)]
    linarith
  have hμ_nn : 0 ≤ μ := by positivity
  calc (p : ℝ) * ((m : ℝ) / (n : ℝ)) * (1 - (m : ℝ) / (n : ℝ)) *
        (((n : ℝ) - (p : ℝ)) / ((n : ℝ) - 1))
      = μ * (1 - (m : ℝ) / (n : ℝ)) * (((n : ℝ) - (p : ℝ)) / ((n : ℝ) - 1)) := rfl
    _ ≤ μ * 1 * 1 := by gcongr
    _ = μ := by ring

private lemma large_mean_lower_bound {n m p d : ℕ}
    (hnp : p < n) (hd1 : 1 ≤ d) (hm : m ≤ n)
    (hlarge : (d : ℝ) + 2 * Real.sqrt ((d : ℝ) + 1) ≤ (p : ℝ) * ((m : ℝ) / (n : ℝ))) :
    1 / 4 ≤ hardtMoitraRecoveryProb n m p d := by
  have hp : p ≤ n := hnp.le
  have hmeas_cast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have : IsProbabilityMeasure (hypergeometricMeasure n m p) :=
    isProbabilityMeasure_hypergeometricMeasure hm hp
  set P_R := (hypergeometricMeasure n m p).map (Nat.cast : ℕ → ℝ)
  have : IsProbabilityMeasure P_R := by
    dsimp [P_R]
    infer_instance
  set μ : ℝ := (p : ℝ) * ((m : ℝ) / (n : ℝ))
  set a : ℝ := μ - (d : ℝ)
  have hsqrt_ge : 1 ≤ Real.sqrt ((d : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [show (1 : ℝ) ≤ (d : ℝ) from Nat.one_le_cast.mpr hd1])
  have ha_ge_sqrt : 2 * Real.sqrt ((d : ℝ) + 1) ≤ a := by linarith
  have ha_ge_two : 2 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have ha_sq_ge : 4 * ((d : ℝ) + 1) ≤ a ^ 2 := by
    have hsq := mul_self_le_mul_self (by positivity) ha_ge_sqrt
    have hsq_r : (2 * Real.sqrt ((d : ℝ) + 1)) * (2 * Real.sqrt ((d : ℝ) + 1)) =
        4 * ((d : ℝ) + 1) := by
      calc _ = 4 * (Real.sqrt ((d : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1)) := by ring
        _ = 4 * ((d : ℝ) + 1) := by rw [Real.mul_self_sqrt (by positivity)]
    linarith [show a * a = a ^ 2 by ring]
  have hd_le_a_sq : (d : ℝ) ≤ a ^ 2 / 4 := by linarith
  have ha_le_a_sq : a ≤ a ^ 2 / 2 := by nlinarith only [ha_ge_two]
  have hmean_eq : ∫ x, x ∂P_R = μ := by
    have h1 := integral_id_map_cast_hypergeometricMeasure (N := n) (K := m) (n := p) hm hp
    convert h1 using 1
    ring
  have hvar_le_μ : variance id P_R ≤ μ := hypergeometric_variance_le_mean hnp hm
  have hvar_le : variance id P_R ≤ 3 / 4 * a ^ 2 := by
    linarith [show μ = (d : ℝ) + a by simp [a]]
  have hmemLp : MemLp id 2 P_R := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact integrable_map_cast_hypergeometricMeasure (fun x : ℝ ↦ x ^ 2) n m p
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmemLp ha_pos
  simp only [id_eq] at hcheb
  rw [hmean_eq] at hcheb
  have hreal_cheb : P_R.real {x : ℝ | a ≤ |x - μ|} ≤ 3 / 4 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg id P_R) (sq_nonneg a))] at h1
    exact h1.trans ((div_le_iff₀ (sq_pos_of_pos ha_pos)).mpr (by linarith))
  have hle_d : (hypergeometricMeasure n m p).real {k | k ≤ d} ≤ 3 / 4 := by
    have hmeas_S : MeasurableSet {x : ℝ | a ≤ |x - μ|} :=
      measurableSet_le measurable_const (measurable_id.sub measurable_const).norm
    have hmap : (hypergeometricMeasure n m p).real {k : ℕ | a ≤ |(k : ℝ) - μ|} =
        P_R.real {x : ℝ | a ≤ |x - μ|} := by
      dsimp [P_R]
      rw [Measure.real, Measure.real, Measure.map_apply hmeas_cast hmeas_S]
      rfl
    have hsub : {k : ℕ | k ≤ d} ⊆ {k : ℕ | a ≤ |(k : ℝ) - μ|} := by
      intro k hk
      simp only [Set.mem_ofPred_eq] at hk ⊢
      have hkd : (k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hk
      rw [abs_of_nonpos (by linarith), neg_sub]
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hmap.le.trans hreal_cheb)
  have hcompl : ({k : ℕ | d + 1 ≤ k}) = ({k : ℕ | k ≤ d})ᶜ := by
    ext k
    simp [not_le]
  rw [hardtMoitraRecoveryProb_def, hcompl, measureReal_compl MeasurableSet.of_discrete,
    probReal_univ]
  linarith

private lemma singleton_eq_prod_factors {n m p k : ℕ}
    (hm : m ≤ n) (hp : p ≤ n) (hkp : k ≤ p) :
    (hypergeometricMeasure n m p).real {k} =
      (p.choose k : ℝ) * (∏ i ∈ Finset.range k, (((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ))) *
        (∏ j ∈ Finset.range (p - k), (((n - m - j : ℕ) : ℝ) / ((n - k - j : ℕ) : ℝ))) := by
  rw [hypergeometricMeasure_real_singleton hm k,
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hkp)),
    Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hdesc_n_split : (∏ i ∈ Finset.range p, ((n - i : ℕ) : ℝ)) =
      (∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ)) *
        (∏ j ∈ Finset.range (p - k), ((n - k - j : ℕ) : ℝ)) := by
    conv_lhs => rw [(Nat.add_sub_of_le hkp).symm, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.sub_sub]
  have hn_choose_pos : (0 : ℝ) < (n.choose p : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hp)
  have h1_pos : (0 : ℝ) < ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) :=
    Finset.prod_pos fun i hi ↦ Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)
  have h2_pos : (0 : ℝ) < ∏ j ∈ Finset.range (p - k), ((n - k - j : ℕ) : ℝ) :=
    Finset.prod_pos fun j hj ↦ Nat.cast_pos.mpr (by have := Finset.mem_range.mp hj; omega)
  rw [div_eq_iff hn_choose_pos.ne']
  field_simp [h1_pos.ne', h2_pos.ne']
  have hdf (a b : ℕ) : (∏ i ∈ Finset.range b, ((a - i : ℕ) : ℝ)) = (a.descFactorial b : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rw [mul_assoc _ (∏ x ∈ Finset.range k, _), ← hdesc_n_split, hdf n p, hdf m k, hdf (n - m) (p - k)]
  have hnat_id : m.choose k * (n - m).choose (p - k) * n.descFactorial p =
      p.choose k * m.descFactorial k * (n - m).descFactorial (p - k) * n.choose p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, ← Nat.choose_mul_factorial_mul_factorial hkp]
    ring
  exact_mod_cast hnat_id

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma tail_prod_ge_of_const_lower {n m p d : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hfac : ∀ j ∈ Finset.range (p - (d + 1)),
      c ≤ ((n - m - j : ℕ) : ℝ) / ((n - (d + 1) - j : ℕ) : ℝ)) :
    c ^ (p - (d + 1)) ≤ ∏ j ∈ Finset.range (p - (d + 1)),
      (((n - m - j : ℕ) : ℝ) / ((n - (d + 1) - j : ℕ) : ℝ)) := by
  have hrew : c ^ (p - (d + 1)) = ∏ _j ∈ Finset.range (p - (d + 1)), c := by
    simp [Finset.prod_const, Finset.card_range]
  rw [hrew]
  exact finset_prod_le_prod _ _ _ (fun _ _ ↦ hc0) hfac

private lemma lead_succ_choose_mul_prod_ge {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {D₀ n m p d : ℕ} (hnp : p < n) (hd1 : 1 ≤ d) (hdD₀ : d < D₀) (hm : m ≤ n)
    (hdp_lt : d < p) (hdm_lt : d < m)
    (hdp_le : (d : ℝ) ≤ τ * (p : ℝ)) (hdm_le : (d : ℝ) ≤ τ * (m : ℝ))
    (hmean : (d : ℝ) ≤ (p : ℝ) * ((m : ℝ) / (n : ℝ))) :
    (1 - τ) ^ (2 * D₀) / (D₀.factorial : ℝ) ≤
      (p.choose (d + 1) : ℝ) *
        ∏ i ∈ Finset.range (d + 1), (((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1mτ_pos : 0 < 1 - τ := by linarith
  have hch_ge :
      ((1 - τ) * (p : ℝ)) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ (p.choose (d + 1) : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))), mul_comm, ← Nat.cast_mul,
      mul_comm (p.choose (d + 1)), ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hrew : ((p : ℝ) * (1 - τ)) ^ (d + 1) =
        ∏ _i ∈ Finset.range (d + 1), ((1 - τ) * (p : ℝ)) := by
      simp [Finset.prod_const, Finset.card_range, mul_comm]
    rw [hrew]
    refine finset_prod_le_prod (Finset.range (d + 1)) _ _ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_sub (hid.trans hdp_lt.le)]
    have : (i : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hid
    linarith
  have hmprod_ge : ((1 - τ) * (m : ℝ) / (n : ℝ)) ^ (d + 1) ≤
      ∏ i ∈ Finset.range (d + 1), (((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := by
    have hrew : ((1 - τ) * (m : ℝ) / (n : ℝ)) ^ (d + 1) =
        ∏ _i ∈ Finset.range (d + 1), ((1 - τ) * (m : ℝ) / (n : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hrew]
    refine finset_prod_le_prod (Finset.range (d + 1)) _ _ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hn_pos hni_pos, Nat.cast_sub (hid.trans hdm_lt.le),
      Nat.cast_sub (hid.trans (hdp_lt.le.trans hnp.le))]
    have hi_le_d : (i : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hid
    have hi_le_n : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hid.trans (hdp_lt.le.trans hnp.le))
    have hi_le_m : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hid.trans hdm_lt.le)
    have h1 : (1 - τ) * (m : ℝ) ≤ (m : ℝ) - (i : ℝ) := by linarith
    have h2 : (n : ℝ) - (i : ℝ) ≤ (n : ℝ) := by linarith
    have h3 : 0 ≤ (n : ℝ) - (i : ℝ) := by linarith
    have h4 : 0 ≤ (m : ℝ) - (i : ℝ) := by linarith
    exact mul_le_mul h1 h2 h3 h4
  have hfac_le : ((d + 1).factorial : ℝ) ≤ (D₀.factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le hdD₀)
  have hμ_ge_one : 1 ≤ (p : ℝ) * ((m : ℝ) / (n : ℝ)) := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    linarith
  have hpow_ge : (1 - τ) ^ (2 * D₀) ≤
      (((1 - τ) * (p : ℝ)) * ((1 - τ) * (m : ℝ) / (n : ℝ))) ^ (d + 1) := by
    have hbase : (1 - τ) ^ 2 ≤ ((1 - τ) * (p : ℝ)) * ((1 - τ) * (m : ℝ) / (n : ℝ)) := by
      have heq : ((1 - τ) * (p : ℝ)) * ((1 - τ) * (m : ℝ) / (n : ℝ)) =
          (1 - τ) ^ 2 * ((p : ℝ) * ((m : ℝ) / (n : ℝ))) := by ring
      rw [heq]
      nlinarith only [hμ_ge_one, sq_nonneg (1 - τ)]
    have h1 : (1 - τ) ^ (2 * D₀) ≤ (1 - τ) ^ (2 * (d + 1)) :=
      pow_le_pow_of_le_one h1mτ_pos.le (by linarith) (by omega)
    have h2 : (1 - τ) ^ (2 * (d + 1)) = ((1 - τ) ^ 2) ^ (d + 1) := by rw [pow_mul]
    exact h1.trans (h2 ▸ pow_le_pow_left₀ (sq_nonneg _) hbase (d + 1))
  calc (1 - τ) ^ (2 * D₀) / (D₀.factorial : ℝ)
      ≤ (((1 - τ) * (p : ℝ)) * ((1 - τ) * (m : ℝ) / (n : ℝ))) ^ (d + 1) /
          ((d + 1).factorial : ℝ) :=
          div_le_div₀ (by positivity) hpow_ge
            (Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))) hfac_le
    _ = (((1 - τ) * (p : ℝ)) ^ (d + 1) / ((d + 1).factorial : ℝ)) *
          ((1 - τ) * (m : ℝ) / (n : ℝ)) ^ (d + 1) := by rw [mul_pow]; ring
    _ ≤ (p.choose (d + 1) : ℝ) *
          ∏ i ∈ Finset.range (d + 1), (((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := by gcongr

private lemma small_d_small_mean_lower_bound {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {D₀ : ℕ} (hD₀ : 1 ≤ D₀) :
    ∃ c > 0, ∀ {n p d m : ℕ},
      p < n → 1 ≤ d → d < p → d < D₀ → m ≤ n →
      (d : ℝ) / (p : ℝ) ≤ (m : ℝ) / (n : ℝ) →
      (d : ℝ) / (p : ℝ) ≤ τ → (p : ℝ) / (n : ℝ) ≤ τ →
      (p : ℝ) * ((m : ℝ) / (n : ℝ)) < (d : ℝ) + 2 * Real.sqrt ((d : ℝ) + 1) →
      c ≤ hardtMoitraRecoveryProb n m p d := by
  set M₀ : ℝ := (D₀ : ℝ) + 2 * Real.sqrt ((D₀ : ℝ) + 1)
  have hM₀_pos : 1 < M₀ := by
    have h1 : (1 : ℝ) ≤ (D₀ : ℝ) := Nat.one_le_cast.mpr hD₀
    have h2 : 1 ≤ Real.sqrt ((D₀ : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith)
    dsimp [M₀]
    linarith
  let P₁ : ℕ := Nat.ceil (2 * M₀ / (1 - τ)) + 4
  let N₁ : ℕ := 2 * P₁ ^ 2 + 2
  have hP₁_ge : 4 ≤ P₁ := by omega
  let c_fin : ℝ := (1 : ℝ) / ((N₁ : ℝ) ^ N₁)
  let c_mid : ℝ := (1 / (2 * (P₁ : ℝ))) ^ P₁
  let c_tail : ℝ := ((1 - τ) ^ (2 * D₀) / ((D₀.factorial : ℝ))) * Real.exp (-2 * M₀ / (1 - τ))
  refine ⟨min c_fin (min c_mid c_tail), ?_, ?_⟩
  · have : 0 < 1 - τ := by linarith
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  · intro n p d m hpn hd1 hdp hdD₀ hmn h_ratio hdp_τ hpn_τ hsmall
    have : IsProbabilityMeasure (hypergeometricMeasure n m p) :=
      isProbabilityMeasure_hypergeometricMeasure hmn hpn.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdp_le : (d : ℝ) ≤ τ * (p : ℝ) := (div_le_iff₀ hp_pos).mp hdp_τ
    have hpn_le : (p : ℝ) ≤ τ * (n : ℝ) := (div_le_iff₀ hn_pos).mp hpn_τ
    have hdn_le : (d : ℝ) * (n : ℝ) ≤ (m : ℝ) * (p : ℝ) :=
      (div_le_div_iff₀ hp_pos hn_pos).mp h_ratio
    have hdm_le : (d : ℝ) ≤ τ * (m : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hp_pos
      calc (d : ℝ) * (p : ℝ) ≤ (d : ℝ) * (τ * (n : ℝ)) := by gcongr
        _ = τ * ((d : ℝ) * (n : ℝ)) := by ring
        _ ≤ τ * ((m : ℝ) * (p : ℝ)) := by gcongr
        _ = (τ * (m : ℝ)) * (p : ℝ) := by ring
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hdm_lt : d < m := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith only [hdm_le, hd_pos, hτ0]
      have : τ * (m : ℝ) < (m : ℝ) := by nlinarith only [hτ1, hm_pos]
      exact Nat.cast_lt.mp (show (d : ℝ) < (m : ℝ) by linarith only [hdm_le, this])
    have hmean : (d : ℝ) ≤ (p : ℝ) * ((m : ℝ) / (n : ℝ)) := by
      have : (d : ℝ) ≤ (m : ℝ) * (p : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hdn_le
      linarith [show (p : ℝ) * ((m : ℝ) / (n : ℝ)) = (m : ℝ) * (p : ℝ) / (n : ℝ) by ring]
    have hμ_lt_M₀ : (p : ℝ) * ((m : ℝ) / (n : ℝ)) < M₀ := by
      have hd_le : (d : ℝ) ≤ (D₀ : ℝ) := Nat.cast_le.mpr hdD₀.le
      have hsq_le : Real.sqrt ((d : ℝ) + 1) ≤ Real.sqrt ((D₀ : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      dsimp [M₀]
      linarith
    have hP₁_pos : (0 : ℝ) < (P₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hp_small : p ≤ P₁
    · by_cases hn_small : n ≤ N₁
      · refine (min_le_left _ _).trans ?_
        let k₀ : ℕ := max (d + 1) (p - (n - m))
        have hk₀_le_p : k₀ ≤ p := max_le (Nat.succ_le_of_lt hdp) (Nat.sub_le _ _)
        have hk₀_le_m : k₀ ≤ m := max_le (Nat.succ_le_of_lt hdm_lt) (by omega)
        have hrem_le : p - k₀ ≤ n - m := by dsimp [k₀]; omega
        have hk₀_le_prob :
            (hypergeometricMeasure n m p).real {k₀} ≤ hardtMoitraRecoveryProb n m p d := by
          rw [hardtMoitraRecoveryProb_def]
          exact measureReal_mono (fun j hj ↦ by
            simp only [Set.mem_singleton_iff] at hj
            simp only [Set.mem_ofPred_eq, hj]
            exact le_max_left _ _) (measure_ne_top _ _)
        refine le_trans ?_ hk₀_le_prob
        rw [hypergeometricMeasure_real_singleton hmn k₀,
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hk₀_le_p))]
        have hnum_ge : (1 : ℝ) ≤ (m.choose k₀ : ℝ) * ((n - m).choose (p - k₀) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.choose_pos hk₀_le_m) (Nat.choose_pos hrem_le)
        have hden_le : (n.choose p : ℝ) ≤ (N₁ : ℝ) ^ N₁ := by
          exact_mod_cast (Nat.choose_le_pow n p).trans ((Nat.pow_le_pow_left hn_small p).trans
            (Nat.pow_le_pow_right (by omega) (hpn.le.trans hn_small)))
        have hden_pos : (0 : ℝ) < (n.choose p : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hpn.le)
        calc c_fin = 1 / ((N₁ : ℝ) ^ N₁) := rfl
          _ ≤ 1 / (n.choose p : ℝ) := one_div_le_one_div_of_le hden_pos hden_le
          _ ≤ (m.choose k₀ : ℝ) * ((n - m).choose (p - k₀) : ℝ) / (n.choose p : ℝ) :=
              div_le_div_of_nonneg_right hnum_ge hden_pos.le
      · push Not at hn_small
        refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
        have hPp_le : (hypergeometricMeasure n m p).real {p} ≤ hardtMoitraRecoveryProb n m p d := by
          rw [hardtMoitraRecoveryProb_def]
          exact measureReal_mono (fun j hj ↦ by
            simp only [Set.mem_singleton_iff] at hj
            simp only [Set.mem_ofPred_eq]
            omega)
            (measure_ne_top _ _)
        refine le_trans ?_ hPp_le
        rw [singleton_eq_prod_factors (k := p) hmn hpn.le (le_refl p),
          Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Finset.prod_range_zero, mul_one]
        have hn_gt : 2 * (P₁ : ℝ) ^ 2 + 2 < (n : ℝ) := by exact_mod_cast hn_small
        have hfac : ∀ i ∈ Finset.range p,
            1 / (2 * (P₁ : ℝ)) ≤ ((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) := by
          intro i hi
          have hip : i < p := Finset.mem_range.mp hi
          have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hi_le : (i : ℝ) ≤ (P₁ : ℝ) := Nat.cast_le.mpr (hip.le.trans hp_small)
          have h1_le_d : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
          have hn_le_mp : (n : ℝ) ≤ (m : ℝ) * (P₁ : ℝ) := by
            calc (n : ℝ) = 1 * (n : ℝ) := by ring
              _ ≤ (d : ℝ) * (n : ℝ) := by gcongr
              _ ≤ (m : ℝ) * (p : ℝ) := hdn_le
              _ ≤ (m : ℝ) * (P₁ : ℝ) := by gcongr
          have him : i ≤ m := Nat.cast_le.mp
            (show (i : ℝ) ≤ (m : ℝ) by nlinarith only [hn_gt, hi_le, hn_le_mp, hP₁_pos])
          rw [div_le_div_iff₀ (by positivity) hni_pos, one_mul,
            Nat.cast_sub him, Nat.cast_sub (show i ≤ n by omega)]
          nlinarith only [hn_gt, hi_le, hn_le_mp, hP₁_pos]
        have hprod_ge : (1 / (2 * (P₁ : ℝ))) ^ p ≤
            ∏ i ∈ Finset.range p, (((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := by
          have hrew : (1 / (2 * (P₁ : ℝ))) ^ p =
              ∏ _i ∈ Finset.range p, (1 / (2 * (P₁ : ℝ))) := by
            simp [Finset.prod_const, Finset.card_range]
          rw [hrew]
          exact finset_prod_le_prod _ _ _ (fun _ _ ↦ by positivity) hfac
        have hP₁_ge4 : (4 : ℝ) ≤ (P₁ : ℝ) := Nat.cast_le.mpr hP₁_ge
        have hpow_ge : (1 / (2 * (P₁ : ℝ))) ^ P₁ ≤ (1 / (2 * (P₁ : ℝ))) ^ p :=
          pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
            hp_small
        exact hpow_ge.trans hprod_ge
    · push Not at hp_small
      refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      have hPd1_le :
          (hypergeometricMeasure n m p).real {d + 1} ≤ hardtMoitraRecoveryProb n m p d := by
        rw [hardtMoitraRecoveryProb_def]
        exact measureReal_mono
          (fun j hj ↦ by simp only [Set.mem_singleton_iff] at hj; simp [hj]) (measure_ne_top _ _)
      refine le_trans ?_ hPd1_le
      have h1mτ_pos : 0 < 1 - τ := by linarith
      have hp_gt : 2 * M₀ / (1 - τ) < (p : ℝ) := by
        have h1 : 2 * M₀ / (1 - τ) ≤ (Nat.ceil (2 * M₀ / (1 - τ)) : ℝ) := Nat.le_ceil _
        have h2 : (P₁ : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hp_small
        have h3 : (Nat.ceil (2 * M₀ / (1 - τ)) : ℝ) + 4 = (P₁ : ℝ) := by simp [P₁]
        linarith
      set x : ℝ := M₀ / ((1 - τ) * (p : ℝ))
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 * M₀ < (p : ℝ) * (1 - τ) := (div_lt_iff₀ h1mτ_pos).mp hp_gt
        linarith
      have hm_le_M₀ : (m : ℝ) ≤ M₀ * (n : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have h1 := mul_lt_mul_of_pos_right hμ_lt_M₀ hn_pos
        have heq : (p : ℝ) * ((m : ℝ) / (n : ℝ)) * (n : ℝ) = (m : ℝ) * (p : ℝ) := by
          field_simp [hn_pos.ne']
        linarith
      have hmn_lt_half : (m : ℝ) / (n : ℝ) < (1 - τ) / 2 := by
        have h1 : (m : ℝ) / (n : ℝ) ≤ M₀ / (p : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hp_pos]
          exact (le_div_iff₀ hp_pos).mp hm_le_M₀
        have h2 : M₀ / (p : ℝ) < (1 - τ) / 2 := by
          rw [div_lt_iff₀ hp_pos]
          have hlt := (div_lt_iff₀ h1mτ_pos).mp hp_gt
          linarith
        linarith
      rw [singleton_eq_prod_factors (k := d + 1) hmn hpn.le (Nat.succ_le_of_lt hdp)]
      have hlead := lead_succ_choose_mul_prod_ge hτ0 hτ1 hpn hd1 hdD₀ hmn
        hdp hdm_lt hdp_le hdm_le hmean
      have htail_prod := tail_prod_ge_of_const_lower (c := 1 - x) (n := n) (m := m) (p := p)
        (d := d) (by linarith)
        (fun j hj ↦ by
          have hjp : j < p - (d + 1) := Finset.mem_range.mp hj
          have hden_pos : (0 : ℝ) < ((n - (d + 1) - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hnm_ge_j : j ≤ n - m := by
            have hm_lt_n : (m : ℝ) < ((1 - τ) / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hmn_lt_half
            have : (p : ℝ) ≤ (n : ℝ) - (m : ℝ) := by nlinarith only [hm_lt_n, hpn_le, hτ0, hn_pos]
            have hp_le_nm : p ≤ n - m :=
              (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_sub hmn]; exact this)
            exact show j ≤ n - m by omega
          rw [le_div_iff₀ hden_pos, Nat.cast_sub hnm_ge_j, Nat.cast_sub hmn,
            Nat.cast_sub (R := ℝ) (by omega), Nat.cast_sub (R := ℝ) (by omega)]
          have hnp_ge : (1 - τ) * (n : ℝ) ≤ (n : ℝ) - (p : ℝ) := by linarith
          have hnp_pos : 0 < (n : ℝ) - (p : ℝ) := by
            linarith [show (p : ℝ) < (n : ℝ) by exact_mod_cast hpn]
          have hratio_le : (m : ℝ) / ((n : ℝ) - (p : ℝ)) ≤ x := by
            rw [div_le_iff₀ hnp_pos]
            have hx_eq : x * ((n : ℝ) - (p : ℝ)) =
                (M₀ / (p : ℝ)) * (((n : ℝ) - (p : ℝ)) / (1 - τ)) := by
              dsimp [x]
              field_simp [hp_pos.ne', h1mτ_pos.ne']
            rw [hx_eq]
            have h1 : (n : ℝ) ≤ ((n : ℝ) - (p : ℝ)) / (1 - τ) := by
              rw [le_div_iff₀ h1mτ_pos]
              linarith
            calc (m : ℝ) ≤ (M₀ / (p : ℝ)) * (n : ℝ) := by convert hm_le_M₀ using 1; ring
              _ ≤ (M₀ / (p : ℝ)) * (((n : ℝ) - (p : ℝ)) / (1 - τ)) := by gcongr
          have hden_ge : (n : ℝ) - (p : ℝ) ≤ (n : ℝ) - ((d : ℝ) + 1) - (j : ℝ) := by
            have hjdp : (j : ℝ) + ((d : ℝ) + 1) ≤ (p : ℝ) := by
              exact_mod_cast (show j + (d + 1) ≤ p by omega)
            linarith
          have hm_le_xden : (m : ℝ) ≤ x * ((n : ℝ) - ((d : ℝ) + 1) - (j : ℝ)) := by
            have : (m : ℝ) ≤ x * ((n : ℝ) - (p : ℝ)) := (div_le_iff₀ hnp_pos).mp hratio_le
            nlinarith only [this, hden_ge, hx0]
          have hdiff_ge : (d : ℝ) + 1 ≤ (m : ℝ) := by
            exact_mod_cast Nat.add_one_le_iff.mpr hdm_lt
          have hd1_cast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by
            push_cast
            rfl
          rw [hd1_cast]
          have hlin : (1 - x) * ((n : ℝ) - ((d : ℝ) + 1) - (j : ℝ)) =
              (n : ℝ) - ((d : ℝ) + 1) - (j : ℝ) - x * ((n : ℝ) - ((d : ℝ) + 1) - (j : ℝ)) := by ring
          linarith)
      have hexp_ge : Real.exp (-2 * M₀ / (1 - τ)) ≤ (1 - x) ^ (p - (d + 1)) := by
        have h2 : (Real.exp (-2 * x)) ^ (p - (d + 1)) ≤ (1 - x) ^ (p - (d + 1)) :=
          pow_le_pow_left₀ (Real.exp_nonneg _) (one_sub_ge_exp_neg_two_mul hx0 hx1) _
        rw [← Real.exp_nat_mul] at h2
        refine (Real.exp_le_exp.mpr ?_).trans h2
        have hp_sub_le : ((p - (d + 1) : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (by omega)
        have hmul_eq : (p : ℝ) * (-2 * x) = -2 * M₀ / (1 - τ) := by
          simp only [x]
          field_simp [hp_pos.ne', h1mτ_pos.ne']
        calc -2 * M₀ / (1 - τ) = (p : ℝ) * (-2 * x) := hmul_eq.symm
          _ ≤ ((p - (d + 1) : ℕ) : ℝ) * (-2 * x) :=
              mul_le_mul_of_nonpos_right hp_sub_le (by linarith)
      calc c_tail = ((1 - τ) ^ (2 * D₀) / (D₀.factorial : ℝ)) *
              Real.exp (-2 * M₀ / (1 - τ)) := rfl
        _ ≤ ((p.choose (d + 1) : ℝ) *
              ∏ i ∈ Finset.range (d + 1), (((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ))) *
            (∏ j ∈ Finset.range (p - (d + 1)),
              (((n - m - j : ℕ) : ℝ) / ((n - (d + 1) - j : ℕ) : ℝ))) := by
          gcongr
          exact hexp_ge.trans htail_prod

private lemma large_d_params {τ M S : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hM : M = 64 / (1 - τ) ^ 2) {n m p d : ℕ} (hS : S = Real.sqrt (d : ℝ))
    (hpn : p < n) (hdp : d < p) (_hmn : m ≤ n)
    (h_ratio : (d : ℝ) / (p : ℝ) ≤ (m : ℝ) / (n : ℝ))
    (hdp_τ : (d : ℝ) / (p : ℝ) ≤ τ) (_hpn_τ : (p : ℝ) / (n : ℝ) ≤ τ)
    (hsmall : (p : ℝ) * ((m : ℝ) / (n : ℝ)) < (d : ℝ) + 2 * Real.sqrt ((d : ℝ) + 1))
    (hS_ge : 12 * M ≤ S) :
    0 < 1 - τ ∧ 64 ≤ M ∧ 768 ≤ S ∧ 0 < S ∧ (0 : ℝ) < (d : ℝ) ∧ S ^ 2 = (d : ℝ) ∧
      S ≤ (d : ℝ) ∧ (0 : ℝ) < (p : ℝ) ∧ (0 : ℝ) < (n : ℝ) ∧
      (d : ℝ) * (n : ℝ) ≤ (m : ℝ) * (p : ℝ) ∧ (d : ℝ) ≤ (p : ℝ) ∧ (d : ℝ) ≤ (m : ℝ) ∧
      (d : ℝ) ≤ (p : ℝ) * ((m : ℝ) / (n : ℝ)) ∧
      (p : ℝ) * ((m : ℝ) / (n : ℝ)) < (d : ℝ) + 4 * S ∧
      32 / M ≤ 1 - (m : ℝ) / (n : ℝ) := by
  have h1mτ : 0 < 1 - τ := by linarith
  have hM64 : 64 ≤ M := by
    rw [hM, le_div_iff₀ (sq_pos_of_pos h1mτ)]
    nlinarith only [hτ0, h1mτ]
  have hS768 : 768 ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    by_contra! hle
    have h0 : d = 0 := Nat.cast_eq_zero.mp (le_antisymm hle (Nat.cast_nonneg d))
    simp [hS, h0] at hS768
    linarith
  have hSsq : S ^ 2 = (d : ℝ) := by
    rw [hS]
    exact Real.sq_sqrt hdpos.le
  have hSled : S ≤ (d : ℝ) := by nlinarith only [hS768, hSsq]
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdn_le : (d : ℝ) * (n : ℝ) ≤ (m : ℝ) * (p : ℝ) :=
    (div_le_div_iff₀ hppos hnpos).mp h_ratio
  have hd_le_p : (d : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hdp.le
  have hd_le_m : (d : ℝ) ≤ (m : ℝ) := le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpn.le) hdpos.le).trans hdn_le) hppos
  have hsqrt_d1 : Real.sqrt ((d : ℝ) + 1) ≤ 2 * S := by
    have h1 : Real.sqrt ((d : ℝ) + 1) ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (4 * (d : ℝ)) = 2 * S := by
      rw [show (4 : ℝ) * (d : ℝ) = 2 ^ 2 * (d : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), ← hS]
    linarith
  have hμ_ge : (d : ℝ) ≤ (p : ℝ) * ((m : ℝ) / (n : ℝ)) := by
    have h1 : (d : ℝ) ≤ (m : ℝ) * (p : ℝ) / (n : ℝ) := (le_div_iff₀ hnpos).mpr hdn_le
    linarith [show (p : ℝ) * ((m : ℝ) / (n : ℝ)) = (m : ℝ) * (p : ℝ) / (n : ℝ) by ring]
  have hμ_lt : (p : ℝ) * ((m : ℝ) / (n : ℝ)) < (d : ℝ) + 4 * S := by linarith
  have h64M_eq : 64 / M = (1 - τ) ^ 2 := by
    rw [hM]
    field_simp [h1mτ.ne']
  have h64M_le : 64 / M ≤ 1 - τ := by nlinarith only [h64M_eq, hτ0, h1mτ]
  have hmn_lt : (m : ℝ) / (n : ℝ) < τ + 4 / S := by
    have h1 : ((p : ℝ) * ((m : ℝ) / (n : ℝ))) / (p : ℝ) = (m : ℝ) / (n : ℝ) := by
      field_simp [hppos.ne']
    rw [← h1]
    have h2 := div_lt_div_of_pos_right hμ_lt hppos
    have h3 : ((d : ℝ) + 4 * S) / (p : ℝ) = (d : ℝ) / (p : ℝ) + 4 * S / (p : ℝ) := add_div _ _ _
    have h4 : 4 * S / (p : ℝ) ≤ 4 / S := by
      rw [div_le_div_iff₀ hppos hSpos]
      nlinarith only [hSsq, hd_le_p]
    linarith
  have h1m_mn : 32 / M ≤ 1 - (m : ℝ) / (n : ℝ) := by
    have h3 : 4 / S ≤ 32 / M := by
      rw [div_le_div_iff₀ hSpos (by positivity)]
      linarith only [hM64, hS_ge]
    linarith [show 32 / M + 32 / M = 64 / M by ring]
  exact ⟨h1mτ, hM64, hS768, hSpos, hdpos, hSsq, hSled, hppos, hnpos, hdn_le, hd_le_p,
    hd_le_m, hμ_ge, hμ_lt, h1m_mn⟩

private lemma poly_step_bounds {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) :
    (1 - (6 + 2 * M) * ε) * ((1 + M * ε) * (1 + ε)) ≤ (1 - M * ε) * (1 - ε) ^ 2 ∧
    (1 - (6 + 2 * M) * ε) * (1 + ε) ^ 3 ≤ (1 - M * ε) * (1 - ε) ^ 2 := by
  constructor
  · have h1 : 0 ≤ 3 * ε + (2 * M ^ 2 + 9 * M + 7) * ε ^ 2 + (2 * M ^ 2 + 5 * M) * ε ^ 3 := by
      positivity
    linarith [show (1 - M * ε) * (1 - ε) ^ 2 - (1 - (6 + 2 * M) * ε) * ((1 + M * ε) * (1 + ε)) =
      3 * ε + (2 * M ^ 2 + 9 * M + 7) * ε ^ 2 + (2 * M ^ 2 + 5 * M) * ε ^ 3 by ring]
  · have h1 : 0 ≤ (M + 1) * ε + (8 * M + 16) * ε ^ 2 +
        (5 * M + 17) * ε ^ 3 + (2 * M + 6) * ε ^ 4 := by positivity
    linarith [show (1 - M * ε) * (1 - ε) ^ 2 - (1 - (6 + 2 * M) * ε) * (1 + ε) ^ 3 =
      (M + 1) * ε + (8 * M + 16) * ε ^ 2 + (5 * M + 17) * ε ^ 3 + (2 * M + 6) * ε ^ 4 by ring]

private lemma adjacent_step_combine {M ε Q P_k P_k1 L R : ℝ}
    (hQ : 0 < Q) (h1pε : 0 < 1 + ε) (h1Mε : 0 < 1 + M * ε)
    (hPk_nn : 0 ≤ P_k) (hPk1_nn : 0 ≤ P_k1)
    (hpoly1 : (1 - (6 + 2 * M) * ε) * ((1 + M * ε) * (1 + ε)) ≤ (1 - M * ε) * (1 - ε) ^ 2)
    (hpoly2 : (1 - (6 + 2 * M) * ε) * (1 + ε) ^ 3 ≤ (1 - M * ε) * (1 - ε) ^ 2)
    (hnorm : L * P_k1 = R * P_k)
    (hL_lo : (1 - M * ε) * (1 - ε) ^ 2 * Q * P_k1 ≤ L * P_k1)
    (hL_hi : L * P_k1 ≤ (1 + M * ε) * (1 + ε) * Q * P_k1)
    (hR_lo : (1 - M * ε) * (1 - ε) ^ 2 * Q * P_k ≤ R * P_k)
    (hR_hi : R * P_k ≤ (1 + ε) ^ 3 * Q * P_k) :
    (1 - (6 + 2 * M) * ε) * P_k ≤ P_k1 ∧ (1 - (6 + 2 * M) * ε) * P_k1 ≤ P_k := by
  constructor
  · have hcomb : (1 - M * ε) * (1 - ε) ^ 2 * P_k * Q ≤ (1 + M * ε) * (1 + ε) * P_k1 * Q := by
      linarith
    have hcomb' := le_of_mul_le_mul_right hcomb hQ
    have hstep1 : (1 - (6 + 2 * M) * ε) * P_k * ((1 + M * ε) * (1 + ε)) ≤
        P_k1 * ((1 + M * ε) * (1 + ε)) := by
      calc (1 - (6 + 2 * M) * ε) * P_k * ((1 + M * ε) * (1 + ε))
          = ((1 - (6 + 2 * M) * ε) * ((1 + M * ε) * (1 + ε))) * P_k := by ring
        _ ≤ ((1 - M * ε) * (1 - ε) ^ 2) * P_k := mul_le_mul_of_nonneg_right hpoly1 hPk_nn
        _ ≤ (1 + M * ε) * (1 + ε) * P_k1 := hcomb'
        _ = P_k1 * ((1 + M * ε) * (1 + ε)) := by ring
    exact le_of_mul_le_mul_right hstep1 (mul_pos h1Mε h1pε)
  · have hcomb : (1 - M * ε) * (1 - ε) ^ 2 * P_k1 * Q ≤ (1 + ε) ^ 3 * P_k * Q := by
      linarith
    have hcomb' := le_of_mul_le_mul_right hcomb hQ
    have hstep2 : (1 - (6 + 2 * M) * ε) * P_k1 * ((1 + ε) ^ 3) ≤ P_k * ((1 + ε) ^ 3) := by
      calc (1 - (6 + 2 * M) * ε) * P_k1 * ((1 + ε) ^ 3)
          = ((1 - (6 + 2 * M) * ε) * ((1 + ε) ^ 3)) * P_k1 := by ring
        _ ≤ ((1 - M * ε) * (1 - ε) ^ 2) * P_k1 := mul_le_mul_of_nonneg_right hpoly2 hPk1_nn
        _ ≤ (1 + ε) ^ 3 * P_k := hcomb'
        _ = P_k * ((1 + ε) ^ 3) := by ring
    exact le_of_mul_le_mul_right hstep2 (pow_pos h1pε 3)

private lemma large_d_adjacent_step {τ M S : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hM : M = 64 / (1 - τ) ^ 2) {n m p d k : ℕ} (hS : S = Real.sqrt (d : ℝ))
    (hpn : p < n) (hdp : d < p) (hmn : m ≤ n)
    (h_ratio : (d : ℝ) / (p : ℝ) ≤ (m : ℝ) / (n : ℝ))
    (hdp_τ : (d : ℝ) / (p : ℝ) ≤ τ) (hpn_τ : (p : ℝ) / (n : ℝ) ≤ τ)
    (hsmall : (p : ℝ) * ((m : ℝ) / (n : ℝ)) < (d : ℝ) + 2 * Real.sqrt ((d : ℝ) + 1))
    (hS_ge : (12 + 4 * M) * M ≤ S)
    (hk_lo : (d : ℝ) - 4 * S ≤ (k : ℝ)) (hk_hi : (k : ℝ) ≤ (d : ℝ) + 8 * S) :
    (1 - (6 + 2 * M) * (M / S)) * (hypergeometricMeasure n m p).real {k} ≤
      (hypergeometricMeasure n m p).real {k + 1} ∧
    (1 - (6 + 2 * M) * (M / S)) * (hypergeometricMeasure n m p).real {k + 1} ≤
      (hypergeometricMeasure n m p).real {k} := by
  have h1mτ_pos : 0 < 1 - τ := by linarith
  have hM_pos : 0 < M := by rw [hM]; positivity
  have hS_ge12 : 12 * M ≤ S := by nlinarith only [hS_ge, hM_pos]
  obtain ⟨_, hM_ge64, hS_ge768, hS_pos, hd_pos, hS_sq, hS_le_d, hp_pos, hn_pos,
    hdn_le, hd_le_p, hd_le_m, hμ_ge_d, hμ_lt, h1m_mn⟩ :=
    large_d_params hτ0 hτ1 hM hS hpn hdp hmn h_ratio hdp_τ hpn_τ hsmall hS_ge12
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hpn_r : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hpn.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h64M_le : 64 / M ≤ 1 - τ := by
    have heq : 64 / M = (1 - τ) ^ 2 := by rw [hM]; field_simp [h1mτ_pos.ne']
    nlinarith only [heq, hτ0, h1mτ_pos]
  let μ : ℝ := (p : ℝ) * ((m : ℝ) / (n : ℝ))
  have h1m_pn : 64 / M ≤ 1 - (p : ℝ) / (n : ℝ) := by linarith [hpn_τ]
  have h1mτ_d_gt : 8 * S + 1 < (1 - τ) * (d : ℝ) := by
    have h64 : 64 ≤ (1 - τ) * M := by
      have heq : (1 - τ) * M = 64 / (1 - τ) := by rw [hM]; field_simp [h1mτ_pos.ne']
      rw [heq, le_div_iff₀ h1mτ_pos]
      nlinarith only [hτ0, h1mτ_pos]
    have hMS_le : M * S ≤ S * S := by nlinarith only [hS_ge12, hM_pos, hS_pos]
    calc 8 * S + 1 < 64 * S := by linarith only [hS_ge768]
      _ ≤ ((1 - τ) * M) * S := by gcongr
      _ = (1 - τ) * (M * S) := by ring
      _ ≤ (1 - τ) * (S * S) := mul_le_mul_of_nonneg_left hMS_le h1mτ_pos.le
      _ = (1 - τ) * (d : ℝ) := by linear_combination (1 - τ) * hS_sq
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by
    have h1 : (768 : ℝ) * 764 ≤ (d : ℝ) - 4 * S := by nlinarith only [hS_ge768, hS_sq, hS_pos]
    linarith only [hk_lo, h1]
  have hk_ge1 : 1 ≤ k := Nat.one_le_cast.mp hk_ge1_r
  have hk1_lt_p : k + 1 < p := by
    have hdp_le : (d : ℝ) ≤ τ * (p : ℝ) := (div_le_iff₀ hp_pos).mp hdp_τ
    have h1mτ_dp : (1 - τ) * (d : ℝ) ≤ (1 - τ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hd_le_p h1mτ_pos.le
    have hlt_p : ((k + 1 : ℕ) : ℝ) < (p : ℝ) := by
      push_cast
      linarith [show (1 - τ) * (p : ℝ) + τ * (p : ℝ) = (p : ℝ) by ring]
    exact Nat.cast_lt.mp hlt_p
  have hk1_lt_m : k + 1 < m := by
    have hdm_le : (d : ℝ) ≤ τ * (m : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hp_pos
      calc (d : ℝ) * (p : ℝ) ≤ (d : ℝ) * (τ * (n : ℝ)) := by
            gcongr
            exact (div_le_iff₀ hn_pos).mp hpn_τ
        _ = τ * ((d : ℝ) * (n : ℝ)) := by ring
        _ ≤ τ * ((m : ℝ) * (p : ℝ)) := by gcongr
        _ = (τ * (m : ℝ)) * (p : ℝ) := by ring
    have h1mτ_dm : (1 - τ) * (d : ℝ) ≤ (1 - τ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hd_le_m h1mτ_pos.le
    have hlt_m : ((k + 1 : ℕ) : ℝ) < (m : ℝ) := by
      push_cast
      linarith [show (1 - τ) * (m : ℝ) + τ * (m : ℝ) = (m : ℝ) by ring]
    exact Nat.cast_lt.mp hlt_m
  have hadj := hypergeometricMeasure_real_singleton_adjacent (k := k) hmn hpn.le (by omega)
  let P_k := (hypergeometricMeasure n m p).real {k}
  let P_k1 := (hypergeometricMeasure n m p).real {k + 1}
  have hPk_nn : 0 ≤ P_k := measureReal_nonneg
  have hPk1_nn : 0 ≤ P_k1 := measureReal_nonneg
  let ε : ℝ := M / S
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 12 := by
    dsimp [ε]
    rw [div_le_iff₀ hS_pos]
    linarith
  have hMε_le : M * ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [mul_div_assoc', div_le_iff₀ hS_pos]
    nlinarith only [hS_ge, hM_pos]
  have hεd_eq : ε * (d : ℝ) = M * S := by
    dsimp [ε]
    rw [← hS_sq]
    field_simp [hS_pos.ne']
  have h1m_mn_nn : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := le_trans (by positivity) h1m_mn
  let Q : ℝ := (1 - (m : ℝ) / (n : ℝ)) * (1 - (p : ℝ) / (n : ℝ))
  have h32_64 : 32 / M ≤ 64 / M := div_le_div_of_nonneg_right (by norm_num) hM_pos.le
  have h8_64 : 8 / M ≤ 64 / M := div_le_div_of_nonneg_right (by norm_num) hM_pos.le
  have h8_32 : 8 / M ≤ 32 / M := div_le_div_of_nonneg_right (by norm_num) hM_pos.le
  have hprod_1m : 1024 / M ^ 2 ≤ Q := by
    calc 1024 / M ^ 2 = (32 / M) * (32 / M) := by ring
      _ ≤ (1 - (m : ℝ) / (n : ℝ)) * (1 - (p : ℝ) / (n : ℝ)) :=
          mul_le_mul h1m_mn (h32_64.trans h1m_pn) (by positivity) h1m_mn_nn
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hprod_1m
  have h8_pn : 8 / S ≤ ε * (1 - (p : ℝ) / (n : ℝ)) := by
    have heq : 8 / S = ε * (8 / M) := by
      dsimp [ε]
      field_simp [hS_pos.ne', hM_ne]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (h8_64.trans h1m_pn) hε_pos.le
  have h8_mn : 8 / S ≤ ε * (1 - (m : ℝ) / (n : ℝ)) := by
    have heq : 8 / S = ε * (8 / M) := by
      dsimp [ε]
      field_simp [hS_pos.ne', hM_ne]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (h8_32.trans h1m_mn) hε_pos.le
  have hf_m_lo : (1 - ε) * (1 - (p : ℝ) / (n : ℝ)) ≤ ((m - k : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub (by omega), sub_div, div_self hm_pos.ne']
    have h1 : (d : ℝ) / (m : ℝ) ≤ (p : ℝ) / (n : ℝ) :=
      (div_le_div_iff₀ hm_pos hn_pos).mpr (hdn_le.trans_eq (mul_comm _ _))
    have h2 : ((k : ℝ) - (d : ℝ)) / (m : ℝ) ≤ 8 / S := by
      rw [div_le_div_iff₀ hm_pos hS_pos]
      calc ((k : ℝ) - (d : ℝ)) * S ≤ (8 * S) * S :=
            mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
        _ = 8 * (d : ℝ) := by linear_combination 8 * hS_sq
        _ ≤ 8 * (m : ℝ) := by gcongr
    have heq1 : (k : ℝ) / (m : ℝ) = (d : ℝ) / (m : ℝ) + ((k : ℝ) - (d : ℝ)) / (m : ℝ) := by ring
    have heq2 : (1 - ε) * (1 - (p : ℝ) / (n : ℝ)) =
        1 - (p : ℝ) / (n : ℝ) - ε * (1 - (p : ℝ) / (n : ℝ)) := by ring
    linarith
  have hf_p_lo : (1 - ε) * (1 - (m : ℝ) / (n : ℝ)) ≤ ((p - k : ℕ) : ℝ) / (p : ℝ) := by
    rw [Nat.cast_sub (by omega), sub_div, div_self hp_pos.ne']
    have h2 : ((k : ℝ) - (d : ℝ)) / (p : ℝ) ≤ 8 / S := by
      rw [div_le_div_iff₀ hp_pos hS_pos]
      calc ((k : ℝ) - (d : ℝ)) * S ≤ (8 * S) * S :=
            mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
        _ = 8 * (d : ℝ) := by linear_combination 8 * hS_sq
        _ ≤ 8 * (p : ℝ) := by gcongr
    have heq1 : (k : ℝ) / (p : ℝ) = (d : ℝ) / (p : ℝ) + ((k : ℝ) - (d : ℝ)) / (p : ℝ) := by ring
    have heq2 : (1 - ε) * (1 - (m : ℝ) / (n : ℝ)) =
        1 - (m : ℝ) / (n : ℝ) - ε * (1 - (m : ℝ) / (n : ℝ)) := by ring
    linarith
  have hmp_lt_d4S : (m : ℝ) * (p : ℝ) < ((d : ℝ) + 4 * S) * (n : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hμ_lt hn_pos
    have heq : μ * (n : ℝ) = (m : ℝ) * (p : ℝ) := by
      dsimp [μ]
      field_simp [hn_pos.ne']
    linarith
  have hf_m_hi : ((m - k : ℕ) : ℝ) / (m : ℝ) ≤ (1 + ε) * (1 - (p : ℝ) / (n : ℝ)) := by
    rw [Nat.cast_sub (by omega), sub_div, div_self hm_pos.ne']
    have hpn_lt : (p : ℝ) / (n : ℝ) ≤ (d : ℝ) / (m : ℝ) + 4 / S := by
      rw [div_le_iff₀ hn_pos, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_add_div _ _ hm_pos.ne' hS_pos.ne', le_div_iff₀ (mul_pos hm_pos hS_pos)]
      calc (p : ℝ) * ((m : ℝ) * S) = ((m : ℝ) * (p : ℝ)) * S := by ring
        _ ≤ (((d : ℝ) + 4 * S) * (n : ℝ)) * S := by gcongr
        _ = (d : ℝ) * (n : ℝ) * S + 4 * (n : ℝ) * (d : ℝ) := by
            linear_combination 4 * (n : ℝ) * hS_sq
        _ ≤ (d : ℝ) * (n : ℝ) * S + 4 * (n : ℝ) * (m : ℝ) := by gcongr
        _ = (d : ℝ) * (n : ℝ) * S + (m : ℝ) * (4 * (n : ℝ)) := by ring
    have hdk : (d : ℝ) / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) + 4 / S := by
      have h1 : ((d : ℝ) - (k : ℝ)) / (m : ℝ) ≤ 4 / S := by
        rw [div_le_div_iff₀ hm_pos hS_pos]
        calc ((d : ℝ) - (k : ℝ)) * S ≤ (4 * S) * S :=
              mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
          _ = 4 * (d : ℝ) := by linear_combination 4 * hS_sq
          _ ≤ 4 * (m : ℝ) := by gcongr
      have heq : (d : ℝ) / (m : ℝ) = (k : ℝ) / (m : ℝ) + ((d : ℝ) - (k : ℝ)) / (m : ℝ) := by ring
      linarith
    have heq1 : (k : ℝ) / (m : ℝ) = (d : ℝ) / (m : ℝ) + ((k : ℝ) - (d : ℝ)) / (m : ℝ) := by ring
    have heq2 : (1 + ε) * (1 - (p : ℝ) / (n : ℝ)) =
        1 - (p : ℝ) / (n : ℝ) + ε * (1 - (p : ℝ) / (n : ℝ)) := by ring
    linarith [show 4 / S + 4 / S = 8 / S by ring]
  have hf_p_hi : ((p - k : ℕ) : ℝ) / (p : ℝ) ≤ (1 + ε) * (1 - (m : ℝ) / (n : ℝ)) := by
    rw [Nat.cast_sub (by omega), sub_div, div_self hp_pos.ne']
    have hmn_lt2 : (m : ℝ) / (n : ℝ) ≤ (d : ℝ) / (p : ℝ) + 4 / S := by
      rw [div_le_iff₀ hn_pos, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_add_div _ _ hp_pos.ne' hS_pos.ne', le_div_iff₀ (mul_pos hp_pos hS_pos)]
      calc (m : ℝ) * ((p : ℝ) * S) = ((m : ℝ) * (p : ℝ)) * S := by ring
        _ ≤ (((d : ℝ) + 4 * S) * (n : ℝ)) * S := by gcongr
        _ = (d : ℝ) * (n : ℝ) * S + 4 * (n : ℝ) * (d : ℝ) := by
            linear_combination 4 * (n : ℝ) * hS_sq
        _ ≤ (d : ℝ) * (n : ℝ) * S + 4 * (n : ℝ) * (p : ℝ) := by gcongr
        _ = (d : ℝ) * (n : ℝ) * S + (p : ℝ) * (4 * (n : ℝ)) := by ring
    have hdk : (d : ℝ) / (p : ℝ) ≤ (k : ℝ) / (p : ℝ) + 4 / S := by
      have h1 : ((d : ℝ) - (k : ℝ)) / (p : ℝ) ≤ 4 / S := by
        rw [div_le_div_iff₀ hp_pos hS_pos]
        calc ((d : ℝ) - (k : ℝ)) * S ≤ (4 * S) * S :=
              mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
          _ = 4 * (d : ℝ) := by linear_combination 4 * hS_sq
          _ ≤ 4 * (p : ℝ) := by gcongr
      have heq : (d : ℝ) / (p : ℝ) = (k : ℝ) / (p : ℝ) + ((d : ℝ) - (k : ℝ)) / (p : ℝ) := by ring
      linarith
    have heq1 : (k : ℝ) / (p : ℝ) = (d : ℝ) / (p : ℝ) + ((k : ℝ) - (d : ℝ)) / (p : ℝ) := by ring
    have heq2 : (1 + ε) * (1 - (m : ℝ) / (n : ℝ)) =
        1 - (m : ℝ) / (n : ℝ) + ε * (1 - (m : ℝ) / (n : ℝ)) := by ring
    linarith [show 4 / S + 4 / S = 8 / S by ring]
  have h4S_MS : 4 * S ≤ M * S := by nlinarith only [hM_ge64, hS_pos]
  have h8S1_MS : 8 * S + 1 ≤ M * S := by nlinarith only [hM_ge64, hS_ge768]
  have hkd_lo : 1 - ε ≤ ((k + 1 : ℕ) : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    push_cast
    linarith [show (1 - ε) * (d : ℝ) = (d : ℝ) - M * S by linear_combination -hεd_eq]
  have hkd_hi : ((k + 1 : ℕ) : ℝ) / (d : ℝ) ≤ 1 + ε := by
    rw [div_le_iff₀ hd_pos]
    push_cast
    linarith [show (1 + ε) * (d : ℝ) = (d : ℝ) + M * S by linear_combination hεd_eq]
  have h9_S : 9 / S ≤ (M * ε) * Q := by
    have h1 : 9 / S ≤ (M * ε) * (1024 / M ^ 2) := by
      have heq : (M * ε) * (1024 / M ^ 2) = 1024 / S := by
        dsimp [ε]
        field_simp [hS_pos.ne', hM_ne]
      rw [heq]
      exact div_le_div_of_nonneg_right (by norm_num) hS_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_left hprod_1m (by positivity))
  have hdiff_hi : (((k : ℝ) + 1) - μ) / (n : ℝ) ≤ 9 / S := by
    rw [div_le_div_iff₀ hn_pos hS_pos]
    calc (((k : ℝ) + 1) - μ) * S ≤ (8 * S + 1) * S :=
          mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
      _ = 8 * (d : ℝ) + S := by linear_combination 8 * hS_sq
      _ ≤ 9 * (n : ℝ) := by linarith
  have hdiff_lo : -(9 / S) ≤ (((k : ℝ) + 1) - μ) / (n : ℝ) := by
    rw [← neg_div, div_le_div_iff₀ hS_pos hn_pos]
    calc -9 * (n : ℝ) ≤ -8 * (d : ℝ) := by linarith
      _ = (-8 * S) * S := by linear_combination 8 * hS_sq
      _ ≤ (((k : ℝ) + 1) - μ) * S := mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
  have hrem_lo_r : (1 - M * ε) * Q ≤ Q + (((k : ℝ) + 1) - μ) / (n : ℝ) := by
    linarith [show (1 - M * ε) * Q = Q - (M * ε) * Q by ring]
  have hrem_hi_r : Q + (((k : ℝ) + 1) - μ) / (n : ℝ) ≤ (1 + M * ε) * Q := by
    linarith [show (1 + M * ε) * Q = Q + (M * ε) * Q by ring]
  have hsub_le : p - (k + 1) ≤ n - m := by
    have hpos_r : 0 < Q + (((k : ℝ) + 1) - μ) / (n : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith) hQ_pos) hrem_lo_r
    have heq_r : Q + (((k : ℝ) + 1) - μ) / (n : ℝ) =
        ((n : ℝ) - (m : ℝ) - ((p : ℝ) - ((k : ℝ) + 1))) / (n : ℝ) := by
      dsimp [Q, μ]
      field_simp [hn_pos.ne']
      ring
    rw [heq_r, div_pos_iff_of_pos_right hn_pos] at hpos_r
    have hsub_r : ((p - (k + 1) : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hmn]
      push_cast
      linarith
    exact (Nat.cast_le (α := ℝ)).mp hsub_r
  have hrem_id : ((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ) =
      Q + (((k : ℝ) + 1) - μ) / (n : ℝ) := by
    rw [Nat.cast_sub hsub_le, Nat.cast_sub hmn, Nat.cast_sub (by omega)]
    push_cast
    dsimp [Q, μ]
    field_simp [hn_pos.ne']
    ring
  have hrem_hi : ((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ) ≤ (1 + M * ε) * Q :=
    hrem_id ▸ hrem_hi_r
  have hrem_lo : (1 - M * ε) * Q ≤ ((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ) :=
    hrem_id ▸ hrem_lo_r
  have hmp_dn_ge : 1 ≤ ((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hd_pos hn_pos), one_mul]
    exact hdn_le
  have hmp_dn_le : ((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ)) ≤ 1 + ε := by
    rw [div_le_iff₀ (mul_pos hd_pos hn_pos),
      show (1 + ε) * ((d : ℝ) * (n : ℝ)) = ((d : ℝ) + M * S) * (n : ℝ) by
        linear_combination hεd_eq * (n : ℝ)]
    exact hmp_lt_d4S.le.trans (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
  have hnorm : (((k + 1 : ℕ) : ℝ) / (d : ℝ)) *
        (((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ)) * P_k1 =
      (((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ))) *
        (((m - k : ℕ) : ℝ) / (m : ℝ)) * (((p - k : ℕ) : ℝ) / (p : ℝ)) * P_k := by
    have h1 : (((k + 1 : ℕ) : ℝ) * ((n - m - (p - (k + 1)) : ℕ) : ℝ) * P_k1) /
          ((d : ℝ) * (n : ℝ)) =
        (((m - k : ℕ) : ℝ) * ((p - k : ℕ) : ℝ) * P_k) / ((d : ℝ) * (n : ℝ)) := by
      dsimp [P_k1, P_k]
      rw [hadj]
    have hlhs : (((k + 1 : ℕ) : ℝ) / (d : ℝ)) *
          (((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ)) * P_k1 =
        (((k + 1 : ℕ) : ℝ) * ((n - m - (p - (k + 1)) : ℕ) : ℝ) * P_k1) /
          ((d : ℝ) * (n : ℝ)) := by ring
    have hrhs : (((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ))) *
          (((m - k : ℕ) : ℝ) / (m : ℝ)) * (((p - k : ℕ) : ℝ) / (p : ℝ)) * P_k =
        (((m - k : ℕ) : ℝ) * ((p - k : ℕ) : ℝ) * P_k) / ((d : ℝ) * (n : ℝ)) := by
      field_simp [hm_pos.ne', hp_pos.ne', hd_pos.ne', hn_pos.ne']
    rw [hlhs, hrhs, h1]
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_le1 : 1 - ε ≤ 1 := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  have h1mMε_le_mp : 1 - M * ε ≤ ((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ)) :=
    (show 1 - M * ε ≤ 1 by nlinarith only [hM_pos, hε_pos]).trans hmp_dn_ge
  have h1m_pn_nn : 0 ≤ 1 - (p : ℝ) / (n : ℝ) := le_trans (by positivity) h1m_pn
  have h1mMε_Q_nn : 0 ≤ (1 - M * ε) * Q := mul_nonneg (by linarith) hQ_pos.le
  have h1mε_pn_nn : 0 ≤ (1 - ε) * (1 - (p : ℝ) / (n : ℝ)) := mul_nonneg h1mε_pos.le h1m_pn_nn
  have h1pε_pn_nn : 0 ≤ (1 + ε) * ((1 + ε) * (1 - (p : ℝ) / (n : ℝ))) :=
    mul_nonneg h1pε_pos.le (mul_nonneg h1pε_pos.le h1m_pn_nn)
  obtain ⟨hpoly1, hpoly2⟩ := poly_step_bounds hM_pos.le hε_pos.le
  have hQ_eq : Q = (1 - (m : ℝ) / (n : ℝ)) * (1 - (p : ℝ) / (n : ℝ)) := rfl
  have hε_eq : ε = M / S := rfl
  have hPk_eq : P_k = (hypergeometricMeasure n m p).real {k} := rfl
  have hPk1_eq : P_k1 = (hypergeometricMeasure n m p).real {k + 1} := rfl
  clear_value μ ε Q P_k P_k1
  have hL_hi : (((k + 1 : ℕ) : ℝ) / (d : ℝ)) *
      (((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ)) * P_k1 ≤
      (1 + M * ε) * (1 + ε) * Q * P_k1 := by
    have hprod_le : (((k + 1 : ℕ) : ℝ) / (d : ℝ)) *
        (((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ)) ≤ (1 + ε) * ((1 + M * ε) * Q) :=
      mul_le_mul hkd_hi hrem_hi (by positivity) h1pε_pos.le
    calc (((k + 1 : ℕ) : ℝ) / (d : ℝ)) *
          (((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ)) * P_k1
        ≤ ((1 + ε) * ((1 + M * ε) * Q)) * P_k1 :=
          mul_le_mul_of_nonneg_right hprod_le hPk1_nn
      _ = (1 + M * ε) * (1 + ε) * Q * P_k1 := by ring
  have hL_lo : (1 - M * ε) * (1 - ε) ^ 2 * Q * P_k1 ≤ (((k + 1 : ℕ) : ℝ) / (d : ℝ)) *
      (((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ)) * P_k1 := by
    have hprod_ge : (1 - ε) * ((1 - M * ε) * Q) ≤ (((k + 1 : ℕ) : ℝ) / (d : ℝ)) *
        (((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ)) :=
      mul_le_mul hkd_lo hrem_lo h1mMε_Q_nn (by positivity)
    calc (1 - M * ε) * (1 - ε) ^ 2 * Q * P_k1
        = ((1 - ε) * ((1 - M * ε) * Q)) * (1 - ε) * P_k1 := by ring
      _ ≤ (((k + 1 : ℕ) : ℝ) / (d : ℝ)) *
          (((n - m - (p - (k + 1)) : ℕ) : ℝ) / (n : ℝ)) * 1 * P_k1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hprod_ge h1mε_le1 (by positivity) (by positivity)) hPk1_nn
      _ = _ := by ring
  have hR_lo : (1 - M * ε) * (1 - ε) ^ 2 * Q * P_k ≤ (((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ))) *
      (((m - k : ℕ) : ℝ) / (m : ℝ)) * (((p - k : ℕ) : ℝ) / (p : ℝ)) * P_k := by
    have hprod_ge : (1 - M * ε) * ((1 - ε) * (1 - (p : ℝ) / (n : ℝ))) *
        ((1 - ε) * (1 - (m : ℝ) / (n : ℝ))) ≤
        (((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ))) *
          (((m - k : ℕ) : ℝ) / (m : ℝ)) * (((p - k : ℕ) : ℝ) / (p : ℝ)) :=
      mul_le_mul (mul_le_mul h1mMε_le_mp hf_m_lo h1mε_pn_nn (by positivity))
        hf_p_lo (mul_nonneg h1mε_pos.le h1m_mn_nn) (by positivity)
    calc (1 - M * ε) * (1 - ε) ^ 2 * Q * P_k
        = ((1 - M * ε) * ((1 - ε) * (1 - (p : ℝ) / (n : ℝ))) *
          ((1 - ε) * (1 - (m : ℝ) / (n : ℝ)))) * P_k := by rw [hQ_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod_ge hPk_nn
  have hR_hi : (((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ))) *
      (((m - k : ℕ) : ℝ) / (m : ℝ)) * (((p - k : ℕ) : ℝ) / (p : ℝ)) * P_k ≤
      (1 + ε) ^ 3 * Q * P_k := by
    have hprod_le : (((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ))) *
        (((m - k : ℕ) : ℝ) / (m : ℝ)) * (((p - k : ℕ) : ℝ) / (p : ℝ)) ≤
        (1 + ε) * ((1 + ε) * (1 - (p : ℝ) / (n : ℝ))) *
          ((1 + ε) * (1 - (m : ℝ) / (n : ℝ))) :=
      mul_le_mul (mul_le_mul hmp_dn_le hf_m_hi (by positivity) h1pε_pos.le)
        hf_p_hi (by positivity) h1pε_pn_nn
    calc (((m : ℝ) * (p : ℝ)) / ((d : ℝ) * (n : ℝ))) *
          (((m - k : ℕ) : ℝ) / (m : ℝ)) * (((p - k : ℕ) : ℝ) / (p : ℝ)) * P_k
        ≤ ((1 + ε) * ((1 + ε) * (1 - (p : ℝ) / (n : ℝ))) *
            ((1 + ε) * (1 - (m : ℝ) / (n : ℝ)))) * P_k :=
          mul_le_mul_of_nonneg_right hprod_le hPk_nn
      _ = (1 + ε) ^ 3 * Q * P_k := by rw [hQ_eq]; ring
  rw [← hε_eq, ← hPk_eq, ← hPk1_eq]
  exact adjacent_step_combine hQ_pos h1pε_pos (by positivity) hPk_nn hPk1_nn
    hpoly1 hpoly2 hnorm hL_lo hL_hi hR_lo hR_hi

private lemma large_d_window_ratio {τ M S : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hM : M = 64 / (1 - τ) ^ 2) {n m p d a b : ℕ} (hS : S = Real.sqrt (d : ℝ))
    (hpn : p < n) (hdp : d < p) (hmn : m ≤ n)
    (h_ratio : (d : ℝ) / (p : ℝ) ≤ (m : ℝ) / (n : ℝ))
    (hdp_τ : (d : ℝ) / (p : ℝ) ≤ τ) (hpn_τ : (p : ℝ) / (n : ℝ) ≤ τ)
    (hsmall : (p : ℝ) * ((m : ℝ) / (n : ℝ)) < (d : ℝ) + 2 * Real.sqrt ((d : ℝ) + 1))
    (hS_ge : (12 + 4 * M) * M ≤ S)
    (ha_lo : (d : ℝ) - 4 * S ≤ (a : ℝ)) (ha_hi : (a : ℝ) ≤ (d : ℝ) + 8 * S)
    (hb_lo : (d : ℝ) - 4 * S ≤ (b : ℝ)) (hb_hi : (b : ℝ) ≤ (d : ℝ) + 8 * S) :
    Real.exp (-24 * (6 + 2 * M) * M) * (hypergeometricMeasure n m p).real {a} ≤
      (hypergeometricMeasure n m p).real {b} := by
  have h1mτ_pos : 0 < 1 - τ := by linarith
  have hM_pos : 0 < M := by rw [hM]; positivity
  have hS_pos : 0 < S := by nlinarith only [hS_ge, hM_pos]
  let q : ℝ := 1 - (6 + 2 * M) * (M / S)
  have hx0 : 0 ≤ (6 + 2 * M) * (M / S) := by positivity
  have hx1 : (6 + 2 * M) * (M / S) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hS_pos]
    nlinarith only [hS_ge, hM_pos]
  have hq_nn : 0 ≤ q := by dsimp [q]; linarith
  have hq_exp : Real.exp (-2 * (6 + 2 * M) * M / S) ≤ q := by
    have h1 := one_sub_ge_exp_neg_two_mul hx0 hx1
    rwa [show -2 * ((6 + 2 * M) * (M / S)) = -2 * (6 + 2 * M) * M / S by ring] at h1
  have hpow_exp : ∀ r : ℕ, (r : ℝ) ≤ 12 * S → Real.exp (-24 * (6 + 2 * M) * M) ≤ q ^ r := by
    intro r hr
    have h1 : (Real.exp (-2 * (6 + 2 * M) * M / S)) ^ r ≤ q ^ r :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hq_exp r
    rw [← Real.exp_nat_mul] at h1
    refine (Real.exp_le_exp.mpr ?_).trans h1
    have hmul : (12 * S) * (-2 * (6 + 2 * M) * M / S) = -24 * (6 + 2 * M) * M := by
      field_simp [hS_pos.ne']
      ring
    have hneg : -2 * (6 + 2 * M) * M / S ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hM_pos]) hS_pos.le
    calc -24 * (6 + 2 * M) * M = (12 * S) * (-2 * (6 + 2 * M) * M / S) := hmul.symm
      _ ≤ (r : ℝ) * (-2 * (6 + 2 * M) * M / S) := mul_le_mul_of_nonpos_right hr hneg
  by_cases hab : a ≤ b
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hr_le : (r : ℝ) ≤ 12 * S := by push_cast at hb_hi; linarith
    have hind : ∀ j : ℕ, j ≤ r →
        q ^ j * (hypergeometricMeasure n m p).real {a} ≤
          (hypergeometricMeasure n m p).real {a + j} := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hlo_j : (d : ℝ) - 4 * S ≤ ((a + j : ℕ) : ℝ) := by
          linarith [show (a : ℝ) ≤ ((a + j : ℕ) : ℝ) by exact_mod_cast Nat.le_add_right a j]
        have hhi_j : ((a + j : ℕ) : ℝ) ≤ (d : ℝ) + 8 * S := by
          linarith [show ((a + j : ℕ) : ℝ) ≤ ((a + r : ℕ) : ℝ) by
            exact_mod_cast Nat.add_le_add_left (Nat.le_of_succ_le hj) a]
        have hstep := (large_d_adjacent_step hτ0 hτ1 hM hS hpn hdp hmn h_ratio hdp_τ hpn_τ
          hsmall hS_ge hlo_j hhi_j).1
        rw [← Nat.add_assoc, pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hq_nn).trans hstep
    exact (mul_le_mul_of_nonneg_right (hpow_exp r hr_le) measureReal_nonneg).trans (hind r le_rfl)
  · push Not at hab
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab.le
    have hr_le : (r : ℝ) ≤ 12 * S := by push_cast at ha_hi; linarith
    have hind : ∀ j : ℕ, j ≤ r →
        q ^ j * (hypergeometricMeasure n m p).real {b + j} ≤
          (hypergeometricMeasure n m p).real {b} := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hlo_j : (d : ℝ) - 4 * S ≤ ((b + j : ℕ) : ℝ) := by
          linarith [show (b : ℝ) ≤ ((b + j : ℕ) : ℝ) by exact_mod_cast Nat.le_add_right b j]
        have hhi_j : ((b + j : ℕ) : ℝ) ≤ (d : ℝ) + 8 * S := by
          linarith [show ((b + j : ℕ) : ℝ) ≤ ((b + r : ℕ) : ℝ) by
            exact_mod_cast Nat.add_le_add_left (Nat.le_of_succ_le hj) b]
        have hstep := (large_d_adjacent_step hτ0 hτ1 hM hS hpn hdp hmn h_ratio hdp_τ hpn_τ
          hsmall hS_ge hlo_j hhi_j).2
        rw [← Nat.add_assoc, pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg hq_nn j)).trans
          (ih (Nat.le_of_succ_le hj))
    exact (mul_le_mul_of_nonneg_right (hpow_exp r hr_le) measureReal_nonneg).trans (hind r le_rfl)

private lemma large_d_small_mean_lower_bound {τ M S : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hM : M = 64 / (1 - τ) ^ 2) {n m p d : ℕ} (hS : S = Real.sqrt (d : ℝ))
    (hpn : p < n) (hdp : d < p) (hmn : m ≤ n)
    (h_ratio : (d : ℝ) / (p : ℝ) ≤ (m : ℝ) / (n : ℝ))
    (hdp_τ : (d : ℝ) / (p : ℝ) ≤ τ) (hpn_τ : (p : ℝ) / (n : ℝ) ≤ τ)
    (hsmall : (p : ℝ) * ((m : ℝ) / (n : ℝ)) < (d : ℝ) + 2 * Real.sqrt ((d : ℝ) + 1))
    (hS_ge : (12 + 4 * M) * M ≤ S) :
    11 * Real.exp (-24 * (6 + 2 * M) * M) / 288 ≤ hardtMoitraRecoveryProb n m p d := by
  have hp : p ≤ n := hpn.le
  have hmeas_cast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have : IsProbabilityMeasure (hypergeometricMeasure n m p) :=
    isProbabilityMeasure_hypergeometricMeasure hmn hp
  set P_R := (hypergeometricMeasure n m p).map (Nat.cast : ℕ → ℝ)
  have : IsProbabilityMeasure P_R := by
    dsimp [P_R]
    infer_instance
  have h1mτ : 0 < 1 - τ := by linarith
  have hM_pos : 0 < M := by rw [hM]; positivity
  have hS_ge12 : 12 * M ≤ S := by nlinarith only [hS_ge, hM_pos]
  obtain ⟨_, _, hS_ge768, hS_pos, _, hS_sq, _, hp_pos, _, _, hd_le_p, _, hμ_ge_d, hμ_lt, _⟩ :=
    large_d_params hτ0 hτ1 hM hS hpn hdp hmn h_ratio hdp_τ hpn_τ hsmall hS_ge12
  let μ : ℝ := (p : ℝ) * ((m : ℝ) / (n : ℝ))
  have hμ_ge_d' : (d : ℝ) ≤ μ := hμ_ge_d
  have hμ_lt' : μ < (d : ℝ) + 4 * S := hμ_lt
  have hμ_le_5d : μ ≤ 5 * (d : ℝ) := by
    dsimp [μ]
    linarith
  have hmean_eq : ∫ x, x ∂P_R = μ := by
    have h1 := integral_id_map_cast_hypergeometricMeasure (N := n) (K := m) (n := p) hmn hp
    convert h1 using 1
    ring
  have hvar_le : variance id P_R ≤ 5 * (d : ℝ) :=
    (hypergeometric_variance_le_mean hpn hmn).trans hμ_le_5d
  have hmemLp : MemLp id 2 P_R := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact integrable_map_cast_hypergeometricMeasure (fun x : ℝ ↦ x ^ 2) n m p
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmemLp (show 0 < 4 * S by positivity)
  simp only [id_eq] at hcheb
  rw [hmean_eq] at hcheb
  have htail_le : (hypergeometricMeasure n m p).real {k | 4 * S ≤ |(k : ℝ) - μ|} ≤ 5 / 16 := by
    have hreal_cheb : P_R.real {x : ℝ | 4 * S ≤ |x - μ|} ≤ 5 / 16 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg id P_R) (sq_nonneg _))] at h1
      have hdiv : variance id P_R / (4 * S) ^ 2 ≤ 5 / 16 := by
        have hsq16 : (4 * S) ^ 2 = 16 * (d : ℝ) := by linear_combination 16 * hS_sq
        rw [hsq16, div_le_iff₀ (by positivity)]
        linarith
      exact h1.trans hdiv
    have hmeas_S : MeasurableSet {x : ℝ | 4 * S ≤ |x - μ|} :=
      measurableSet_le measurable_const (measurable_id.sub measurable_const).norm
    have hmap : (hypergeometricMeasure n m p).real {k : ℕ | 4 * S ≤ |(k : ℝ) - μ|} =
        P_R.real {x : ℝ | 4 * S ≤ |x - μ|} := by
      dsimp [P_R]
      rw [Measure.real, Measure.real, Measure.map_apply hmeas_cast hmeas_S]
      rfl
    rwa [← hmap] at hreal_cheb
  have hsum_all := hypergeometric_sum_range_eq_one hmn hp
  let J : Finset ℕ := (Finset.range (p + 1)).filter (fun k : ℕ ↦ |(k : ℝ) - μ| < 4 * S)
  let Jc : Finset ℕ := (Finset.range (p + 1)).filter (fun k : ℕ ↦ ¬ |(k : ℝ) - μ| < 4 * S)
  have hJc_le : ∑ k ∈ Jc, (hypergeometricMeasure n m p).real {k} ≤ 5 / 16 := by
    rw [finset_real_sum_singletons]
    have hsub : (Jc : Set ℕ) ⊆ {k : ℕ | 4 * S ≤ |(k : ℝ) - μ|} := by
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, not_lt, Jc] at hk
      exact hk.2
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans htail_le
  have hJ_ge : 11 / 16 ≤ ∑ k ∈ J, (hypergeometricMeasure n m p).real {k} := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (p + 1))
      (fun k : ℕ ↦ |(k : ℝ) - μ| < 4 * S) (fun k : ℕ ↦ (hypergeometricMeasure n m p).real {k})
    dsimp [J, Jc] at hJc_le ⊢
    linarith
  have hμ_sub_nn : 0 ≤ μ - 4 * S := by nlinarith only [hS_ge768, hS_sq, hμ_ge_d']
  clear_value μ
  have hJ_card : (J.card : ℝ) ≤ 9 * S := by
    let a₀ : ℕ := Nat.floor (μ - 4 * S)
    let b₀ : ℕ := Nat.ceil (μ + 4 * S)
    have hJ_sub : J ⊆ Finset.Icc a₀ b₀ := by
      intro k hk
      have hk_abs : |(k : ℝ) - μ| < 4 * S := (Finset.mem_filter.mp hk).2
      rw [abs_lt] at hk_abs
      rw [Finset.mem_Icc]
      exact ⟨Nat.floor_le_of_le (by linarith),
        (Nat.cast_le (α := ℝ)).mp ((by linarith : (k : ℝ) ≤ μ + 4 * S).trans (Nat.le_ceil _))⟩
    have ha₀_gt : μ - 4 * S - 1 < (a₀ : ℝ) := Nat.sub_one_lt_floor _
    have hb₀_lt : (b₀ : ℝ) < μ + 4 * S + 1 := Nat.ceil_lt_add_one (by linarith)
    have hab_le : a₀ ≤ b₀ := by
      have h1 : (a₀ : ℝ) ≤ μ - 4 * S := Nat.floor_le hμ_sub_nn
      have h2 : μ + 4 * S ≤ (b₀ : ℝ) := Nat.le_ceil _
      exact (Nat.cast_le (α := ℝ)).mp (show (a₀ : ℝ) ≤ (b₀ : ℝ) by linarith only [h1, h2, hS_pos])
    have hcard_r : ((Finset.Icc a₀ b₀).card : ℝ) ≤ 9 * S := by
      rw [Nat.card_Icc a₀ b₀, Nat.cast_sub (by omega)]
      push_cast
      linarith
    exact (Nat.cast_le.mpr (Finset.card_le_card hJ_sub)).trans hcard_r
  have hexists_k :
      ∃ k_star ∈ J, 11 / (144 * S) ≤ (hypergeometricMeasure n m p).real {k_star} := by
    by_contra! hall
    have hJ_ne : J.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hJ_ge
      linarith
    have hsum_lt : ∑ k ∈ J, (hypergeometricMeasure n m p).real {k} <
        (J.card : ℝ) * (11 / (144 * S)) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty hJ_ne hall
    have hbound : (J.card : ℝ) * (11 / (144 * S)) ≤ 11 / 16 := by
      calc (J.card : ℝ) * (11 / (144 * S)) ≤ (9 * S) * (11 / (144 * S)) := by gcongr
        _ = 11 / 16 := by field_simp [hS_pos.ne']; ring
    linarith
  rcases hexists_k with ⟨k_star, hk_star_mem, hk_star_ge⟩
  have hk_star_abs : |(k_star : ℝ) - μ| < 4 * S := (Finset.mem_filter.mp hk_star_mem).2
  rw [abs_lt] at hk_star_abs
  have hk_star_lo : (d : ℝ) - 4 * S ≤ (k_star : ℝ) := by linarith only [hk_star_abs.1, hμ_ge_d']
  have hk_star_hi : (k_star : ℝ) ≤ (d : ℝ) + 8 * S := by linarith only [hk_star_abs.2, hμ_lt']
  let s : ℕ := Nat.floor S
  have hs_gt : S - 1 < (s : ℝ) := Nat.sub_one_lt_floor S
  have hs_le : (s : ℝ) ≤ S := Nat.floor_le hS_pos.le
  have hs_ge_half : S / 2 ≤ (s : ℝ) := by linarith
  have hd_add_s_le_p : d + s ≤ p := by
    have hdp_le : (d : ℝ) ≤ τ * (p : ℝ) := (div_le_iff₀ hp_pos).mp hdp_τ
    have h64_1mτM : 64 ≤ (1 - τ) * M := by
      have heq : (1 - τ) * M = 64 / (1 - τ) := by
        rw [hM]
        field_simp [h1mτ.ne']
      rw [heq, le_div_iff₀ h1mτ]
      nlinarith only [hτ0, h1mτ]
    have hS_le_1mτd : S ≤ (1 - τ) * (d : ℝ) := by
      have hMS_le : M * S ≤ S * S := by nlinarith only [hS_ge12, hM_pos, hS_pos]
      calc S = 1 * S := (one_mul S).symm
        _ ≤ ((1 - τ) * M) * S := by gcongr; linarith
        _ = (1 - τ) * (M * S) := by ring
        _ ≤ (1 - τ) * (S * S) := mul_le_mul_of_nonneg_left hMS_le h1mτ.le
        _ = (1 - τ) * (d : ℝ) := by linear_combination (1 - τ) * hS_sq
    have h1mτ_dp : (1 - τ) * (d : ℝ) ≤ (1 - τ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hd_le_p h1mτ.le
    have hsum_le : (d : ℝ) + (s : ℝ) ≤ (p : ℝ) := by
      linarith [show (1 - τ) * (p : ℝ) + τ * (p : ℝ) = (p : ℝ) by ring]
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; exact hsum_le)
  have hsub_icc : (Finset.Icc (d + 1) (d + s) : Set ℕ) ⊆ {k : ℕ | d + 1 ≤ k} := by
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq] at hk ⊢
    exact hk.1
  have htail_ge_sum :
      ∑ k ∈ Finset.Icc (d + 1) (d + s), (hypergeometricMeasure n m p).real {k} ≤
        hardtMoitraRecoveryProb n m p d := by
    rw [hardtMoitraRecoveryProb_def, finset_real_sum_singletons]
    exact measureReal_mono hsub_icc (measure_ne_top _ _)
  have hterm_ge : ∀ k ∈ Finset.Icc (d + 1) (d + s),
      11 * Real.exp (-24 * (6 + 2 * M) * M) / (144 * S) ≤
        (hypergeometricMeasure n m p).real {k} := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    have hk_lo : (d : ℝ) - 4 * S ≤ (k : ℝ) := by
      linarith [show (d : ℝ) + 1 ≤ (k : ℝ) by exact_mod_cast hk1]
    have hk_hi : (k : ℝ) ≤ (d : ℝ) + 8 * S := by
      linarith [show (k : ℝ) ≤ (d : ℝ) + (s : ℝ) by exact_mod_cast hk2]
    have hwin := large_d_window_ratio hτ0 hτ1 hM hS hpn hdp hmn h_ratio hdp_τ hpn_τ hsmall hS_ge
      hk_star_lo hk_star_hi hk_lo hk_hi
    calc 11 * Real.exp (-24 * (6 + 2 * M) * M) / (144 * S)
        = Real.exp (-24 * (6 + 2 * M) * M) * (11 / (144 * S)) := by ring
      _ ≤ Real.exp (-24 * (6 + 2 * M) * M) * (hypergeometricMeasure n m p).real {k_star} := by
          gcongr
      _ ≤ (hypergeometricMeasure n m p).real {k} := hwin
  have hcard_icc : ((Finset.Icc (d + 1) (d + s)).card : ℝ) = (s : ℝ) := by
    rw [Nat.card_Icc]
    exact Nat.cast_sub (by omega) |>.trans (by push_cast; ring)
  calc 11 * Real.exp (-24 * (6 + 2 * M) * M) / 288
      = (S / 2) * (11 * Real.exp (-24 * (6 + 2 * M) * M) / (144 * S)) := by
          field_simp [hS_pos.ne']
          ring
    _ ≤ (s : ℝ) * (11 * Real.exp (-24 * (6 + 2 * M) * M) / (144 * S)) := by gcongr
    _ = ∑ _k ∈ Finset.Icc (d + 1) (d + s),
          (11 * Real.exp (-24 * (6 + 2 * M) * M) / (144 * S)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_icc]
    _ ≤ ∑ k ∈ Finset.Icc (d + 1) (d + s), (hypergeometricMeasure n m p).real {k} :=
          Finset.sum_le_sum hterm_ge
    _ ≤ hardtMoitraRecoveryProb n m p d := htail_ge_sum

/-- Constant-order iteration bound in the bounded-ratio regime: for every `τ : ℝ` with
`0 < τ < 1`, there exists `c > 0` depending only on `τ` such that whenever `p < n`, `1 ≤ d`,
`d < p`, `m ≤ n`, `d / p ≤ m / n`, `d / p ≤ τ`, and `p / n ≤ τ`, the per-iteration success
probability satisfies `c ≤ hardtMoitraRecoveryProb n m p d` and the expected iteration count
satisfies `1 / hardtMoitraRecoveryProb n m p d ≤ c⁻¹`. -/
theorem hardtMoitraRecoveryProb_const_lower_bound {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ c > 0, ∀ {n p d m : ℕ},
      p < n → 1 ≤ d → d < p → m ≤ n →
      (d : ℝ) / (p : ℝ) ≤ (m : ℝ) / (n : ℝ) →
      (d : ℝ) / (p : ℝ) ≤ τ → (p : ℝ) / (n : ℝ) ≤ τ →
      c ≤ hardtMoitraRecoveryProb n m p d ∧
        1 / hardtMoitraRecoveryProb n m p d ≤ c⁻¹ := by
  let M : ℝ := 64 / (1 - τ) ^ 2
  let D₀ : ℕ := Nat.ceil (((12 + 4 * M) * M) ^ 2) + 100
  rcases small_d_small_mean_lower_bound hτ0 hτ1 (show 1 ≤ D₀ by omega) with
    ⟨c_small, hc_small_pos, hc_small⟩
  let c_large : ℝ := 11 * Real.exp (-24 * (6 + 2 * M) * M) / 288
  let c : ℝ := min (1 / 4) (min c_small c_large)
  have hc_pos : 0 < c := lt_min (by norm_num) (lt_min hc_small_pos (by positivity))
  refine ⟨c, hc_pos, fun {n p d m} hpn hd1 hdp hmn h_ratio hdp_τ hpn_τ ↦ ?_⟩
  have hlow : c ≤ hardtMoitraRecoveryProb n m p d := by
    by_cases hlarge : (d : ℝ) + 2 * Real.sqrt ((d : ℝ) + 1) ≤ (p : ℝ) * ((m : ℝ) / (n : ℝ))
    · exact (min_le_left _ _).trans (large_mean_lower_bound hpn hd1 hmn hlarge)
    · push Not at hlarge
      by_cases hdD₀ : d < D₀
      · exact (min_le_right _ _).trans
          ((min_le_left _ _).trans (hc_small hpn hd1 hdp hdD₀ hmn h_ratio hdp_τ hpn_τ hlarge))
      · push Not at hdD₀
        have hS_ge : (12 + 4 * M) * M ≤ Real.sqrt (d : ℝ) := by
          have h1 : ((12 + 4 * M) * M) ^ 2 ≤ (D₀ : ℝ) := by
            have h2 : ((12 + 4 * M) * M) ^ 2 ≤ (Nat.ceil (((12 + 4 * M) * M) ^ 2) : ℝ) :=
              Nat.le_ceil _
            have h3 : (Nat.ceil (((12 + 4 * M) * M) ^ 2) : ℝ) ≤ (D₀ : ℝ) :=
              Nat.cast_le.mpr (by omega)
            linarith
          exact Real.le_sqrt_of_sq_le (h1.trans (Nat.cast_le.mpr hdD₀))
        exact (min_le_right _ _).trans ((min_le_right _ _).trans
          (large_d_small_mean_lower_bound hτ0 hτ1 rfl rfl hpn hdp hmn h_ratio hdp_τ hpn_τ
            hlarge hS_ge))
  refine ⟨hlow, ?_⟩
  have hinv := one_div_le_one_div_of_le hc_pos hlow
  rwa [one_div c] at hinv

end Papers.arxiv_1711_11220
