module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelaziz Bounhar, Mireille Sarkiss,
   Michèle Wigger, "Distributed Detection under Stringent Resource Constraints",
   arXiv:2601.07989 (v1), https://arxiv.org/abs/2601.07989. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07989.Defs

import PaperLib.InformationTheory.KullbackLeibler.BlowingUp
import PaperLib.Statistics.HypothesisTesting.SteinLemma
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Zero-Rate Converse via Marton Blowing-Up and Stein's Lemma

Proof of the Shalaby–Papamarcou zero-rate converse for distributed hypothesis testing over any
sequence of finite message alphabets `{M n}` with subexponential growth
`Real.log (Fintype.card (M n)) / n → 0` and downstream randomized channel
`K n : M n → PMF (Z n)`:

1. `zeroRate_channel_converse_bound`: general randomized channel converse bounding any achievable
   miss-detection exponent `θ` at Type-I level `ε < 1` by `exponentE1 P Q`.
2. `zeroRate_detection_scheme_converse`: specialization to `DetectionScheme U V X Y n (k n)`
   whenever `(k n : ℝ) / n → 0` (covering both Theorem 1 Case 1 and Remark 1 for finite `k`).
3. `sublin_case1_converse` and `steinExponentSublin_le_exponentE1`: operational converse for
   sublinear channel-use setups.
4. `subexp_highProb_factor_converse` and `subexp_factor_converse`: specializations to encoders
   factoring through subexponentially growing codeword subsets `C n ⊆ (Fin (m n) → X)` on
   high-probability input sets `U_good n` or `(P_U^n ∪ Q_U^n)`-supported inputs, used in
   Theorems 2 and 3 (`SublinearCost.lean`, `ExpectedCostConverse.lean`).

## Source correspondence

In `ResourceLimited_Detection_v5.tex` (`arXiv:2601.07989v1`):
- Section II.B (`\label{thm_sublinear}`, `\eqref{eq:Ia}`, Remark 1): `sublin_case1_converse`,
  `zeroRate_detection_scheme_converse`.
- Section III / Appendix C: `subexp_factor_converse`.
- Section IV / Appendix E.1:
  `subexp_highProb_factor_converse`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Statistics
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_07989

/-! ### 1. Marginal and product-measure summation identities -/

private lemma sum_pi_prod_fst {U V : Type*} [Fintype V] (μ : PMF (U × V)) (n : ℕ)
    (u : Fin n → U) :
    ∑ v : Fin n → V, (PMF.pi (fun _ : Fin n ↦ μ) (fun i ↦ (u i, v i))).toReal =
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) u).toReal := by
  have hprod : ∀ v : Fin n → V,
      (PMF.pi (fun _ : Fin n ↦ μ) (fun i ↦ (u i, v i))).toReal =
        ∏ i : Fin n, (μ (u i, v i)).toReal := fun v ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hprod, ← Fintype.prod_sum fun i b ↦ (μ (u i, b)).toReal, PMF.pi_apply,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _]

private lemma sum_pi_prod_snd {U V : Type*} [Fintype U] (μ : PMF (U × V)) (n : ℕ)
    (v : Fin n → V) :
    ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ μ) (fun i ↦ (u i, v i))).toReal =
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal := by
  have hprod : ∀ u : Fin n → U,
      (PMF.pi (fun _ : Fin n ↦ μ) (fun i ↦ (u i, v i))).toReal =
        ∏ i : Fin n, (μ (u i, v i)).toReal := fun u ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hprod, ← Fintype.prod_sum fun i a ↦ (μ (a, v i)).toReal, PMF.pi_apply,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _]

private lemma sum_filter_fst_pi_toReal {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    (μ : PMF (U × V)) (n : ℕ) (S : Finset (Fin n → U)) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → U × V ↦ (fun i ↦ (w i).1) ∈ S),
        (PMF.pi (fun _ : Fin n ↦ μ) w).toReal =
      ∑ u ∈ S, (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) u).toReal := by
  classical
  let e : ((Fin n → U) × (Fin n → V)) ≃ (Fin n → U × V) :=
    ⟨fun uv i ↦ (uv.1 i, uv.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ u : Fin n → U,
      (∑ v : Fin n → V, if (fun i ↦ (e (u, v) i).1) ∈ S then
          (PMF.pi (fun _ : Fin n ↦ μ) (e (u, v))).toReal else 0) =
        if u ∈ S then (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) u).toReal else 0 := fun u ↦ by
    dsimp only [e, Equiv.coe_fn_mk]
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      exact sum_pi_prod_fst μ n u
    · simp [hu]
  simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma sum_filter_snd_pi_toReal {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (μ : PMF (U × V)) (n : ℕ) (D : Finset (Fin n → V)) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → U × V ↦ (fun i ↦ (w i).2) ∈ D),
        (PMF.pi (fun _ : Fin n ↦ μ) w).toReal =
      ∑ v ∈ D, (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal := by
  classical
  let e : ((Fin n → U) × (Fin n → V)) ≃ (Fin n → U × V) :=
    ⟨fun uv i ↦ (uv.1 i, uv.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ v : Fin n → V,
      (∑ u : Fin n → U, if (fun i ↦ (e (u, v) i).2) ∈ D then
          (PMF.pi (fun _ : Fin n ↦ μ) (e (u, v))).toReal else 0) =
        if v ∈ D then (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal else 0 := fun v ↦ by
    dsimp only [e, Equiv.coe_fn_mk]
    by_cases hv : v ∈ D
    · simp only [hv, ↓reduceIte]
      exact sum_pi_prod_snd μ n v
    · simp [hv]
  simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma pi_measureReal_eq_sum {α : Type*}
    (R : PMF α) (n : ℕ) (s : Finset (Fin n → α)) :
    (let _ : MeasurableSpace α := ⊤
     (Measure.pi fun _ : Fin n ↦ R.toMeasure).real (s : Set (Fin n → α))) =
      ∑ w ∈ s, (PMF.pi (fun _ : Fin n ↦ R) w).toReal := by
  classical
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hsing : ∀ w : Fin n → α,
      (Measure.pi fun _ : Fin n ↦ R.toMeasure) {w} = PMF.pi (fun _ : Fin n ↦ R) w := by
    intro w
    rw [Measure.pi_singleton, PMF.pi_apply]
    exact Finset.prod_congr rfl fun i _ ↦ R.toMeasure_apply_singleton _ (measurableSet_singleton _)
  rw [measureReal_def, ← MeasureTheory.sum_measure_singleton (s := s), ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [hsing]
  · intro w _; rw [hsing]; exact (PMF.pi _).apply_ne_top w

private lemma pi_toReal_prod_sum_eq_one {U V : Type*} [Fintype U] [Fintype V]
    (R : PMF (U × V)) (n : ℕ) :
    ∑ u : Fin n → U, ∑ v : Fin n → V,
      (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal = 1 := by
  simp_rw [sum_pi_prod_fst]
  exact (PMF.pi fun _ : Fin n ↦ R.map Prod.fst).sum_toReal_eq_one

/-! ### 2. Abstract zero-rate converse (Shalaby–Papamarcou) -/

private noncomputable def accProb {V Z M : Type*} [Fintype Z]
    (K : DiscreteChannel M Z) (dec : V → Z → Fin 2) (v : V) (m : M) : ℝ :=
  ∑ z : Z, if dec v z = 0 then (K m z).toReal else 0

private lemma accProb_nonneg {V Z M : Type*} [Fintype Z]
    (K : DiscreteChannel M Z) (dec : V → Z → Fin 2) (v : V) (m : M) :
    0 ≤ accProb K dec v m :=
  Finset.sum_nonneg fun z _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma accProb_le_one {V Z M : Type*} [Fintype Z]
    (K : DiscreteChannel M Z) (dec : V → Z → Fin 2) (v : V) (m : M) :
    accProb K dec v m ≤ 1 := by
  refine (Finset.sum_le_sum fun z _ ↦ ?_).trans_eq (K m).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

private lemma one_sub_typeI_eq_sum_accProb {U V M Z : Type*} [Fintype U] [Fintype V] [Fintype Z]
    (P : PMF (U × V)) (n : ℕ) (K : DiscreteChannel M Z) (enc : (Fin n → U) → M)
    (dec : (Fin n → V) → Z → Fin 2) :
    1 - (∑ u : Fin n → U, ∑ v : Fin n → V, ∑ z : Z,
        if dec v z = 1 then
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * (K (enc u) z).toReal
        else 0) =
      ∑ u : Fin n → U, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * accProb K dec v (enc u) := by
  have hsplit : (∑ u : Fin n → U, ∑ v : Fin n → V, ∑ z : Z,
        if dec v z = 1 then
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * (K (enc u) z).toReal
        else 0) +
      (∑ u : Fin n → U, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * accProb K dec v (enc u)) = 1 := by
    simp_rw [accProb, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hinner : ∀ (u : Fin n → U) (v : Fin n → V),
        ∑ z : Z, ((if dec v z = 1 then
            (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * (K (enc u) z).toReal
          else 0) +
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
            (if dec v z = 0 then (K (enc u) z).toReal else 0)) =
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal := fun u v ↦ by
      have hterm : ∀ z : Z,
          (if dec v z = 1 then
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * (K (enc u) z).toReal
            else 0) +
            (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
              (if dec v z = 0 then (K (enc u) z).toReal else 0) =
            (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * (K (enc u) z).toReal :=
          fun z ↦ by
        generalize dec v z = d
        fin_cases d <;> simp
      simp_rw [hterm, ← Finset.mul_sum, (K (enc u)).sum_toReal_eq_one, mul_one]
    simp_rw [hinner]
    exact pi_toReal_prod_sum_eq_one P n
  linarith

private lemma typeII_eq_sum_accProb {U V M Z : Type*} [Fintype U] [Fintype V] [Fintype Z]
    (Q : PMF (U × V)) (n : ℕ) (K : DiscreteChannel M Z) (enc : (Fin n → U) → M)
    (dec : (Fin n → V) → Z → Fin 2) :
    (∑ u : Fin n → U, ∑ v : Fin n → V, ∑ z : Z,
        if dec v z = 0 then
          (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * (K (enc u) z).toReal
        else 0) =
      ∑ u : Fin n → U, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * accProb K dec v (enc u) := by
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [accProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> simp

private lemma zeroRate_channel_subset_converse_bound
    {U V : Type*} [Finite U] [Fintype V]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    {M Z : ℕ → Type*} [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Fintype (Z n)]
    (K : ∀ n : ℕ, DiscreteChannel (M n) (Z n))
    (enc : ∀ n : ℕ, (Fin n → U) → M n)
    (dec : ∀ n : ℕ, (Fin n → V) → Z n → Fin 2)
    (U_good : ∀ n : ℕ, Finset (Fin n → U))
    (α β : ℕ → ℝ)
    (hM : Tendsto (fun n : ℕ ↦ Real.log (Fintype.card (M n)) / (n : ℝ)) atTop (𝓝 0))
    (hU_good : Tendsto (fun n : ℕ ↦
      1 - ∑ u ∈ U_good n, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) atTop (𝓝 0))
    (hα_le_one : ∀ n, α n ≤ 1)
    (hα_bound : ∀ n, 1 - α n ≤
      (1 - ∑ u ∈ U_good n, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) +
      ∑ u ∈ U_good n, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
          accProb (K n) (dec n) v (enc n u))
    (hβ_nonneg : ∀ n, 0 ≤ β n) (hβ_le_one : ∀ n, β n ≤ 1)
    (hβ_bound : ∀ n,
      ∑ u ∈ U_good n, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
          accProb (K n) (dec n) v (enc n u) ≤ β n)
    {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞} (hach : IsRateAchieved α β ε θ) :
    θ ≤ exponentE1 P Q := by
  classical
  have _ := Fintype.ofFinite U
  let _ : MeasurableSpace (U × V) := ⊤
  let _ : MeasurableSingletonClass (U × V) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, hμ_fst, hμ_snd, hE1_kl, hE1_real, hD_nn⟩ := exists_isMin_exponentE1 P Q hQ
  set D : ℝ := discreteKLDiv μ.toProbDist Q.toProbDist
  have hkl_fin : klDiv μ.toMeasure Q.toMeasure ≠ ⊤ := by
    rw [← hE1_kl, hE1_real]; exact ENNReal.ofReal_ne_top
  have hkl_toReal : (klDiv μ.toMeasure Q.toMeasure).toReal = D := by
    rw [← hE1_kl, hE1_real, ENNReal.toReal_ofReal hD_nn]
  have hach_iff := (isRateAchieved_iff hβ_nonneg hβ_le_one).mp hach
  let ε' : ℝ := (max ε 0 + 1) / 2
  have hε'_lt : ε' < 1 := by dsimp [ε']; linarith [max_lt hε zero_lt_one]
  have hε_lt_ε' : ε < ε' := by dsimp [ε']; linarith [le_max_left ε 0, max_lt hε zero_lt_one]
  let η : ℝ := (1 - ε') / 3
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_lt_one : η < 1 := by dsimp [η, ε']; linarith [le_max_right ε 0]
  have hev_α : ∀ᶠ n : ℕ in atTop, α n < ε' :=
    eventually_lt_of_limsup_lt (hach_iff.1.trans_lt hε_lt_ε')
      (isBoundedUnder_of ⟨1, hα_le_one⟩)
  let δ : ℕ → ℝ := fun n ↦
    1 - ∑ u ∈ U_good n, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal
  have hev_δ : ∀ᶠ n : ℕ in atTop, δ n < η :=
    hU_good.eventually (gt_mem_nhds hη_pos)
  let r : ℕ → ℝ := fun n ↦ Real.log (Fintype.card (M n)) - Real.log η
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have hcard : (1 : ℝ) ≤ (Fintype.card (M n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := M n)
    have hlog_card : 0 ≤ Real.log (Fintype.card (M n)) := Real.log_nonneg hcard
    have hlog_η : Real.log η < 0 := Real.log_neg hη_pos hη_lt_one
    dsimp [r]; linarith
  let ℓ : ℕ → ℕ := fun n ↦ Nat.ceil (3 * Real.sqrt ((n : ℝ) * r n)) + 1
  have hℓ_pos : ∀ n : ℕ, 0 < ℓ n := fun n ↦ Nat.succ_pos _
  have hℓ_div_tendsto : Tendsto (fun n : ℕ ↦ (ℓ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hr_div : Tendsto (fun n : ℕ ↦ r n / (n : ℝ)) atTop (𝓝 0) := by
      simp_rw [r, sub_div]
      simpa using hM.sub ((tendsto_const_nhds (x := Real.log η)).div_atTop
        tendsto_natCast_atTop_atTop)
    have hsqrt_div : Tendsto (fun n : ℕ ↦ 3 * Real.sqrt (r n / (n : ℝ)) + 2 / (n : ℝ))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul (hr_div.sqrt)).add
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_div
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hceil_lt : (ℓ n : ℝ) ≤ 3 * Real.sqrt ((n : ℝ) * r n) + 2 := by
      have h1 : (Nat.ceil (3 * Real.sqrt ((n : ℝ) * r n)) : ℝ) <
          3 * Real.sqrt ((n : ℝ) * r n) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (ℓ n : ℝ) = (Nat.ceil (3 * Real.sqrt ((n : ℝ) * r n)) : ℝ) + 1 := by
        simp [ℓ]
      linarith
    have hsqrt_eq : Real.sqrt ((n : ℝ) * r n) / (n : ℝ) = Real.sqrt (r n / (n : ℝ)) := by
      rw [show (n : ℝ) * r n = (n : ℝ) ^ 2 * (r n / (n : ℝ)) by field_simp [hn_pos.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le, mul_div_cancel_left₀ _ hn_pos.ne']
    calc
      (ℓ n : ℝ) / (n : ℝ) ≤ (3 * Real.sqrt ((n : ℝ) * r n) + 2) / (n : ℝ) :=
        div_le_div_of_nonneg_right hceil_lt hn_pos.le
      _ = 3 * (Real.sqrt ((n : ℝ) * r n) / (n : ℝ)) + 2 / (n : ℝ) := by ring
      _ = 3 * Real.sqrt (r n / (n : ℝ)) + 2 / (n : ℝ) := by rw [hsqrt_eq]
  let msgWeight : ∀ n : ℕ, M n → ℝ := fun n m ↦
    ∑ u ∈ U_good n, ∑ v : Fin n → V,
      if enc n u = m ∧ η ≤ accProb (K n) (dec n) v m then
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal
      else 0
  let mStar : ∀ n : ℕ, M n := fun n ↦
    (Finset.exists_max_image (Finset.univ : Finset (M n)) (msgWeight n)
      Finset.univ_nonempty).choose
  have hmStar_max : ∀ (n : ℕ) (m : M n), msgWeight n m ≤ msgWeight n (mStar n) := fun n m ↦
    (Finset.exists_max_image (Finset.univ : Finset (M n)) (msgWeight n)
      Finset.univ_nonempty).choose_spec.2 m (Finset.mem_univ m)
  let SStar : ∀ n : ℕ, Finset (Fin n → U) := fun n ↦
    (U_good n).filter fun u ↦ enc n u = mStar n
  let DStar : ∀ n : ℕ, Finset (Fin n → V) := fun n ↦
    Finset.univ.filter fun v ↦ η ≤ accProb (K n) (dec n) v (mStar n)
  let A_raw : ∀ n : ℕ, Set (Fin n → U × V) := fun n ↦
    ((Finset.univ.filter fun w : Fin n → U × V ↦
        (fun i ↦ (w i).1) ∈ hammingThickening (SStar n) (ℓ n) ∧
        (fun i ↦ (w i).2) ∈ hammingThickening (DStar n) (ℓ n) :
      Finset (Fin n → U × V)) : Set (Fin n → U × V))
  let B_raw : ∀ n : ℕ, Finset (Fin n → U × V) := fun n ↦
    Finset.univ.filter fun w : Fin n → U × V ↦
      (fun i ↦ (w i).1) ∈ SStar n ∧ (fun i ↦ (w i).2) ∈ DStar n
  have hmStar_lower : ∀ n : ℕ, α n < ε' → δ n < η →
      η / (Fintype.card (M n) : ℝ) ≤
        ∑ u ∈ SStar n, ∑ v ∈ DStar n,
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal := by
    intro n hnα hnδ
    have hsplit_B : 1 - α n ≤ δ n +
        (∑ u ∈ U_good n, ∑ v : Fin n → V,
          if η ≤ accProb (K n) (dec n) v (enc n u) then
            (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal
          else 0) + η := by
      have hterm_le : ∀ (u : Fin n → U) (v : Fin n → V),
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
              accProb (K n) (dec n) v (enc n u) ≤
            (if η ≤ accProb (K n) (dec n) v (enc n u) then
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) +
              η * (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal := fun u v ↦ by
        by_cases hgood : η ≤ accProb (K n) (dec n) v (enc n u)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
          have hle1 : (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
              accProb (K n) (dec n) v (enc n u) ≤
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal :=
            mul_le_of_le_one_right ENNReal.toReal_nonneg (accProb_le_one _ _ _ _)
          have hnn : 0 ≤ η * (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal :=
            mul_nonneg hη_pos.le ENNReal.toReal_nonneg
          linarith
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgood, zero_add]
          have hlt : accProb (K n) (dec n) v (enc n u) ≤ η := le_of_not_ge hgood
          calc
            (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                accProb (K n) (dec n) v (enc n u)
              ≤ (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * η :=
                mul_le_mul_of_nonneg_left hlt ENNReal.toReal_nonneg
            _ = η * (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal := mul_comm _ _
      have hsub_le_one : ∑ u ∈ U_good n, ∑ v : Fin n → V,
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal ≤ 1 := by
        calc
          ∑ u ∈ U_good n, ∑ v : Fin n → V,
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal
            ≤ ∑ u : Fin n → U, ∑ v : Fin n → V,
                (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
          _ = 1 := pi_toReal_prod_sum_eq_one P n
      have hgood_bound : ∑ u ∈ U_good n, ∑ v : Fin n → V,
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
            accProb (K n) (dec n) v (enc n u) ≤
          (∑ u ∈ U_good n, ∑ v : Fin n → V,
            if η ≤ accProb (K n) (dec n) v (enc n u) then
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) + η := by
        calc
          ∑ u ∈ U_good n, ∑ v : Fin n → V,
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                accProb (K n) (dec n) v (enc n u)
            ≤ ∑ u ∈ U_good n, ∑ v : Fin n → V,
                ((if η ≤ accProb (K n) (dec n) v (enc n u) then
                  (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) +
                  η * (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal) :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm_le u v
          _ = (∑ u ∈ U_good n, ∑ v : Fin n → V,
                if η ≤ accProb (K n) (dec n) v (enc n u) then
                  (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) +
              η * ∑ u ∈ U_good n, ∑ v : Fin n → V,
                (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ (∑ u ∈ U_good n, ∑ v : Fin n → V,
                if η ≤ accProb (K n) (dec n) v (enc n u) then
                  (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) + η * 1 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_le_one hη_pos.le)
          _ = (∑ u ∈ U_good n, ∑ v : Fin n → V,
                if η ≤ accProb (K n) (dec n) v (enc n u) then
                  (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) + η := by
              rw [mul_one]
      have hsum := hα_bound n
      change 1 - α n ≤ δ n + ∑ u ∈ U_good n, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
          accProb (K n) (dec n) v (enc n u) at hsum
      linarith
    have hB_ge : η ≤
        ∑ u ∈ U_good n, ∑ v : Fin n → V,
          if η ≤ accProb (K n) (dec n) v (enc n u) then
            (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0 := by
      dsimp [η] at hsplit_B hnδ ⊢
      linarith
    have hpart :
        (∑ u ∈ U_good n, ∑ v : Fin n → V,
          if η ≤ accProb (K n) (dec n) v (enc n u) then
            (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) =
        ∑ m : M n, msgWeight n m := by
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_eq_single (enc n u)]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hcard_mul : η ≤ (Fintype.card (M n) : ℝ) * msgWeight n (mStar n) := by
      calc
        η ≤ ∑ u ∈ U_good n, ∑ v : Fin n → V,
              if η ≤ accProb (K n) (dec n) v (enc n u) then
                (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0 := hB_ge
        _ = ∑ m : M n, msgWeight n m := hpart
        _ ≤ ∑ _m : M n, msgWeight n (mStar n) := Finset.sum_le_sum fun m _ ↦ hmStar_max n m
        _ = (Fintype.card (M n) : ℝ) * msgWeight n (mStar n) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hrect :
        msgWeight n (mStar n) =
        ∑ u ∈ SStar n, ∑ v ∈ DStar n,
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal := by
      dsimp only [msgWeight]
      simp_rw [SStar, DStar, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : enc n u = mStar n
      · simp [hu]
      · simp [hu]
    rw [← hrect]
    exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith)
  have hlevel :
      limsup (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real (A_raw n)ᶜ)
        atTop ≤ (2 / 3 : ℝ) := by
    have hcobb : IsCoboundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real (A_raw n)ᶜ) :=
      isBoundedUnder_of (⟨(0 : ℝ), fun _ ↦ measureReal_nonneg⟩) |>.isCoboundedUnder_le
    refine limsup_le_of_le hcobb ?_
    filter_upwards [hev_α, hev_δ] with n hnα hnδ
    have hrect_le := hmStar_lower n hnα hnδ
    have hS_mass : η / (Fintype.card (M n) : ℝ) ≤
        ∑ u ∈ SStar n, (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) u).toReal := by
      rw [hμ_fst]
      refine hrect_le.trans ?_
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← sum_pi_prod_fst P n u]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        ENNReal.toReal_nonneg
    have hD_mass : η / (Fintype.card (M n) : ℝ) ≤
        ∑ v ∈ DStar n, (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal := by
      rw [hμ_snd]
      refine hrect_le.trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← sum_pi_prod_snd P n v]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        ENNReal.toReal_nonneg
    have hηM_pos : 0 < η / (Fintype.card (M n) : ℝ) :=
      div_pos hη_pos (Nat.cast_pos.mpr Fintype.card_pos)
    have hr_eq : -Real.log (η / (Fintype.card (M n) : ℝ)) = r n := by
      rw [Real.log_div hη_pos.ne' (Nat.cast_pos.mpr Fintype.card_pos).ne']
      ring
    have hsqrt_le_third :
        Real.sqrt ((n : ℝ) * (-Real.log (η / (Fintype.card (M n) : ℝ)))) / (ℓ n : ℝ) ≤
          1 / 3 := by
      rw [hr_eq]
      have hceil_ge : 3 * Real.sqrt ((n : ℝ) * r n) ≤ (ℓ n : ℝ) := by
        have h1 : 3 * Real.sqrt ((n : ℝ) * r n) ≤
            (Nat.ceil (3 * Real.sqrt ((n : ℝ) * r n)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (3 * Real.sqrt ((n : ℝ) * r n)) : ℝ) ≤ (ℓ n : ℝ) := by
          simp [ℓ]
        linarith
      exact (div_le_iff₀ (Nat.cast_pos.mpr (hℓ_pos n))).mpr (by linarith)
    have hS_blow : (2 / 3 : ℝ) ≤
        ∑ u ∈ hammingThickening (SStar n) (ℓ n),
          (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) u).toReal := by
      have h := marton_blowing_up_sqrt (fun _ : Fin n ↦ μ.map Prod.fst) (SStar n)
        hηM_pos hS_mass (hℓ_pos n)
      linarith
    have hD_blow : (2 / 3 : ℝ) ≤
        ∑ v ∈ hammingThickening (DStar n) (ℓ n),
          (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal := by
      have h := marton_blowing_up_sqrt (fun _ : Fin n ↦ μ.map Prod.snd) (DStar n)
        hηM_pos hD_mass (hℓ_pos n)
      linarith
    let F_set : Finset (Fin n → U × V) := Finset.univ.filter fun w ↦
      (fun i ↦ (w i).1) ∈ hammingThickening (SStar n) (ℓ n) ∧
      (fun i ↦ (w i).2) ∈ hammingThickening (DStar n) (ℓ n)
    have hcompl_eq : (A_raw n)ᶜ = ((F_setᶜ : Finset (Fin n → U × V)) : Set (Fin n → U × V)) := by
      ext w; simp [A_raw, F_set]
    rw [hcompl_eq, pi_measureReal_eq_sum μ n F_setᶜ]
    have hcompl_sub : F_setᶜ ⊆
        (Finset.univ.filter fun w : Fin n → U × V ↦
          (fun i ↦ (w i).1) ∈ (hammingThickening (SStar n) (ℓ n))ᶜ) ∪
        (Finset.univ.filter fun w : Fin n → U × V ↦
          (fun i ↦ (w i).2) ∈ (hammingThickening (DStar n) (ℓ n))ᶜ) := by
      intro w hw
      simp only [F_set, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and] at hw
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_compl, true_and]
      by_cases hu : (fun i ↦ (w i).1) ∈ hammingThickening (SStar n) (ℓ n)
      · exact Or.inr (hw hu)
      · exact Or.inl hu
    have hcompl_sum :
        ∑ w ∈ F_setᶜ, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal ≤
          (∑ w ∈ Finset.univ.filter (fun w : Fin n → U × V ↦
              (fun i ↦ (w i).1) ∈ (hammingThickening (SStar n) (ℓ n))ᶜ),
            (PMF.pi (fun _ : Fin n ↦ μ) w).toReal) +
          (∑ w ∈ Finset.univ.filter (fun w : Fin n → U × V ↦
              (fun i ↦ (w i).2) ∈ (hammingThickening (DStar n) (ℓ n))ᶜ),
            (PMF.pi (fun _ : Fin n ↦ μ) w).toReal) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcompl_sub fun _ _ _ ↦
        ENNReal.toReal_nonneg).trans ?_
      have hunion := Finset.sum_union_inter (f := fun w ↦ (PMF.pi (fun _ : Fin n ↦ μ) w).toReal)
        (s₁ := Finset.univ.filter fun w : Fin n → U × V ↦
          (fun i ↦ (w i).1) ∈ (hammingThickening (SStar n) (ℓ n))ᶜ)
        (s₂ := Finset.univ.filter fun w : Fin n → U × V ↦
          (fun i ↦ (w i).2) ∈ (hammingThickening (DStar n) (ℓ n))ᶜ)
      have hinter : 0 ≤ ∑ w ∈
          (Finset.univ.filter (fun w : Fin n → U × V ↦
            (fun i ↦ (w i).1) ∈ (hammingThickening (SStar n) (ℓ n))ᶜ)) ∩
          (Finset.univ.filter (fun w : Fin n → U × V ↦
            (fun i ↦ (w i).2) ∈ (hammingThickening (DStar n) (ℓ n))ᶜ)),
          (PMF.pi (fun _ : Fin n ↦ μ) w).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      linarith
    rw [sum_filter_fst_pi_toReal, sum_filter_snd_pi_toReal] at hcompl_sum
    have hS_compl : ∑ u ∈ (hammingThickening (SStar n) (ℓ n))ᶜ,
        (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) u).toReal ≤ 1 / 3 := by
      have htot := Finset.sum_add_sum_compl (hammingThickening (SStar n) (ℓ n))
        fun u ↦ (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) u).toReal
      rw [(PMF.pi fun _ : Fin n ↦ μ.map Prod.fst).sum_toReal_eq_one] at htot
      linarith
    have hD_compl : ∑ v ∈ (hammingThickening (DStar n) (ℓ n))ᶜ,
        (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal ≤ 1 / 3 := by
      have htot := Finset.sum_add_sum_compl (hammingThickening (DStar n) (ℓ n))
        fun v ↦ (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal
      rw [(PMF.pi fun _ : Fin n ↦ μ.map Prod.snd).sum_toReal_eq_one] at htot
      linarith
    linarith
  have _ : Nonempty (U × V) := ⟨Q.support_nonempty.choose⟩
  let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun uv : U × V ↦ (Q uv).toReal
  have hγ_pos : 0 < γ := by
    obtain ⟨uv, _, huv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun uv : U × V ↦ (Q uv).toReal
    dsimp [γ]
    rw [huv]
    exact ENNReal.toReal_pos (hQ uv).ne' (Q.apply_ne_top uv)
  have hγ_le_one : γ ≤ 1 := by
    obtain ⟨uv⟩ := ‹Nonempty (U × V)›
    have h1 : γ ≤ (Q uv).toReal := Finset.inf'_le _ (Finset.mem_univ uv)
    have h2 : (Q uv).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one Q uv)
    exact h1.trans h2
  let err : ℕ → ℝ := fun n ↦
    -Real.log η + (2 * ℓ n : ℝ) * Real.log ((Fintype.card (U × V) : ℝ) / γ) +
      (n : ℝ) * Real.binEntropy ((2 * ℓ n : ℝ) / (n : ℝ))
  have herr_div_tendsto : Tendsto (fun n : ℕ ↦ err n / (n : ℝ)) atTop (𝓝 0) := by
    have h2l : Tendsto (fun n : ℕ ↦ (2 * ℓ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hℓ_div_tendsto
      simpa [Nat.cast_mul, mul_div_assoc] using h
    have hbin : Tendsto (fun n : ℕ ↦ Real.binEntropy ((2 * ℓ n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      rw [← Real.binEntropy_zero]
      exact Real.binEntropy_continuous.tendsto 0 |>.comp h2l
    have hterm1 : Tendsto (fun n : ℕ ↦ (-Real.log η) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hterm2 : Tendsto (fun n : ℕ ↦
        ((2 * ℓ n : ℝ) / (n : ℝ)) * Real.log ((Fintype.card (U × V) : ℝ) / γ)) atTop (𝓝 0) := by
      simpa using h2l.mul tendsto_const_nhds
    have hsum := (hterm1.add hterm2).add hbin
    simp only [add_zero] at hsum
    refine hsum.congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp [err]
    field_simp [hn_pos.ne']
  have hQ_A_bound : ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (A_raw n) ≤ Real.exp (err n) * β n := by
    have hev_4l : ∀ᶠ n : ℕ in atTop, (2 * ℓ n : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      have h2l : Tendsto (fun n : ℕ ↦ (2 * ℓ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [Nat.cast_mul, mul_div_assoc] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul hℓ_div_tendsto
      exact h2l.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 1, hev_4l] with n hn1 h4l
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h4l_nat : 2 * (2 * ℓ n) ≤ n := by
      have hmul := (div_le_iff₀ hn_pos).mp h4l
      exact_mod_cast (by linarith : (2 * (2 * ℓ n) : ℝ) ≤ n)
    let F_set : Finset (Fin n → U × V) := Finset.univ.filter fun w ↦
      (fun i ↦ (w i).1) ∈ hammingThickening (SStar n) (ℓ n) ∧
      (fun i ↦ (w i).2) ∈ hammingThickening (DStar n) (ℓ n)
    have hF_sub : F_set ⊆ hammingThickening (B_raw n) (2 * ℓ n) := by
      intro w' hw'
      simp only [F_set, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_hammingThickening_iff] at hw'
      obtain ⟨⟨u, huS, hdu⟩, ⟨v, hvD, hdv⟩⟩ := hw'
      refine mem_hammingThickening_iff.mpr ⟨fun i ↦ (u i, v i), ?_, ?_⟩
      · simp [B_raw, huS, hvD]
      · have hsub_coords : (Finset.univ.filter fun i : Fin n ↦ (u i, v i) ≠ w' i) ⊆
            (Finset.univ.filter fun i : Fin n ↦ u i ≠ (w' i).1) ∪
            (Finset.univ.filter fun i : Fin n ↦ v i ≠ (w' i).2) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.ext_iff,
            not_and] at hi
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
          by_cases h1 : u i = (w' i).1
          · exact Or.inr (hi h1)
          · exact Or.inl h1
        have hcard := (Finset.card_le_card hsub_coords).trans (Finset.card_union_le _ _)
        change hammingDist (fun i ↦ (u i, v i)) w' ≤ 2 * ℓ n
        simp only [hammingDist] at hdu hdv ⊢
        omega
    have hA_eq : (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (A_raw n) =
        ∑ w ∈ F_set, (PMF.pi (fun _ : Fin n ↦ Q) w).toReal := by
      simpa [A_raw, F_set] using pi_measureReal_eq_sum Q n F_set
    have hF_le_thick :
        ∑ w ∈ F_set, (PMF.pi (fun _ : Fin n ↦ Q) w).toReal ≤
          ∑ w ∈ hammingThickening (B_raw n) (2 * ℓ n),
            (PMF.pi (fun _ : Fin n ↦ Q) w).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hpi_thick := pi_hammingThickening_le (fun _ : Fin n ↦ Q) (B_raw n)
      hγ_pos hγ_le_one (fun _ uv ↦ Finset.inf'_le _ (Finset.mem_univ uv)) (2 * ℓ n)
    have hvol := hammingBallVolume_le_pow_mul_exp_binEntropy
      (q := Fintype.card (U × V)) (n := n) (ℓ := 2 * ℓ n)
      Fintype.card_pos hn1 h4l_nat
    have hB_le_β : ∑ w ∈ B_raw n, (PMF.pi (fun _ : Fin n ↦ Q) w).toReal ≤ β n / η := by
      have hB_eq : ∑ w ∈ B_raw n, (PMF.pi (fun _ : Fin n ↦ Q) w).toReal =
          ∑ u ∈ SStar n, ∑ v ∈ DStar n,
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal := by
        let e : ((Fin n → U) × (Fin n → V)) ≃ (Fin n → U × V) :=
          ⟨fun uv i ↦ (uv.1 i, uv.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
            fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
        dsimp only [B_raw]
        rw [Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type]
        trans ∑ u : Fin n → U, if u ∈ SStar n then
            ∑ v ∈ DStar n, (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [e, Equiv.coe_fn_mk]
          by_cases hu : u ∈ SStar n
          · simp only [hu, true_and, ↓reduceIte]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          · simp [hu]
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hmul_η : η * ∑ u ∈ SStar n, ∑ v ∈ DStar n,
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal ≤ β n := by
        rw [Finset.mul_sum]
        have hstep1 : ∑ u ∈ SStar n, η * ∑ v ∈ DStar n,
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal ≤
            ∑ u ∈ SStar n, ∑ v ∈ DStar n,
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                accProb (K n) (dec n) v (enc n u) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hu_eq : enc n u = mStar n := (Finset.mem_filter.mp hu).2
          have hv_ge : η ≤ accProb (K n) (dec n) v (mStar n) := (Finset.mem_filter.mp hv).2
          rw [hu_eq, mul_comm η _]
          exact mul_le_mul_of_nonneg_left hv_ge ENNReal.toReal_nonneg
        have hstep2 : ∑ u ∈ SStar n, ∑ v ∈ DStar n,
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                accProb (K n) (dec n) v (enc n u) ≤
            ∑ u ∈ SStar n, ∑ v : Fin n → V,
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                accProb (K n) (dec n) v (enc n u) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun v _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (accProb_nonneg _ _ _ _)
        have hstep3 : ∑ u ∈ SStar n, ∑ v : Fin n → V,
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                accProb (K n) (dec n) v (enc n u) ≤
            ∑ u ∈ U_good n, ∑ v : Fin n → V,
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                accProb (K n) (dec n) v (enc n u) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
            Finset.sum_nonneg fun v _ ↦ mul_nonneg ENNReal.toReal_nonneg (accProb_nonneg _ _ _ _)
        exact hstep1.trans (hstep2.trans (hstep3.trans (hβ_bound n)))
      rw [hB_eq]
      exact (le_div_iff₀ hη_pos).mpr (by linarith)
    have hcard_pos : (0 : ℝ) < (Fintype.card (U × V) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hratio_pos : (0 : ℝ) < (Fintype.card (U × V) : ℝ) / γ := div_pos hcard_pos hγ_pos
    have hexp_pow :
        (Fintype.card (U × V) : ℝ) ^ (2 * ℓ n) * γ⁻¹ ^ (2 * ℓ n) =
          Real.exp ((2 * ℓ n : ℝ) * Real.log ((Fintype.card (U × V) : ℝ) / γ)) := by
      rw [← mul_pow, ← div_eq_mul_inv, ← Real.rpow_natCast,
        Real.rpow_def_of_pos hratio_pos, mul_comm]
      push_cast
      rfl
    have hexp_invη : Real.exp (-Real.log η) = η⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hη_pos]
    have hcoeff_eq :
        ((Fintype.card (U × V) : ℝ) ^ (2 * ℓ n) *
            Real.exp ((n : ℝ) * Real.binEntropy ((2 * ℓ n : ℝ) / (n : ℝ)))) *
            γ⁻¹ ^ (2 * ℓ n) * (β n / η) =
          Real.exp (err n) * β n := by
      have h1 :
          ((Fintype.card (U × V) : ℝ) ^ (2 * ℓ n) *
              Real.exp ((n : ℝ) * Real.binEntropy ((2 * ℓ n : ℝ) / (n : ℝ)))) *
              γ⁻¹ ^ (2 * ℓ n) * (β n / η) =
            (η⁻¹ * ((Fintype.card (U × V) : ℝ) ^ (2 * ℓ n) * γ⁻¹ ^ (2 * ℓ n)) *
              Real.exp ((n : ℝ) * Real.binEntropy ((2 * ℓ n : ℝ) / (n : ℝ)))) * β n := by
        rw [div_eq_mul_inv]; ring
      rw [h1, ← hexp_invη, hexp_pow, ← Real.exp_add, ← Real.exp_add]
    calc
      (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (A_raw n)
        = ∑ w ∈ F_set, (PMF.pi (fun _ : Fin n ↦ Q) w).toReal := hA_eq
      _ ≤ ∑ w ∈ hammingThickening (B_raw n) (2 * ℓ n),
            (PMF.pi (fun _ : Fin n ↦ Q) w).toReal := hF_le_thick
      _ ≤ (TauCeti.hammingBallVolume (Fintype.card (U × V)) n (2 * ℓ n) : ℝ) *
            γ⁻¹ ^ (2 * ℓ n) * ∑ w ∈ B_raw n, (PMF.pi (fun _ : Fin n ↦ Q) w).toReal := hpi_thick
      _ ≤ ((Fintype.card (U × V) : ℝ) ^ (2 * ℓ n) *
            Real.exp ((n : ℝ) * Real.binEntropy ((2 * ℓ n : ℝ) / (n : ℝ)))) *
            γ⁻¹ ^ (2 * ℓ n) * (β n / η) := by
          refine mul_le_mul ?_ hB_le_β (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
            (by positivity)
          push_cast at hvol
          exact mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = Real.exp (err n) * β n := hcoeff_eq
  have hθ'_le_D : ∀ θ' : ℝ, ENNReal.ofReal θ' < θ → θ' ≤ D := by
    intro θ' hθ'
    have hδ_bound : ∀ δ₀ : ℝ, 0 < δ₀ → θ' - δ₀ ≤ D := fun δ₀ hδ₀ ↦ by
      have hev_err : ∀ᶠ n : ℕ in atTop, err n ≤ (n : ℝ) * δ₀ := by
        filter_upwards [eventually_ge_atTop 1, herr_div_tendsto.eventually (gt_mem_nhds hδ₀)]
          with n hn1 hn_div
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hlt := (div_lt_iff₀ hn_pos).mp hn_div
        linarith
      have hev_Q : ∀ᶠ n : ℕ in atTop,
          (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (A_raw n) ≤
            Real.exp (-(n : ℝ) * (θ' - δ₀)) := by
        filter_upwards [hQ_A_bound, hach_iff.2 θ' hθ', hev_err] with n hnQ hnβ hnerr
        calc
          (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real (A_raw n)
            ≤ Real.exp (err n) * β n := hnQ
          _ ≤ Real.exp (err n) * Real.exp (-(n : ℝ) * θ') :=
              mul_le_mul_of_nonneg_left hnβ (Real.exp_pos _).le
          _ = Real.exp (err n + -(n : ℝ) * θ') := (Real.exp_add _ _).symm
          _ ≤ Real.exp ((n : ℝ) * δ₀ + -(n : ℝ) * θ') :=
              Real.exp_le_exp.mpr (add_le_add hnerr le_rfl)
          _ = Real.exp (-(n : ℝ) * (θ' - δ₀)) := by ring_nf
      have hcon := Statistics.stein_converse_exponent μ.toMeasure Q.toMeasure hkl_fin A_raw
        (fun _ ↦ Finset.measurableSet _) (by norm_num : (2 / 3 : ℝ) < 1) hlevel hev_Q
      rwa [hkl_toReal] at hcon
    by_contra hnot
    push Not at hnot
    have hδ₀ : 0 < (θ' - D) / 2 := by linarith
    have hbad := hδ_bound ((θ' - D) / 2) hδ₀
    linarith
  by_contra hnot
  push Not at hnot
  rw [hE1_real] at hnot
  obtain ⟨θ', hD_lt_θ', hθ'_lt⟩ : ∃ θ' : ℝ, D < θ' ∧ ENNReal.ofReal θ' < θ := by
    by_cases hθ_top : θ = ⊤
    · exact ⟨D + 1, by linarith, hθ_top ▸ ENNReal.ofReal_lt_top⟩
    · have hθ_pos : 0 < θ.toReal := ENNReal.toReal_pos (zero_le.trans_lt hnot).ne' hθ_top
      have hθ_eq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθ_top
      have hD_lt_r : D < θ.toReal := by
        have h1 : ENNReal.ofReal D < ENNReal.ofReal θ.toReal := by rwa [hθ_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp h1
      refine ⟨(D + θ.toReal) / 2, by linarith, ?_⟩
      conv_rhs => rw [← hθ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr (by linarith)
  exact (not_le_of_gt hD_lt_θ') (hθ'_le_D θ' hθ'_lt)

/-- **General zero-rate converse (Shalaby–Papamarcou 1992)**: for arbitrary finite message
alphabets `M n` with `Real.log (Fintype.card (M n)) / n → 0` and arbitrary downstream discrete
channels `K n : DiscreteChannel (M n) (Z n)`, any rate `θ` achievable at Type-I error level
`ε < 1` satisfies `θ ≤ exponentE1 P Q`. -/
theorem zeroRate_channel_converse_bound
    {U V : Type*} [Fintype U] [Fintype V]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    {M Z : ℕ → Type*} [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, Fintype (Z n)]
    (K : ∀ n : ℕ, DiscreteChannel (M n) (Z n))
    (enc : ∀ n : ℕ, (Fin n → U) → M n)
    (dec : ∀ n : ℕ, (Fin n → V) → Z n → Fin 2)
    (hM : Tendsto (fun n : ℕ ↦ Real.log (Fintype.card (M n)) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞}
    (hach : IsRateAchieved
      (fun n ↦ ∑ u : Fin n → U, ∑ v : Fin n → V, ∑ z : Z n,
        if dec n v z = 1 then
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * (K n (enc n u) z).toReal
        else 0)
      (fun n ↦ ∑ u : Fin n → U, ∑ v : Fin n → V, ∑ z : Z n,
        if dec n v z = 0 then
          (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * (K n (enc n u) z).toReal
        else 0)
      ε θ) :
    θ ≤ exponentE1 P Q := by
  classical
  let α : ℕ → ℝ := fun n ↦ ∑ u : Fin n → U, ∑ v : Fin n → V, ∑ z : Z n,
    if dec n v z = 1 then
      (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * (K n (enc n u) z).toReal
    else 0
  let β : ℕ → ℝ := fun n ↦ ∑ u : Fin n → U, ∑ v : Fin n → V, ∑ z : Z n,
    if dec n v z = 0 then
      (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * (K n (enc n u) z).toReal
    else 0
  have hU_good : Tendsto (fun n : ℕ ↦
      1 - ∑ u ∈ (Finset.univ : Finset (Fin n → U)),
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) atTop (𝓝 0) := by
    have hzero : ∀ n : ℕ, 1 - ∑ u ∈ (Finset.univ : Finset (Fin n → U)),
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal = 0 := fun n ↦ by
      rw [show (∑ u ∈ (Finset.univ : Finset (Fin n → U)),
          (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) = 1 from
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst)).sum_toReal_eq_one, sub_self]
    simpa only [hzero] using tendsto_const_nhds
  have hα_le_one : ∀ n, α n ≤ 1 := fun n ↦ by
    have h1 := one_sub_typeI_eq_sum_accProb P n (K n) (enc n) (dec n)
    have hnn : 0 ≤ ∑ u : Fin n → U, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
          accProb (K n) (dec n) v (enc n u) :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg ENNReal.toReal_nonneg (accProb_nonneg _ _ _ _)
    linarith
  have hα_bound : ∀ n, 1 - α n ≤
      (1 - ∑ u ∈ (Finset.univ : Finset (Fin n → U)),
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) +
      ∑ u ∈ Finset.univ, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
          accProb (K n) (dec n) v (enc n u) := fun n ↦ by
    rw [show (∑ u ∈ (Finset.univ : Finset (Fin n → U)),
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) = 1 from
      (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst)).sum_toReal_eq_one, sub_self, zero_add]
    exact (one_sub_typeI_eq_sum_accProb P n (K n) (enc n) (dec n)).le
  have hβ_nonneg : ∀ n, 0 ≤ β n := fun n ↦
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun z _ ↦ by
      split_ifs <;> positivity
  have hβ_le_one : ∀ n, β n ≤ 1 := fun n ↦ by
    rw [show β n = ∑ u : Fin n → U, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
          accProb (K n) (dec n) v (enc n u) from
      typeII_eq_sum_accProb Q n (K n) (enc n) (dec n)]
    calc
      ∑ u : Fin n → U, ∑ v : Fin n → V,
          (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
            accProb (K n) (dec n) v (enc n u)
        ≤ ∑ u : Fin n → U, ∑ v : Fin n → V,
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * 1 :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (accProb_le_one _ _ _ _) ENNReal.toReal_nonneg
      _ = 1 := by simp_rw [mul_one]; exact pi_toReal_prod_sum_eq_one Q n
  have hβ_bound : ∀ n,
      ∑ u ∈ Finset.univ, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
          accProb (K n) (dec n) v (enc n u) ≤ β n := fun n ↦
    (typeII_eq_sum_accProb Q n (K n) (enc n) (dec n)).ge
  exact zeroRate_channel_subset_converse_bound P Q hQ K enc dec (fun _ ↦ Finset.univ) α β hM
    hU_good hα_le_one hα_bound hβ_nonneg hβ_le_one hβ_bound hε hach

/-! ### 3. Specializations to `DetectionScheme` and subexponential codeword subsets -/

/-- Zero-rate converse for `DetectionScheme U V X Y n (k n)` whenever `(k n : ℝ) / n → 0`
(covering both sublinear `k n` in Theorem 1 Case 1 and fixed finite `k` in Remark 1). -/
theorem zeroRate_detection_scheme_converse
    {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Nonempty X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (k : ℕ → ℕ) (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (S : ∀ n : ℕ, DetectionScheme U V X Y n (k n)) {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞}
    (hach : IsRateAchieved (fun n ↦ typeIError P Γ (S n))
      (fun n ↦ typeIIError Q Γ (S n)) ε θ) :
    θ ≤ exponentE1 P Q := by
  have _ := Fintype.ofFinite X
  have hM : Tendsto (fun n : ℕ ↦ Real.log (Fintype.card (Fin (k n) → X)) / (n : ℝ))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) * Real.log (Fintype.card X))
        atTop (𝓝 0) := by
      simpa using hk.mul tendsto_const_nhds
    refine hlim.congr fun n ↦ ?_
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    ring
  refine zeroRate_channel_converse_bound P Q hQ
    (M := fun n ↦ Fin (k n) → X) (Z := fun n ↦ Fin (k n) → Y)
    (fun n ↦ dmcExtend (k n) Γ) (fun n ↦ (S n).encode) (fun n ↦ (S n).decode) hM hε ?_
  simpa only [typeIError_def, typeIIError_def, jointErrorProb_def] using hach

/-- Converse bound `θ ≤ exponentE1 P Q` for any `IsSublinAchievable` exponent when
`(k n : ℝ) / n → 0`. -/
theorem sublin_case1_converse
    {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Nonempty X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (k : ℕ → ℕ) (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞} (h : IsSublinAchievable P Q Γ k ε θ) :
    θ ≤ exponentE1 P Q := by
  rw [isSublinAchievable_def] at h
  obtain ⟨_, S, hach⟩ := h
  exact zeroRate_detection_scheme_converse P Q hQ Γ k hk S hε hach

/-- Operational Stein-exponent upper bound `steinExponentSublin P Q Γ k ε ≤ exponentE1 P Q`
whenever `(k n : ℝ) / n → 0` and `ε < 1`. -/
theorem steinExponentSublin_le_exponentE1
    {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Nonempty X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (k : ℕ → ℕ) (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : ε < 1) :
    steinExponentSublin P Q Γ k ε ≤ exponentE1 P Q := by
  rw [steinExponentSublin_def]
  exact sSup_le fun _ h ↦ sublin_case1_converse P Q hQ Γ k hk hε h

/-- Zero-rate converse for `DetectionScheme U V X Y n (m n)` whose encoder takes values inside a
subexponentially growing codeword subset `C n ⊆ (Fin (m n) → X)` on a high-probability subset
`U_good n` with `1 - P_U^n(U_good n) → 0`. Used in Theorem 2 (`SublinearCost.lean`) and Theorem 3
(`ExpectedCostConverse.lean`). -/
theorem subexp_highProb_factor_converse
    {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (m : ℕ → ℕ) (U_good : ∀ n : ℕ, Finset (Fin n → U))
    (hU_good : Tendsto (fun n : ℕ ↦
      1 - ∑ u ∈ U_good n, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) atTop (𝓝 0))
    (C : ∀ n : ℕ, Finset (Fin (m n) → X)) (hC_ne : ∀ n, (C n).Nonempty)
    (hC_growth : Tendsto (fun n : ℕ ↦ Real.log ((C n).card : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (S : ∀ n : ℕ, DetectionScheme U V X Y n (m n))
    (hfac : ∀ n (u : Fin n → U), u ∈ U_good n → (S n).encode u ∈ C n)
    {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞}
    (hach : IsRateAchieved (fun n ↦ typeIError P Γ (S n))
      (fun n ↦ typeIIError Q Γ (S n)) ε θ) :
    θ ≤ exponentE1 P Q := by
  classical
  have _ := Fintype.ofFinite X
  let M : ℕ → Type _ := fun n ↦ ↥(C n)
  have _ : ∀ n, Nonempty (M n) := fun n ↦ ⟨⟨(hC_ne n).choose, (hC_ne n).choose_spec⟩⟩
  let xDefault : ∀ n, M n := fun n ↦ ⟨(hC_ne n).choose, (hC_ne n).choose_spec⟩
  let enc' : ∀ n, (Fin n → U) → M n := fun n u ↦
    if h : u ∈ U_good n then ⟨(S n).encode u, hfac n u h⟩ else xDefault n
  let K : ∀ n, DiscreteChannel (M n) (Fin (m n) → Y) := fun n c ↦ dmcExtend (m n) Γ c.1
  have hM_growth : Tendsto (fun n : ℕ ↦ Real.log (Fintype.card (M n)) / (n : ℝ)) atTop (𝓝 0) :=
    hC_growth.congr fun n ↦ by rw [Fintype.card_coe]
  have hacc_eq : ∀ n (u : Fin n → U) (v : Fin n → V), u ∈ U_good n →
      accProb (K n) (S n).decode v (enc' n u) =
        accProb (dmcExtend (m n) Γ) (S n).decode v ((S n).encode u) := fun n u v hu ↦ by
    have henc : (enc' n u).1 = (S n).encode u := by simp [enc', hu]
    simp only [accProb, K, henc]
  have hα_bound : ∀ n, 1 - typeIError P Γ (S n) ≤
      (1 - ∑ u ∈ U_good n, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) +
      ∑ u ∈ U_good n, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
          accProb (K n) (S n).decode v (enc' n u) := fun n ↦ by
    have hcompl : 1 - ∑ u ∈ U_good n, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal =
        ∑ u ∈ (U_good n)ᶜ, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal := by
      have htot := Finset.sum_add_sum_compl (U_good n)
        fun u ↦ (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal
      rw [(PMF.pi (fun _ : Fin n ↦ P.map Prod.fst)).sum_toReal_eq_one] at htot
      linarith
    rw [hcompl, typeIError_def, jointErrorProb_def, one_sub_typeI_eq_sum_accProb,
      ← Finset.sum_add_sum_compl (U_good n), add_comm]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun u _ ↦ ?_
      calc
        ∑ v : Fin n → V,
            (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
              accProb (dmcExtend (m n) Γ) (S n).decode v ((S n).encode u)
          ≤ ∑ v : Fin n → V, (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * 1 :=
            Finset.sum_le_sum fun v _ ↦
              mul_le_mul_of_nonneg_left (accProb_le_one _ _ _ _) ENNReal.toReal_nonneg
        _ = (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal := by
            simp_rw [mul_one, sum_pi_prod_fst]
    · refine le_of_eq (Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v _ ↦ ?_)
      rw [hacc_eq n u v hu]
  have hβ_bound : ∀ n,
      ∑ u ∈ U_good n, ∑ v : Fin n → V,
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
          accProb (K n) (S n).decode v (enc' n u) ≤ typeIIError Q Γ (S n) := fun n ↦ by
    rw [typeIIError_def, jointErrorProb_def, typeII_eq_sum_accProb]
    calc
      ∑ u ∈ U_good n, ∑ v : Fin n → V,
          (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
            accProb (K n) (S n).decode v (enc' n u)
        = ∑ u ∈ U_good n, ∑ v : Fin n → V,
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
              accProb (dmcExtend (m n) Γ) (S n).decode v ((S n).encode u) := by
            refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            rw [hacc_eq n u v hu]
      _ ≤ ∑ u : Fin n → U, ∑ v : Fin n → V,
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
              accProb (dmcExtend (m n) Γ) (S n).decode v ((S n).encode u) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (accProb_nonneg _ _ _ _)
  exact zeroRate_channel_subset_converse_bound P Q hQ K enc' (fun n ↦ (S n).decode) U_good
    (fun n ↦ typeIError P Γ (S n)) (fun n ↦ typeIIError Q Γ (S n)) hM_growth hU_good
    (fun n ↦ typeIError_le_one P Γ (S n)) hα_bound
    (fun n ↦ typeIIError_nonneg Q Γ (S n)) (fun n ↦ typeIIError_le_one Q Γ (S n))
    hβ_bound hε hach

/-- Zero-rate converse for `DetectionScheme U V X Y n (m n)` whose encoder takes values inside a
subexponentially growing codeword subset `C n ⊆ (Fin (m n) → X)` on `(P_U^n ∪ Q_U^n)`-supported
inputs. Used in Theorem 2 (`SublinearCost.lean`). -/
theorem subexp_factor_converse
    {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (m : ℕ → ℕ) (C : ∀ n : ℕ, Finset (Fin (m n) → X)) (hC_ne : ∀ n, (C n).Nonempty)
    (hC_growth : Tendsto (fun n : ℕ ↦ Real.log ((C n).card : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (S : ∀ n : ℕ, DetectionScheme U V X Y n (m n))
    (hfac : ∀ n (u : Fin n → U),
      (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u ≠ 0 ∨
        PMF.pi (fun _ : Fin n ↦ Q.map Prod.fst) u ≠ 0) → (S n).encode u ∈ C n)
    {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞}
    (hach : IsRateAchieved (fun n ↦ typeIError P Γ (S n))
      (fun n ↦ typeIIError Q Γ (S n)) ε θ) :
    θ ≤ exponentE1 P Q := by
  classical
  have _ := Fintype.ofFinite X
  let U_good : ∀ n : ℕ, Finset (Fin n → U) := fun n ↦ Finset.univ.filter fun u ↦
    PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u ≠ 0 ∨
      PMF.pi (fun _ : Fin n ↦ Q.map Prod.fst) u ≠ 0
  have hU_good : Tendsto (fun n : ℕ ↦
      1 - ∑ u ∈ U_good n, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) atTop (𝓝 0) := by
    have hzero : ∀ n : ℕ,
        1 - ∑ u ∈ U_good n, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal = 0 := fun n ↦ by
      have htot := Finset.sum_add_sum_compl (U_good n)
        fun u ↦ (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal
      rw [(PMF.pi (fun _ : Fin n ↦ P.map Prod.fst)).sum_toReal_eq_one] at htot
      have hc : ∑ u ∈ (U_good n)ᶜ, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          simp only [U_good, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or, not_not] at hu
          simp [hu.1]
      linarith
    simpa only [hzero] using tendsto_const_nhds
  exact subexp_highProb_factor_converse P Q hQ Γ m U_good hU_good C hC_ne hC_growth S
    (fun n u hu ↦ hfac n u (Finset.mem_filter.mp hu).2) hε hach

end Papers.arxiv_2601_07989

end

