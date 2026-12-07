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

public import Papers.arxiv_2601_07989.SublinearUses

import PaperLib.InformationTheory.Entropy.StrongTypicality
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Expected-Cost Achievability for Fully-Connected Channels (Theorem 3, Case 2)

Formalization of Section IV / Appendix D (`\label{sec:achievability}`, `\eqref{eq:IIIb}`,
`\eqref{eq:IIId}`) of Bounhar–Sarkiss–Wigger (`arXiv:2601.07989v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Expected cost under hypothesis `H = 0` (`\eqref{eq:IIIb}`, Appendix D.1)**:
   `expCostH0_case2_achievable` and `exponent_le_steinExponentExpCostH0_case2`, achieving every
   `0 < θ < min (exponentE1 P Q) (exponentE2 P Q Γ)` when `¬ HasZeroErrorInputPair Γ`.
2. **Expected cost under both hypotheses `H ∈ {0, 1}` (`\eqref{eq:IIId}`, Appendix D.2)**:
   `expCostBoth_case2_achievable` and `exponent_le_steinExponentExpCostBoth_case2`, achieving
   every `0 < θ < min (exponentE1 P Q) (min (exponentE2 P Q Γ) (exponentE3 P Q))` when
   `¬ HasZeroErrorInputPair Γ`.

## Source correspondence

In `ResourceLimited_Detection_v5.tex` (`arXiv:2601.07989v1`):
- Section IV (`\label{thm:expected}`, `\eqref{eq:IIIb}`),
  Appendix D.1:
  `expCostH0_case2_achievable`, `exponent_le_steinExponentExpCostH0_case2`.
- Section IV (`\label{thm:expected}`, `\eqref{eq:IIId}`), Appendix D.2:
  `expCostBoth_case2_achievable`, `exponent_le_steinExponentExpCostBoth_case2`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_07989

/-! ### 1. Asymptotic and variational compactness helpers -/

section Helpers

private lemma eventually_pow_mul_exp_neg_le_one (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n + 1 : ℝ) ^ d) * Real.exp (-(n : ℝ) * δ) ≤ 1 := by
  let C₀ : ℝ := ((2 : ℝ) ^ d * ((d + 1).factorial : ℝ)) / δ ^ (d + 1)
  refine eventually_atTop.mpr ⟨Nat.ceil C₀ + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnC : C₀ ≤ (n : ℝ) :=
    (Nat.le_ceil C₀).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn)
  have hpow_exp : ((n : ℝ) * δ) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ Real.exp ((n : ℝ) * δ) :=
    Real.pow_div_factorial_le_exp ((n : ℝ) * δ) (mul_nonneg hn_pos.le hδ.le) (d + 1)
  have hexp_pos : 0 < Real.exp ((n : ℝ) * δ) := Real.exp_pos _
  have hfact_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
  have hnp1 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have h1 : (n + 1 : ℝ) ^ d ≤ Real.exp ((n : ℝ) * δ) := by
    calc (n + 1 : ℝ) ^ d
        ≤ (2 * (n : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hnp1 d
      _ = (2 : ℝ) ^ d * (n : ℝ) ^ d := mul_pow 2 (n : ℝ) d
      _ = (C₀ / (n : ℝ)) * (((n : ℝ) * δ) ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
          dsimp only [C₀]
          rw [mul_pow, pow_succ (n : ℝ) d]
          field_simp [hn_pos.ne', hδ.ne', hfact_pos.ne']
      _ ≤ 1 * Real.exp ((n : ℝ) * δ) :=
          mul_le_mul ((div_le_one hn_pos).mpr hnC) hpow_exp (by positivity) zero_le_one
      _ = Real.exp ((n : ℝ) * δ) := one_mul _
  rw [show -(n : ℝ) * δ = -((n : ℝ) * δ) by ring, Real.exp_neg]
  exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hexp_pos.le)).trans_eq
    (mul_inv_cancel₀ hexp_pos.ne')

private lemma eventually_poly_exp_le_exp {θ₁ θ₂ : ℝ} (hlt : θ₂ < θ₁) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℝ) ^ d) * Real.exp (-(n : ℝ) * θ₁) ≤ Real.exp (-(n : ℝ) * θ₂) := by
  filter_upwards [eventually_pow_mul_exp_neg_le_one d (sub_pos.mpr hlt)] with n hn
  have hexp : Real.exp (-(n : ℝ) * θ₁) =
      Real.exp (-(n : ℝ) * (θ₁ - θ₂)) * Real.exp (-(n : ℝ) * θ₂) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq (one_mul _)

private lemma eventually_const_mul_exp_le_exp (K : ℝ) {θ₁ θ₂ : ℝ} (hlt : θ₂ < θ₁) :
    ∀ᶠ n : ℕ in atTop, K * Real.exp (-(n : ℝ) * θ₁) ≤ Real.exp (-(n : ℝ) * θ₂) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * (θ₁ - θ₂))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hlt))
  filter_upwards [hexp.eventually_ge_atTop K] with n hn
  have hmul := mul_le_mul_of_nonneg_right hn (Real.exp_pos (-(n : ℝ) * θ₁)).le
  refine hmul.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

private lemma toReal_lt_of_ofReal_lt {θ' : ℝ} {θ : ℝ≥0∞} (hθ_top : θ ≠ ⊤)
    (h : ENNReal.ofReal θ' < θ) : θ' < θ.toReal := by
  by_cases hθ'0 : 0 ≤ θ'
  · have hθ_eq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθ_top
    have hθ_pos : 0 < θ.toReal := by
      have h0 : (0 : ℝ≥0∞) < θ :=
        (ENNReal.ofReal_zero ▸ ENNReal.ofReal_le_ofReal hθ'0).trans_lt h
      exact ENNReal.toReal_pos h0.ne' hθ_top
    rw [← hθ_eq] at h
    exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp h
  · push Not at hθ'0
    exact hθ'0.trans_le ENNReal.toReal_nonneg

private lemma sum_pi_prod_snd_local {U V : Type*} [Fintype U] (μ : PMF (U × V)) (n : ℕ)
    (v : Fin n → V) :
    ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal =
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal := by
  have hprod : ∀ u : Fin n → U,
      (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal =
        ∏ i : Fin n, (μ (u i, v i)).toReal := fun u ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hprod, ← Fintype.prod_sum fun i a ↦ (μ (a, v i)).toReal, PMF.pi_apply,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _]

private lemma exists_pos_le_discreteKLDiv_of_lt_sInf_marginals {U V : Type*} [Fintype U]
    [Fintype V] (mU : PMF U) (mV : PMF V) (Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    {θ' : ℝ}
    (hθ' : θ' < (let _ : MeasurableSpace (U × V) := ⊤
      sInf {d : ℝ≥0∞ | ∃ μ : PMF (U × V),
        μ.map Prod.fst = mU ∧ μ.map Prod.snd = mV ∧
          d = InformationTheory.klDiv μ.toMeasure Q.toMeasure}).toReal) :
    ∃ μ > 0, ∀ ν : PMF (U × V),
      (∀ u : U, |(ν.map Prod.fst u).toReal - (mU u).toReal| ≤ μ) →
      (∀ v : V, |(ν.map Prod.snd v).toReal - (mV v).toReal| ≤ μ) →
        θ' ≤ discreteKLDiv ν.toProbDist Q.toProbDist := by
  classical
  let C : Set (U × V → ℝ) := {p | (∀ uv, 0 ≤ p uv) ∧ ∑ uv, p uv = 1}
  have hC_cpt : IsCompact C := isCompact_probDistSet (U × V)
  have hQ_ne : ∀ uv : U × V, Q.toProbDist uv ≠ 0 := fun uv ↦
    (ENNReal.toReal_pos (hQ uv).ne' (Q.apply_ne_top uv)).ne'
  have hF_cont : ContinuousOn (fun p ↦ discreteKLDiv p Q.toProbDist) C :=
    (continuousOn_discreteKLDiv_left Q.toProbDist).mono fun p _ uv hq ↦ absurd hq (hQ_ne uv)
  let B : Set (U × V → ℝ) := C ∩ (fun p ↦ discreteKLDiv p Q.toProbDist) ⁻¹' Set.Iic θ'
  have hB_cpt : IsCompact B := hC_cpt.of_isClosed_subset
    (hF_cont.preimage_isClosed_of_isClosed hC_cpt.isClosed isClosed_Iic) Set.inter_subset_left
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · refine ⟨1, zero_lt_one, fun ν _ _ ↦ ?_⟩
    by_contra hlt
    have hnot : ν.toProbDist ∉ B := by rw [hBe]; exact Set.notMem_empty _
    exact hnot ⟨ν.isProbDist_toProbDist, (not_le.mp hlt).le⟩
  · let g : (U × V → ℝ) → ℝ := fun p ↦
      (∑ u : U, |∑ v : V, p (u, v) - (mU u).toReal|) +
        (∑ v : V, |∑ u : U, p (u, v) - (mV v).toReal|)
    have hg_cont : Continuous g :=
      (continuous_finsetSum Finset.univ fun u _ ↦ Continuous.abs
        ((continuous_finsetSum Finset.univ fun v _ ↦ continuous_apply (u, v)).sub
          continuous_const)).add
        (continuous_finsetSum Finset.univ fun v _ ↦ Continuous.abs
          ((continuous_finsetSum Finset.univ fun u _ ↦ continuous_apply (u, v)).sub
            continuous_const))
    obtain ⟨p₀, hp₀B, hp₀_min⟩ := hB_cpt.exists_isMinOn hBne hg_cont.continuousOn
    have hp₀_pos : 0 < g p₀ := by
      by_contra hle
      push Not at hle
      have hnn1 : 0 ≤ ∑ u : U, |∑ v : V, p₀ (u, v) - (mU u).toReal| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hnn2 : 0 ≤ ∑ v : V, |∑ u : U, p₀ (u, v) - (mV v).toReal| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsum1_0 : (∑ u : U, |∑ v : V, p₀ (u, v) - (mU u).toReal|) = 0 := by
        dsimp [g] at hle; linarith
      have hsum2_0 : (∑ v : V, |∑ u : U, p₀ (u, v) - (mV v).toReal|) = 0 := by
        dsimp [g] at hle; linarith
      have hp₀_prob : IsProbDist p₀ := hp₀B.1
      let μ₀ : PMF (U × V) := hp₀_prob.toPMF
      have hμ₀_fst : μ₀.map Prod.fst = mU := by
        ext u
        refine (ENNReal.toReal_eq_toReal_iff' ((μ₀.map Prod.fst).apply_ne_top u)
          (mU.apply_ne_top u)).mp ?_
        rw [PMF.map_fst_apply_fintype μ₀, ENNReal.toReal_sum fun _ _ ↦ μ₀.apply_ne_top _]
        simp_rw [μ₀, hp₀_prob.toReal_toPMF_apply]
        exact sub_eq_zero.mp (abs_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum1_0
            u (Finset.mem_univ u)))
      have hμ₀_snd : μ₀.map Prod.snd = mV := by
        ext v
        refine (ENNReal.toReal_eq_toReal_iff' ((μ₀.map Prod.snd).apply_ne_top v)
          (mV.apply_ne_top v)).mp ?_
        rw [PMF.map_snd_apply_fintype μ₀, ENNReal.toReal_sum fun _ _ ↦ μ₀.apply_ne_top _]
        simp_rw [μ₀, hp₀_prob.toReal_toPMF_apply]
        exact sub_eq_zero.mp (abs_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum2_0
            v (Finset.mem_univ v)))
      let _ : MeasurableSpace (U × V) := ⊤
      let _ : MeasurableSingletonClass (U × V) := ⟨fun _ ↦ trivial⟩
      have hInf_le :
          sInf {d : ℝ≥0∞ | ∃ μ : PMF (U × V),
            μ.map Prod.fst = mU ∧ μ.map Prod.snd = mV ∧
              d = InformationTheory.klDiv μ.toMeasure Q.toMeasure} ≤
            InformationTheory.klDiv μ₀.toMeasure Q.toMeasure :=
        sInf_le ⟨μ₀, hμ₀_fst, hμ₀_snd, rfl⟩
      have hkl_eq := klDiv_pmf_eq_ofReal_discreteKLDiv μ₀ Q hQ
      rw [hkl_eq.1] at hInf_le
      have hInf_real_le :
          (sInf {d : ℝ≥0∞ | ∃ μ : PMF (U × V),
            μ.map Prod.fst = mU ∧ μ.map Prod.snd = mV ∧
              d = InformationTheory.klDiv μ.toMeasure Q.toMeasure}).toReal ≤
            discreteKLDiv p₀ Q.toProbDist := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hInf_le
        rwa [ENNReal.toReal_ofReal hkl_eq.2, hp₀_prob.toProbDist_toPMF] at h
      have hp₀_le : discreteKLDiv p₀ Q.toProbDist ≤ θ' := hp₀B.2
      linarith
    have hU_ne : Nonempty U := ⟨mU.support_nonempty.choose⟩
    have hcard_pos : (0 : ℝ) < (Fintype.card U : ℝ) + (Fintype.card V : ℝ) := by
      have : 0 < Fintype.card U := Fintype.card_pos
      positivity
    let μ : ℝ := g p₀ / (2 * ((Fintype.card U : ℝ) + (Fintype.card V : ℝ)))
    refine ⟨μ, by positivity, fun ν hfst hsnd ↦ ?_⟩
    have h1 : (∑ u : U, |∑ v : V, ν.toProbDist (u, v) - (mU u).toReal|) ≤
        (Fintype.card U : ℝ) * μ := by
      calc ∑ u : U, |∑ v : V, ν.toProbDist (u, v) - (mU u).toReal|
          = ∑ u : U, |(ν.map Prod.fst u).toReal - (mU u).toReal| := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [PMF.map_fst_apply_fintype ν, ENNReal.toReal_sum fun _ _ ↦ ν.apply_ne_top _]
            simp_rw [PMF.toProbDist_apply]
        _ ≤ ∑ _u : U, μ := Finset.sum_le_sum fun u _ ↦ hfst u
        _ = (Fintype.card U : ℝ) * μ := by simp
    have h2 : (∑ v : V, |∑ u : U, ν.toProbDist (u, v) - (mV v).toReal|) ≤
        (Fintype.card V : ℝ) * μ := by
      calc ∑ v : V, |∑ u : U, ν.toProbDist (u, v) - (mV v).toReal|
          = ∑ v : V, |(ν.map Prod.snd v).toReal - (mV v).toReal| := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [PMF.map_snd_apply_fintype ν, ENNReal.toReal_sum fun _ _ ↦ ν.apply_ne_top _]
            simp_rw [PMF.toProbDist_apply]
        _ ≤ ∑ _v : V, μ := Finset.sum_le_sum fun v _ ↦ hsnd v
        _ = (Fintype.card V : ℝ) * μ := by simp
    by_contra hlt
    have hmem : ν.toProbDist ∈ B := ⟨ν.isProbDist_toProbDist, (not_le.mp hlt).le⟩
    have hg_min : g p₀ ≤ g ν.toProbDist := hp₀_min hmem
    have hg_le : g ν.toProbDist ≤ ((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) * μ :=
      (add_le_add h1 h2).trans_eq (by ring)
    have heq : ((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) * μ = g p₀ / 2 := by
      dsimp [μ]; field_simp [hcard_pos.ne']
    linarith

private lemma exists_pos_strongTypicalFinset_pi_le {α : Type*} [Fintype α] (F P : PMF α)
    (hsupp : F.support ⊆ P.support) {D' : ℝ}
    (hD' : D' < discreteKLDiv F.toProbDist P.toProbDist) :
    ∃ r > 0, ∀ {μ : ℝ}, μ ∈ Set.Ioo 0 r → ∀ {n : ℕ}, 1 ≤ n →
      (∑ x ∈ strongTypicalFinset n F μ, (PMF.pi (fun _ : Fin n ↦ P) x).toReal) ≤
        ((n + 1 : ℝ) ^ Fintype.card α) * Real.exp (-(n : ℝ) * D') := by
  classical
  have hsupp_r : ∀ a : α, P.toProbDist a = 0 → F.toProbDist a = 0 := fun a ha ↦ by
    have hPa : P a = 0 :=
      ((ENNReal.toReal_eq_zero_iff (P a)).mp
        (by simpa [PMF.toProbDist_apply] using ha)).resolve_right (P.apply_ne_top a)
    have hFa : F a = 0 := by
      by_contra hne_f
      exact (P.mem_support_iff a).mp (hsupp ((F.mem_support_iff a).mpr hne_f)) hPa
    simp [PMF.toProbDist_apply, hFa]
  have hmem_F : F.toProbDist ∈
      {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ a, P.toProbDist a = 0 → p a = 0} :=
    ⟨F.isProbDist_toProbDist.1, F.isProbDist_toProbDist.2, hsupp_r⟩
  have hne : ({F.toProbDist} ∩
      {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ a, P.toProbDist a = 0 → p a = 0}).Nonempty :=
    ⟨F.toProbDist, rfl, hmem_F⟩
  have htend := tendsto_sInf_discreteKLDiv_closed_support P.toProbDist
    (isClosed_singleton (x := F.toProbDist)) hne
  have hlim_eq : sInf ((fun p ↦ discreteKLDiv p P.toProbDist) ''
      ({F.toProbDist} ∩
        {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ a, P.toProbDist a = 0 → p a = 0})) =
      discreteKLDiv F.toProbDist P.toProbDist := by
    have hinter : {F.toProbDist} ∩
        {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ a, P.toProbDist a = 0 → p a = 0} =
        {F.toProbDist} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, hp ▸ hmem_F⟩⟩
    rw [hinter, Set.image_singleton, csInf_singleton]
  rw [hlim_eq] at htend
  have hev := htend.eventually (lt_mem_nhds hD')
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr_ball⟩ := hev
  refine ⟨r, hr_pos, fun {μ} hμ {n} hn ↦ ?_⟩
  have hμ_inf : D' < sInf ((fun p ↦ discreteKLDiv p P.toProbDist) ''
      {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
        (∀ a, P.toProbDist a = 0 → p a = 0) ∧
        ∃ q ∈ ({F.toProbDist} : Set (α → ℝ)), ∀ a, |p a - q a| ≤ μ}) := by
    refine hr_ball ⟨?_, hμ.1⟩
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hμ.1]
    exact hμ.2
  refine sum_strongTypicalFinset_pi_le hn F P μ fun ν hνF hν_ball hνP ↦ ?_
  have hmem_set : ν.toProbDist ∈
      {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
        (∀ a, P.toProbDist a = 0 → p a = 0) ∧
        ∃ q ∈ ({F.toProbDist} : Set (α → ℝ)), ∀ a, |p a - q a| ≤ μ} := by
    refine ⟨ν.isProbDist_toProbDist.1, ν.isProbDist_toProbDist.2, ?_, F.toProbDist, rfl, ?_⟩
    · intro a ha
      have hPa : P a = 0 :=
        ((ENNReal.toReal_eq_zero_iff (P a)).mp
          (by simpa [PMF.toProbDist_apply] using ha)).resolve_right (P.apply_ne_top a)
      have hνa : ν a = 0 := by
        by_contra hne_ν
        exact (P.mem_support_iff a).mp (hνP ((ν.mem_support_iff a).mpr hne_ν)) hPa
      simp [PMF.toProbDist_apply, hνa]
    · intro a
      simp only [PMF.toProbDist_apply]
      by_cases hFa : F a = 0
      · have hνa : ν a = 0 := by
          by_contra hne_ν
          exact (F.mem_support_iff a).mp (hνF ((ν.mem_support_iff a).mpr hne_ν)) hFa
        simpa [hFa, hνa] using hμ.1.le
      · exact hν_ball a hFa
  have hbdd : BddBelow ((fun p ↦ discreteKLDiv p P.toProbDist) ''
      {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
        (∀ a, P.toProbDist a = 0 → p a = 0) ∧
        ∃ q ∈ ({F.toProbDist} : Set (α → ℝ)), ∀ a, |p a - q a| ≤ μ}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    exact discreteKLDiv_nonneg hp.1 (fun _ ↦ P.toProbDist_nonneg _) hp.2.1
      P.sum_toReal_eq_one hp.2.2.1
  have hle := csInf_le hbdd ⟨ν.toProbDist, hmem_set, rfl⟩
  simpa [PMF.toProbDist_def] using hμ_inf.le.trans hle

private noncomputable def prodTypicalFinset {U V : Type*} [Fintype U] [Fintype V]
    (mU : PMF U) (mV : PMF V) (μ : ℝ) (n : ℕ) : Finset (Fin n → U × V) := by
  classical
  exact Finset.univ.filter fun w : Fin n → U × V ↦
    (fun i ↦ (w i).1) ∈ strongTypicalFinset n mU μ ∧
    (fun i ↦ (w i).2) ∈ strongTypicalFinset n mV μ

private lemma sum_prodTypicalFinset_eq {U V : Type*} [Fintype U] [Fintype V]
    (mU : PMF U) (mV : PMF V) (R : PMF (U × V)) (μ : ℝ) (n : ℕ) :
    (∑ u : Fin n → U, ∑ v : Fin n → V,
      by classical exact if u ∈ strongTypicalFinset n mU μ ∧
          v ∈ strongTypicalFinset n mV μ then
        (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal else 0) =
      ∑ w ∈ prodTypicalFinset mU mV μ n, (PMF.pi (fun _ : Fin n ↦ R) w).toReal := by
  classical
  let e : (Fin n → U) × (Fin n → V) ≃ (Fin n → U × V) :=
    ⟨fun uv i ↦ (uv.1 i, uv.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.sum_prod_type', prodTypicalFinset, Finset.sum_filter]
  conv_rhs => rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ by simp [e]

private lemma sum_prodTypicalFinset_ge_one_sub {U V : Type*} [Fintype U] [Fintype V]
    (P : PMF (U × V)) {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    1 - ((Fintype.card U : ℝ) / (4 * μ ^ 2 * (n : ℝ)) +
        (Fintype.card V : ℝ) / (4 * μ ^ 2 * (n : ℝ))) ≤
      ∑ w ∈ prodTypicalFinset (P.map Prod.fst) (P.map Prod.snd) μ n,
        (PMF.pi (fun _ : Fin n ↦ P) w).toReal := by
  classical
  let S := prodTypicalFinset (P.map Prod.fst) (P.map Prod.snd) μ n
  have htot := Finset.sum_add_sum_compl S fun w ↦ (PMF.pi (fun _ : Fin n ↦ P) w).toReal
  rw [(PMF.pi fun _ : Fin n ↦ P).sum_toReal_eq_one] at htot
  have hcompl : ∑ w ∈ Sᶜ, (PMF.pi (fun _ : Fin n ↦ P) w).toReal ≤
      (∑ w : Fin n → U × V,
        if (fun i ↦ (w i).1) ∉ strongTypicalFinset n (P.map Prod.fst) μ then
          (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) +
      (∑ w : Fin n → U × V,
        if (fun i ↦ (w i).2) ∉ strongTypicalFinset n (P.map Prod.snd) μ then
          (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) := by
    have hrew : ∑ w ∈ Sᶜ, (PMF.pi (fun _ : Fin n ↦ P) w).toReal =
        ∑ w : Fin n → U × V, if w ∉ S then (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext w; simp
    rw [hrew, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    by_cases hw1 : (fun i ↦ (w i).1) ∈ strongTypicalFinset n (P.map Prod.fst) μ <;>
      by_cases hw2 : (fun i ↦ (w i).2) ∈ strongTypicalFinset n (P.map Prod.snd) μ <;>
      simp only [S, prodTypicalFinset, Finset.mem_filter, Finset.mem_univ, hw1, hw2,
        and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero,
        zero_add, le_refl]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hfst := sum_notMem_strongTypicalFinset_fst_le hn P hμ
  have hsnd := sum_notMem_strongTypicalFinset_snd_le hn P hμ
  linarith

private lemma sum_prodTypicalFinset_pi_le {U V : Type*} [Fintype U] [Fintype V]
    (mU : PMF U) (mV : PMF V) (Q : PMF (U × V)) {n : ℕ} (hn : 1 ≤ n)
    {μ μ₀ θ' : ℝ} (hμ : μ ≤ μ₀)
    (hkl : ∀ ν : PMF (U × V),
      (∀ u : U, |(ν.map Prod.fst u).toReal - (mU u).toReal| ≤ μ₀) →
      (∀ v : V, |(ν.map Prod.snd v).toReal - (mV v).toReal| ≤ μ₀) →
        θ' ≤ discreteKLDiv ν.toProbDist Q.toProbDist) :
    (∑ w ∈ prodTypicalFinset mU mV μ n, (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) ≤
      ((n + 1 : ℝ) ^ Fintype.card (U × V)) * Real.exp (-(n : ℝ) * θ') := by
  classical
  refine sum_mem_filter_pi_le hn Q (prodTypicalFinset mU mV μ n) fun w hw _ ↦ ?_
  have hw' : (fun i ↦ (w i).1) ∈ strongTypicalFinset n mU μ ∧
      (fun i ↦ (w i).2) ∈ strongTypicalFinset n mV μ := by
    simpa [prodTypicalFinset] using hw
  simpa [PMF.toProbDist_def] using hkl (empiricalTypePMF hn w)
    (fun u ↦ by
      rw [empiricalTypePMF_map_fst]
      exact (abs_toReal_empiricalTypePMF_sub_le_of_mem_strongTypicalFinset hn hw'.1 u).trans hμ)
    (fun v ↦ by
      rw [empiricalTypePMF_map_snd]
      exact (abs_toReal_empiricalTypePMF_sub_le_of_mem_strongTypicalFinset hn hw'.2 v).trans hμ)

end Helpers

/-! ### 2. Shared expected-cost scheme, cost check, and Type-I error convergence -/

section SharedScheme

private noncomputable def expCostScheme {U V X Y : Type*} [Fintype V] [Zero X] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) (xHat : X) (C : ℕ → ℝ) (μ : ℕ → ℝ)
    (goodU : ∀ n : ℕ, Finset (Fin n → U)) (n : ℕ) : DetectionScheme U V X Y n n where
  encode u :=
    by
      classical
      exact if 1 ≤ n ∧ 0 < C n then
        (if u ∈ goodU n then fun _ ↦ (0 : X) else fun _ ↦ xHat)
      else fun _ ↦ (0 : X)
  decode v y :=
    by
      classical
      exact if 1 ≤ n ∧ 0 < C n then
        (if v ∈ strongTypicalFinset n (P.map Prod.snd) (μ n) ∧
            y ∈ strongTypicalFinset n (Γ 0) (μ n) then 0 else 1)
      else 0

private lemma expCostScheme_encode_of_mem {U V X Y : Type*} [Fintype V] [Zero X] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) (xHat : X) (C : ℕ → ℝ) (μ : ℕ → ℝ)
    (goodU : ∀ n : ℕ, Finset (Fin n → U)) {n : ℕ} (hn : 1 ≤ n) (hCn : 0 < C n)
    {u : Fin n → U} (hu : u ∈ goodU n) :
    (expCostScheme P Γ xHat C μ goodU n).encode u = fun _ ↦ (0 : X) := by
  classical
  dsimp only [expCostScheme]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hn, hCn⟩ h)]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd hu h)

private lemma expCostScheme_encode_of_notMem {U V X Y : Type*} [Fintype V] [Zero X] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) (xHat : X) (C : ℕ → ℝ) (μ : ℕ → ℝ)
    (goodU : ∀ n : ℕ, Finset (Fin n → U)) {n : ℕ} (hn : 1 ≤ n) (hCn : 0 < C n)
    {u : Fin n → U} (hu : u ∉ goodU n) :
    (expCostScheme P Γ xHat C μ goodU n).encode u = fun _ ↦ xHat := by
  classical
  dsimp only [expCostScheme]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hn, hCn⟩ h)]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hu)

private lemma expCostScheme_encode_of_not_pos {U V X Y : Type*} [Fintype V] [Zero X] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) (xHat : X) (C : ℕ → ℝ) (μ : ℕ → ℝ)
    (goodU : ∀ n : ℕ, Finset (Fin n → U)) {n : ℕ} (hnC : ¬ (1 ≤ n ∧ 0 < C n))
    (u : Fin n → U) :
    (expCostScheme P Γ xHat C μ goodU n).encode u = fun _ ↦ (0 : X) := by
  dsimp only [expCostScheme]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnC)

private lemma expCostScheme_decode_eq_zero_iff {U V X Y : Type*} [Fintype V] [Zero X] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) (xHat : X) (C : ℕ → ℝ) (μ : ℕ → ℝ)
    (goodU : ∀ n : ℕ, Finset (Fin n → U)) {n : ℕ} (hn : 1 ≤ n) (hCn : 0 < C n)
    (v : Fin n → V) (y : Fin n → Y) :
    (expCostScheme P Γ xHat C μ goodU n).decode v y = 0 ↔
      v ∈ strongTypicalFinset n (P.map Prod.snd) (μ n) ∧
        y ∈ strongTypicalFinset n (Γ 0) (μ n) := by
  dsimp only [expCostScheme]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hn, hCn⟩ h)]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

private lemma expectedCost_expCostScheme_le {U V X Y : Type*} [Fintype U] [Fintype V] [Zero X]
    [Fintype Y] (P R : PMF (U × V)) (Γ : DiscreteChannel X Y) {xHat : X} (hxHat : xHat ≠ 0)
    {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC_nn : ∀ n : ℕ, 0 ≤ C n)
    (goodU : ∀ n : ℕ, Finset (Fin n → U))
    (hgood : ∀ n : ℕ, 1 ≤ n → 0 < C n →
      strongTypicalFinset n (R.map Prod.fst)
        (Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C n))) ⊆ goodU n)
    (n : ℕ) :
    expectedCost R c
      (expCostScheme P Γ xHat C
        (fun m ↦ Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C m))) goodU n).encode ≤
      C n := by
  classical
  rw [isZeroCostFn_def] at hc
  let μ : ℕ → ℝ := fun m ↦ Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C m))
  have hc0 : c 0 = 0 := (hc.2 0).mpr rfl
  rw [expectedCost_def]
  by_cases hnC : 1 ≤ n ∧ 0 < C n
  · obtain ⟨hn, hCn⟩ := hnC
    have hU_ne : Nonempty U := ⟨R.support_nonempty.choose.1⟩
    have hU_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
    have hcx_pos : 0 < c xHat := lt_of_le_of_ne (hc.1 xHat) (Ne.symm (mt (hc.2 xHat).mp hxHat))
    have harg_pos : 0 < (Fintype.card U : ℝ) * c xHat / (4 * C n) :=
      div_pos (mul_pos hU_pos hcx_pos) (mul_pos (by norm_num) hCn)
    have hμ_pos : 0 < μ n := Real.sqrt_pos.mpr harg_pos
    have hμ_sq : (μ n) ^ 2 = (Fintype.card U : ℝ) * c xHat / (4 * C n) :=
      Real.sq_sqrt harg_pos.le
    have hsub := hgood n hn hCn
    have hterm : ∀ u : Fin n → U,
        (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal *
          blockCost c ((expCostScheme P Γ xHat C μ goodU n).encode u) ≤
        (if u ∉ strongTypicalFinset n (R.map Prod.fst) (μ n) then
          (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal else 0) *
          ((n : ℝ) * c xHat) := fun u ↦ by
      rw [blockCost_def]
      by_cases hu_good : u ∈ goodU n
      · rw [expCostScheme_encode_of_mem P Γ xHat C μ goodU hn hCn hu_good]
        simp only [hc0, Finset.sum_const_zero, mul_zero]
        split_ifs <;> positivity
      · have hu_not : u ∉ strongTypicalFinset n (R.map Prod.fst) (μ n) := fun hu ↦
          hu_good (hsub hu)
        rw [expCostScheme_encode_of_notMem P Γ xHat C μ goodU hn hCn hu_good]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hu_not, not_false_eq_true, ↓reduceIte, le_refl]
    calc ∑ u : Fin n → U,
          (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal *
            blockCost c ((expCostScheme P Γ xHat C μ goodU n).encode u)
        ≤ ∑ u : Fin n → U,
            (if u ∉ strongTypicalFinset n (R.map Prod.fst) (μ n) then
              (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal else 0) *
              ((n : ℝ) * c xHat) := Finset.sum_le_sum fun u _ ↦ hterm u
      _ = (∑ u : Fin n → U, if u ∉ strongTypicalFinset n (R.map Prod.fst) (μ n) then
            (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal else 0) *
            ((n : ℝ) * c xHat) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((Fintype.card U : ℝ) / (4 * (μ n) ^ 2 * (n : ℝ))) * ((n : ℝ) * c xHat) :=
          mul_le_mul_of_nonneg_right
            (sum_notMem_strongTypicalFinset_le hn (R.map Prod.fst) hμ_pos) (by positivity)
      _ = C n := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [hμ_sq]
          field_simp [hCn.ne', hn_pos.ne', hcx_pos.ne', hU_pos.ne']
  · have hzero : ∀ u : Fin n → U,
        blockCost c ((expCostScheme P Γ xHat C μ goodU n).encode u) = 0 := fun u ↦ by
      rw [blockCost_def, expCostScheme_encode_of_not_pos P Γ xHat C μ goodU hnC u]
      simp [hc0]
    rw [Finset.sum_eq_zero fun u _ ↦ by rw [hzero u, mul_zero]]
    exact hC_nn n

private lemma tendsto_mu_nhdsWithin {U X : Type*} [Fintype U] [Zero X] (hU : Nonempty U)
    {xHat : X} (hxHat : xHat ≠ 0) {c : X → ℝ} (hc : IsZeroCostFn c)
    {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C n)))
      atTop (𝓝[>] 0) := by
  rw [isZeroCostFn_def] at hc
  rw [isSublinearCostSeq_def] at hC
  have hU_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr (@Fintype.card_pos U _ hU)
  have hcx_pos : 0 < c xHat := lt_of_le_of_ne (hc.1 xHat) (Ne.symm (mt (hc.2 xHat).mp hxHat))
  have hdiv : Tendsto (fun n : ℕ ↦ (Fintype.card U : ℝ) * c xHat / (4 * C n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) hC.2.1)
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C n)))
      atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
  filter_upwards [hC.2.1.eventually_gt_atTop 0] with n hCn
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hU_pos hcx_pos) (mul_pos (by norm_num) hCn))

private lemma tendsto_typeIError_expCostScheme {U V X Y : Type*} [Fintype U] [Fintype V]
    [Zero X] [Fintype Y] (P : PMF (U × V)) (Γ : DiscreteChannel X Y) {xHat : X}
    (hxHat : xHat ≠ 0) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) (goodU : ∀ n : ℕ, Finset (Fin n → U))
    (hgood : ∀ n : ℕ, 1 ≤ n → 0 < C n →
      strongTypicalFinset n (P.map Prod.fst)
        (Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C n))) ⊆ goodU n) :
    Tendsto (fun n : ℕ ↦ typeIError P Γ
      (expCostScheme P Γ xHat C
        (fun m ↦ Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C m))) goodU n))
      atTop (𝓝 0) := by
  classical
  rw [isZeroCostFn_def] at hc
  rw [isSublinearCostSeq_def] at hC
  let μ : ℕ → ℝ := fun m ↦ Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C m))
  let A : ℝ := (Fintype.card U : ℝ) * c xHat / 4
  have hU_ne : Nonempty U := ⟨P.support_nonempty.choose.1⟩
  have hU_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hcx_pos : 0 < c xHat := lt_of_le_of_ne (hc.1 xHat) (Ne.symm (mt (hc.2 xHat).mp hxHat))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let pUV : ℕ → ℝ := fun n ↦
    1 - (((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) / (4 * A)) * (C n / (n : ℝ))
  let pY : ℕ → ℝ := fun n ↦
    1 - ((Fintype.card Y : ℝ) / (4 * A)) * (C n / (n : ℝ))
  have hpUV_tend : Tendsto pUV atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦
        (((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) / (4 * A)) * (C n / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using hC.2.2.const_mul (((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) / (4 * A))
    simpa [pUV] using tendsto_const_nhds (x := (1 : ℝ)).sub h0
  have hpY_tend : Tendsto pY atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((Fintype.card Y : ℝ) / (4 * A)) * (C n / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using hC.2.2.const_mul ((Fintype.card Y : ℝ) / (4 * A))
    simpa [pY] using tendsto_const_nhds (x := (1 : ℝ)).sub h0
  have hα_tend : Tendsto (fun n : ℕ ↦ 1 - pUV n * pY n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub (hpUV_tend.mul hpY_tend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hα_tend
    (Eventually.of_forall fun n ↦ typeIError_nonneg P Γ _) ?_
  filter_upwards [eventually_ge_atTop 1, hC.2.1.eventually_gt_atTop 0,
    hpY_tend.eventually (le_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hCn hpY_nn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have harg_pos : 0 < A / C n := div_pos hA_pos hCn
  have hμ_eq : μ n = Real.sqrt (A / C n) := by
    dsimp [μ, A]; congr 1; ring
  have hμ_pos : 0 < μ n := by rw [hμ_eq]; exact Real.sqrt_pos.mpr harg_pos
  have hμ_sq : (μ n) ^ 2 = A / C n := by rw [hμ_eq]; exact Real.sq_sqrt harg_pos.le
  have hsub := hgood n hn hCn
  let T_U := strongTypicalFinset n (P.map Prod.fst) (μ n)
  let T_V := strongTypicalFinset n (P.map Prod.snd) (μ n)
  let T_Y := strongTypicalFinset n (Γ 0) (μ n)
  let qUV : ℝ := ∑ w ∈ prodTypicalFinset (P.map Prod.fst) (P.map Prod.snd) (μ n) n,
    (PMF.pi (fun _ : Fin n ↦ P) w).toReal
  let qY : ℝ := ∑ y ∈ T_Y, (PMF.pi (fun _ : Fin n ↦ Γ 0) y).toReal
  have h1_sub : qUV * qY ≤ 1 - typeIError P Γ (expCostScheme P Γ xHat C μ goodU n) := by
    rw [one_sub_typeIError, jointErrorProb_def]
    have hterm : ∀ u : Fin n → U, ∀ v : Fin n → V,
        (if u ∈ T_U ∧ v ∈ T_V then
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) * qY ≤
        ∑ y : Fin n → Y,
          if (expCostScheme P Γ xHat C μ goodU n).decode v y = 0 then
            (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
              (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal
          else 0 := fun u v ↦ by
      by_cases huv : u ∈ T_U ∧ v ∈ T_V
      · simp only [huv]
        have hu_good : u ∈ goodU n := hsub huv.1
        have hsum_y : ∀ y : Fin n → Y,
            (if y ∈ T_Y then
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                (PMF.pi (fun _ : Fin n ↦ Γ 0) y).toReal
            else 0) ≤
            if (expCostScheme P Γ xHat C μ goodU n).decode v y = 0 then
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal
            else 0 := fun y ↦ by
          by_cases hy : y ∈ T_Y
          · have hdec := (expCostScheme_decode_eq_zero_iff P Γ xHat C μ goodU hn hCn v y).mpr
              ⟨huv.2, hy⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h,
              ite_eq_left_iff.mpr fun h ↦ absurd hdec h,
              expCostScheme_encode_of_mem P Γ xHat C μ goodU hn hCn hu_good,
              dmcExtend_apply]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
            split_ifs <;> positivity
        calc (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal * qY
            = ∑ y : Fin n → Y,
                if y ∈ T_Y then
                  (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                    (PMF.pi (fun _ : Fin n ↦ Γ 0) y).toReal
                else 0 := by
              dsimp only [qY]
              rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
          _ ≤ _ := Finset.sum_le_sum fun y _ ↦ hsum_y y
      · simp only [huv, ↓reduceIte, zero_mul]
        exact Finset.sum_nonneg fun y _ ↦ by split_ifs <;> positivity
    calc qUV * qY
        = (∑ u : Fin n → U, ∑ v : Fin n → V,
            if u ∈ T_U ∧ v ∈ T_V then
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) * qY := by
          congr 1
          exact (sum_prodTypicalFinset_eq (P.map Prod.fst) (P.map Prod.snd) P (μ n) n).symm
      _ = ∑ u : Fin n → U, ∑ v : Fin n → V,
            (if u ∈ T_U ∧ v ∈ T_V then
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) * qY := by
          simp_rw [Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm u v
  have hpUV_le_qUV : pUV n ≤ qUV := by
    have hge := sum_prodTypicalFinset_ge_one_sub P hn hμ_pos
    have heq : (Fintype.card U : ℝ) / (4 * (μ n) ^ 2 * (n : ℝ)) +
        (Fintype.card V : ℝ) / (4 * (μ n) ^ 2 * (n : ℝ)) =
        (((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) / (4 * A)) * (C n / (n : ℝ)) := by
      rw [hμ_sq]; field_simp [hA_pos.ne', hCn.ne', hn_pos.ne']
    dsimp only [pUV, qUV]
    linarith
  have hpY_le_qY : pY n ≤ qY := by
    have hge := sum_mem_strongTypicalFinset_ge hn (Γ 0) hμ_pos
    have heq : (Fintype.card Y : ℝ) / (4 * (μ n) ^ 2 * (n : ℝ)) =
        ((Fintype.card Y : ℝ) / (4 * A)) * (C n / (n : ℝ)) := by
      rw [hμ_sq]; field_simp [hA_pos.ne', hCn.ne', hn_pos.ne']
    dsimp only [pY, qY, T_Y]
    linarith
  have hqUV_nn : 0 ≤ qUV := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hprod_le : pUV n * pY n ≤ qUV * qY :=
    mul_le_mul hpUV_le_qUV hpY_le_qY hpY_nn hqUV_nn
  linarith

end SharedScheme

/-! ### 3. Case 2 expected-cost achievability under `H = 0` (`\eqref{eq:IIIb}`) -/

section Case2H0

private lemma typeIIError_expCostScheme_H0_le {U V X Y : Type*} [Fintype U] [Fintype V] [Zero X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (xHat : X) (C : ℕ → ℝ)
    (μ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (hCn : 0 < C n) :
    typeIIError Q Γ
        (expCostScheme P Γ xHat C μ (fun m ↦ strongTypicalFinset m (P.map Prod.fst) (μ m)) n) ≤
      (∑ w ∈ prodTypicalFinset (P.map Prod.fst) (P.map Prod.snd) (μ n) n,
          (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) +
        (∑ v ∈ strongTypicalFinset n (P.map Prod.snd) (μ n),
            (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal) *
          (∑ y ∈ strongTypicalFinset n (Γ 0) (μ n),
            (PMF.pi (fun _ : Fin n ↦ Γ xHat) y).toReal) := by
  classical
  rw [typeIIError_def, jointErrorProb_def]
  let goodU : ∀ m : ℕ, Finset (Fin m → U) :=
    fun m ↦ strongTypicalFinset m (P.map Prod.fst) (μ m)
  let T_U := goodU n
  let T_V := strongTypicalFinset n (P.map Prod.snd) (μ n)
  let T_Y := strongTypicalFinset n (Γ 0) (μ n)
  let qY : ℝ := ∑ y ∈ T_Y, (PMF.pi (fun _ : Fin n ↦ Γ xHat) y).toReal
  have hinner : ∀ u : Fin n → U, ∀ v : Fin n → V,
      (∑ y : Fin n → Y,
        if (expCostScheme P Γ xHat C μ goodU n).decode v y = 0 then
          (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
            (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal
        else 0) ≤
      (if u ∈ T_U ∧ v ∈ T_V then
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0) +
      (if v ∈ T_V then
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * qY else 0) := fun u v ↦ by
    by_cases hv : v ∈ T_V
    · by_cases hu : u ∈ T_U
      · simp only [hu, hv, and_self, ↓reduceIte]
        have hle1 : (∑ y : Fin n → Y,
            if (expCostScheme P Γ xHat C μ goodU n).decode v y = 0 then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal
            else 0) ≤ (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal := by
          calc _ ≤ ∑ y : Fin n → Y,
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal :=
              Finset.sum_le_sum fun y _ ↦ by split_ifs <;> [exact le_rfl; positivity]
            _ = _ := by rw [← Finset.mul_sum, (dmcExtend n Γ _).sum_toReal_eq_one, mul_one]
        exact hle1.trans (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)))
      · simp only [hu, hv, false_and, ↓reduceIte, zero_add]
        have hterm : ∀ y : Fin n → Y,
            (if (expCostScheme P Γ xHat C μ goodU n).decode v y = 0 then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal
            else 0) =
            if y ∈ T_Y then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (PMF.pi (fun _ : Fin n ↦ Γ xHat) y).toReal
            else 0 := fun y ↦ by
          rw [expCostScheme_encode_of_notMem P Γ xHat C μ goodU hn hCn hu, dmcExtend_apply]
          by_cases hy : y ∈ T_Y
          · have hdec := (expCostScheme_decode_eq_zero_iff P Γ xHat C μ goodU hn hCn v y).mpr
              ⟨hv, hy⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdec h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
          · have hndec : (expCostScheme P Γ xHat C μ goodU n).decode v y ≠ 0 := by
              rw [ne_eq, expCostScheme_decode_eq_zero_iff P Γ xHat C μ goodU hn hCn v y]
              exact fun h ↦ hy h.2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndec),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
        simp_rw [hterm]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    · simp only [hv, and_false, ↓reduceIte, add_zero]
      refine le_of_eq (Finset.sum_eq_zero fun y _ ↦ ?_)
      have hndec : (expCostScheme P Γ xHat C μ goodU n).decode v y ≠ 0 := by
        rw [ne_eq, expCostScheme_decode_eq_zero_iff P Γ xHat C μ goodU hn hCn v y]
        exact fun h ↦ hv h.1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndec)]
  calc ∑ u : Fin n → U, ∑ v : Fin n → V, ∑ y : Fin n → Y, _
      ≤ ∑ u : Fin n → U, ∑ v : Fin n → V,
          ((if u ∈ T_U ∧ v ∈ T_V then
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0) +
          (if v ∈ T_V then
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * qY else 0)) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hinner u v
    _ = (∑ u : Fin n → U, ∑ v : Fin n → V,
          if u ∈ T_U ∧ v ∈ T_V then
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0) +
        (∑ u : Fin n → U, ∑ v : Fin n → V,
          if v ∈ T_V then
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * qY else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ w ∈ prodTypicalFinset (P.map Prod.fst) (P.map Prod.snd) (μ n) n,
          (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) +
        (∑ v ∈ T_V, (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal) * qY := by
        congr 1
        · exact sum_prodTypicalFinset_eq (P.map Prod.fst) (P.map Prod.snd) Q (μ n) n
        · rw [Finset.sum_comm]
          have hsum_v : ∀ v : Fin n → V,
              (∑ u : Fin n → U, if v ∈ T_V then
                  (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * qY else 0) =
                if v ∈ T_V then
                  (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal * qY else 0 :=
            fun v ↦ by
              by_cases hv : v ∈ T_V
              · simp only [hv, ↓reduceIte, ← Finset.sum_mul, sum_pi_prod_snd_local Q n v]
              · simp [hv]
          simp_rw [hsum_v]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]

/-- **Theorem 3, Case 2 (`H = 0`) achievability** (`\eqref{eq:IIIb}`, Appendix D.1): for a
fully-connected DMC (`¬ HasZeroErrorInputPair Γ`), zero-cost symbol `0 : X` (`IsZeroCostFn c`),
full-support `Q`, and sublinear cost sequence `C`, every
`0 < θ < min (exponentE1 P Q) (exponentE2 P Q Γ)` is achievable under the `H = 0` expected cost
constraint at any Type-I error level `ε ≥ 0`. -/
theorem expCostH0_case2_achievable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Zero X]
    [DecidableEq X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ}
    (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ} (hε0 : 0 ≤ ε)
    {θ : ℝ≥0∞} (hθ0 : 0 < θ) (hθ : θ < min (exponentE1 P Q) (exponentE2 P Q Γ)) :
    IsExpCostH0Achievable P Q Γ c C ε θ := by
  classical
  have hc_unfold := hc
  rw [isZeroCostFn_def] at hc_unfold
  have hC_unfold := hC
  rw [isSublinearCostSeq_def] at hC_unfold
  rcases subsingleton_or_nontrivial X with hX | hX
  · have herase : Finset.univ.erase (0 : X) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (Finset.mem_erase.mp hx).1 (Subsingleton.elim x 0)
    have hθ_kl :
        (let _ : MeasurableSpace V := ⊤
         θ < InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) := by
      have h2 : θ < exponentE2 P Q Γ := hθ.trans_le (min_le_right _ _)
      rw [exponentE2_def] at h2
      dsimp only at h2 ⊢
      rw [herase, Finset.sup_empty, bot_eq_zero, add_zero] at h2
      exact h2
    have hsub := sublin_case2_achievable_general P Q Γ (fun n ↦ n) hε0 hθ0 hθ_kl
    rw [isSublinAchievable_def] at hsub
    obtain ⟨_, S, hrate⟩ := hsub
    rw [isExpCostH0Achievable_def]
    refine ⟨hθ0, S, fun n ↦ ?_, hrate⟩
    rw [expectedCost_def]
    have hbc : ∀ u : Fin n → U, blockCost c ((S n).encode u) = 0 := fun u ↦ by
      rw [blockCost_def]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Subsingleton.elim ((S n).encode u i) (0 : X)]
        exact (hc_unfold.2 0).mpr rfl
    rw [Finset.sum_eq_zero fun u _ ↦ by rw [hbc u, mul_zero]]
    exact hC_unfold.1 n
  · let _ : MeasurableSpace (U × V) := ⊤
    let _ : MeasurableSingletonClass (U × V) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace V := ⊤
    let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace Y := ⊤
    let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
    have hE1_ne : exponentE1 P Q ≠ ⊤ := exponentE1_ne_top P Q hQ
    have hQV_pos : ∀ v : V, 0 < Q.map Prod.snd v := fun v ↦ by
      rw [PMF.map_snd_apply_fintype]
      obtain ⟨u₀⟩ := (⟨P.support_nonempty.choose.1⟩ : Nonempty U)
      exact lt_of_lt_of_le (hQ (u₀, v)) (Finset.single_le_sum (f := fun u : U ↦ Q (u, v))
        (fun _ _ ↦ zero_le) (Finset.mem_univ u₀))
    have hPV_supp : (P.map Prod.snd).support ⊆ (Q.map Prod.snd).support := fun v _ ↦
      (PMF.mem_support_iff (Q.map Prod.snd) v).mpr (hQV_pos v).ne'
    have hE2_ne : exponentE2 P Q Γ ≠ ⊤ :=
      exponentE2_ne_top_of_not_hasZeroErrorInputPair hconn hPV_supp
    have hθ_ne : θ ≠ ⊤ := ne_top_of_lt (hθ.trans_le (min_le_left _ _))
    have hS_ne : (Finset.univ.erase (0 : X)).Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      exact ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
    obtain ⟨xHat, hxHat_mem, hsup_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ.erase (0 : X))
      hS_ne fun x ↦ InformationTheory.klDiv (Γ 0).toMeasure (Γ x).toMeasure
    have hxHat_ne : xHat ≠ 0 := (Finset.mem_erase.mp hxHat_mem).1
    have hkl_V := klDiv_pmf_eq_ofReal_discreteKLDiv (P.map Prod.snd) (Q.map Prod.snd) hQV_pos
    have hkl_Γ := klDiv_pmf_eq_ofReal_discreteKLDiv_of_support
      (support_subset_of_not_hasZeroErrorInputPair hconn 0 xHat)
    let D_V : ℝ := discreteKLDiv (P.map Prod.snd).toProbDist (Q.map Prod.snd).toProbDist
    let D_Γ : ℝ := discreteKLDiv (Γ 0).toProbDist (Γ xHat).toProbDist
    have hE2_eq : exponentE2 P Q Γ = ENNReal.ofReal (D_V + D_Γ) := by
      rw [exponentE2_def]
      dsimp only
      rw [hsup_eq, hkl_V.1, hkl_Γ.1, ← ENNReal.ofReal_add hkl_V.2 hkl_Γ.2]
    have hθ_lt_E1 : θ.toReal < (exponentE1 P Q).toReal :=
      (ENNReal.toReal_lt_toReal hθ_ne hE1_ne).mpr (hθ.trans_le (min_le_left _ _))
    have hθ_lt_E2 : θ.toReal < D_V + D_Γ := by
      have h1 := (ENNReal.toReal_lt_toReal hθ_ne hE2_ne).mpr (hθ.trans_le (min_le_right _ _))
      rwa [hE2_eq, ENNReal.toReal_ofReal (add_nonneg hkl_V.2 hkl_Γ.2)] at h1
    let μ : ℕ → ℝ := fun n ↦ Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C n))
    let goodU : ∀ n : ℕ, Finset (Fin n → U) :=
      fun n ↦ strongTypicalFinset n (P.map Prod.fst) (μ n)
    let S : ∀ n : ℕ, DetectionScheme U V X Y n n :=
      fun n ↦ expCostScheme P Γ xHat C μ goodU n
    rw [isExpCostH0Achievable_def]
    refine ⟨hθ0, S, fun n ↦ expectedCost_expCostScheme_le P P Γ hxHat_ne hc hC_unfold.1 goodU
        (fun _ _ _ ↦ Subset.rfl) n,
      (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
        (fun n ↦ typeIIError_le_one Q Γ (S n))).mpr ⟨?_, ?_⟩⟩
    · exact ((tendsto_typeIError_expCostScheme P Γ hxHat_ne hc hC goodU
        (fun _ _ _ ↦ Subset.rfl)).limsup_eq).le.trans hε0
    · intro θ'' hθ''
      have hθ''_lt : θ'' < θ.toReal := toReal_lt_of_ofReal_lt hθ_ne hθ''
      let θ_mid : ℝ := (θ'' + θ.toReal) / 2
      let θ''' : ℝ := (θ'' + θ_mid) / 2
      have hθ''_lt''' : θ'' < θ''' := by dsimp [θ''', θ_mid]; linarith
      have hθ'''_lt_mid : θ''' < θ_mid := by dsimp [θ''', θ_mid]; linarith
      have hmid_lt_θ : θ_mid < θ.toReal := by dsimp [θ_mid]; linarith
      have hmid_lt_E1 : θ_mid < (exponentE1 P Q).toReal := hmid_lt_θ.trans hθ_lt_E1
      let η : ℝ := (D_V + D_Γ - θ_mid) / 2
      have hη_pos : 0 < η := by dsimp [η]; linarith
      let D_V' : ℝ := D_V - η
      let D_Γ' : ℝ := D_Γ - η
      have hsum_D' : D_V' + D_Γ' = θ_mid := by dsimp [D_V', D_Γ', η]; ring
      obtain ⟨μ₀, hμ₀_pos, hμ₀_kl⟩ := exists_pos_le_discreteKLDiv_of_lt_sInf_marginals
        (P.map Prod.fst) (P.map Prod.snd) Q hQ (by simpa [exponentE1_def] using hmid_lt_E1)
      obtain ⟨r_V, hrV_pos, hrV⟩ := exists_pos_strongTypicalFinset_pi_le
        (P.map Prod.snd) (Q.map Prod.snd) hPV_supp (D' := D_V') (by dsimp [D_V']; linarith)
      obtain ⟨r_Γ, hrΓ_pos, hrΓ⟩ := exists_pos_strongTypicalFinset_pi_le
        (Γ 0) (Γ xHat) (support_subset_of_not_hasZeroErrorInputPair hconn 0 xHat)
        (D' := D_Γ') (by dsimp [D_Γ']; linarith)
      have hU_ne : Nonempty U := ⟨P.support_nonempty.choose.1⟩
      have hμ_tend := tendsto_mu_nhdsWithin hU_ne hxHat_ne hc hC
      let r_min : ℝ := min μ₀ (min r_V r_Γ)
      have hr_min_pos : 0 < r_min := lt_min hμ₀_pos (lt_min hrV_pos hrΓ_pos)
      have hev_μ : ∀ᶠ n : ℕ in atTop, μ n ∈ Set.Ioo 0 r_min :=
        hμ_tend.eventually (Ioo_mem_nhdsGT hr_min_pos)
      filter_upwards [eventually_ge_atTop 1, hC_unfold.2.1.eventually_gt_atTop 0, hev_μ,
        eventually_poly_exp_le_exp hθ'''_lt_mid (Fintype.card (U × V)),
        eventually_poly_exp_le_exp hθ'''_lt_mid (Fintype.card V + Fintype.card Y),
        eventually_const_mul_exp_le_exp 2 hθ''_lt''']
        with n hn hCn hμn hpoly1 hpoly2 hconst
      have hμ_le_μ₀ : μ n ≤ μ₀ := hμn.2.le.trans (min_le_left _ _)
      have hμ_Ioo_V : μ n ∈ Set.Ioo 0 r_V :=
        ⟨hμn.1, hμn.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      have hμ_Ioo_Γ : μ n ∈ Set.Ioo 0 r_Γ :=
        ⟨hμn.1, hμn.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      have hterm1 : (∑ w ∈ prodTypicalFinset (P.map Prod.fst) (P.map Prod.snd) (μ n) n,
            (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) ≤ Real.exp (-(n : ℝ) * θ''') :=
        (sum_prodTypicalFinset_pi_le (P.map Prod.fst) (P.map Prod.snd) Q hn hμ_le_μ₀
          hμ₀_kl).trans hpoly1
      have hV_le := hrV hμ_Ioo_V hn
      have hΓ_le := hrΓ hμ_Ioo_Γ hn
      have hterm2 : (∑ v ∈ strongTypicalFinset n (P.map Prod.snd) (μ n),
            (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal) *
            (∑ y ∈ strongTypicalFinset n (Γ 0) (μ n),
              (PMF.pi (fun _ : Fin n ↦ Γ xHat) y).toReal) ≤
            Real.exp (-(n : ℝ) * θ''') := by
        calc _ ≤ (((n + 1 : ℝ) ^ Fintype.card V) * Real.exp (-(n : ℝ) * D_V')) *
              (((n + 1 : ℝ) ^ Fintype.card Y) * Real.exp (-(n : ℝ) * D_Γ')) :=
              mul_le_mul hV_le hΓ_le (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
                (by positivity)
          _ = ((n + 1 : ℝ) ^ (Fintype.card V + Fintype.card Y)) *
                Real.exp (-(n : ℝ) * θ_mid) := by
              have hexp : Real.exp (-(n : ℝ) * D_V') * Real.exp (-(n : ℝ) * D_Γ') =
                  Real.exp (-(n : ℝ) * (D_V' + D_Γ')) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [mul_mul_mul_comm, pow_add, hexp, hsum_D']
          _ ≤ Real.exp (-(n : ℝ) * θ''') := hpoly2
      have hβ_le := typeIIError_expCostScheme_H0_le P Q Γ xHat C μ hn hCn
      calc typeIIError Q Γ (S n)
          ≤ Real.exp (-(n : ℝ) * θ''') + Real.exp (-(n : ℝ) * θ''') := by linarith
        _ = 2 * Real.exp (-(n : ℝ) * θ''') := by ring
        _ ≤ Real.exp (-(n : ℝ) * θ'') := hconst

/-- **Theorem 3, Case 2 (`H = 0`) exponent lower bound** (`\eqref{eq:IIIb}`): under
`¬ HasZeroErrorInputPair Γ`, full-support `Q`, `IsZeroCostFn c`, and `IsSublinearCostSeq C`,
`min (exponentE1 P Q) (exponentE2 P Q Γ) ≤ steinExponentExpCostH0 P Q Γ c C ε` for all `ε ≥ 0`. -/
theorem exponent_le_steinExponentExpCostH0_case2 {U V X Y : Type*} [Fintype U] [Fintype V]
    [Fintype X] [Zero X] [DecidableEq X] [Fintype Y] (P Q : PMF (U × V))
    (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y) (hconn : ¬ HasZeroErrorInputPair Γ)
    {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    min (exponentE1 P Q) (exponentE2 P Q Γ) ≤ steinExponentExpCostH0 P Q Γ c C ε := by
  by_contra hlt
  push Not at hlt
  obtain ⟨θ, hs, hE⟩ := exists_between hlt
  have hθ0 : 0 < θ := lt_of_le_of_lt zero_le hs
  have hach := expCostH0_case2_achievable P Q hQ Γ hconn hc hC hε0 hθ0 hE
  exact not_le_of_gt hs (by rw [steinExponentExpCostH0_def]; exact le_sSup hach)

end Case2H0

/-! ### 4. Case 2 expected-cost achievability under both hypotheses (`\eqref{eq:IIId}`) -/

section Case2Both

private lemma typeIIError_expCostScheme_both_le {U V X Y : Type*} [Fintype U] [Fintype V] [Zero X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (xHat : X) (C : ℕ → ℝ)
    (μ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (hCn : 0 < C n) :
    typeIIError Q Γ
        (expCostScheme P Γ xHat C μ
          (fun m ↦ by
            classical
            exact strongTypicalFinset m (P.map Prod.fst) (μ m) ∪
              strongTypicalFinset m (Q.map Prod.fst) (μ m)) n) ≤
      (∑ w ∈ prodTypicalFinset (P.map Prod.fst) (P.map Prod.snd) (μ n) n,
          (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) +
      (∑ w ∈ prodTypicalFinset (Q.map Prod.fst) (P.map Prod.snd) (μ n) n,
          (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) +
      (∑ v ∈ strongTypicalFinset n (P.map Prod.snd) (μ n),
          (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal) *
        (∑ y ∈ strongTypicalFinset n (Γ 0) (μ n),
          (PMF.pi (fun _ : Fin n ↦ Γ xHat) y).toReal) := by
  classical
  rw [typeIIError_def, jointErrorProb_def]
  let T_PU := strongTypicalFinset n (P.map Prod.fst) (μ n)
  let T_QU := strongTypicalFinset n (Q.map Prod.fst) (μ n)
  let T_V := strongTypicalFinset n (P.map Prod.snd) (μ n)
  let T_Y := strongTypicalFinset n (Γ 0) (μ n)
  let goodU : ∀ m : ℕ, Finset (Fin m → U) :=
    fun m ↦ strongTypicalFinset m (P.map Prod.fst) (μ m) ∪
      strongTypicalFinset m (Q.map Prod.fst) (μ m)
  let qY : ℝ := ∑ y ∈ T_Y, (PMF.pi (fun _ : Fin n ↦ Γ xHat) y).toReal
  have hinner : ∀ u : Fin n → U, ∀ v : Fin n → V,
      (∑ y : Fin n → Y,
        if (expCostScheme P Γ xHat C μ goodU n).decode v y = 0 then
          (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
            (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal
        else 0) ≤
      (if u ∈ T_PU ∧ v ∈ T_V then
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0) +
      (if u ∈ T_QU ∧ v ∈ T_V then
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0) +
      (if v ∈ T_V then
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * qY else 0) := fun u v ↦ by
    by_cases hv : v ∈ T_V
    · by_cases hu : u ∈ T_PU ∪ T_QU
      · have hle1 : (∑ y : Fin n → Y,
            if (expCostScheme P Γ xHat C μ goodU n).decode v y = 0 then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal
            else 0) ≤ (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal := by
          calc _ ≤ ∑ y : Fin n → Y,
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal :=
              Finset.sum_le_sum fun y _ ↦ by split_ifs <;> [exact le_rfl; positivity]
            _ = _ := by rw [← Finset.mul_sum, (dmcExtend n Γ _).sum_toReal_eq_one, mul_one]
        have hqY_nn : 0 ≤ (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * qY :=
          mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        rcases Finset.mem_union.mp hu with huP | huQ
        · simp only [huP, hv, and_self, ↓reduceIte]
          refine hle1.trans (le_trans ?_ (le_add_of_nonneg_right hqY_nn))
          exact le_add_of_nonneg_right (by split_ifs <;> positivity)
        · simp only [huQ, hv, and_self, ↓reduceIte]
          refine hle1.trans (le_trans ?_ (le_add_of_nonneg_right hqY_nn))
          exact le_add_of_nonneg_left (by split_ifs <;> positivity)
      · have huP : u ∉ T_PU := fun h ↦ hu (Finset.mem_union_left _ h)
        have huQ : u ∉ T_QU := fun h ↦ hu (Finset.mem_union_right _ h)
        simp only [huP, huQ, hv, false_and, ↓reduceIte, zero_add]
        have hu_not : u ∉ goodU n := by simpa [goodU, T_PU, T_QU] using hu
        have hterm : ∀ y : Fin n → Y,
            (if (expCostScheme P Γ xHat C μ goodU n).decode v y = 0 then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (dmcExtend n Γ ((expCostScheme P Γ xHat C μ goodU n).encode u) y).toReal
            else 0) =
            if y ∈ T_Y then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (PMF.pi (fun _ : Fin n ↦ Γ xHat) y).toReal
            else 0 := fun y ↦ by
          rw [expCostScheme_encode_of_notMem P Γ xHat C μ goodU hn hCn hu_not, dmcExtend_apply]
          by_cases hy : y ∈ T_Y
          · have hdec := (expCostScheme_decode_eq_zero_iff P Γ xHat C μ goodU hn hCn v y).mpr
              ⟨hv, hy⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdec h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
          · have hndec : (expCostScheme P Γ xHat C μ goodU n).decode v y ≠ 0 := by
              rw [ne_eq, expCostScheme_decode_eq_zero_iff P Γ xHat C μ goodU hn hCn v y]
              exact fun h ↦ hy h.2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndec),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
        simp_rw [hterm]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    · simp only [hv, and_false, ↓reduceIte, add_zero]
      refine le_of_eq (Finset.sum_eq_zero fun y _ ↦ ?_)
      have hndec : (expCostScheme P Γ xHat C μ goodU n).decode v y ≠ 0 := by
        rw [ne_eq, expCostScheme_decode_eq_zero_iff P Γ xHat C μ goodU hn hCn v y]
        exact fun h ↦ hv h.1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndec)]
  calc ∑ u : Fin n → U, ∑ v : Fin n → V, ∑ y : Fin n → Y, _
      ≤ ∑ u : Fin n → U, ∑ v : Fin n → V,
          ((if u ∈ T_PU ∧ v ∈ T_V then
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0) +
          (if u ∈ T_QU ∧ v ∈ T_V then
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0) +
          (if v ∈ T_V then
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * qY else 0)) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hinner u v
    _ = ((∑ u : Fin n → U, ∑ v : Fin n → V,
            if u ∈ T_PU ∧ v ∈ T_V then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0) +
          (∑ u : Fin n → U, ∑ v : Fin n → V,
            if u ∈ T_QU ∧ v ∈ T_V then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal else 0)) +
        (∑ u : Fin n → U, ∑ v : Fin n → V,
          if v ∈ T_V then
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * qY else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ w ∈ prodTypicalFinset (P.map Prod.fst) (P.map Prod.snd) (μ n) n,
          (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) +
        (∑ w ∈ prodTypicalFinset (Q.map Prod.fst) (P.map Prod.snd) (μ n) n,
          (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) +
        (∑ v ∈ T_V, (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal) * qY := by
        congr 1
        · congr 1
          · exact sum_prodTypicalFinset_eq (P.map Prod.fst) (P.map Prod.snd) Q (μ n) n
          · exact sum_prodTypicalFinset_eq (Q.map Prod.fst) (P.map Prod.snd) Q (μ n) n
        · rw [Finset.sum_comm]
          have hsum_v : ∀ v : Fin n → V,
              (∑ u : Fin n → U, if v ∈ T_V then
                  (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal * qY else 0) =
                if v ∈ T_V then
                  (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal * qY else 0 :=
            fun v ↦ by
              by_cases hv : v ∈ T_V
              · simp only [hv, ↓reduceIte, ← Finset.sum_mul, sum_pi_prod_snd_local Q n v]
              · simp [hv]
          simp_rw [hsum_v]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]

/-- **Theorem 3, Case 2 (both hypotheses) achievability** (`\eqref{eq:IIId}`, Appendix D.2): for a
fully-connected DMC (`¬ HasZeroErrorInputPair Γ`), zero-cost symbol `0 : X` (`IsZeroCostFn c`),
full-support `Q`, and sublinear cost sequence `C`, every
`0 < θ < min (exponentE1 P Q) (min (exponentE2 P Q Γ) (exponentE3 P Q))` is achievable under
expected cost constraints under both `H = 0` and `H = 1` at any Type-I error level `ε ≥ 0`. -/
theorem expCostBoth_case2_achievable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X]
    [Zero X] [DecidableEq X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ}
    (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ} (hε0 : 0 ≤ ε)
    {θ : ℝ≥0∞} (hθ0 : 0 < θ)
    (hθ : θ < min (exponentE1 P Q) (min (exponentE2 P Q Γ) (exponentE3 P Q))) :
    IsExpCostBothAchievable P Q Γ c C ε θ := by
  classical
  have hc_unfold := hc
  rw [isZeroCostFn_def] at hc_unfold
  have hC_unfold := hC
  rw [isSublinearCostSeq_def] at hC_unfold
  rcases subsingleton_or_nontrivial X with hX | hX
  · have herase : Finset.univ.erase (0 : X) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (Finset.mem_erase.mp hx).1 (Subsingleton.elim x 0)
    have hθ_kl :
        (let _ : MeasurableSpace V := ⊤
         θ < InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) := by
      have h2 : θ < exponentE2 P Q Γ :=
        hθ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rw [exponentE2_def] at h2
      dsimp only at h2 ⊢
      rw [herase, Finset.sup_empty, bot_eq_zero, add_zero] at h2
      exact h2
    have hsub := sublin_case2_achievable_general P Q Γ (fun n ↦ n) hε0 hθ0 hθ_kl
    rw [isSublinAchievable_def] at hsub
    obtain ⟨_, S, hrate⟩ := hsub
    have hcost : ∀ R : PMF (U × V), ∀ n : ℕ, expectedCost R c (S n).encode ≤ C n := fun R n ↦ by
      rw [expectedCost_def]
      have hbc : ∀ u : Fin n → U, blockCost c ((S n).encode u) = 0 := fun u ↦ by
        rw [blockCost_def]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Subsingleton.elim ((S n).encode u i) (0 : X)]
          exact (hc_unfold.2 0).mpr rfl
      rw [Finset.sum_eq_zero fun u _ ↦ by rw [hbc u, mul_zero]]
      exact hC_unfold.1 n
    rw [isExpCostBothAchievable_def]
    exact ⟨hθ0, S, hcost P, hcost Q, hrate⟩
  · let _ : MeasurableSpace (U × V) := ⊤
    let _ : MeasurableSingletonClass (U × V) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace V := ⊤
    let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace Y := ⊤
    let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
    have hE1_ne : exponentE1 P Q ≠ ⊤ := exponentE1_ne_top P Q hQ
    have hE3_ne : exponentE3 P Q ≠ ⊤ := exponentE3_ne_top P Q hQ
    have hQV_pos : ∀ v : V, 0 < Q.map Prod.snd v := fun v ↦ by
      rw [PMF.map_snd_apply_fintype]
      obtain ⟨u₀⟩ := (⟨P.support_nonempty.choose.1⟩ : Nonempty U)
      exact lt_of_lt_of_le (hQ (u₀, v)) (Finset.single_le_sum (f := fun u : U ↦ Q (u, v))
        (fun _ _ ↦ zero_le) (Finset.mem_univ u₀))
    have hPV_supp : (P.map Prod.snd).support ⊆ (Q.map Prod.snd).support := fun v _ ↦
      (PMF.mem_support_iff (Q.map Prod.snd) v).mpr (hQV_pos v).ne'
    have hE2_ne : exponentE2 P Q Γ ≠ ⊤ :=
      exponentE2_ne_top_of_not_hasZeroErrorInputPair hconn hPV_supp
    have hθ_ne : θ ≠ ⊤ := ne_top_of_lt (hθ.trans_le (min_le_left _ _))
    have hS_ne : (Finset.univ.erase (0 : X)).Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      exact ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
    obtain ⟨xHat, hxHat_mem, hsup_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ.erase (0 : X))
      hS_ne fun x ↦ InformationTheory.klDiv (Γ 0).toMeasure (Γ x).toMeasure
    have hxHat_ne : xHat ≠ 0 := (Finset.mem_erase.mp hxHat_mem).1
    have hkl_V := klDiv_pmf_eq_ofReal_discreteKLDiv (P.map Prod.snd) (Q.map Prod.snd) hQV_pos
    have hkl_Γ := klDiv_pmf_eq_ofReal_discreteKLDiv_of_support
      (support_subset_of_not_hasZeroErrorInputPair hconn 0 xHat)
    let D_V : ℝ := discreteKLDiv (P.map Prod.snd).toProbDist (Q.map Prod.snd).toProbDist
    let D_Γ : ℝ := discreteKLDiv (Γ 0).toProbDist (Γ xHat).toProbDist
    have hE2_eq : exponentE2 P Q Γ = ENNReal.ofReal (D_V + D_Γ) := by
      rw [exponentE2_def]
      dsimp only
      rw [hsup_eq, hkl_V.1, hkl_Γ.1, ← ENNReal.ofReal_add hkl_V.2 hkl_Γ.2]
    have hθ_lt_E1 : θ.toReal < (exponentE1 P Q).toReal :=
      (ENNReal.toReal_lt_toReal hθ_ne hE1_ne).mpr (hθ.trans_le (min_le_left _ _))
    have hθ_lt_E3 : θ.toReal < (exponentE3 P Q).toReal :=
      (ENNReal.toReal_lt_toReal hθ_ne hE3_ne).mpr
        (hθ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hθ_lt_E2 : θ.toReal < D_V + D_Γ := by
      have h1 := (ENNReal.toReal_lt_toReal hθ_ne hE2_ne).mpr
        (hθ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [hE2_eq, ENNReal.toReal_ofReal (add_nonneg hkl_V.2 hkl_Γ.2)] at h1
    let μ : ℕ → ℝ := fun n ↦ Real.sqrt ((Fintype.card U : ℝ) * c xHat / (4 * C n))
    let goodU : ∀ n : ℕ, Finset (Fin n → U) :=
      fun n ↦ strongTypicalFinset n (P.map Prod.fst) (μ n) ∪
        strongTypicalFinset n (Q.map Prod.fst) (μ n)
    let S : ∀ n : ℕ, DetectionScheme U V X Y n n :=
      fun n ↦ expCostScheme P Γ xHat C μ goodU n
    have hsub_P : ∀ n : ℕ, 1 ≤ n → 0 < C n →
        strongTypicalFinset n (P.map Prod.fst) (μ n) ⊆ goodU n := fun n _ _ ↦
      Finset.subset_union_left
    have hsub_Q : ∀ n : ℕ, 1 ≤ n → 0 < C n →
        strongTypicalFinset n (Q.map Prod.fst) (μ n) ⊆ goodU n := fun n _ _ ↦
      Finset.subset_union_right
    rw [isExpCostBothAchievable_def]
    refine ⟨hθ0, S,
      fun n ↦ expectedCost_expCostScheme_le P P Γ hxHat_ne hc hC_unfold.1 goodU hsub_P n,
      fun n ↦ expectedCost_expCostScheme_le P Q Γ hxHat_ne hc hC_unfold.1 goodU hsub_Q n,
      (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
        (fun n ↦ typeIIError_le_one Q Γ (S n))).mpr ⟨?_, ?_⟩⟩
    · exact ((tendsto_typeIError_expCostScheme P Γ hxHat_ne hc hC goodU
        hsub_P).limsup_eq).le.trans hε0
    · intro θ'' hθ''
      have hθ''_lt : θ'' < θ.toReal := toReal_lt_of_ofReal_lt hθ_ne hθ''
      let θ_mid : ℝ := (θ'' + θ.toReal) / 2
      let θ''' : ℝ := (θ'' + θ_mid) / 2
      have hθ''_lt''' : θ'' < θ''' := by dsimp [θ''', θ_mid]; linarith
      have hθ'''_lt_mid : θ''' < θ_mid := by dsimp [θ''', θ_mid]; linarith
      have hmid_lt_θ : θ_mid < θ.toReal := by dsimp [θ_mid]; linarith
      let η : ℝ := (D_V + D_Γ - θ_mid) / 2
      have hη_pos : 0 < η := by dsimp [η]; linarith
      let D_V' : ℝ := D_V - η
      let D_Γ' : ℝ := D_Γ - η
      have hsum_D' : D_V' + D_Γ' = θ_mid := by dsimp [D_V', D_Γ', η]; ring
      obtain ⟨μ₁, hμ₁_pos, hμ₁_kl⟩ := exists_pos_le_discreteKLDiv_of_lt_sInf_marginals
        (P.map Prod.fst) (P.map Prod.snd) Q hQ
        (by simpa [exponentE1_def] using hmid_lt_θ.trans hθ_lt_E1)
      obtain ⟨μ₃, hμ₃_pos, hμ₃_kl⟩ := exists_pos_le_discreteKLDiv_of_lt_sInf_marginals
        (Q.map Prod.fst) (P.map Prod.snd) Q hQ
        (by simpa [exponentE3_def] using hmid_lt_θ.trans hθ_lt_E3)
      obtain ⟨r_V, hrV_pos, hrV⟩ := exists_pos_strongTypicalFinset_pi_le
        (P.map Prod.snd) (Q.map Prod.snd) hPV_supp (D' := D_V') (by dsimp [D_V']; linarith)
      obtain ⟨r_Γ, hrΓ_pos, hrΓ⟩ := exists_pos_strongTypicalFinset_pi_le
        (Γ 0) (Γ xHat) (support_subset_of_not_hasZeroErrorInputPair hconn 0 xHat)
        (D' := D_Γ') (by dsimp [D_Γ']; linarith)
      have hU_ne : Nonempty U := ⟨P.support_nonempty.choose.1⟩
      have hμ_tend := tendsto_mu_nhdsWithin hU_ne hxHat_ne hc hC
      let r_min : ℝ := min (min μ₁ μ₃) (min r_V r_Γ)
      have hr_min_pos : 0 < r_min := lt_min (lt_min hμ₁_pos hμ₃_pos) (lt_min hrV_pos hrΓ_pos)
      have hev_μ : ∀ᶠ n : ℕ in atTop, μ n ∈ Set.Ioo 0 r_min :=
        hμ_tend.eventually (Ioo_mem_nhdsGT hr_min_pos)
      filter_upwards [eventually_ge_atTop 1, hC_unfold.2.1.eventually_gt_atTop 0, hev_μ,
        eventually_poly_exp_le_exp hθ'''_lt_mid (Fintype.card (U × V)),
        eventually_poly_exp_le_exp hθ'''_lt_mid (Fintype.card V + Fintype.card Y),
        eventually_const_mul_exp_le_exp 3 hθ''_lt''']
        with n hn hCn hμn hpoly1 hpoly2 hconst
      have hμ_le_μ₁ : μ n ≤ μ₁ := hμn.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hμ_le_μ₃ : μ n ≤ μ₃ := hμn.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hμ_Ioo_V : μ n ∈ Set.Ioo 0 r_V :=
        ⟨hμn.1, hμn.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      have hμ_Ioo_Γ : μ n ∈ Set.Ioo 0 r_Γ :=
        ⟨hμn.1, hμn.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      have hterm1 : (∑ w ∈ prodTypicalFinset (P.map Prod.fst) (P.map Prod.snd) (μ n) n,
            (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) ≤ Real.exp (-(n : ℝ) * θ''') :=
        (sum_prodTypicalFinset_pi_le (P.map Prod.fst) (P.map Prod.snd) Q hn hμ_le_μ₁
          hμ₁_kl).trans hpoly1
      have hterm3 : (∑ w ∈ prodTypicalFinset (Q.map Prod.fst) (P.map Prod.snd) (μ n) n,
            (PMF.pi (fun _ : Fin n ↦ Q) w).toReal) ≤ Real.exp (-(n : ℝ) * θ''') :=
        (sum_prodTypicalFinset_pi_le (Q.map Prod.fst) (P.map Prod.snd) Q hn hμ_le_μ₃
          hμ₃_kl).trans hpoly1
      have hV_le := hrV hμ_Ioo_V hn
      have hΓ_le := hrΓ hμ_Ioo_Γ hn
      have hterm2 : (∑ v ∈ strongTypicalFinset n (P.map Prod.snd) (μ n),
            (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal) *
            (∑ y ∈ strongTypicalFinset n (Γ 0) (μ n),
              (PMF.pi (fun _ : Fin n ↦ Γ xHat) y).toReal) ≤
            Real.exp (-(n : ℝ) * θ''') := by
        calc _ ≤ (((n + 1 : ℝ) ^ Fintype.card V) * Real.exp (-(n : ℝ) * D_V')) *
              (((n + 1 : ℝ) ^ Fintype.card Y) * Real.exp (-(n : ℝ) * D_Γ')) :=
              mul_le_mul hV_le hΓ_le (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
                (by positivity)
          _ = ((n + 1 : ℝ) ^ (Fintype.card V + Fintype.card Y)) *
                Real.exp (-(n : ℝ) * θ_mid) := by
              have hexp : Real.exp (-(n : ℝ) * D_V') * Real.exp (-(n : ℝ) * D_Γ') =
                  Real.exp (-(n : ℝ) * (D_V' + D_Γ')) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [mul_mul_mul_comm, pow_add, hexp, hsum_D']
          _ ≤ Real.exp (-(n : ℝ) * θ''') := hpoly2
      have hβ_le := typeIIError_expCostScheme_both_le P Q Γ xHat C μ hn hCn
      calc typeIIError Q Γ (S n)
          ≤ Real.exp (-(n : ℝ) * θ''') + Real.exp (-(n : ℝ) * θ''') +
              Real.exp (-(n : ℝ) * θ''') := by linarith
        _ = 3 * Real.exp (-(n : ℝ) * θ''') := by ring
        _ ≤ Real.exp (-(n : ℝ) * θ'') := hconst

/-- **Theorem 3, Case 2 (both hypotheses) exponent lower bound** (`\eqref{eq:IIId}`): under
`¬ HasZeroErrorInputPair Γ`, full-support `Q`, `IsZeroCostFn c`, and `IsSublinearCostSeq C`,
`min (exponentE1 P Q) (min (exponentE2 P Q Γ) (exponentE3 P Q)) ≤
steinExponentExpCostBoth P Q Γ c C ε` for all `ε ≥ 0`. -/
theorem exponent_le_steinExponentExpCostBoth_case2 {U V X Y : Type*} [Fintype U] [Fintype V]
    [Fintype X] [Zero X] [DecidableEq X] [Fintype Y] (P Q : PMF (U × V))
    (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y) (hconn : ¬ HasZeroErrorInputPair Γ)
    {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    min (exponentE1 P Q) (min (exponentE2 P Q Γ) (exponentE3 P Q)) ≤
      steinExponentExpCostBoth P Q Γ c C ε := by
  by_contra hlt
  push Not at hlt
  obtain ⟨θ, hs, hE⟩ := exists_between hlt
  have hθ0 : 0 < θ := lt_of_le_of_lt zero_le hs
  have hach := expCostBoth_case2_achievable P Q hQ Γ hconn hc hC hε0 hθ0 hE
  exact not_le_of_gt hs (by rw [steinExponentExpCostBoth_def]; exact le_sSup hach)

end Case2Both

end Papers.arxiv_2601_07989

end
