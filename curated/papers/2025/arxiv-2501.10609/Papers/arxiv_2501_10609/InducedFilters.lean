module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10609.SequentialProbability

/-!
# Law-Matching Conditional Bridges and SPA-Induced Discrete Filters

Formalizes the law-matching conditional probability bridges from `SequentialProbAssignment` joint
distributions to `probVec` and `condProbVec`, together with the Bayes-optimal and SPA-induced
causal, delayed, lookahead, posterior-mean, and arbitrary integer-offset discrete filters from
Section III, Section IV, and Section V of `main.tex`.

## Main declarations

- **Law-matching conditional bridges**:
  - `Papers.arxiv_2501_10609.map_jointPMF_toReal_eq_probVec`,
  - `Papers.arxiv_2501_10609.causalSPA_toReal_eq_condProbVec`,
  - `Papers.arxiv_2501_10609.delayCondPMF_toReal_eq_condProbVec`,
  - `Papers.arxiv_2501_10609.lookaheadCondPMF_toReal_eq_condProbVec`.
- **Optimal and SPA-induced filters**:
  - `Papers.arxiv_2501_10609.optCausalFilter`, `Papers.arxiv_2501_10609.spaCausalFilter`,
  - `Papers.arxiv_2501_10609.spaPosteriorMean` (squared-error posterior mean, Eq. (14)),
    `Papers.arxiv_2501_10609.spaPosteriorMean_sq_loss_le`,
  - `Papers.arxiv_2501_10609.optDelayFilter`, `Papers.arxiv_2501_10609.spaDelayFilter`,
  - `Papers.arxiv_2501_10609.optLookaheadFilter`, `Papers.arxiv_2501_10609.spaLookaheadFilter`,
  - `Papers.arxiv_2501_10609.offsetWindowLen`,
  - `Papers.arxiv_2501_10609.optProcessOffsetFilter`,
  - `Papers.arxiv_2501_10609.spaProcessOffsetFilter`.

## Source correspondence

Corresponds to `main.tex` Section III (`eq:X_opt`,
`eq:causal_estimator`, `eq:causal_estimator_delay`, `eq:non_causal_estimator`), Section IV.B
(`eq:Asymptotic_filter`, squared-error reduction Eq. (14), `eq: universal filter with delay`,
`eq: universal filter with lookahead`), and Section V.C (Eqs. (18)–(19)).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2501_10609

/-! ### 1. Law-matching bridges from SPA PMFs to `probVec` and `condProbVec` -/

section LawBridges

/-- Prefix marginal bridge: if `jointPMF Q N` matches `probVec μ Z`, then `jointPMF Q m` matches
the prefix law of `Z` for every `m ≤ N`. -/
theorem map_jointPMF_toReal_eq_probVec {Ω AZ : Type*} [MeasurableSpace Ω] [Finite AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ} {Z : Fin N → Ω → AZ}
    (hZ : ∀ t, AEMeasurable (Z t) μ) {Q : SequentialProbAssignment AZ}
    (hLaw : ∀ z : Fin N → AZ, (jointPMF Q N z).toReal = probVec μ (fun ω i ↦ Z i ω) z)
    {m : ℕ} (hm : m ≤ N) (z : Fin m → AZ) :
    (jointPMF Q m z).toReal = probVec μ (fun ω (i : Fin m) ↦ Z (Fin.castLE hm i) ω) z := by
  classical
  let _ := Fintype.ofFinite AZ
  rw [← map_castLE_jointPMF Q hm, PMF.map_apply]
  trans (∑ v ∈ Finset.univ.filter (fun v : Fin N → AZ ↦ (fun i ↦ v (Fin.castLE hm i)) = z),
      jointPMF Q N v).toReal
  · congr 1
    rw [tsum_fintype]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : z = (fun i ↦ v (Fin.castLE hm i)) <;> simp [hv, eq_comm]
  rw [ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _]
  simp_rw [hLaw, probVec_apply]
  rw [← measureReal_biUnion_finset₀
    ((pairwiseDisjoint_pi_eq Z).subset (Set.subset_univ _)).aedisjoint
    fun v _ ↦ nullMeasurable_pi_eq hZ v]
  congr 1
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    exists_prop, exists_eq_right']

/-- Causal conditional bridge: if `jointPMF Q N` matches `probVec μ Z`, then `Q t h` matches
`condProbVec` of `Z_t` given `Z^{t-1} = h` on every positive-probability history `h`. -/
theorem causalSPA_toReal_eq_condProbVec {Ω AZ : Type*} [MeasurableSpace Ω] [Finite AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ} {Z : Fin N → Ω → AZ}
    (hZ : ∀ t, AEMeasurable (Z t) μ) {Q : SequentialProbAssignment AZ}
    (hLaw : ∀ z : Fin N → AZ, (jointPMF Q N z).toReal = probVec μ (fun ω i ↦ Z i ω) z)
    {t : ℕ} (ht : t < N) (h : Fin t → AZ)
    (hh : μ.real {ω | ∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i} ≠ 0) (a : AZ) :
    (Q t h a).toReal =
      condProbVec μ (Z ⟨t, ht⟩) (fun ω (i : Fin t) ↦ Z ⟨i.1, by omega⟩ ω) h a := by
  have hPh : (jointPMF Q t h).toReal =
      μ.real {ω | ∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i} := by
    rw [map_jointPMF_toReal_eq_probVec hZ hLaw (by omega : t ≤ N) h, probVec_apply]
    congr 1
    ext ω
    simp [funext_iff, Fin.castLE]
  have hPa : (jointPMF Q (t + 1) (Fin.snoc h a)).toReal =
      μ.real {ω | Z ⟨t, ht⟩ ω = a ∧ ∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i} := by
    rw [map_jointPMF_toReal_eq_probVec hZ hLaw (by omega : t + 1 ≤ N) (Fin.snoc h a), probVec_apply]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff, Fin.castLE]
    refine ⟨fun hω ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨ha, hhω⟩ i ↦ ?_⟩
    · simpa using hω (Fin.last t)
    · simpa using hω i.castSucc
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using ha
      · simpa using hhω j
  rw [jointPMF_snoc, ENNReal.toReal_mul, hPh] at hPa
  rw [condProbVec_apply]
  have heq : μ.real {ω | Z ⟨t, ht⟩ ω = a ∧ (fun i : Fin t ↦ Z ⟨i.1, by omega⟩ ω) = h} =
      μ.real {ω | Z ⟨t, ht⟩ ω = a ∧ ∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i} := by
    congr 1; ext ω; simp [funext_iff]
  have hden : μ.real {ω | (fun i : Fin t ↦ Z ⟨i.1, by omega⟩ ω) = h} =
      μ.real {ω | ∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i} := by
    congr 1; ext ω; simp [funext_iff]
  rw [heq, hden, ← hPa, mul_div_cancel_left₀ _ hh]

/-- Delayed conditional bridge: for `1 ≤ d`, if `jointPMF Q N` matches the law of `Z`, then
`delayCondPMF Q d t` matches `condProbVec` of `Z_t` given `Z^{t-d}`. -/
theorem delayCondPMF_toReal_eq_condProbVec {Ω AZ : Type*} [MeasurableSpace Ω] [Finite AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ} {Z : Fin N → Ω → AZ}
    (hZ : ∀ t, AEMeasurable (Z t) μ) {Q : SequentialProbAssignment AZ}
    (hLaw : ∀ z : Fin N → AZ, (jointPMF Q N z).toReal = probVec μ (fun ω i ↦ Z i ω) z)
    {d : ℕ} (hd : 1 ≤ d) {t : ℕ} (ht : t < N) (h : Fin ((t + 1) - d) → AZ)
    (hh : μ.real {ω | ∀ i : Fin ((t + 1) - d), Z ⟨i.1, by omega⟩ ω = h i} ≠ 0) (a : AZ) :
    (delayCondPMF Q d t h a).toReal =
      condProbVec μ (Z ⟨t, ht⟩) (fun ω (i : Fin ((t + 1) - d)) ↦ Z ⟨i.1, by omega⟩ ω) h a := by
  classical
  let _ := Fintype.ofFinite AZ
  let s : ℕ := (t + 1) - d
  let k : ℕ := t - s
  have hst : s + k = t := by dsimp [s, k]; omega
  have hPh_eq : (jointPMF Q s h).toReal =
      μ.real {ω | (fun i : Fin s ↦ Z ⟨i.1, by omega⟩ ω) = h} := by
    rw [map_jointPMF_toReal_eq_probVec hZ hLaw (by omega : s ≤ N) h, probVec_apply]
    rfl
  have hh' : μ.real {ω | (fun i : Fin s ↦ Z ⟨i.1, by omega⟩ ω) = h} ≠ 0 := by
    simpa [s, funext_iff] using hh
  have hPh_enn : jointPMF Q s h ≠ 0 := fun h0 ↦ hh' (by rw [← hPh_eq, h0, ENNReal.toReal_zero])
  rw [delayCondPMF_eq_bind, PMF.bind_apply, tsum_fintype,
    show ∑ u : Fin k → AZ, condFuturePMF Q s h k u * Q (s + k) (Fin.append h u) a =
        (jointPMF Q s h)⁻¹ * ∑ u : Fin k → AZ,
          jointPMF Q (s + k + 1) (Fin.snoc (Fin.append h u) a) by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [jointPMF_snoc, jointPMF_append, ← mul_assoc, ← mul_assoc,
        ENNReal.inv_mul_cancel hPh_enn (PMF.apply_ne_top _ _), one_mul],
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _]
  have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (v : Fin m₁ → AZ),
      jointPMF Q m₁ v = jointPMF Q m₂ (v ∘ Fin.cast hm.symm) := fun hm _ ↦ by subst hm; rfl
  have hnum_cast : ∀ u : Fin k → AZ,
      (jointPMF Q (s + k + 1) (Fin.snoc (Fin.append h u) a)).toReal =
        (jointPMF Q (t + 1) ((Fin.snoc (Fin.append h u) a) ∘ Fin.cast (by omega))).toReal :=
    fun u ↦ congrArg ENNReal.toReal (hcast (by omega : s + k + 1 = t + 1) _)
  simp_rw [hnum_cast, map_jointPMF_toReal_eq_probVec hZ hLaw (by omega : t + 1 ≤ N), probVec_apply]
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin k → AZ))
      (fun u ↦ {ω | (fun (i : Fin (t + 1)) ↦ Z (Fin.castLE (by omega) i) ω) =
        Fin.snoc (Fin.append h u) a ∘ Fin.cast (by omega)}) := fun u₁ _ u₂ _ hu ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hu
    ext j
    have heq := congrFun (h₁.symm.trans h₂) ⟨s + j.1, by omega⟩
    simp only [Function.comp_apply, Fin.cast_mk] at heq
    rwa [show (⟨s + j.1, by omega⟩ : Fin (s + k + 1)) = (Fin.natAdd s j).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right, Fin.append_right] at heq
  rw [← measureReal_biUnion_finset₀ (hdisj.subset (Set.subset_univ _)).aedisjoint
    fun u _ ↦ nullMeasurable_pi_eq (fun i ↦ hZ _) _]
  conv_rhs => rw [condProbVec_apply, ← hPh_eq, div_eq_inv_mul]
  congr 2
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq, funext_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨ha, hhω⟩ ↦ ⟨fun j ↦ Z ⟨s + j.1, by omega⟩ ω,
      fun i ↦ ?_⟩⟩
  · have h0 := hu (Fin.last t)
    rwa [Function.comp_apply, show Fin.castLE (by omega : t + 1 ≤ N) (Fin.last t) = ⟨t, ht⟩ by
      ext; simp, show Fin.cast (by omega : t + 1 = s + k + 1) (Fin.last t) = Fin.last (s + k) by
      ext; simp [hst], Fin.snoc_last] at h0
  · have h1 := hu ⟨i.1, by omega⟩
    rwa [Function.comp_apply, show Fin.castLE (by omega : t + 1 ≤ N) ⟨i.1, by omega⟩ =
      ⟨i.1, by omega⟩ by ext; simp, show Fin.cast (by omega : t + 1 = s + k + 1) ⟨i.1, by omega⟩ =
      (Fin.castAdd k i).castSucc by ext; simp, Fin.snoc_castSucc, Fin.append_left] at h1
  · simp only [Function.comp_apply]
    rcases lt_or_ge i.1 t with hit | hit
    · rw [show Fin.cast (by omega : t + 1 = s + k + 1) i =
        (⟨i.1, by omega⟩ : Fin (s + k)).castSucc by ext; simp, Fin.snoc_castSucc]
      rcases lt_or_ge i.1 s with his | his
      · rw [show (⟨i.1, by omega⟩ : Fin (s + k)) = Fin.castAdd k ⟨i.1, his⟩ by ext; simp,
          Fin.append_left, show Fin.castLE (by omega : t + 1 ≤ N) i = ⟨i.1, by omega⟩ by ext; simp]
        exact hhω ⟨i.1, his⟩
      · rw [show (⟨i.1, by omega⟩ : Fin (s + k)) = Fin.natAdd s ⟨i.1 - s, by omega⟩ by
          ext; simp; omega, Fin.append_right]
        congr 2
        ext
        simp
        omega
    · have hi_eq : i.1 = t := by have := i.isLt; omega
      rw [show Fin.cast (by omega : t + 1 = s + k + 1) i = Fin.last (s + k) by
        ext; simp [hi_eq, hst], Fin.snoc_last]
      convert ha using 2
      ext
      simp [hi_eq]

/-- Lookahead conditional bridge: if `jointPMF Q N` matches the law of `Z`, then
`lookaheadCondPMF Q t l h fut` matches `condProbVec` of `Z_t` given `(Z^{t-1}, Z_{t+1}^{t+l})`. -/
theorem lookaheadCondPMF_toReal_eq_condProbVec {Ω AZ : Type*} [MeasurableSpace Ω] [Fintype AZ]
    [Nonempty AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ} {Z : Fin N → Ω → AZ}
    (hZ : ∀ t, AEMeasurable (Z t) μ) {Q : SequentialProbAssignment AZ}
    (hLaw : ∀ z : Fin N → AZ, (jointPMF Q N z).toReal = probVec μ (fun ω i ↦ Z i ω) z)
    (t l : ℕ) (htl : t + l < N) (h : Fin t → AZ) (fut : Fin l → AZ)
    (hpos : μ.real {ω | (∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i) ∧
      (∀ j : Fin l, Z ⟨t + 1 + j.1, by omega⟩ ω = fut j)} ≠ 0) (a : AZ) :
    (lookaheadCondPMF Q t l h fut a).toReal =
      condProbVec μ (Z ⟨t, by omega⟩)
        (fun ω ↦ (fun i : Fin t ↦ Z ⟨i.1, by omega⟩ ω,
          fun j : Fin l ↦ Z ⟨t + 1 + j.1, by omega⟩ ω)) (h, fut) a := by
  classical
  have hcell_eq : ∀ b : AZ,
      (jointPMF Q (t + (l + 1)) (Fin.append h (Fin.cons b fut))).toReal =
        μ.real {ω | Z ⟨t, by omega⟩ ω = b ∧ (∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i) ∧
          (∀ j : Fin l, Z ⟨t + 1 + j.1, by omega⟩ ω = fut j)} := fun b ↦ by
    rw [map_jointPMF_toReal_eq_probVec hZ hLaw (by omega : t + (l + 1) ≤ N), probVec_apply]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff]
    have ht_i : Fin.castLE (by omega : t + (l + 1) ≤ N) (Fin.natAdd t 0) = ⟨t, by omega⟩ :=
      Fin.ext rfl
    have hi_i : ∀ i : Fin t, Fin.castLE (by omega : t + (l + 1) ≤ N) (Fin.castAdd (l + 1) i) =
        ⟨i.1, by omega⟩ := fun _ ↦ Fin.ext rfl
    have hj_i : ∀ j : Fin l, Fin.castLE (by omega : t + (l + 1) ≤ N) (Fin.natAdd t j.succ) =
        ⟨t + 1 + j.1, by omega⟩ := fun j ↦ Fin.ext (by simp; omega)
    refine ⟨fun hω ↦ ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hb, hh, hfut⟩ k ↦ ?_⟩
    · have h0 := hω (Fin.natAdd t 0); rwa [ht_i, Fin.append_right, Fin.cons_zero] at h0
    · have h1 := hω (Fin.castAdd (l + 1) i); rwa [hi_i i, Fin.append_left] at h1
    · have h2 := hω (Fin.natAdd t j.succ); rwa [hj_i j, Fin.append_right, Fin.cons_succ] at h2
    · refine Fin.addCases (fun l' ↦ ?_) (fun r' ↦ ?_) k
      · rw [Fin.append_left, hi_i l']; exact hh l'
      · rw [Fin.append_right]
        refine Fin.cases ?_ (fun j ↦ ?_) r'
        · rw [ht_i, Fin.cons_zero]; exact hb
        · rw [hj_i j, Fin.cons_succ]; exact hfut j
  have hden_real :
      ∑ b : AZ, (jointPMF Q (t + (l + 1)) (Fin.append h (Fin.cons b fut))).toReal =
        μ.real {ω | (∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i) ∧
          (∀ j : Fin l, Z ⟨t + 1 + j.1, by omega⟩ ω = fut j)} := by
    simp_rw [hcell_eq]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset AZ)
        (fun b ↦ {ω | Z ⟨t, by omega⟩ ω = b ∧ (∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i) ∧
          (∀ j : Fin l, Z ⟨t + 1 + j.1, by omega⟩ ω = fut j)}) :=
      fun _ _ _ _ hb ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hb (h₁.1.symm.trans h₂.1)
    have hm1 : NullMeasurableSet {ω | ∀ i : Fin t, Z ⟨i.1, by omega⟩ ω = h i} μ := by
      simpa [funext_iff] using nullMeasurable_pi_eq (fun i : Fin t ↦ hZ ⟨i.1, by omega⟩) h
    have hm2 : NullMeasurableSet {ω | ∀ j : Fin l, Z ⟨t + 1 + j.1, by omega⟩ ω = fut j} μ := by
      simpa [funext_iff] using nullMeasurable_pi_eq (fun j : Fin l ↦ hZ ⟨t + 1 + j.1, by omega⟩) fut
    rw [← measureReal_biUnion_finset₀ hdisj.aedisjoint fun b _ ↦
      ((hZ _).nullMeasurable (measurableSet_singleton b)).inter (hm1.inter hm2)]
    congr 1
    ext ω
    simp
  have hJ : ∑ b : AZ, jointPMF Q (t + (l + 1)) (Fin.append h (Fin.cons b fut)) ≠ 0 := fun h0 ↦ by
    apply hpos
    rw [← hden_real, ← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, h0]
    simp
  rw [lookaheadCondPMF_toReal_of_joint_ne_zero Q t l h fut hJ a, hden_real, hcell_eq a,
    condProbVec_apply]
  congr 1 <;> congr 1 <;> ext ω <;> simp [funext_iff]

end LawBridges

/-! ### 2. Optimal and SPA-induced causal, delayed, lookahead, and offset filters -/

section InducedFilters

/-- SPA-induced causal filter $\hat{X}_B^{Q_{Z_t \mid Z^{t-1}}}(Z_t) =
\hat{X}_B(F(Q_{Z_t \mid Z^{t-1}}, \Pi, Z_t))$. -/
noncomputable def spaCausalFilter {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (Q : SequentialProbAssignment AZ) (t : ℕ) (w : Fin (t + 1) → AZ) : AHat :=
  channelBayesEstimator Λ M (fun a ↦ (Q t (Fin.init w) a).toReal) (w (Fin.last t))

lemma spaCausalFilter_def {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (Q : SequentialProbAssignment AZ) (t : ℕ) (w : Fin (t + 1) → AZ) :
    spaCausalFilter Λ M Q t w =
      channelBayesEstimator Λ M (fun a ↦ (Q t (Fin.init w) a).toReal) (w (Fin.last t)) := by
  unfold spaCausalFilter
  rfl

@[simp, grind =] lemma spaCausalFilter_apply {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (Q : SequentialProbAssignment AZ) (t : ℕ) (w : Fin (t + 1) → AZ) :
    spaCausalFilter Λ M Q t w =
      channelBayesEstimator Λ M (fun a ↦ (Q t (Fin.init w) a).toReal) (w (Fin.last t)) := by
  unfold spaCausalFilter
  rfl

/-- Bayes-optimal causal filter $\hat{X}_t^{\mathrm{opt}}(Z^t) = \hat{X}_B(P_{X_t \mid Z^t})$. -/
noncomputable def optCausalFilter {Ω AX AZ AHat : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : Fin n → Ω → AX) (Z : Fin n → Ω → AZ)
    (t : Fin n) (w : Fin (t.1 + 1) → AZ) : AHat :=
  bayesEstimator Λ
    (condProbVec μ (X t) (fun ω (i : Fin (t.1 + 1)) ↦ Z ⟨i.1, by have := t.2; omega⟩ ω) w)

lemma optCausalFilter_def {Ω AX AZ AHat : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : Fin n → Ω → AX) (Z : Fin n → Ω → AZ)
    (t : Fin n) (w : Fin (t.1 + 1) → AZ) :
    optCausalFilter μ Λ X Z t w =
      bayesEstimator Λ
        (condProbVec μ (X t) (fun ω (i : Fin (t.1 + 1)) ↦ Z ⟨i.1, by have := t.2; omega⟩ ω) w) := by
  unfold optCausalFilter
  rfl

/-- Posterior mean $\sum_{x \in \mathcal{A}_X} \mathrm{val}(x)\,F(q, \Pi, z)(x)$ under squared-error
loss. -/
noncomputable def spaPosteriorMean {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (val : AX → ℝ) (M : Matrix AX AZ ℝ) (q : AZ → ℝ) (z : AZ) : ℝ :=
  ∑ x : AX, val x * channelPosterior q M z x

lemma spaPosteriorMean_def {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (val : AX → ℝ) (M : Matrix AX AZ ℝ) (q : AZ → ℝ) (z : AZ) :
    spaPosteriorMean val M q z = ∑ x : AX, val x * channelPosterior q M z x := by
  unfold spaPosteriorMean
  rfl

/-- Under squared-error loss `(val x - xHat)^2` on ℝ, `spaPosteriorMean val M q z` minimizes the
posterior-weighted squared loss whenever `q z ≠ 0`. -/
theorem spaPosteriorMean_sq_loss_le {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (val : AX → ℝ) {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] {q : AZ → ℝ} {z : AZ}
    (hqz : q z ≠ 0) (xHat : ℝ) :
    ∑ x : AX, (val x - spaPosteriorMean val M q z) ^ 2 * channelPosterior q M z x ≤
      ∑ x : AX, (val x - xHat) ^ 2 * channelPosterior q M z x := by
  let m := spaPosteriorMean val M q z
  have hsum1 : ∑ x : AX, channelPosterior q M z x = 1 := sum_channelPosterior_eq_one hqz
  have hm_eq : ∑ x : AX, val x * channelPosterior q M z x = m :=
    (spaPosteriorMean_def val M q z).symm
  have hexpand : ∀ y : ℝ, ∑ x : AX, (val x - y) ^ 2 * channelPosterior q M z x =
      (∑ x : AX, val x ^ 2 * channelPosterior q M z x) - 2 * y * m + y ^ 2 := fun y ↦ by
    calc ∑ x : AX, (val x - y) ^ 2 * channelPosterior q M z x
        = ∑ x : AX, (val x ^ 2 * channelPosterior q M z x -
            2 * y * (val x * channelPosterior q M z x) +
            y ^ 2 * channelPosterior q M z x) := Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x : AX, val x ^ 2 * channelPosterior q M z x) -
            2 * y * (∑ x : AX, val x * channelPosterior q M z x) +
            y ^ 2 * ∑ x : AX, channelPosterior q M z x := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ x : AX, val x ^ 2 * channelPosterior q M z x) - 2 * y * m + y ^ 2 := by
          rw [hm_eq, hsum1, mul_one]
  rw [hexpand m, hexpand xHat]
  nlinarith [sq_nonneg (xHat - m)]

/-- SPA-induced delayed filter $\hat{X}_B(\Pi^{-\top} Q_{Z_t \mid Z^{t-d}})$. -/
noncomputable def spaDelayFilter {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (Q : SequentialProbAssignment AZ) (d t : ℕ) (h : Fin ((t + 1) - d) → AZ) : AHat :=
  bayesEstimator Λ ((invTranspose M).mulVec (fun a ↦ (delayCondPMF Q d t h a).toReal))

lemma spaDelayFilter_def {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (Q : SequentialProbAssignment AZ) (d t : ℕ) (h : Fin ((t + 1) - d) → AZ) :
    spaDelayFilter Λ M Q d t h =
      bayesEstimator Λ ((invTranspose M).mulVec (fun a ↦ (delayCondPMF Q d t h a).toReal)) := by
  unfold spaDelayFilter
  rfl

@[simp, grind =] lemma spaDelayFilter_apply {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (Q : SequentialProbAssignment AZ) (d t : ℕ) (h : Fin ((t + 1) - d) → AZ) :
    spaDelayFilter Λ M Q d t h =
      bayesEstimator Λ ((invTranspose M).mulVec (fun a ↦ (delayCondPMF Q d t h a).toReal)) := by
  unfold spaDelayFilter
  rfl

/-- Bayes-optimal delayed filter $\hat{X}_t^{\mathrm{opt}}(Z^{t-d})$ given $Z^{t-d}$. -/
noncomputable def optDelayFilter {Ω AX AZ AHat : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : Fin n → Ω → AX) (Z : Fin n → Ω → AZ)
    (d : ℕ) (t : Fin n) (h : Fin ((t.1 + 1) - d) → AZ) : AHat :=
  bayesEstimator Λ
    (condProbVec μ (X t) (fun ω (i : Fin ((t.1 + 1) - d)) ↦ Z ⟨i.1, by have := t.2; omega⟩ ω) h)

lemma optDelayFilter_def {Ω AX AZ AHat : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : Fin n → Ω → AX) (Z : Fin n → Ω → AZ)
    (d : ℕ) (t : Fin n) (h : Fin ((t.1 + 1) - d) → AZ) :
    optDelayFilter μ Λ X Z d t h =
      bayesEstimator Λ (condProbVec μ (X t)
        (fun ω (i : Fin ((t.1 + 1) - d)) ↦ Z ⟨i.1, by have := t.2; omega⟩ ω) h) := by
  unfold optDelayFilter
  rfl

/-- SPA-induced lookahead filter $\hat{X}_B(F(Q_{Z_t \mid Z^{t-1}, Z_{t+1}^{t+l}}, \Pi, Z_t))$. -/
noncomputable def spaLookaheadFilter {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Nonempty AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (Q : SequentialProbAssignment AZ) (t l : ℕ) (w : Fin (t + l + 1) → AZ) : AHat :=
  channelBayesEstimator Λ M
    (fun a ↦ (lookaheadCondPMF Q t l
      (fun i : Fin t ↦ w ⟨i.1, by omega⟩)
      (fun j : Fin l ↦ w ⟨t + 1 + j.1, by omega⟩) a).toReal)
    (w ⟨t, by omega⟩)

lemma spaLookaheadFilter_def {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Nonempty AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (Q : SequentialProbAssignment AZ) (t l : ℕ) (w : Fin (t + l + 1) → AZ) :
    spaLookaheadFilter Λ M Q t l w =
      channelBayesEstimator Λ M
        (fun a ↦ (lookaheadCondPMF Q t l
          (fun i : Fin t ↦ w ⟨i.1, by omega⟩)
          (fun j : Fin l ↦ w ⟨t + 1 + j.1, by omega⟩) a).toReal)
        (w ⟨t, by omega⟩) := by
  unfold spaLookaheadFilter
  rfl

/-- Zero lookahead (`l = 0`) reduces `spaLookaheadFilter` to `spaCausalFilter`. -/
@[simp] theorem spaLookaheadFilter_zero {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Nonempty AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (Q : SequentialProbAssignment AZ) (t : ℕ) (w : Fin (t + 0 + 1) → AZ) :
    spaLookaheadFilter Λ M Q t 0 w = spaCausalFilter Λ M Q t w := by
  simp only [spaLookaheadFilter_def, spaCausalFilter_def, lookaheadCondPMF_zero]
  rfl

/-- Bayes-optimal lookahead filter $\hat{X}_t^{\mathrm{opt}}(Z^{t+l}) =
\hat{X}_B(P_{X_t \mid Z^{t+l}})$. -/
noncomputable def optLookaheadFilter {Ω AX AZ AHat : Type*} {N : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : Fin N → Ω → AX) (Z : Fin N → Ω → AZ)
    (t l : ℕ) (htl : t + l < N) (w : Fin (t + l + 1) → AZ) : AHat :=
  bayesEstimator Λ
    (condProbVec μ (X ⟨t, by omega⟩) (fun ω (i : Fin (t + l + 1)) ↦ Z ⟨i.1, by omega⟩ ω) w)

lemma optLookaheadFilter_def {Ω AX AZ AHat : Type*} {N : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : Fin N → Ω → AX) (Z : Fin N → Ω → AZ)
    (t l : ℕ) (htl : t + l < N) (w : Fin (t + l + 1) → AZ) :
    optLookaheadFilter μ Λ X Z t l htl w =
      bayesEstimator Λ (condProbVec μ (X ⟨t, by omega⟩)
        (fun ω (i : Fin (t + l + 1)) ↦ Z ⟨i.1, by omega⟩ ω) w) := by
  unfold optLookaheadFilter
  rfl

/-- Observation prefix length $\max((t + 1) + k, 0)$ available at 0-indexed step `t : ℕ` under
signed lookahead/delay offset `k : ℤ` (`k ≥ 0` lookahead, `k < 0` delay). -/
@[expose] def offsetWindowLen (t : ℕ) (k : ℤ) : ℕ := ((t : ℤ) + 1 + k).toNat

lemma offsetWindowLen_def (t : ℕ) (k : ℤ) : offsetWindowLen t k = ((t : ℤ) + 1 + k).toNat := rfl

@[simp] lemma offsetWindowLen_zero (t : ℕ) : offsetWindowLen t 0 = t + 1 := by
  simp [offsetWindowLen]

@[simp] lemma offsetWindowLen_natCast (t l : ℕ) : offsetWindowLen t (l : ℤ) = t + l + 1 := by
  unfold offsetWindowLen
  omega

@[simp] lemma offsetWindowLen_neg_natCast (t d : ℕ) :
    offsetWindowLen t (-(d : ℤ)) = (t + 1) - d := by
  unfold offsetWindowLen
  omega

/-- Bayes-optimal process filter $\hat{X}_t^{\mathrm{opt}}(Z^{t+k})$ at 0-indexed step `t : ℕ`
with signed integer offset `k : ℤ`. -/
noncomputable def optProcessOffsetFilter {Ω AX AZ AHat : Type*} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : ℕ → Ω → AX) (Z : ℕ → Ω → AZ)
    (t : ℕ) (k : ℤ) (w : Fin (offsetWindowLen t k) → AZ) : AHat :=
  bayesEstimator Λ (condProbVec μ (X t) (fun ω (i : Fin (offsetWindowLen t k)) ↦ Z i.1 ω) w)

lemma optProcessOffsetFilter_def {Ω AX AZ AHat : Type*} [MeasurableSpace Ω]
    [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : ℕ → Ω → AX) (Z : ℕ → Ω → AZ)
    (t : ℕ) (k : ℤ) (w : Fin (offsetWindowLen t k) → AZ) :
    optProcessOffsetFilter μ Λ X Z t k w =
      bayesEstimator Λ
        (condProbVec μ (X t) (fun ω (i : Fin (offsetWindowLen t k)) ↦ Z i.1 ω) w) := by
  unfold optProcessOffsetFilter
  rfl

/-- SPA-induced filter $\hat{X}_t^{ao}(Z^{t+k})$ at 0-indexed step `t : ℕ` with integer offset
`k : ℤ`, unifying `spaLookaheadFilter` (`0 ≤ k`) and `spaDelayFilter` (`k < 0`). -/
noncomputable def spaProcessOffsetFilter {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Nonempty AZ] [Fintype AHat] [Nonempty AHat]
    (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ) (Q : SequentialProbAssignment AZ)
    (t : ℕ) (k : ℤ) (w : Fin (offsetWindowLen t k) → AZ) : AHat :=
  if hk : 0 ≤ k then
    spaLookaheadFilter Λ M Q t k.toNat
      (w ∘ Fin.cast (by unfold offsetWindowLen; omega))
  else
    spaDelayFilter Λ M Q (-k).toNat t
      (w ∘ Fin.cast (by unfold offsetWindowLen; omega))

lemma spaProcessOffsetFilter_of_nonneg {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Nonempty AZ] [Fintype AHat] [Nonempty AHat]
    (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ) (Q : SequentialProbAssignment AZ)
    (t : ℕ) {k : ℤ} (hk : 0 ≤ k) (w : Fin (offsetWindowLen t k) → AZ) :
    spaProcessOffsetFilter Λ M Q t k w =
      spaLookaheadFilter Λ M Q t k.toNat (w ∘ Fin.cast (by unfold offsetWindowLen; omega)) := by
  unfold spaProcessOffsetFilter
  exact dite_eq_left hk

lemma spaProcessOffsetFilter_of_neg {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Nonempty AZ] [Fintype AHat] [Nonempty AHat]
    (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ) (Q : SequentialProbAssignment AZ)
    (t : ℕ) {k : ℤ} (hk : k < 0) (w : Fin (offsetWindowLen t k) → AZ) :
    spaProcessOffsetFilter Λ M Q t k w =
      spaDelayFilter Λ M Q (-k).toNat t (w ∘ Fin.cast (by unfold offsetWindowLen; omega)) := by
  unfold spaProcessOffsetFilter
  exact dite_eq_right (not_le.mpr hk)

end InducedFilters

end Papers.arxiv_2501_10609
