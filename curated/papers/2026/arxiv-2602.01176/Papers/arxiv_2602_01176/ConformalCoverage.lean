module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Yunus Laitinen Imanov, Rana Irem
   Turhan, Isgandar Jafarli, "When Does Cheap Physics Help? Gated Multi-Fidelity
   Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees",
   arXiv:2602.01176 (v1), https://arxiv.org/abs/2602.01176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.Symmetrization
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2602_01176.Defs

/-!
# Function-Level Split-Conformal Coverage for Multi-Fidelity Surrogates

Formalization of function-level split-conformal prediction (Section 5.1, Eq. (7), and
Theorem 5.1) from `arXiv:2602.01176` under standard Lean axioms, built directly on the canonical
split-conformal and exchangeability libraries in `PaperLib.Statistics.Conformal.Split` and
`PaperLib.Probability.Exchangeability.Symmetrization`.

## Main declarations

- `Papers.arxiv_2602_01176.mem_conformalBand_forall_iff`: equivalence between simultaneous
  containment of `uHF · mu` in `conformalBand m s s0 q · mu` over the evaluation grid `G` and
  the supremum normalized score bound `(fieldScore G hG uHF m s s0 mu : EReal) ≤ q`.
- `Papers.arxiv_2602_01176.measurable_fieldScore`,
  `Papers.arxiv_2602_01176.measurable_fieldScore_uncurry`: measurability and joint measurability
  of the grid-supremum normalized field score.
- `Papers.arxiv_2602_01176.thm_conformal_lower`,
  `Papers.arxiv_2602_01176.thm_conformal_upper`: conditional (fixed `m`, `s`) simultaneous
  grid-level lower (`≥ 1 - α`) and upper (`≤ 1 - α + 1 / (n + 1)`) coverage guarantees for
  exchangeable parameters.
- `Papers.arxiv_2602_01176.thm_conformal_lower_of_indep`,
  `Papers.arxiv_2602_01176.thm_conformal_upper_of_indep`: unconditional simultaneous coverage
  guarantees with random training data `D` independent of the exchangeable calibration/test
  parameters, via common-shock exchangeability.
- `Papers.arxiv_2602_01176.thm_conformal_lower_of_iid`,
  `Papers.arxiv_2602_01176.thm_conformal_upper_of_iid`,
  `Papers.arxiv_2602_01176.thm_conformal_lower_of_iid_indep`,
  `Papers.arxiv_2602_01176.thm_conformal_upper_of_iid_indep`: specializations to i.i.d.
  parameters drawn from a common distribution.
-/

public section

namespace Papers.arxiv_2602_01176

open MeasureTheory ProbabilityTheory Real

/-! ### 1. Simultaneous Band Equivalence and Score Measurability -/

section ScoreProperties

/-- The true field `uHF · mu` lies inside `conformalBand m s s0 q x mu` simultaneously for all
grid points `x ∈ G` if and only if its normalized supremum score `fieldScore G hG uHF m s s0 mu`
is at most `q`. -/
theorem mem_conformalBand_forall_iff {X M : Type*} (G : Finset X) (hG : G.Nonempty)
    (uHF m s : X → M → ℝ) (s0 : ℝ) (hs0 : 0 < s0) (mu : M) (hs : ∀ x, 0 ≤ s x mu)
    (q : EReal) :
    (∀ x ∈ G, uHF x mu ∈ conformalBand m s s0 q x mu) ↔
      ((fieldScore G hG uHF m s s0 mu : ℝ) : EReal) ≤ q := by
  cases q with
  | bot =>
    simp only [conformalBand_bot, Set.mem_empty_iff_false, le_bot_iff, EReal.coe_ne_bot,
      iff_false]
    push Not
    exact ⟨hG.choose, hG.choose_spec, trivial⟩
  | top =>
    simp [conformalBand_top]
  | coe r =>
    simp only [conformalBand_coe, Set.mem_Icc, EReal.coe_le_coe_iff, fieldScore_def,
      Finset.sup'_le_iff]
    refine forall₂_congr fun x _ ↦ ?_
    have hpos : 0 < s x mu + s0 := by linarith [hs x]
    rw [div_le_iff₀ hpos, abs_le]
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩

/-- Pointwise supremum over a finite nonempty index set preserves measurability of real-valued
functions. -/
private theorem measurable_finset_sup' {α X : Type*} [MeasurableSpace α]
    (G : Finset X) (hG : G.Nonempty) (f : X → α → ℝ)
    (hf : ∀ x ∈ G, Measurable (f x)) :
    Measurable fun a : α ↦ G.sup' hG fun x ↦ f x a := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    exact absurd hG Finset.not_nonempty_empty
  | @insert a F ha ih =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq :
          (fun y : α ↦ (insert a F).sup' (Finset.insert_nonempty a F) fun x ↦ f x y) =
            fun y : α ↦ f a y ⊔ (F.sup' hF fun x ↦ f x y) := by
        ext y
        exact Finset.sup'_insert hF _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a F)).sup
        (ih hF fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Measurability of the supremum normalized field score `fieldScore` over a finite nonempty
evaluation grid `G`. -/
theorem measurable_fieldScore {X M : Type*} [MeasurableSpace M]
    (G : Finset X) (hG : G.Nonempty) (uHF m s : X → M → ℝ) (s0 : ℝ)
    (huHF : ∀ x ∈ G, Measurable (uHF x)) (hm : ∀ x ∈ G, Measurable (m x))
    (hs : ∀ x ∈ G, Measurable (s x)) :
    Measurable (fieldScore G hG uHF m s s0) := by
  have heq : fieldScore G hG uHF m s s0 =
      fun mu : M ↦ G.sup' hG fun x ↦ |uHF x mu - m x mu| / (s x mu + s0) :=
    funext fun _ ↦ fieldScore_def G hG uHF m s s0 _
  rw [heq]
  exact measurable_finset_sup' G hG (fun x mu ↦ |uHF x mu - m x mu| / (s x mu + s0)) fun x hx ↦
    (((huHF x hx).sub (hm x hx)).norm).div ((hs x hx).add measurable_const)

/-- Joint measurability of the supremum normalized field score as a function of the parameter `mu`
and random training data `t`, when `m` and `s` are jointly measurable on `M × T`. -/
theorem measurable_fieldScore_uncurry {X M T : Type*} [MeasurableSpace M] [MeasurableSpace T]
    (G : Finset X) (hG : G.Nonempty) (uHF : X → M → ℝ) (m s : T → X → M → ℝ) (s0 : ℝ)
    (huHF : ∀ x ∈ G, Measurable (uHF x))
    (hm : ∀ x ∈ G, Measurable (Function.uncurry fun (mu : M) (t : T) ↦ m t x mu))
    (hs : ∀ x ∈ G, Measurable (Function.uncurry fun (mu : M) (t : T) ↦ s t x mu)) :
    Measurable (Function.uncurry fun (mu : M) (t : T) ↦
      fieldScore G hG uHF (m t) (s t) s0 mu) := by
  have heq :
      (Function.uncurry fun (mu : M) (t : T) ↦ fieldScore G hG uHF (m t) (s t) s0 mu) =
        fun p : M × T ↦ G.sup' hG fun x ↦ |uHF x p.1 - m p.2 x p.1| / (s p.2 x p.1 + s0) := by
    ext ⟨mu, t⟩
    exact fieldScore_def G hG uHF (m t) (s t) s0 mu
  rw [heq]
  exact measurable_finset_sup' G hG
    (fun x (p : M × T) ↦ |uHF x p.1 - m p.2 x p.1| / (s p.2 x p.1 + s0)) fun x hx ↦
    ((((huHF x hx).comp measurable_fst).sub (hm x hx)).norm).div
      ((hs x hx).add measurable_const)

end ScoreProperties

/-! ### 2. Conditional Simultaneous Coverage Bounds (Fixed Surrogate Mean and Spread) -/

section ConditionalCoverage

/-- Simultaneous field coverage lower bound for fixed surrogate mean `m` and spread `s`: for an
exchangeable `(n + 1)`-tuple of calibration and test parameters `mu`, the split-conformal
prediction band contains `uHF · (mu ω (Fin.last n))` simultaneously across all `x ∈ G` with
probability at least `1 - alpha`. -/
theorem thm_conformal_lower {Ω X M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (mu : Ω → Fin (n + 1) → M) (hmu : AEMeasurable mu P)
    (hexch : IsExchangeable mu P)
    (G : Finset X) (hG : G.Nonempty)
    (uHF m s : X → M → ℝ) (s0 : ℝ) (hs0 : 0 < s0)
    (hs_nonneg : ∀ x mu', 0 ≤ s x mu')
    (huHF : ∀ x ∈ G, Measurable (uHF x)) (hm : ∀ x ∈ G, Measurable (m x))
    (hs : ∀ x ∈ G, Measurable (s x))
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    1 - alpha ≤
      P.real {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand m s s0
            (conformalQuantile alpha
              (fun i : Fin n ↦ fieldScore G hG uHF m s s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} := by
  let score : M → ℝ := fieldScore G hG uHF m s s0
  have hscore : Measurable score := measurable_fieldScore G hG uHF m s s0 huHF hm hs
  let S : Ω → Fin (n + 1) → ℝ := fun ω i ↦ score (mu ω i)
  have hS_exch : IsExchangeable S P := hexch.comp_post hmu hscore
  have hS_meas : AEMeasurable S P :=
    (Measurable.of_eval fun i ↦ hscore.comp (measurable_pi_apply i)).comp_aemeasurable hmu
  have hevent :
      {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand m s s0
            (conformalQuantile alpha
              (fun i : Fin n ↦ fieldScore G hG uHF m s s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} =
        {ω | (S ω (Fin.last n) : EReal) ≤
          conformalQuantile alpha (fun i : Fin n ↦ S ω i.castSucc)} := by
    ext ω
    exact mem_conformalBand_forall_iff G hG uHF m s s0 hs0 (mu ω (Fin.last n))
      (fun x ↦ hs_nonneg x (mu ω (Fin.last n))) _
  rw [hevent]
  exact measureReal_le_conformalQuantile_of_isExchangeable hS_exch hS_meas halpha

/-- Simultaneous field coverage upper bound for fixed surrogate mean `m` and spread `s`: when the
function-level nonconformity scores are almost surely distinct and `alpha ≤ 1`, the simultaneous
coverage probability is at most `1 - alpha + 1 / (n + 1)`. -/
theorem thm_conformal_upper {Ω X M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (mu : Ω → Fin (n + 1) → M) (hmu : AEMeasurable mu P)
    (hexch : IsExchangeable mu P)
    (G : Finset X) (hG : G.Nonempty)
    (uHF m s : X → M → ℝ) (s0 : ℝ) (hs0 : 0 < s0)
    (hs_nonneg : ∀ x mu', 0 ≤ s x mu')
    (huHF : ∀ x ∈ G, Measurable (uHF x)) (hm : ∀ x ∈ G, Measurable (m x))
    (hs : ∀ x ∈ G, Measurable (s x))
    (hinj : ∀ᵐ ω ∂P,
      Function.Injective (fun i : Fin (n + 1) ↦ fieldScore G hG uHF m s s0 (mu ω i)))
    {alpha : ℝ} (halpha : alpha ≤ 1) :
    P.real {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand m s s0
            (conformalQuantile alpha
              (fun i : Fin n ↦ fieldScore G hG uHF m s s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} ≤
      1 - alpha + 1 / ((n : ℝ) + 1) := by
  let score : M → ℝ := fieldScore G hG uHF m s s0
  have hscore : Measurable score := measurable_fieldScore G hG uHF m s s0 huHF hm hs
  let S : Ω → Fin (n + 1) → ℝ := fun ω i ↦ score (mu ω i)
  have hS_exch : IsExchangeable S P := hexch.comp_post hmu hscore
  have hS_meas : AEMeasurable S P :=
    (Measurable.of_eval fun i ↦ hscore.comp (measurable_pi_apply i)).comp_aemeasurable hmu
  have hevent :
      {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand m s s0
            (conformalQuantile alpha
              (fun i : Fin n ↦ fieldScore G hG uHF m s s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} =
        {ω | (S ω (Fin.last n) : EReal) ≤
          conformalQuantile alpha (fun i : Fin n ↦ S ω i.castSucc)} := by
    ext ω
    exact mem_conformalBand_forall_iff G hG uHF m s s0 hs0 (mu ω (Fin.last n))
      (fun x ↦ hs_nonneg x (mu ω (Fin.last n))) _
  rw [hevent]
  have halpha' : alpha ≤ 1 + 1 / ((n : ℝ) + 1) := by
    have hnonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact measureReal_le_conformalQuantile_le_of_ae_injective hS_exch hS_meas hinj halpha'

end ConditionalCoverage

/-! ### 3. Unconditional Simultaneous Coverage with Independent Random Training Data -/

section UnconditionalCoverage

/-- Unconditional simultaneous field coverage lower bound: when `mu` is exchangeable and independent
of random training data `D` used to fit the surrogate mean `m (D ω)` and spread `s (D ω)`, the
split-conformal band covers `uHF · (mu ω (Fin.last n))` simultaneously across `x ∈ G` with
probability at least `1 - alpha`. -/
theorem thm_conformal_lower_of_indep {Ω X M T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (mu : Ω → Fin (n + 1) → M) (hmu : AEMeasurable mu P)
    (hexch : IsExchangeable mu P)
    (D : Ω → T) (hD : AEMeasurable D P) (hindep : IndepFun mu D P)
    (G : Finset X) (hG : G.Nonempty)
    (uHF : X → M → ℝ) (m s : T → X → M → ℝ) (s0 : ℝ) (hs0 : 0 < s0)
    (hs_nonneg : ∀ t x mu', 0 ≤ s t x mu')
    (huHF : ∀ x ∈ G, Measurable (uHF x))
    (hm : ∀ x ∈ G, Measurable (Function.uncurry fun (mu' : M) (t : T) ↦ m t x mu'))
    (hs : ∀ x ∈ G, Measurable (Function.uncurry fun (mu' : M) (t : T) ↦ s t x mu'))
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    1 - alpha ≤
      P.real {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand (m (D ω)) (s (D ω)) s0
            (conformalQuantile alpha
              (fun i : Fin n ↦
                fieldScore G hG uHF (m (D ω)) (s (D ω)) s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} := by
  let g : M → T → ℝ := fun mu' t ↦ fieldScore G hG uHF (m t) (s t) s0 mu'
  have hg : Measurable (Function.uncurry g) :=
    measurable_fieldScore_uncurry G hG uHF m s s0 huHF hm hs
  let S : Ω → Fin (n + 1) → ℝ := fun ω i ↦ g (mu ω i) (D ω)
  have hS_exch : IsExchangeable S P := hexch.commonShock hmu hD hindep hg
  have hS_meas : AEMeasurable S P :=
    (Measurable.of_eval fun i ↦
      hg.comp (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
        measurable_snd)).comp_aemeasurable (hmu.prodMk hD)
  have hevent :
      {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand (m (D ω)) (s (D ω)) s0
            (conformalQuantile alpha
              (fun i : Fin n ↦
                fieldScore G hG uHF (m (D ω)) (s (D ω)) s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} =
        {ω | (S ω (Fin.last n) : EReal) ≤
          conformalQuantile alpha (fun i : Fin n ↦ S ω i.castSucc)} := by
    ext ω
    exact mem_conformalBand_forall_iff G hG uHF (m (D ω)) (s (D ω)) s0 hs0
      (mu ω (Fin.last n)) (fun x ↦ hs_nonneg (D ω) x (mu ω (Fin.last n))) _
  rw [hevent]
  exact measureReal_le_conformalQuantile_of_isExchangeable hS_exch hS_meas halpha

/-- Unconditional simultaneous field coverage upper bound: when `mu` is exchangeable and independent
of random training data `D`, the fitted nonconformity scores are almost surely distinct, and
`alpha ≤ 1`, the simultaneous coverage probability is at most `1 - alpha + 1 / (n + 1)`. -/
theorem thm_conformal_upper_of_indep {Ω X M T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (mu : Ω → Fin (n + 1) → M) (hmu : AEMeasurable mu P)
    (hexch : IsExchangeable mu P)
    (D : Ω → T) (hD : AEMeasurable D P) (hindep : IndepFun mu D P)
    (G : Finset X) (hG : G.Nonempty)
    (uHF : X → M → ℝ) (m s : T → X → M → ℝ) (s0 : ℝ) (hs0 : 0 < s0)
    (hs_nonneg : ∀ t x mu', 0 ≤ s t x mu')
    (huHF : ∀ x ∈ G, Measurable (uHF x))
    (hm : ∀ x ∈ G, Measurable (Function.uncurry fun (mu' : M) (t : T) ↦ m t x mu'))
    (hs : ∀ x ∈ G, Measurable (Function.uncurry fun (mu' : M) (t : T) ↦ s t x mu'))
    (hinj : ∀ᵐ ω ∂P,
      Function.Injective
        (fun i : Fin (n + 1) ↦ fieldScore G hG uHF (m (D ω)) (s (D ω)) s0 (mu ω i)))
    {alpha : ℝ} (halpha : alpha ≤ 1) :
    P.real {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand (m (D ω)) (s (D ω)) s0
            (conformalQuantile alpha
              (fun i : Fin n ↦
                fieldScore G hG uHF (m (D ω)) (s (D ω)) s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} ≤
      1 - alpha + 1 / ((n : ℝ) + 1) := by
  let g : M → T → ℝ := fun mu' t ↦ fieldScore G hG uHF (m t) (s t) s0 mu'
  have hg : Measurable (Function.uncurry g) :=
    measurable_fieldScore_uncurry G hG uHF m s s0 huHF hm hs
  let S : Ω → Fin (n + 1) → ℝ := fun ω i ↦ g (mu ω i) (D ω)
  have hS_exch : IsExchangeable S P := hexch.commonShock hmu hD hindep hg
  have hS_meas : AEMeasurable S P :=
    (Measurable.of_eval fun i ↦
      hg.comp (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
        measurable_snd)).comp_aemeasurable (hmu.prodMk hD)
  have hevent :
      {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand (m (D ω)) (s (D ω)) s0
            (conformalQuantile alpha
              (fun i : Fin n ↦
                fieldScore G hG uHF (m (D ω)) (s (D ω)) s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} =
        {ω | (S ω (Fin.last n) : EReal) ≤
          conformalQuantile alpha (fun i : Fin n ↦ S ω i.castSucc)} := by
    ext ω
    exact mem_conformalBand_forall_iff G hG uHF (m (D ω)) (s (D ω)) s0 hs0
      (mu ω (Fin.last n)) (fun x ↦ hs_nonneg (D ω) x (mu ω (Fin.last n))) _
  rw [hevent]
  have halpha' : alpha ≤ 1 + 1 / ((n : ℝ) + 1) := by
    have hnonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact measureReal_le_conformalQuantile_le_of_ae_injective hS_exch hS_meas hinj halpha'

end UnconditionalCoverage

/-! ### 4. Specializations to i.i.d. Parameters -/

section IIDSpecialization

/-- Simultaneous field coverage lower bound for i.i.d. calibration and test parameters and fixed
surrogate mean `m` and spread `s`. -/
theorem thm_conformal_lower_of_iid {Ω X M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (mu : Ω → Fin (n + 1) → M)
    (hiid : iIndepFun (fun i ω ↦ mu ω i) P)
    (hident : ∀ i j : Fin (n + 1), IdentDistrib (fun ω ↦ mu ω i) (fun ω ↦ mu ω j) P P)
    (G : Finset X) (hG : G.Nonempty)
    (uHF m s : X → M → ℝ) (s0 : ℝ) (hs0 : 0 < s0)
    (hs_nonneg : ∀ x mu', 0 ≤ s x mu')
    (huHF : ∀ x ∈ G, Measurable (uHF x)) (hm : ∀ x ∈ G, Measurable (m x))
    (hs : ∀ x ∈ G, Measurable (s x))
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    1 - alpha ≤
      P.real {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand m s s0
            (conformalQuantile alpha
              (fun i : Fin n ↦ fieldScore G hG uHF m s s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} :=
  thm_conformal_lower mu (AEMeasurable.of_eval fun i ↦ (hident i i).aemeasurable_fst)
    (IsExchangeable.of_iIndepFun_of_identDistrib hiid hident)
    G hG uHF m s s0 hs0 hs_nonneg huHF hm hs halpha

/-- Simultaneous field coverage upper bound for i.i.d. calibration and test parameters and fixed
surrogate mean `m` and spread `s` when the nonconformity scores are almost surely distinct. -/
theorem thm_conformal_upper_of_iid {Ω X M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (mu : Ω → Fin (n + 1) → M)
    (hiid : iIndepFun (fun i ω ↦ mu ω i) P)
    (hident : ∀ i j : Fin (n + 1), IdentDistrib (fun ω ↦ mu ω i) (fun ω ↦ mu ω j) P P)
    (G : Finset X) (hG : G.Nonempty)
    (uHF m s : X → M → ℝ) (s0 : ℝ) (hs0 : 0 < s0)
    (hs_nonneg : ∀ x mu', 0 ≤ s x mu')
    (huHF : ∀ x ∈ G, Measurable (uHF x)) (hm : ∀ x ∈ G, Measurable (m x))
    (hs : ∀ x ∈ G, Measurable (s x))
    (hinj : ∀ᵐ ω ∂P,
      Function.Injective (fun i : Fin (n + 1) ↦ fieldScore G hG uHF m s s0 (mu ω i)))
    {alpha : ℝ} (halpha : alpha ≤ 1) :
    P.real {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand m s s0
            (conformalQuantile alpha
              (fun i : Fin n ↦ fieldScore G hG uHF m s s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} ≤
      1 - alpha + 1 / ((n : ℝ) + 1) :=
  thm_conformal_upper mu (AEMeasurable.of_eval fun i ↦ (hident i i).aemeasurable_fst)
    (IsExchangeable.of_iIndepFun_of_identDistrib hiid hident)
    G hG uHF m s s0 hs0 hs_nonneg huHF hm hs hinj halpha

/-- Unconditional simultaneous field coverage lower bound for i.i.d. calibration and test
parameters independent of random training data `D` used to fit `m` and `s`. -/
theorem thm_conformal_lower_of_iid_indep {Ω X M T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (mu : Ω → Fin (n + 1) → M)
    (hiid : iIndepFun (fun i ω ↦ mu ω i) P)
    (hident : ∀ i j : Fin (n + 1), IdentDistrib (fun ω ↦ mu ω i) (fun ω ↦ mu ω j) P P)
    (D : Ω → T) (hD : AEMeasurable D P) (hindep : IndepFun mu D P)
    (G : Finset X) (hG : G.Nonempty)
    (uHF : X → M → ℝ) (m s : T → X → M → ℝ) (s0 : ℝ) (hs0 : 0 < s0)
    (hs_nonneg : ∀ t x mu', 0 ≤ s t x mu')
    (huHF : ∀ x ∈ G, Measurable (uHF x))
    (hm : ∀ x ∈ G, Measurable (Function.uncurry fun (mu' : M) (t : T) ↦ m t x mu'))
    (hs : ∀ x ∈ G, Measurable (Function.uncurry fun (mu' : M) (t : T) ↦ s t x mu'))
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    1 - alpha ≤
      P.real {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand (m (D ω)) (s (D ω)) s0
            (conformalQuantile alpha
              (fun i : Fin n ↦
                fieldScore G hG uHF (m (D ω)) (s (D ω)) s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} :=
  thm_conformal_lower_of_indep mu
    (AEMeasurable.of_eval fun i ↦ (hident i i).aemeasurable_fst)
    (IsExchangeable.of_iIndepFun_of_identDistrib hiid hident)
    D hD hindep G hG uHF m s s0 hs0 hs_nonneg huHF hm hs halpha

/-- Unconditional simultaneous field coverage upper bound for i.i.d. calibration and test
parameters independent of random training data `D` when the fitted nonconformity scores are
almost surely distinct. -/
theorem thm_conformal_upper_of_iid_indep {Ω X M T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (mu : Ω → Fin (n + 1) → M)
    (hiid : iIndepFun (fun i ω ↦ mu ω i) P)
    (hident : ∀ i j : Fin (n + 1), IdentDistrib (fun ω ↦ mu ω i) (fun ω ↦ mu ω j) P P)
    (D : Ω → T) (hD : AEMeasurable D P) (hindep : IndepFun mu D P)
    (G : Finset X) (hG : G.Nonempty)
    (uHF : X → M → ℝ) (m s : T → X → M → ℝ) (s0 : ℝ) (hs0 : 0 < s0)
    (hs_nonneg : ∀ t x mu', 0 ≤ s t x mu')
    (huHF : ∀ x ∈ G, Measurable (uHF x))
    (hm : ∀ x ∈ G, Measurable (Function.uncurry fun (mu' : M) (t : T) ↦ m t x mu'))
    (hs : ∀ x ∈ G, Measurable (Function.uncurry fun (mu' : M) (t : T) ↦ s t x mu'))
    (hinj : ∀ᵐ ω ∂P,
      Function.Injective
        (fun i : Fin (n + 1) ↦ fieldScore G hG uHF (m (D ω)) (s (D ω)) s0 (mu ω i)))
    {alpha : ℝ} (halpha : alpha ≤ 1) :
    P.real {ω | ∀ x ∈ G,
        uHF x (mu ω (Fin.last n)) ∈
          conformalBand (m (D ω)) (s (D ω)) s0
            (conformalQuantile alpha
              (fun i : Fin n ↦
                fieldScore G hG uHF (m (D ω)) (s (D ω)) s0 (mu ω i.castSucc)))
            x (mu ω (Fin.last n))} ≤
      1 - alpha + 1 / ((n : ℝ) + 1) :=
  thm_conformal_upper_of_indep mu
    (AEMeasurable.of_eval fun i ↦ (hident i i).aemeasurable_fst)
    (IsExchangeable.of_iIndepFun_of_identDistrib hiid hident)
    D hD hindep G hG uHF m s s0 hs0 hs_nonneg huHF hm hs hinj halpha

end IIDSpecialization

end Papers.arxiv_2602_01176
