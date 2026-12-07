module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyi Zheng, Ying Jin, "Online Selective
   Conformal Prediction with Asymmetric Rules: A Permutation Test Approach", arXiv:2602.10018
   (v1), https://arxiv.org/abs/2602.10018v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Statistics.Resampling.PermutationTest
public import Papers.arxiv_2602_10018.Basic

/-!
# Monte Carlo Selective Permutation P-Values and Conditional Calibration

Defines the `+1`-adjusted Monte Carlo selective permutation $p$-values (`selMCPValue`,
`selMCRandPValue`) for `M` i.i.d. uniform draws from a finite group `G` and proves finite-sample
selection-conditional super-uniformity and randomized calibration under any
`ProbabilityTheory.IsGroupInvariantLaw G P`.

## Main declarations

- `Papers.arxiv_2602_10018.selMCRefCard`, `Papers.arxiv_2602_10018.selMCGeCount`
- `Papers.arxiv_2602_10018.selMCGtCount`, `Papers.arxiv_2602_10018.selMCEqCount`
- `Papers.arxiv_2602_10018.selMCPValue`, `Papers.arxiv_2602_10018.selMCRandPValue`
- `Papers.arxiv_2602_10018.measureReal_prod_selMCPValue_le`
- `Papers.arxiv_2602_10018.cond_measureReal_prod_selMCPValue_le`
- `Papers.arxiv_2602_10018.measureReal_prod_selMCRandPValue_eq`
- `Papers.arxiv_2602_10018.cond_measureReal_prod_selMCRandPValue_eq`

## Source correspondence

Supports Section 2.2 (`method.tex`) and Appendix B.1 (`appendix.tex`) of `arXiv:2602.10018v1`
for the Monte Carlo permutation reference set `\Pi_t^\star = \Pi_t^{(M)}` in Theorem
`\label{thm: general scc}`.

## Formalization Notes

None in this module; statement discrepancies in downstream sections are documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10018

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

section SelectiveMonteCarlo

variable {G 𝒳 : Type*} {M : ℕ} [Monoid G] [MulAction G 𝒳]

/-- Monte Carlo selective reference cardinality
`1 + #{m : Fin M | sel (gs m • x) = true}`. -/
noncomputable def selMCRefCard (sel : 𝒳 → Bool) (x : 𝒳) (gs : Fin M → G) : ℕ := by
  classical exact 1 + (Finset.univ.filter fun m : Fin M ↦ sel (gs m • x) = true).card

/-- Monte Carlo selective upper-tail count. -/
noncomputable def selMCGeCount (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳)
    (gs : Fin M → G) : ℕ := by
  classical
  exact (if V x ≤ V ((1 : G) • x) then 1 else 0) +
    (Finset.univ.filter fun m : Fin M ↦ sel (gs m • x) = true ∧ V x ≤ V (gs m • x)).card

/-- Monte Carlo selective strict upper-tail count. -/
noncomputable def selMCGtCount (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳)
    (gs : Fin M → G) : ℕ := by
  classical
  exact (Finset.univ.filter fun m : Fin M ↦ sel (gs m • x) = true ∧ V x < V (gs m • x)).card

/-- Monte Carlo selective tie count. -/
noncomputable def selMCEqCount (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳)
    (gs : Fin M → G) : ℕ := by
  classical
  exact 1 +
    (Finset.univ.filter fun m : Fin M ↦ sel (gs m • x) = true ∧ V (gs m • x) = V x).card

/-- Selective Monte Carlo permutation $p$-value `selMCGeCount / selMCRefCard`. -/
noncomputable def selMCPValue (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳)
    (gs : Fin M → G) : ℝ :=
  (selMCGeCount sel V x gs : ℝ) / (selMCRefCard sel x gs : ℝ)

/-- Randomized selective Monte Carlo permutation $p$-value
`(selMCGtCount + u * selMCEqCount) / selMCRefCard`. -/
noncomputable def selMCRandPValue (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳)
    (gs : Fin M → G) (u : ℝ) : ℝ :=
  ((selMCGtCount sel V x gs : ℝ) + u * (selMCEqCount sel V x gs : ℝ)) /
    (selMCRefCard sel x gs : ℝ)

/-- Definitional equation for `selMCRefCard`. -/
theorem selMCRefCard_def (sel : 𝒳 → Bool) (x : 𝒳) (gs : Fin M → G) :
    selMCRefCard sel x gs =
      1 + (by classical exact (Finset.univ.filter fun m : Fin M ↦ sel (gs m • x) = true).card) :=
  by rfl

/-- Definitional equation for `selMCGeCount`. -/
theorem selMCGeCount_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) (gs : Fin M → G) :
    selMCGeCount sel V x gs = (by classical
      exact (if V x ≤ V ((1 : G) • x) then 1 else 0) +
        (Finset.univ.filter fun m : Fin M ↦
          sel (gs m • x) = true ∧ V x ≤ V (gs m • x)).card) :=
  by rfl

/-- Definitional equation for `selMCGtCount`. -/
theorem selMCGtCount_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) (gs : Fin M → G) :
    selMCGtCount sel V x gs = (by classical
      exact (Finset.univ.filter fun m : Fin M ↦
        sel (gs m • x) = true ∧ V x < V (gs m • x)).card) := by
  rfl

/-- Definitional equation for `selMCEqCount`. -/
theorem selMCEqCount_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) (gs : Fin M → G) :
    selMCEqCount sel V x gs = (by classical
      exact 1 + (Finset.univ.filter fun m : Fin M ↦
        sel (gs m • x) = true ∧ V (gs m • x) = V x).card) := by
  rfl

/-- Definitional equation for `selMCPValue`. -/
theorem selMCPValue_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) (gs : Fin M → G) :
    selMCPValue sel V x gs = (selMCGeCount sel V x gs : ℝ) / (selMCRefCard sel x gs : ℝ) := by
  rfl

/-- Definitional equation for `selMCRandPValue`. -/
theorem selMCRandPValue_def (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳)
    (gs : Fin M → G) (u : ℝ) :
    selMCRandPValue sel V x gs u =
      ((selMCGtCount sel V x gs : ℝ) + u * (selMCEqCount sel V x gs : ℝ)) /
        (selMCRefCard sel x gs : ℝ) := by
  rfl

/-- Positivity of `selMCRefCard`. -/
theorem one_le_selMCRefCard (sel : 𝒳 → Bool) (x : 𝒳) (gs : Fin M → G) :
    1 ≤ selMCRefCard sel x gs := by
  rw [selMCRefCard_def]
  exact Nat.le_add_right 1 _

end SelectiveMonteCarlo

section SelectiveMonteCarloProofs

private def mcSwapMap {G : Type*} [Group G] {M : ℕ} (m₀ : Fin M) :
    (Fin M → G) ≃ (Fin M → G) where
  toFun g m := if m = m₀ then (g m₀)⁻¹ else g m * (g m₀)⁻¹
  invFun g m := if m = m₀ then (g m₀)⁻¹ else g m * (g m₀)⁻¹
  left_inv g := by
    ext m
    by_cases hm : m = m₀ <;> simp [hm, mul_assoc]
  right_inv g := by
    ext m
    by_cases hm : m = m₀ <;> simp [hm, mul_assoc]

private def mcOrbitSwap {G 𝒳 : Type*} [Group G] [MulAction G 𝒳] {M : ℕ} :
    Option (Fin M) → 𝒳 × (Fin M → G) → 𝒳 × (Fin M → G)
  | none, p => p
  | some m₀, p => (p.2 m₀ • p.1, mcSwapMap m₀ p.2)

private lemma mcOrbitSwap_act_eq {G 𝒳 : Type*} [Group G] [MulAction G 𝒳] {M : ℕ}
    (x : 𝒳) (gs : Fin M → G) (o j : Option (Fin M)) :
    optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1 =
      optPermAct gs (Equiv.swap none o j) • x := by
  rcases o with _ | m₀
  · simp [mcOrbitSwap]
  · rcases j with _ | m
    · simp [mcOrbitSwap]
    · by_cases hm : m = m₀
      · subst hm
        simp [mcOrbitSwap, mcSwapMap, inv_smul_smul]
      · simp [mcOrbitSwap, mcSwapMap, hm,
          Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none m)
            (Option.some_injective _ |>.ne hm),
          mul_smul, inv_smul_smul]

private lemma mcSwap_measurePreserving {G 𝒳 : Type*} [Group G] [Finite G] [Nonempty G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace 𝒳] [MulAction G 𝒳]
    [MeasurableConstSMul G 𝒳] {M : ℕ} {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) (o : Option (Fin M)) :
    (P.prod (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G))).map
        (mcOrbitSwap o) =
      P.prod (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G)) := by
  rcases o with _ | m₀
  · rw [show (mcOrbitSwap (G := G) (𝒳 := 𝒳) (M := M) none) = id from rfl, Measure.map_id]
  · have : Fintype G := Fintype.ofFinite G
    set Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G)
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    have : SMulInvariantMeasure G 𝒳 P := hP.smulInvariantMeasure
    have hψ : Measurable (mcOrbitSwap (𝒳 := 𝒳) (some m₀)) :=
      Measurable.prodMk
        (measurable_from_prod_countable_left fun g ↦ measurable_const_smul (g m₀))
        ((Measurable.of_discrete (f := mcSwapMap (G := G) m₀)).comp measurable_snd)
    ext s hs
    rw [Measure.map_apply hψ hs, Measure.prod_apply_symm (hψ hs), Measure.prod_apply_symm hs]
    have hmapQ : Q.map (mcSwapMap (G := G) m₀) = Q := by
      dsimp [Q]
      rw [pi_uniformOn_univ_eq M, (mcSwapMap (G := G) m₀).map_uniformOn_univ]
    conv_rhs => rw [← hmapQ]
    rw [lintegral_map (measurable_measure_prodMk_right hs) .of_discrete]
    refine lintegral_congr fun g ↦ ?_
    change P ((fun x : 𝒳 ↦ g m₀ • x) ⁻¹' ((fun x : 𝒳 ↦ (x, mcSwapMap m₀ g)) ⁻¹' s)) = _
    rw [measure_preimage_smul]

variable {G 𝒳 : Type*} {M : ℕ} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableConstSMul G 𝒳]

/-- Joint measurability of `(x, gs) ↦ selMCPValue sel V x gs`. -/
theorem measurable_selMCPValue [Countable G] {sel : 𝒳 → Bool} (hsel : Measurable sel)
    {V : 𝒳 → ℝ} (hV : Measurable V) :
    Measurable fun p : 𝒳 × (Fin M → G) ↦ selMCPValue sel V p.1 p.2 := by
  classical
  have href : Measurable fun p : 𝒳 × (Fin M → G) ↦ selMCRefCard sel p.1 p.2 := by
    have hfun : (fun p : 𝒳 × (Fin M → G) ↦ selMCRefCard sel p.1 p.2) = fun p ↦
        1 + ∑ m : Fin M, if sel (p.2 m • p.1) = true then (1 : ℕ) else 0 := by
      ext p; rw [selMCRefCard_def, Finset.card_filter]
    rw [hfun]
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hsel.comp (measurable_from_prod_countable_left fun g : Fin M → G ↦
      measurable_const_smul (g m))) (measurableSet_singleton true)
  have hge : Measurable fun p : 𝒳 × (Fin M → G) ↦ selMCGeCount sel V p.1 p.2 := by
    have hfun : (fun p : 𝒳 × (Fin M → G) ↦ selMCGeCount sel V p.1 p.2) = fun p ↦
        (if V p.1 ≤ V ((1 : G) • p.1) then 1 else 0) +
          ∑ m : Fin M,
            if sel (p.2 m • p.1) = true ∧ V p.1 ≤ V (p.2 m • p.1) then (1 : ℕ) else 0 := by
      ext p; rw [selMCGeCount_def, Finset.card_filter]
    rw [hfun]
    refine Measurable.add ?_ (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
    · exact Measurable.ite (measurableSet_le (hV.comp measurable_fst)
        (hV.comp ((measurable_const_smul (1 : G)).comp measurable_fst)))
        measurable_const measurable_const
    · refine Measurable.ite ?_ measurable_const measurable_const
      exact ((hsel.comp (measurable_from_prod_countable_left fun g : Fin M → G ↦
            measurable_const_smul (g m))) (measurableSet_singleton true)).inter
        (measurableSet_le (hV.comp measurable_fst)
          (measurable_from_prod_countable_left fun g : Fin M → G ↦
            hV.comp (measurable_const_smul (g m))))
  have hp : (fun p : 𝒳 × (Fin M → G) ↦ selMCPValue sel V p.1 p.2) =
      fun p ↦ (selMCGeCount sel V p.1 p.2 : ℝ) / (selMCRefCard sel p.1 p.2 : ℝ) := by
    ext p; rw [selMCPValue_def]
  rw [hp]
  exact ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hge).div
    ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp href)

/-- Joint measurability of `((x, gs), u) ↦ selMCRandPValue sel V x gs u`. -/
theorem measurable_selMCRandPValue [Countable G] {sel : 𝒳 → Bool} (hsel : Measurable sel)
    {V : 𝒳 → ℝ} (hV : Measurable V) :
    Measurable fun q : (𝒳 × (Fin M → G)) × ℝ ↦ selMCRandPValue sel V q.1.1 q.1.2 q.2 := by
  classical
  have href : Measurable fun p : 𝒳 × (Fin M → G) ↦ selMCRefCard sel p.1 p.2 := by
    have hfun : (fun p : 𝒳 × (Fin M → G) ↦ selMCRefCard sel p.1 p.2) = fun p ↦
        1 + ∑ m : Fin M, if sel (p.2 m • p.1) = true then (1 : ℕ) else 0 := by
      ext p; rw [selMCRefCard_def, Finset.card_filter]
    rw [hfun]
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hsel.comp (measurable_from_prod_countable_left fun g : Fin M → G ↦
      measurable_const_smul (g m))) (measurableSet_singleton true)
  have hgt : Measurable fun p : 𝒳 × (Fin M → G) ↦ selMCGtCount sel V p.1 p.2 := by
    have hfun : (fun p : 𝒳 × (Fin M → G) ↦ selMCGtCount sel V p.1 p.2) = fun p ↦
        ∑ m : Fin M,
          if sel (p.2 m • p.1) = true ∧ V p.1 < V (p.2 m • p.1) then (1 : ℕ) else 0 := by
      ext p; rw [selMCGtCount_def, Finset.card_filter]
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact ((hsel.comp (measurable_from_prod_countable_left fun g : Fin M → G ↦
          measurable_const_smul (g m))) (measurableSet_singleton true)).inter
        (measurableSet_lt (hV.comp measurable_fst)
          (measurable_from_prod_countable_left fun g : Fin M → G ↦
            hV.comp (measurable_const_smul (g m))))
  have heq : Measurable fun p : 𝒳 × (Fin M → G) ↦ selMCEqCount sel V p.1 p.2 := by
    have hfun : (fun p : 𝒳 × (Fin M → G) ↦ selMCEqCount sel V p.1 p.2) = fun p ↦
        1 + ∑ m : Fin M,
          if sel (p.2 m • p.1) = true ∧ V (p.2 m • p.1) = V p.1 then (1 : ℕ) else 0 := by
      ext p; rw [selMCEqCount_def, Finset.card_filter]
    rw [hfun]
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact ((hsel.comp (measurable_from_prod_countable_left fun g : Fin M → G ↦
          measurable_const_smul (g m))) (measurableSet_singleton true)).inter
        (measurableSet_eq_fun (measurable_from_prod_countable_left fun g : Fin M → G ↦
          hV.comp (measurable_const_smul (g m))) (hV.comp measurable_fst))
  have hp : (fun q : (𝒳 × (Fin M → G)) × ℝ ↦ selMCRandPValue sel V q.1.1 q.1.2 q.2) =
      fun q ↦ ((selMCGtCount sel V q.1.1 q.1.2 : ℝ) +
          q.2 * (selMCEqCount sel V q.1.1 q.1.2 : ℝ)) /
        (selMCRefCard sel q.1.1 q.1.2 : ℝ) := by
    ext q; rw [selMCRandPValue_def]
  rw [hp]
  exact (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
        (hgt.comp measurable_fst)).add
      (measurable_snd.mul ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
        (heq.comp measurable_fst)))).div
    ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (href.comp measurable_fst))

omit [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace 𝒳]
  [MeasurableConstSMul G 𝒳] in
private lemma selMCRefCard_swap_eq (sel : 𝒳 → Bool) (x : 𝒳) (gs : Fin M → G)
    {o : Option (Fin M)} (ho : sel (optPermAct gs o • x) = true) :
    selMCRefCard sel (mcOrbitSwap o (x, gs)).1 (mcOrbitSwap o (x, gs)).2 =
      (by classical
        exact (Finset.univ.filter fun j : Option (Fin M) ↦
          sel (optPermAct gs j • x) = true).card) := by
  classical
  rw [selMCRefCard_def]
  let R := Finset.univ.filter fun j : Option (Fin M) ↦ sel (optPermAct gs j • x) = true
  have h1 : 1 + (Finset.univ.filter fun m : Fin M ↦
      sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true).card =
      (Finset.univ.filter fun j : Option (Fin M) ↦
        sel (optPermAct (mcOrbitSwap o (x, gs)).2 j •
          (mcOrbitSwap o (x, gs)).1) = true).card := by
    have hm : Finset.univ.filter (fun j : Option (Fin M) ↦
        sel (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1) = true) =
        insert none ((Finset.univ.filter fun m : Fin M ↦
          sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true).map
            ⟨some, Option.some_injective _⟩) := by
      ext j
      rcases j with _ | m
      · simp [show sel ((mcOrbitSwap o (x, gs)).1) = true by
          rcases o with _ | m₀ <;> simpa [mcOrbitSwap] using ho]
      · simp
    rw [hm, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
  rw [h1]
  refine Finset.card_equiv (Equiv.swap none o) fun j ↦ ?_
  simp [mcOrbitSwap_act_eq]

omit [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace 𝒳]
  [MeasurableConstSMul G 𝒳] in
private lemma selMCPValue_swap_eq (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) (gs : Fin M → G)
    {o : Option (Fin M)} (ho : sel (optPermAct gs o • x) = true) :
    selMCPValue sel V (mcOrbitSwap o (x, gs)).1 (mcOrbitSwap o (x, gs)).2 =
      (by classical
        let R := Finset.univ.filter fun j : Option (Fin M) ↦ sel (optPermAct gs j • x) = true
        exact ((R.filter fun j ↦
          V (optPermAct gs o • x) ≤ V (optPermAct gs j • x)).card : ℝ) / (R.card : ℝ)) := by
  classical
  rw [selMCPValue_def, selMCRefCard_swap_eq sel x gs ho, selMCGeCount_def]
  have hfirst : (mcOrbitSwap o (x, gs)).1 = optPermAct gs o • x := by
    rcases o with _ | m₀ <;> simp [mcOrbitSwap]
  have hge :
      (if V (mcOrbitSwap o (x, gs)).1 ≤ V ((1 : G) • (mcOrbitSwap o (x, gs)).1) then 1 else 0) +
        (Finset.univ.filter fun m : Fin M ↦
          sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true ∧
          V (mcOrbitSwap o (x, gs)).1 ≤
            V ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1)).card =
      ((Finset.univ.filter fun j : Option (Fin M) ↦ sel (optPermAct gs j • x) = true).filter
        fun j ↦ V (optPermAct gs o • x) ≤ V (optPermAct gs j • x)).card := by
    have hnone : V (mcOrbitSwap o (x, gs)).1 ≤ V ((1 : G) • (mcOrbitSwap o (x, gs)).1) := by
      simp
    simp only [hnone, ↓reduceIte]
    rw [add_comm]
    have hm : Finset.univ.filter (fun j : Option (Fin M) ↦
        sel (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1) = true ∧
        V (optPermAct (mcOrbitSwap o (x, gs)).2 none • (mcOrbitSwap o (x, gs)).1) ≤
          V (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1)) =
        insert none ((Finset.univ.filter fun m : Fin M ↦
          sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true ∧
          V (mcOrbitSwap o (x, gs)).1 ≤
            V ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1)).map
            ⟨some, Option.some_injective _⟩) := by
      ext j
      rcases j with _ | m
      · simp [show sel ((mcOrbitSwap o (x, gs)).1) = true by
          rw [hfirst]; exact ho]
      · simp
    have hcard1 :
        (Finset.univ.filter fun m : Fin M ↦
          sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true ∧
          V (mcOrbitSwap o (x, gs)).1 ≤
            V ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1)).card + 1 =
        (Finset.univ.filter fun j : Option (Fin M) ↦
          sel (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1) = true ∧
          V (optPermAct (mcOrbitSwap o (x, gs)).2 none • (mcOrbitSwap o (x, gs)).1) ≤
            V (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1)).card := by
      rw [hm, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
    rw [hcard1]
    refine Finset.card_equiv (Equiv.swap none o) fun j ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mcOrbitSwap_act_eq, mcOrbitSwap_act_eq]
    simp [Equiv.swap_apply_left]
  rw [hge]

omit [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace 𝒳]
  [MeasurableConstSMul G 𝒳] in
private lemma selMCRandPValue_swap_eq (sel : 𝒳 → Bool) (V : 𝒳 → ℝ) (x : 𝒳) (gs : Fin M → G)
    (u : ℝ) {o : Option (Fin M)} (ho : sel (optPermAct gs o • x) = true) :
    selMCRandPValue sel V (mcOrbitSwap o (x, gs)).1 (mcOrbitSwap o (x, gs)).2 u =
      (by classical
        let R := Finset.univ.filter fun j : Option (Fin M) ↦ sel (optPermAct gs j • x) = true
        exact (((R.filter fun j ↦ V (optPermAct gs o • x) < V (optPermAct gs j • x)).card : ℝ) +
            u * ((R.filter fun j ↦
              V (optPermAct gs j • x) = V (optPermAct gs o • x)).card : ℝ)) / (R.card : ℝ)) := by
  classical
  rw [selMCRandPValue_def, selMCRefCard_swap_eq sel x gs ho, selMCGtCount_def, selMCEqCount_def]
  have hfirst : (mcOrbitSwap o (x, gs)).1 = optPermAct gs o • x := by
    rcases o with _ | m₀ <;> simp [mcOrbitSwap]
  have hgt :
      (Finset.univ.filter fun m : Fin M ↦
          sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true ∧
          V (mcOrbitSwap o (x, gs)).1 <
            V ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1)).card =
      ((Finset.univ.filter fun j : Option (Fin M) ↦ sel (optPermAct gs j • x) = true).filter
        fun j ↦ V (optPermAct gs o • x) < V (optPermAct gs j • x)).card := by
    have hm : Finset.univ.filter (fun j : Option (Fin M) ↦
        sel (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1) = true ∧
        V (optPermAct (mcOrbitSwap o (x, gs)).2 none • (mcOrbitSwap o (x, gs)).1) <
          V (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1)) =
        (Finset.univ.filter fun m : Fin M ↦
          sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true ∧
          V (mcOrbitSwap o (x, gs)).1 <
            V ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1)).map
            ⟨some, Option.some_injective _⟩ := by
      ext j
      rcases j with _ | m <;> simp
    rw [← Finset.card_map ⟨some, Option.some_injective _⟩, ← hm]
    refine Finset.card_equiv (Equiv.swap none o) fun j ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mcOrbitSwap_act_eq, mcOrbitSwap_act_eq]
    simp [Equiv.swap_apply_left]
  have heq :
      1 + (Finset.univ.filter fun m : Fin M ↦
          sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true ∧
          V ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) =
            V (mcOrbitSwap o (x, gs)).1).card =
      ((Finset.univ.filter fun j : Option (Fin M) ↦ sel (optPermAct gs j • x) = true).filter
        fun j ↦ V (optPermAct gs j • x) = V (optPermAct gs o • x)).card := by
    have hm : Finset.univ.filter (fun j : Option (Fin M) ↦
        sel (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1) = true ∧
        V (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1) =
          V (optPermAct (mcOrbitSwap o (x, gs)).2 none • (mcOrbitSwap o (x, gs)).1)) =
        insert none ((Finset.univ.filter fun m : Fin M ↦
          sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true ∧
          V ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) =
            V (mcOrbitSwap o (x, gs)).1).map ⟨some, Option.some_injective _⟩) := by
      ext j
      rcases j with _ | m
      · simp [show sel ((mcOrbitSwap o (x, gs)).1) = true by
          rw [hfirst]; exact ho]
      · simp
    have hcard1 :
        1 + (Finset.univ.filter fun m : Fin M ↦
          sel ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) = true ∧
          V ((mcOrbitSwap o (x, gs)).2 m • (mcOrbitSwap o (x, gs)).1) =
            V (mcOrbitSwap o (x, gs)).1).card =
        (Finset.univ.filter fun j : Option (Fin M) ↦
          sel (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1) = true ∧
          V (optPermAct (mcOrbitSwap o (x, gs)).2 j • (mcOrbitSwap o (x, gs)).1) =
            V (optPermAct (mcOrbitSwap o (x, gs)).2 none • (mcOrbitSwap o (x, gs)).1)).card := by
      rw [hm, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
    rw [hcard1]
    refine Finset.card_equiv (Equiv.swap none o) fun j ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mcOrbitSwap_act_eq, mcOrbitSwap_act_eq]
    simp [Equiv.swap_apply_left]
  rw [hgt, heq]

/-- **Monte Carlo selective permutation validity (joint probability form)**: for any finite number
of uniform draws `M : ℕ` from `G` under a `G`-invariant probability measure `P`,
`(P.prod Q).real {p | sel p.1 = true ∧ selMCPValue sel V p.1 p.2 ≤ α}
  ≤ α * P.real {x | sel x = true}`. -/
theorem measureReal_prod_selMCPValue_le [Finite G] [Nonempty G] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P) {sel : 𝒳 → Bool}
    (hsel : Measurable sel) {V : 𝒳 → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G))).real
        {p : 𝒳 × (Fin M → G) | sel p.1 = true ∧ selMCPValue sel V p.1 p.2 ≤ α} ≤
      α * P.real {x : 𝒳 | sel x = true} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G)
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure Q := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  let S_event : Set (𝒳 × (Fin M → G)) := {p | sel p.1 = true}
  let E_event : Set (𝒳 × (Fin M → G)) := {p | sel p.1 = true ∧ selMCPValue sel V p.1 p.2 ≤ α}
  have hS_meas : MeasurableSet S_event :=
    (hsel.comp measurable_fst) (measurableSet_singleton true)
  have hE_meas : MeasurableSet E_event :=
    hS_meas.inter (measurableSet_le (measurable_selMCPValue hsel hV) measurable_const)
  have hΦ_meas : ∀ o : Option (Fin M), Measurable (mcOrbitSwap (G := G) (𝒳 := 𝒳) o) := by
    rintro (_ | m₀)
    · exact measurable_id
    · exact Measurable.prodMk
        (measurable_from_prod_countable_left fun g ↦ measurable_const_smul (g m₀))
        ((Measurable.of_discrete (f := mcSwapMap m₀)).comp measurable_snd)
  have hΦ_pres : ∀ o : Option (Fin M), (P.prod Q).map (mcOrbitSwap o) = P.prod Q :=
    mcSwap_measurePreserving hP
  have hint_E : ∀ o : Option (Fin M),
      Integrable ((mcOrbitSwap o ⁻¹' E_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ)) (P.prod Q) :=
    fun o ↦ (integrable_const (1 : ℝ)).indicator (hE_meas.preimage (hΦ_meas o))
  have hint_S : ∀ o : Option (Fin M),
      Integrable ((mcOrbitSwap o ⁻¹' S_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ)) (P.prod Q) :=
    fun o ↦ (integrable_const (1 : ℝ)).indicator (hS_meas.preimage (hΦ_meas o))
  have hE_orb : ∀ o : Option (Fin M),
      (P.prod Q).real (mcOrbitSwap o ⁻¹' E_event) = (P.prod Q).real E_event := fun o ↦ by
    rw [Measure.real, ← Measure.map_apply (hΦ_meas o) hE_meas, hΦ_pres o, ← Measure.real]
  have hS_orb : ∀ o : Option (Fin M),
      (P.prod Q).real (mcOrbitSwap o ⁻¹' S_event) = (P.prod Q).real S_event := fun o ↦ by
    rw [Measure.real, ← Measure.map_apply (hΦ_meas o) hS_meas, hΦ_pres o, ← Measure.real]
  have hpt : ∀ p : 𝒳 × (Fin M → G),
      ∑ o : Option (Fin M), (mcOrbitSwap o ⁻¹' E_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) p ≤
        α * ∑ o : Option (Fin M),
          (mcOrbitSwap o ⁻¹' S_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) p := fun p ↦ by
    rcases p with ⟨x, gs⟩
    let R := Finset.univ.filter fun j : Option (Fin M) ↦ sel (optPermAct gs j • x) = true
    have hfirst : ∀ o : Option (Fin M), (mcOrbitSwap o (x, gs)).1 = optPermAct gs o • x := by
      rintro (_ | m₀) <;> simp [mcOrbitSwap]
    have hRHS : (∑ o : Option (Fin M),
        (mcOrbitSwap o ⁻¹' S_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) (x, gs)) =
        (R.card : ℝ) := by
      simp [S_event, Set.indicator_apply, R, hfirst]
    have hLHS : (∑ o : Option (Fin M),
        (mcOrbitSwap o ⁻¹' E_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) (x, gs)) =
        ((R.filter fun o ↦ ((R.filter fun j ↦
          V (optPermAct gs o • x) ≤ V (optPermAct gs j • x)).card : ℝ) ≤
            α * (R.card : ℝ)).card : ℝ) := by
      have hzero : ∀ o : Option (Fin M), ¬ sel (optPermAct gs o • x) = true →
          (mcOrbitSwap o ⁻¹' E_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) (x, gs) = 0 :=
        fun o hnot' ↦ by
          simp [E_event, hfirst, hnot']
      rw [← Finset.sum_filter_of_ne (p := fun o : Option (Fin M) ↦ sel (optPermAct gs o • x) = true)
        (fun o _ hne ↦ by by_contra hnot; exact hne (hzero o hnot))]
      simp only [Finset.sum_boole, Set.indicator_apply, Pi.one_apply, Set.mem_preimage, E_event,
        Set.mem_ofPred_eq]
      congr 2
      ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, hfirst]
      constructor
      · rintro ⟨ho, -, hmem⟩
        have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨o, by simpa [R]⟩)
        have hsw := selMCPValue_swap_eq sel V x gs ho
        rw [hfirst] at hsw
        rw [hsw, div_le_iff₀ hRpos] at hmem
        exact ⟨ho, hmem⟩
      · rintro ⟨ho, hmem⟩
        have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨o, by simpa [R]⟩)
        refine ⟨ho, ho, ?_⟩
        have hsw := selMCPValue_swap_eq sel V x gs ho
        rw [hfirst] at hsw
        rw [hsw, div_le_iff₀ hRpos]
        exact hmem
    rw [hLHS, hRHS]
    exact card_subset_self_rank_le R (fun j ↦ V (optPermAct gs j • x))
      (mul_nonneg hα (Nat.cast_nonneg _))
  have hLHS_int : ((M + 1 : ℕ) : ℝ) * (P.prod Q).real E_event =
      ∫ p, (∑ o : Option (Fin M),
        (mcOrbitSwap o ⁻¹' E_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) p) ∂(P.prod Q) := by
    rw [show ((M + 1 : ℕ) : ℝ) * (P.prod Q).real E_event =
          ∑ o : Option (Fin M), (P.prod Q).real (mcOrbitSwap o ⁻¹' E_event) by
        simp [hE_orb, Fintype.card_option],
      Finset.sum_congr rfl fun o _ ↦ (integral_indicator_one (hE_meas.preimage (hΦ_meas o))).symm,
      ← integral_finsetSum Finset.univ fun o _ ↦ hint_E o]
  have hS_eq : (P.prod Q).real S_event = P.real {x : 𝒳 | sel x = true} := by
    have hS_prod : S_event = {x : 𝒳 | sel x = true} ×ˢ Set.univ := by
      ext ⟨x, gs⟩
      simp [S_event]
    rw [hS_prod, Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]
  have hRHS_int : ((M + 1 : ℕ) : ℝ) * (α * P.real {x : 𝒳 | sel x = true}) =
      ∫ p, (α * ∑ o : Option (Fin M),
        (mcOrbitSwap o ⁻¹' S_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) p) ∂(P.prod Q) := by
    rw [← hS_eq, show ((M + 1 : ℕ) : ℝ) * (α * (P.prod Q).real S_event) =
          α * ∑ o : Option (Fin M), (P.prod Q).real (mcOrbitSwap o ⁻¹' S_event) by
        simp [hS_orb, Fintype.card_option]; ring,
      Finset.sum_congr rfl fun o _ ↦ (integral_indicator_one (hS_meas.preimage (hΦ_meas o))).symm,
      ← integral_finsetSum Finset.univ fun o _ ↦ hint_S o, ← integral_const_mul]
  have hint_mono := integral_mono (integrable_finsetSum Finset.univ fun o _ ↦ hint_E o)
    ((integrable_finsetSum Finset.univ fun o _ ↦ hint_S o).const_mul α) hpt
  rw [← hLHS_int, ← hRHS_int] at hint_mono
  exact le_of_mul_le_mul_left hint_mono (by positivity)

/-- **Conditional Monte Carlo selective permutation validity**:
whenever `P {x | sel x = true} ≠ 0`,
`((P.prod Q)[|{p | sel p.1 = true}]).real {p | selMCPValue sel V p.1 p.2 ≤ α} ≤ α`. -/
theorem cond_measureReal_prod_selMCPValue_le [Finite G] [Nonempty G] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P) {sel : 𝒳 → Bool}
    (hsel : Measurable sel) {V : 𝒳 → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α)
    (hpos : P {x : 𝒳 | sel x = true} ≠ 0) :
    ((P.prod (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G)))[|
        {p : 𝒳 × (Fin M → G) | sel p.1 = true}]).real
        {p : 𝒳 × (Fin M → G) | selMCPValue sel V p.1 p.2 ≤ α} ≤ α := by
  set Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G)
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure Q := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have hS_meas : MeasurableSet {p : 𝒳 × (Fin M → G) | sel p.1 = true} :=
    (hsel.comp measurable_fst) (measurableSet_singleton true)
  have hS_prod : {p : 𝒳 × (Fin M → G) | sel p.1 = true} = {x : 𝒳 | sel x = true} ×ˢ Set.univ := by
    ext ⟨x, gs⟩
    simp
  have hS_pos : 0 < (P.prod Q).real {p : 𝒳 × (Fin M → G) | sel p.1 = true} := by
    rw [hS_prod, Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]
    exact ENNReal.toReal_pos hpos (measure_ne_top P _)
  have hS_real : (P.prod Q).real {p : 𝒳 × (Fin M → G) | sel p.1 = true} =
      P.real {x : 𝒳 | sel x = true} := by
    rw [hS_prod, Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]
  rw [Measure.real_def, ProbabilityTheory.cond_apply hS_meas, ENNReal.toReal_mul,
    ENNReal.toReal_inv, Set.inter_comm, ← Measure.real_def, ← Measure.real_def, hS_real,
    inv_mul_le_iff₀ (hS_real ▸ hS_pos), mul_comm]
  simpa [Set.ofPred_and, Set.inter_comm] using
    measureReal_prod_selMCPValue_le hP hsel hV hα

/-- **Monte Carlo selective randomized permutation exact uniformity (joint probability form)**:
for `α ∈ [0, 1]`,
`((P.prod Q).prod (uniformMeasure 0 1)).real {q | sel q.1.1 = true ∧ selMCRandPValue ≤ α}
  = α * P.real {x | sel x = true}`. -/
theorem measureReal_prod_selMCRandPValue_eq [Finite G] [Nonempty G] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P) {sel : 𝒳 → Bool}
    (hsel : Measurable sel) {V : 𝒳 → ℝ} (hV : Measurable V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ((P.prod (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G))).prod
        (TauCeti.Probability.uniformMeasure 0 1)).real
        {q : (𝒳 × (Fin M → G)) × ℝ |
          sel q.1.1 = true ∧ selMCRandPValue sel V q.1.1 q.1.2 q.2 ≤ α} =
      α * P.real {x : 𝒳 | sel x = true} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G)
  let U := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure Q := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  let S_event : Set (𝒳 × (Fin M → G)) := {p | sel p.1 = true}
  let E_event : Set ((𝒳 × (Fin M → G)) × ℝ) :=
    {q | sel q.1.1 = true ∧ selMCRandPValue sel V q.1.1 q.1.2 q.2 ≤ α}
  have hS_meas : MeasurableSet S_event :=
    (hsel.comp measurable_fst) (measurableSet_singleton true)
  have hE_meas : MeasurableSet E_event :=
    ((hS_meas).preimage measurable_fst).inter
      (measurableSet_le (measurable_selMCRandPValue hsel hV) measurable_const)
  have hΦ_meas : ∀ o : Option (Fin M), Measurable (mcOrbitSwap (G := G) (𝒳 := 𝒳) o) := by
    rintro (_ | m₀)
    · exact measurable_id
    · exact Measurable.prodMk
        (measurable_from_prod_countable_left fun g ↦ measurable_const_smul (g m₀))
        ((Measurable.of_discrete (f := mcSwapMap m₀)).comp measurable_snd)
  have hΦ_pres : ∀ o : Option (Fin M), (P.prod Q).map (mcOrbitSwap o) = P.prod Q :=
    mcSwap_measurePreserving hP
  have hterm : ∀ o : Option (Fin M), ((P.prod Q).prod U).real E_event =
      ∫ p, U.real {u : ℝ | (mcOrbitSwap o p, u) ∈ E_event} ∂(P.prod Q) := fun o ↦ by
    have hm : Measurable (Prod.map (mcOrbitSwap (G := G) (𝒳 := 𝒳) o) (id : ℝ → ℝ)) :=
      (hΦ_meas o).prodMap measurable_id
    have hswap : ((P.prod Q).prod U).map (Prod.map (mcOrbitSwap o) id) = (P.prod Q).prod U := by
      rw [← Measure.map_prod_map (P.prod Q) U (hΦ_meas o) measurable_id, hΦ_pres o,
        Measure.map_id]
    rw [Measure.real, ← hswap, Measure.map_apply hm hE_meas,
      Measure.prod_apply (hE_meas.preimage hm),
      ← integral_toReal (measurable_measure_prodMk_left (hE_meas.preimage hm)).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top U _)]
    rfl
  have hint_E : ∀ o : Option (Fin M),
      Integrable (fun p ↦ U.real {u : ℝ | (mcOrbitSwap o p, u) ∈ E_event}) (P.prod Q) :=
    fun o ↦ by
      have hm : Measurable fun p ↦ U.real {u : ℝ | (mcOrbitSwap o p, u) ∈ E_event} :=
        (measurable_measure_prodMk_left
          (hE_meas.preimage ((hΦ_meas o).prodMap measurable_id))).ennreal_toReal
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hint_S : ∀ o : Option (Fin M),
      Integrable ((mcOrbitSwap o ⁻¹' S_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ)) (P.prod Q) :=
    fun o ↦ (integrable_const (1 : ℝ)).indicator (hS_meas.preimage (hΦ_meas o))
  have hS_orb : ∀ o : Option (Fin M),
      (P.prod Q).real (mcOrbitSwap o ⁻¹' S_event) = (P.prod Q).real S_event := fun o ↦ by
    rw [Measure.real, ← Measure.map_apply (hΦ_meas o) hS_meas, hΦ_pres o, ← Measure.real]
  have hpt : ∀ p : 𝒳 × (Fin M → G),
      ∑ o : Option (Fin M), U.real {u : ℝ | (mcOrbitSwap o p, u) ∈ E_event} =
        α * ∑ o : Option (Fin M),
          (mcOrbitSwap o ⁻¹' S_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) p := fun p ↦ by
    rcases p with ⟨x, gs⟩
    let R := Finset.univ.filter fun j : Option (Fin M) ↦ sel (optPermAct gs j • x) = true
    have hfirst : ∀ o : Option (Fin M), (mcOrbitSwap o (x, gs)).1 = optPermAct gs o • x := by
      rintro (_ | m₀) <;> simp [mcOrbitSwap]
    have hRHS : (∑ o : Option (Fin M),
        (mcOrbitSwap o ⁻¹' S_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) (x, gs)) =
        (R.card : ℝ) := by
      simp [S_event, Set.indicator_apply, R, hfirst]
    have hLHS : ∑ o : Option (Fin M), U.real {u : ℝ | (mcOrbitSwap o (x, gs), u) ∈ E_event} =
        ∑ o ∈ R, U.real {u : ℝ |
          ((R.filter fun j ↦ V (optPermAct gs o • x) < V (optPermAct gs j • x)).card : ℝ) +
          u * ((R.filter fun j ↦
            V (optPermAct gs j • x) = V (optPermAct gs o • x)).card : ℝ) ≤ α * (R.card : ℝ)} := by
      have hzero : ∀ o : Option (Fin M), ¬ sel (optPermAct gs o • x) = true →
          U.real {u : ℝ | (mcOrbitSwap o (x, gs), u) ∈ E_event} = 0 := fun o hnot' ↦ by
        have hempty : {u : ℝ | (mcOrbitSwap o (x, gs), u) ∈ E_event} = ∅ := by
          ext u
          simp [E_event, hfirst, hnot']
        simp [hempty]
      rw [← Finset.sum_filter_of_ne (p := fun o : Option (Fin M) ↦ sel (optPermAct gs o • x) = true)
        (fun o _ hne ↦ by by_contra hnot; exact hne (hzero o hnot))]
      refine Finset.sum_congr rfl fun o ho ↦ ?_
      have ho' : sel (optPermAct gs o • x) = true := (Finset.mem_filter.1 ho).2
      have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨o, ho⟩)
      congr 1
      ext u
      simp only [E_event, Set.mem_ofPred_eq, hfirst, ho', true_and]
      have hsw := selMCRandPValue_swap_eq sel V x gs u ho'
      rw [hfirst] at hsw
      rw [hsw, div_le_iff₀ hRpos]
    rw [hLHS, hRHS]
    exact sum_subset_uniformMeasure_rand_eq R (fun j ↦ V (optPermAct gs j • x)) hα0 hα1
  have hLHS_int : ((M + 1 : ℕ) : ℝ) * ((P.prod Q).prod U).real E_event =
      ∫ p, (∑ o : Option (Fin M),
        U.real {u : ℝ | (mcOrbitSwap o p, u) ∈ E_event}) ∂(P.prod Q) := by
    rw [show ((M + 1 : ℕ) : ℝ) * ((P.prod Q).prod U).real E_event =
          ∑ o : Option (Fin M),
            ∫ p, U.real {u : ℝ | (mcOrbitSwap o p, u) ∈ E_event} ∂(P.prod Q) by
        simp [← hterm, Fintype.card_option],
      ← integral_finsetSum Finset.univ fun o _ ↦ hint_E o]
  have hS_eq : (P.prod Q).real S_event = P.real {x : 𝒳 | sel x = true} := by
    have hS_prod : S_event = {x : 𝒳 | sel x = true} ×ˢ Set.univ := by
      ext ⟨x, gs⟩
      simp [S_event]
    rw [hS_prod, Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]
  have hRHS_int : ((M + 1 : ℕ) : ℝ) * (α * P.real {x : 𝒳 | sel x = true}) =
      ∫ p, (α * ∑ o : Option (Fin M),
        (mcOrbitSwap o ⁻¹' S_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) p) ∂(P.prod Q) := by
    rw [← hS_eq, show ((M + 1 : ℕ) : ℝ) * (α * (P.prod Q).real S_event) =
          α * ∑ o : Option (Fin M), (P.prod Q).real (mcOrbitSwap o ⁻¹' S_event) by
        simp [hS_orb, Fintype.card_option]; ring,
      Finset.sum_congr rfl fun o _ ↦ (integral_indicator_one (hS_meas.preimage (hΦ_meas o))).symm,
      ← integral_finsetSum Finset.univ fun o _ ↦ hint_S o, ← integral_const_mul]
  have hint_eq :
      (∫ p, (∑ o : Option (Fin M), U.real {u : ℝ | (mcOrbitSwap o p, u) ∈ E_event}) ∂(P.prod Q)) =
        ∫ p, (α * ∑ o : Option (Fin M),
          (mcOrbitSwap o ⁻¹' S_event).indicator (1 : 𝒳 × (Fin M → G) → ℝ) p) ∂(P.prod Q) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [← hLHS_int, ← hRHS_int] at hint_eq
  simpa [E_event, S_event, Q, U] using mul_left_cancel₀ (by positivity) hint_eq

/-- **Conditional Monte Carlo selective randomized permutation exact calibration**:
whenever `P {x | sel x = true} ≠ 0` and `α ∈ [0, 1]`,
`(((P.prod Q).prod (uniformMeasure 0 1))[|{q | sel q.1.1 = true}]).real
  {q | selMCRandPValue ≤ α} = α`. -/
theorem cond_measureReal_prod_selMCRandPValue_eq [Finite G] [Nonempty G] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P) {sel : 𝒳 → Bool}
    (hsel : Measurable sel) {V : 𝒳 → ℝ} (hV : Measurable V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hpos : P {x : 𝒳 | sel x = true} ≠ 0) :
    (((P.prod (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G))).prod
        (TauCeti.Probability.uniformMeasure 0 1))[|
        {q : (𝒳 × (Fin M → G)) × ℝ | sel q.1.1 = true}]).real
        {q : (𝒳 × (Fin M → G)) × ℝ | selMCRandPValue sel V q.1.1 q.1.2 q.2 ≤ α} = α := by
  set Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set G)
  let U := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure Q := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  let S : Set (𝒳 × (Fin M → G)) := {p | sel p.1 = true}
  let E : Set ((𝒳 × (Fin M → G)) × ℝ) := {q | selMCRandPValue sel V q.1.1 q.1.2 q.2 ≤ α}
  have hS_meas : MeasurableSet S := (hsel.comp measurable_fst) (measurableSet_singleton true)
  have hS_prod : S = {x : 𝒳 | sel x = true} ×ˢ Set.univ := by
    ext ⟨x, gs⟩
    simp [S]
  have hS_pos : 0 < (P.prod Q).real S := by
    rw [hS_prod, Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]
    exact ENNReal.toReal_pos hpos (measure_ne_top P _)
  have hS_real : (P.prod Q).real S = P.real {x : 𝒳 | sel x = true} := by
    rw [hS_prod, Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]
  have hprod : ((P.prod Q).prod U)[|{q : (𝒳 × (Fin M → G)) × ℝ | sel q.1.1 = true}] =
      ((P.prod Q)[|S]).prod U := by
    have hset_eq : {q : (𝒳 × (Fin M → G)) × ℝ | sel q.1.1 = true} = S ×ˢ Set.univ := by
      ext ⟨⟨x, gs⟩, u⟩
      simp [S]
    rw [hset_eq, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left,
      Measure.prod_prod, measure_univ, mul_one]
    conv_rhs => rw [← Measure.restrict_univ (μ := U)]
    rw [Measure.prod_restrict]
  have hcond_eq : ((P.prod Q)[|S]).prod U = ((P.prod Q).prod U)[|S ×ˢ Set.univ] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left,
      Measure.prod_prod, measure_univ, mul_one]
    conv_lhs => rw [← Measure.restrict_univ (μ := U)]
    rw [Measure.prod_restrict]
  rw [hprod, hcond_eq, Measure.real_def,
    ProbabilityTheory.cond_apply (hS_meas.prod MeasurableSet.univ), ENNReal.toReal_mul,
    ENNReal.toReal_inv, Set.inter_comm, Measure.prod_prod, measure_univ, mul_one,
    ← Measure.real_def, ← Measure.real_def, hS_real]
  have hinter : E ∩ (S ×ˢ Set.univ) =
      {q : (𝒳 × (Fin M → G)) × ℝ |
        sel q.1.1 = true ∧ selMCRandPValue sel V q.1.1 q.1.2 q.2 ≤ α} := by
    ext ⟨⟨x, gs⟩, u⟩
    simp [E, S, and_comm]
  rw [hinter, measureReal_prod_selMCRandPValue_eq hP hsel hV hα0 hα1, inv_mul_eq_div,
    mul_div_cancel_right₀ α (hS_real ▸ hS_pos).ne']

end SelectiveMonteCarloProofs

end Papers.arxiv_2602_10018
