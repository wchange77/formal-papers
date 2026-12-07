module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ngo Hoang Tu, Kyungchun Lee,
   "Ultra-Reliable and Low-Latency Short-Packet Communications for Multihop MIMO Relaying",
   arXiv:2112.10529 (v1), https://arxiv.org/abs/2112.10529. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Relations
public import TauCeti.Probability.Distributions.Sums

/-!
# Per-Hop Output SNR and Cumulative Distribution Functions for Multihop MIMO Relaying

Formalizes Section II of Ngo Hoang Tu and Kyungchun Lee,
*Ultra-Reliable and Low-Latency Short-Packet Communications for Multihop MIMO Relaying*
(`arXiv:2112.10529v1`, `Main.tex`, lines 116–188).

## Main declarations

* `Papers.arxiv_2112_10529.DiversityScheme`: transmit/receive diversity scheme selector
  (`tasMRC` for TAS/MRC and `tasSC` for TAS/SC).
* `Papers.arxiv_2112_10529.hopSnrTasMRC`, `Papers.arxiv_2112_10529.hopSnrTasSC`,
  `Papers.arxiv_2112_10529.hopSnr`: instantaneous per-hop output SNR expressions for TAS/MRC
  and TAS/SC.
* `Papers.arxiv_2112_10529.cdfTasMRC`, `Papers.arxiv_2112_10529.cdfTasSC`,
  `Papers.arxiv_2112_10529.hopCdf`: closed-form cumulative distribution functions under
  independent Rayleigh fading (Equations `\eqref{Eq:CDF_TAS/MRC}` and `\eqref{Eq:CDF_TAS/SC}`).
* `Papers.arxiv_2112_10529.cdf_map_hopSnrTasMRC` and
  `Papers.arxiv_2112_10529.cdf_map_hopSnrTasSC`: exact derivations of the per-hop output SNR
  CDFs from i.i.d. exponential link SNRs.
* `Papers.arxiv_2112_10529.cdfTasMRC_le_cdfTasSC`: stochastic dominance of TAS/MRC over TAS/SC
  for every antenna configuration and threshold `γ ≥ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2112_10529

/-- Diversity transmission/reception scheme employed at each hop of the MIMO relay network:
transmit antenna selection with maximum ratio combining (`tasMRC`) or with selection combining
(`tasSC`). -/
inductive DiversityScheme : Type
  | tasMRC
  | tasSC
  deriving DecidableEq, Repr

/-- Instantaneous per-hop output SNR under transmit antenna selection with maximum ratio
combining (TAS/MRC): `max_{i} ∑_{j} γ(i, j)`. -/
def hopSnrTasMRC {nT nR : ℕ} [NeZero nT] (γ : Fin nT → Fin nR → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ∑ j, γ i j

/-- Instantaneous per-hop output SNR under transmit antenna selection with selection
combining (TAS/SC): `max_{i, j} γ(i, j)`. -/
def hopSnrTasSC {nT nR : ℕ} [NeZero nT] [NeZero nR] (γ : Fin nT → Fin nR → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin nT × Fin nR => γ p.1 p.2

/-- Instantaneous per-hop output SNR for a diversity scheme `scheme`. -/
def hopSnr {nT nR : ℕ} [NeZero nT] [NeZero nR]
    (scheme : DiversityScheme) (γ : Fin nT → Fin nR → ℝ) : ℝ :=
  match scheme with
  | .tasMRC => hopSnrTasMRC γ
  | .tasSC => hopSnrTasSC γ

/-- For nonnegative branch SNRs, the TAS/SC output SNR never exceeds the TAS/MRC output SNR. -/
theorem hopSnrTasSC_le_hopSnrTasMRC {nT nR : ℕ} [NeZero nT] [NeZero nR]
    {γ : Fin nT → Fin nR → ℝ} (hγ : ∀ i j, 0 ≤ γ i j) :
    hopSnrTasSC γ ≤ hopSnrTasMRC γ := by
  refine Finset.sup'_le _ _ fun p _ => ?_
  have hsingle : γ p.1 p.2 ≤ ∑ j, γ p.1 j :=
    Finset.single_le_sum (fun j _ => hγ p.1 j) (Finset.mem_univ p.2)
  exact hsingle.trans (Finset.le_sup' (fun i => ∑ j, γ i j) (Finset.mem_univ p.1))

/-- Closed-form cumulative distribution function of the per-hop output SNR under TAS/MRC
in Rayleigh fading with average branch SNR `γBar` (Equation `\eqref{Eq:CDF_TAS/MRC}`). -/
def cdfTasMRC (nT nR : ℕ) (γBar γ : ℝ) : ℝ :=
  (1 - Real.exp (-γ / γBar) *
    ∑ n ∈ Finset.range nR, (γ / γBar) ^ n / (n.factorial : ℝ)) ^ nT

/-- Closed-form cumulative distribution function of the per-hop output SNR under TAS/SC
in Rayleigh fading with average branch SNR `γBar` (Equation `\eqref{Eq:CDF_TAS/SC}`). -/
def cdfTasSC (nT nR : ℕ) (γBar γ : ℝ) : ℝ :=
  (1 - Real.exp (-γ / γBar)) ^ (nT * nR)

/-- Definitional unfolding lemma for `cdfTasMRC`. -/
theorem cdfTasMRC_def (nT nR : ℕ) (γBar γ : ℝ) :
    cdfTasMRC nT nR γBar γ =
      (1 - Real.exp (-γ / γBar) *
        ∑ n ∈ Finset.range nR, (γ / γBar) ^ n / (n.factorial : ℝ)) ^ nT := rfl

/-- Definitional unfolding lemma for `cdfTasSC`. -/
theorem cdfTasSC_def (nT nR : ℕ) (γBar γ : ℝ) :
    cdfTasSC nT nR γBar γ = (1 - Real.exp (-γ / γBar)) ^ (nT * nR) := rfl

/-- Closed-form per-hop output SNR cumulative distribution function for `scheme`. -/
def hopCdf (scheme : DiversityScheme) (nT nR : ℕ) (γBar γ : ℝ) : ℝ :=
  match scheme with
  | .tasMRC => cdfTasMRC nT nR γBar γ
  | .tasSC => cdfTasSC nT nR γBar γ

/-- The closed-form TAS/MRC CDF is continuous in `γ`. -/
@[fun_prop]
theorem continuous_cdfTasMRC (nT nR : ℕ) (γBar : ℝ) :
    Continuous (cdfTasMRC nT nR γBar) := by
  unfold cdfTasMRC
  fun_prop

/-- The closed-form TAS/SC CDF is continuous in `γ`. -/
@[fun_prop]
theorem continuous_cdfTasSC (nT nR : ℕ) (γBar : ℝ) :
    Continuous (cdfTasSC nT nR γBar) := by
  unfold cdfTasSC
  fun_prop

/-- The closed-form per-hop CDF is continuous in `γ` for both diversity schemes. -/
@[fun_prop]
theorem continuous_hopCdf (scheme : DiversityScheme) (nT nR : ℕ) (γBar : ℝ) :
    Continuous (hopCdf scheme nT nR γBar) := by
  cases scheme
  · exact continuous_cdfTasMRC nT nR γBar
  · exact continuous_cdfTasSC nT nR γBar

/-- At `γ = 0`, `cdfTasMRC` equals `0` whenever `1 ≤ nT` and `1 ≤ nR`. -/
theorem cdfTasMRC_zero {nT nR : ℕ} (hnT : 1 ≤ nT) (hnR : 1 ≤ nR) (γBar : ℝ) :
    cdfTasMRC nT nR γBar 0 = 0 := by
  have hnR0 : nR ≠ 0 := by omega
  have hnT0 : nT ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnR0
  simp [cdfTasMRC, Finset.sum_range_succ', hnT0]

/-- At `γ = 0`, `cdfTasSC` equals `0` whenever `1 ≤ nT * nR`. -/
theorem cdfTasSC_zero {nT nR : ℕ} (h : 1 ≤ nT * nR) (γBar : ℝ) :
    cdfTasSC nT nR γBar 0 = 0 := by
  have h0 : nT * nR ≠ 0 := by omega
  simp [cdfTasSC, h0]

/-- `cdfTasSC` is symmetric under swapping `nT` and `nR`. -/
theorem cdfTasSC_swap (nT nR : ℕ) (γBar γ : ℝ) :
    cdfTasSC nT nR γBar γ = cdfTasSC nR nT γBar γ := by
  simp only [cdfTasSC, Nat.mul_comm]

/-- For a fixed transmit antenna `i`, the MRC combined SNR `∑ j, γ i j` has the Erlang
(Gamma) law `gammaMeasure nR γBar⁻¹` when the receive branch SNRs are i.i.d. exponential
with rate `γBar⁻¹`. -/
theorem hasLaw_mrcBranch_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nT nR : ℕ} [NeZero nR] {γ : Fin nT → Fin nR → Ω → ℝ} {γBar : ℝ}
    (hindep : iIndepFun (Function.uncurry γ) P) (hγBar : 0 < γBar)
    (hlaw : ∀ i j, HasLaw (γ i j) (expMeasure γBar⁻¹) P) (i : Fin nT) :
    HasLaw (fun ω => ∑ j : Fin nR, γ i j ω) (gammaMeasure nR γBar⁻¹) P := by
  have hrow : iIndepFun (fun j : Fin nR => γ i j) P :=
    hindep.precomp (g := fun j : Fin nR => (i, j)) (fun _ _ h => (Prod.mk.inj h).2)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_expMeasure hrow
    (inv_pos.mpr hγBar) (fun j => hlaw i j)
  simpa only [Fintype.card_fin] using hsum

/-- Mutual independence of the `nT` MRC branch sums `ω ↦ ∑ j, γ i j ω` across transmit
antennas `i : Fin nT`. -/
theorem iIndepFun_mrcBranches {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nT nR : ℕ} {γ : Fin nT → Fin nR → Ω → ℝ} {γBar : ℝ}
    (hindep : iIndepFun (Function.uncurry γ) P) (hγBar : 0 < γBar)
    (hmeas : ∀ i j, Measurable (γ i j))
    (hlaw : ∀ i j, HasLaw (γ i j) (expMeasure γBar⁻¹) P) :
    iIndepFun (fun (i : Fin nT) ω => ∑ j : Fin nR, γ i j ω) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μ0 : Measure ℝ := expMeasure γBar⁻¹
  have _ : IsProbabilityMeasure μ0 := isProbabilityMeasure_expMeasure (inv_pos.mpr hγBar)
  let πRow : Measure (Fin nR → ℝ) := Measure.pi (fun _ : Fin nR => μ0)
  let πMat : Measure (Fin nT → Fin nR → ℝ) := Measure.pi (fun _ : Fin nT => πRow)
  let uncurryFn : Ω → Fin nT × Fin nR → ℝ := fun ω p => γ p.1 p.2 ω
  have hpi : P.map uncurryFn = Measure.pi (fun _ : Fin nT × Fin nR => μ0) := by
    dsimp only [uncurryFn]
    rw [hindep.map_fun_eq_pi_map fun p : Fin nT × Fin nR => (hmeas p.1 p.2).aemeasurable]
    congr 1
    funext p
    exact (hlaw p.1 p.2).map_eq
  let curryMap : (Fin nT × Fin nR → ℝ) → (Fin nT → Fin nR → ℝ) := fun x i j => x (i, j)
  have hcurryMeas : Measurable curryMap :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i, j)
  let rectSet : Set (Set (Fin nR → ℝ)) :=
    {E | ∃ (t : Fin nR → Set ℝ), (∀ j, MeasurableSet (t j)) ∧ E = Set.univ.pi t}
  have hrectGen :
      MeasurableSpace.generateFrom rectSet = (inferInstance : MeasurableSpace (Fin nR → ℝ)) := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, ht, rfl⟩
      exact MeasurableSet.univ_pi ht
    · rw [MeasurableSpace.pi, iSup_le_iff]
      intro j
      refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
      intro s hs
      refine MeasurableSpace.GenerateMeasurable.basic _
        ⟨Function.update (fun _ => Set.univ) j s, ?_, ?_⟩
      · intro k
        by_cases hk : k = j
        · subst hk; simpa using hs
        · simp [hk]
      · ext x
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro hx k
          by_cases hk : k = j
          · subst hk; simpa using hx
          · simp [hk]
        · intro hx
          simpa using hx j
  have hrectPi : IsPiSystem rectSet := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _
    refine ⟨fun j => t₁ j ∩ t₂ j, fun j => (ht₁ j).inter (ht₂ j), ?_⟩
    ext x
    simp [forall_and]
  have hrectSpan : πRow.FiniteSpanningSetsIn rectSet :=
    { set := fun _ => Set.univ
      set_mem := fun _ => ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ, by simp⟩
      finite := fun _ => measure_lt_top πRow _
      spanning := iUnion_const Set.univ }
  have hcurPi : (Measure.pi (fun _ : Fin nT × Fin nR => μ0)).map curryMap = πMat := by
    refine (Measure.pi_eq_generateFrom (fun _ => hrectGen) (fun _ => hrectPi)
      (fun _ => hrectSpan) fun s hs => ?_).symm
    choose t ht hst using hs
    rw [Measure.map_apply hcurryMeas (MeasurableSet.univ_pi fun i => by
      rw [hst i]; exact MeasurableSet.univ_pi (ht i))]
    have hpre : curryMap ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun p : Fin nT × Fin nR => t p.1 p.2) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall,
        curryMap]
      constructor
      · intro hx i j
        have hxi := hx i
        rw [hst i, Set.mem_pi] at hxi
        exact hxi j trivial
      · intro hx i
        rw [hst i, Set.mem_pi]
        intro j _
        exact hx i j
    rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hst i, Measure.pi_pi]
  have hcurMeas : Measurable (fun ω (i : Fin nT) (j : Fin nR) => γ i j ω) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hmeas i j
  have hcur : P.map (fun ω (i : Fin nT) (j : Fin nR) => γ i j ω) = πMat := by
    have hcomp :
        (fun ω (i : Fin nT) (j : Fin nR) => γ i j ω) = curryMap ∘ uncurryFn := rfl
    rw [hcomp, ← Measure.map_map hcurryMeas
      (measurable_pi_iff.mpr fun p => hmeas p.1 p.2), hpi, hcurPi]
  have hrowSumMeas : Measurable (fun y : Fin nR → ℝ => ∑ j : Fin nR, y j) :=
    Finset.measurable_fun_sum Finset.univ fun j _ => measurable_pi_apply j
  have hsumLaw : ∀ i : Fin nT,
      P.map (fun ω => ∑ j : Fin nR, γ i j ω) =
        πRow.map (fun y : Fin nR → ℝ => ∑ j : Fin nR, y j) := by
    intro i
    have hcomp :
        (fun ω => ∑ j : Fin nR, γ i j ω) =
          ((fun y : Fin nR → ℝ => ∑ j : Fin nR, y j) ∘ (fun z : Fin nT → Fin nR → ℝ => z i)) ∘
            (fun ω (a : Fin nT) (b : Fin nR) => γ a b ω) := rfl
    rw [hcomp, ← Measure.map_map (hrowSumMeas.comp (measurable_pi_apply i)) hcurMeas,
      ← Measure.map_map hrowSumMeas (measurable_pi_apply i), hcur,
      (measurePreserving_eval (fun _ : Fin nT => πRow) i).map_eq]
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (Finset.measurable_fun_sum Finset.univ fun j _ => hmeas i j).aemeasurable)]
  let rowSumAll : (Fin nT → Fin nR → ℝ) → (Fin nT → ℝ) := fun z i => ∑ j : Fin nR, z i j
  have hrowSumAllMeas : Measurable rowSumAll :=
    measurable_pi_iff.mpr fun i => hrowSumMeas.comp (measurable_pi_apply i)
  have hcompAll :
      (fun ω (i : Fin nT) => ∑ j : Fin nR, γ i j ω) =
        rowSumAll ∘ (fun ω (a : Fin nT) (b : Fin nR) => γ a b ω) := rfl
  rw [hcompAll, ← Measure.map_map hrowSumAllMeas hcurMeas, hcur]
  dsimp only [rowSumAll]
  rw [Measure.pi_map_pi (fun _ => hrowSumMeas.aemeasurable)]
  congr 1
  funext i
  exact (hsumLaw i).symm

/-- Derivation of Equation `\eqref{Eq:CDF_TAS/MRC}`: when the `nT × nR` link SNRs are i.i.d.
exponential random variables with mean `γBar > 0`, the per-hop TAS/MRC output SNR has CDF
`cdfTasMRC nT nR γBar γ` for all `γ ≥ 0`. -/
theorem cdf_map_hopSnrTasMRC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nT nR : ℕ} [NeZero nT] [NeZero nR] {γ : Fin nT → Fin nR → Ω → ℝ} {γBar : ℝ}
    (hindep : iIndepFun (Function.uncurry γ) P) (hγBar : 0 < γBar)
    (hmeas : ∀ i j, Measurable (γ i j))
    (hlaw : ∀ i j, HasLaw (γ i j) (expMeasure γBar⁻¹) P) {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (fun ω => hopSnrTasMRC fun i j => γ i j ω)) x = cdfTasMRC nT nR γBar x := by
  have hnR0 : nR ≠ 0 := NeZero.ne nR
  have hpos : (0 : ℝ) < (nR : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnR0)
  have hinv : 0 < γBar⁻¹ := inv_pos.mpr hγBar
  have _ : IsProbabilityMeasure (gammaMeasure (nR : ℝ) γBar⁻¹) :=
    isProbabilityMeasure_gammaMeasure hpos hinv
  have hindepBranches := iIndepFun_mrcBranches hindep hγBar hmeas hlaw
  have hbranchLaw := hasLaw_mrcBranch_gammaMeasure hindep hγBar hlaw
  have hmax := TauCeti.Probability.cdf_max_iid hindepBranches hbranchLaw x
  change cdf (P.map (fun ω => hopSnrTasMRC fun i j => γ i j ω)) x = _ at hmax
  rw [hmax, Fintype.card_fin, TauCeti.Probability.cdf_gammaMeasure_eq hpos hinv x,
    TauCeti.regularizedGamma_natCast hnR0 (mul_nonneg hinv.le hx)]
  simp only [cdfTasMRC, inv_mul_eq_div, neg_div]

/-- Derivation of Equation `\eqref{Eq:CDF_TAS/SC}`: when the `nT × nR` link SNRs are i.i.d.
exponential random variables with mean `γBar > 0`, the per-hop TAS/SC output SNR has CDF
`cdfTasSC nT nR γBar γ` for all `γ ≥ 0`. -/
theorem cdf_map_hopSnrTasSC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nT nR : ℕ} [NeZero nT] [NeZero nR] {γ : Fin nT → Fin nR → Ω → ℝ} {γBar : ℝ}
    (hindep : iIndepFun (Function.uncurry γ) P) (hγBar : 0 < γBar)
    (hlaw : ∀ i j, HasLaw (γ i j) (expMeasure γBar⁻¹) P) {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (fun ω => hopSnrTasSC fun i j => γ i j ω)) x = cdfTasSC nT nR γBar x := by
  have hinv : 0 < γBar⁻¹ := inv_pos.mpr hγBar
  have _ : IsProbabilityMeasure (expMeasure γBar⁻¹) := isProbabilityMeasure_expMeasure hinv
  have hflatLaw : ∀ p : Fin nT × Fin nR, HasLaw (Function.uncurry γ p) (expMeasure γBar⁻¹) P :=
    fun p => hlaw p.1 p.2
  have hmax := TauCeti.Probability.cdf_max_iid hindep hflatLaw x
  change cdf (P.map (fun ω => hopSnrTasSC fun i j => γ i j ω)) x = _ at hmax
  rw [hmax, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    cdf_expMeasure_eq hinv x]
  simp only [hx, ↓reduceIte, cdfTasSC, inv_mul_eq_div, neg_div]

/-- Canonical product-measure realization of independent Rayleigh fading link SNRs with
positive average SNR `γBar > 0`. -/
theorem exists_rayleigh_channel_witness (nT nR : ℕ) {γBar : ℝ} (hγBar : 0 < γBar) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (γ : Fin nT → Fin nR → Ω → ℝ),
      (∀ i j, Measurable (γ i j)) ∧
        iIndepFun (Function.uncurry γ) P ∧
        ∀ i j, HasLaw (γ i j) (expMeasure γBar⁻¹) P := by
  have hinv : 0 < γBar⁻¹ := inv_pos.mpr hγBar
  have _ : IsProbabilityMeasure (expMeasure γBar⁻¹) := isProbabilityMeasure_expMeasure hinv
  refine ⟨Fin nT × Fin nR → ℝ, inferInstance,
    Measure.pi (fun _ : Fin nT × Fin nR => expMeasure γBar⁻¹),
    fun i j ω => ω (i, j), fun i j => measurable_pi_apply (i, j), ?_, ?_⟩
  · exact iIndepFun_pi (fun _ => aemeasurable_id)
  · intro i j
    exact (measurePreserving_eval (fun _ : Fin nT × Fin nR => expMeasure γBar⁻¹) (i, j)).hasLaw

/-- For every `nT ≥ 1`, `nR ≥ 1`, `γBar > 0`, and `γ ≥ 0`, `cdfTasMRC nT nR γBar γ` lies in
`[0, 1]`. -/
theorem cdfTasMRC_mem_Icc {nT nR : ℕ} (hnT : 1 ≤ nT) (hnR : 1 ≤ nR)
    {γBar γ : ℝ} (hγBar : 0 < γBar) (hγ : 0 ≤ γ) :
    cdfTasMRC nT nR γBar γ ∈ Set.Icc (0 : ℝ) 1 := by
  have _ : NeZero nT := ⟨by omega⟩
  have _ : NeZero nR := ⟨by omega⟩
  obtain ⟨Ω, _, P, linkSnr, hmeas, hindep, hlaw⟩ := exists_rayleigh_channel_witness nT nR hγBar
  rw [← cdf_map_hopSnrTasMRC hindep hγBar hmeas hlaw hγ]
  exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

/-- For every `nT`, `nR`, `γBar > 0`, and `γ ≥ 0`, `cdfTasSC nT nR γBar γ` lies in `[0, 1]`. -/
theorem cdfTasSC_mem_Icc (nT nR : ℕ) {γBar γ : ℝ} (hγBar : 0 < γBar) (hγ : 0 ≤ γ) :
    cdfTasSC nT nR γBar γ ∈ Set.Icc (0 : ℝ) 1 := by
  have hnonneg : 0 ≤ 1 - Real.exp (-γ / γBar) := by
    have hle : Real.exp (-γ / γBar) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div, Left.neg_nonpos_iff]
      exact div_nonneg hγ hγBar.le
    linarith
  have hle1 : 1 - Real.exp (-γ / γBar) ≤ 1 := by
    linarith [Real.exp_pos (-γ / γBar)]
  exact ⟨pow_nonneg hnonneg _, pow_le_one₀ hnonneg hle1⟩

/-- Stochastic dominance between TAS/MRC and TAS/SC: for every `nT ≥ 1`, `nR ≥ 1`, `γBar > 0`,
and `γ ≥ 0`, `cdfTasMRC nT nR γBar γ ≤ cdfTasSC nT nR γBar γ`. -/
theorem cdfTasMRC_le_cdfTasSC {nT nR : ℕ} (hnT : 1 ≤ nT) (hnR : 1 ≤ nR)
    {γBar γ : ℝ} (hγBar : 0 < γBar) (hγ : 0 ≤ γ) :
    cdfTasMRC nT nR γBar γ ≤ cdfTasSC nT nR γBar γ := by
  have _ : NeZero nT := ⟨by omega⟩
  have _ : NeZero nR := ⟨by omega⟩
  have hnR0 : nR ≠ 0 := by omega
  have hpos : (0 : ℝ) < (nR : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnR0)
  have hinv : 0 < γBar⁻¹ := inv_pos.mpr hγBar
  have _ : IsProbabilityMeasure (gammaMeasure (nR : ℝ) γBar⁻¹) :=
    isProbabilityMeasure_gammaMeasure hpos hinv
  have _ : IsProbabilityMeasure (expMeasure γBar⁻¹) := isProbabilityMeasure_expMeasure hinv
  have hmrcEq :
      cdfTasMRC nT nR γBar γ = (cdf (gammaMeasure (nR : ℝ) γBar⁻¹) γ) ^ nT := by
    rw [TauCeti.Probability.cdf_gammaMeasure_eq hpos hinv γ,
      TauCeti.regularizedGamma_natCast hnR0 (mul_nonneg hinv.le hγ)]
    simp only [cdfTasMRC, inv_mul_eq_div, neg_div]
  have hscEq :
      cdfTasSC nT nR γBar γ = ((cdf (expMeasure γBar⁻¹) γ) ^ nR) ^ nT := by
    rw [cdf_expMeasure_eq hinv γ]
    simp only [hγ, ↓reduceIte, cdfTasSC, inv_mul_eq_div, neg_div, ← pow_mul, Nat.mul_comm]
  rw [hmrcEq, hscEq]
  refine pow_le_pow_left₀ (cdf_nonneg _ _) ?_ nT
  let Ω := Fin nR → ℝ
  let P : Measure Ω := Measure.pi (fun _ : Fin nR => expMeasure γBar⁻¹)
  have hindep : iIndepFun (fun (j : Fin nR) (ω : Ω) => ω j) P :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hlaw : ∀ j : Fin nR, HasLaw (fun ω : Ω => ω j) (expMeasure γBar⁻¹) P := fun j =>
    (measurePreserving_eval (fun _ : Fin nR => expMeasure γBar⁻¹) j).hasLaw
  have hsumLaw : HasLaw (fun ω : Ω => ∑ j : Fin nR, ω j) (gammaMeasure (nR : ℝ) γBar⁻¹) P := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_expMeasure hindep hinv hlaw
  have hmaxLaw : cdf (P.map (fun ω : Ω => Finset.univ.sup' Finset.univ_nonempty fun j => ω j)) γ =
      (cdf (expMeasure γBar⁻¹) γ) ^ nR := by
    have hmax := TauCeti.Probability.cdf_max_iid hindep hlaw γ
    simpa only [Fintype.card_fin] using hmax
  rw [← hsumLaw.map_eq, ← hmaxLaw]
  have hsumMeas : Measurable (fun ω : Ω => ∑ j : Fin nR, ω j) :=
    Finset.measurable_fun_sum Finset.univ fun j _ => measurable_pi_apply j
  have hmaxMeas : Measurable (fun ω : Ω => Finset.univ.sup' Finset.univ_nonempty fun j => ω j) := by
    classical
    refine measurable_of_Iic fun c => ?_
    have hpre :
        ((fun ω : Ω => Finset.univ.sup' Finset.univ_nonempty fun j => ω j) ⁻¹' Set.Iic c) =
          ⋂ j : Fin nR, (fun ω : Ω => ω j) ⁻¹' Set.Iic c := by
      ext ω
      simp [Finset.sup'_le_iff]
    rw [hpre]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply j) measurableSet_Iic
  rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def,
    Measure.map_apply hsumMeas measurableSet_Iic,
    Measure.map_apply hmaxMeas measurableSet_Iic]
  refine ENNReal.toReal_mono (measure_ne_top P _) ?_
  have hae : ∀ᵐ ω ∂P, ∀ j : Fin nR, 0 ≤ ω j := by
    rw [ae_all_iff]
    intro j
    have h0 : (expMeasure γBar⁻¹) (Set.Iio 0) = 0 := by
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
      refine setLIntegral_eq_zero measurableSet_Iio fun y hy => ?_
      have hy' : ¬ (0 : ℝ) ≤ y := not_le.mpr hy
      simp [gammaPDF, gammaPDFReal, hy']
    rw [ae_iff, ← h0, ← (hlaw j).map_eq,
      Measure.map_apply (measurable_pi_apply j) measurableSet_Iio]
    congr 1
    ext ω
    simp
  refine measure_mono_ae ?_
  filter_upwards [hae] with ω hω
  intro hle
  refine Finset.sup'_le _ _ fun j _ => ?_
  exact (Finset.single_le_sum (fun k _ => hω k) (Finset.mem_univ j)).trans hle

end Papers.arxiv_2112_10529
