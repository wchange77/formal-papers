module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Díaz-Infante Velasco, Yofre H.
   García Gómez, Jesús Adolfo Minjárez-Sosa, "Recursive Filtering and Stochastic Control under
   Finite Partition-Based Observations", arXiv:2608.13825 (v1), https://arxiv.org/abs/2608.13825.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13825.HistoryCorrespondence

/-!
# Ionescu–Tulcea Trajectory Disintegration and Law Correspondence

This module establishes the finite-dimensional prefix disintegration of the canonical POMDP
trajectory measure `pomdpTrajMeasure` and proves the exact trajectory-law correspondence between
`pomdpTrajMeasure` and the completely observable information-state MDP measure `infoMdpTrajMeasure`
under the measurable history mappings $\Gamma_t$ and $\Lambda_t$, formalized under standard Lean
axioms:

- Prefix characterization and one-step disintegration of `ProbabilityTheory.Kernel.trajMeasure`
  for `pomdpTrajMeasure` and `infoMdpTrajMeasure`.
- Stage-wise disintegration of `pomdpTrajMeasure` along observable histories, randomized control
  kernels, recursively filtered beliefs `obsBeliefKernel`, and one-step observation kernels
  `infoObsKernel`.
- Exact pushforward identity `(pomdpTrajMeasure ... π_o).map pomdpToInfoMdpTraj =
  infoMdpTrajMeasure ... (obsToInfoPolicyRaw π_o)` and reverse-policy trajectory invariance
  under `infoToObsPolicyRaw` and `obsToInfoPolicy`.

## Main declarations

* `Papers.arxiv_2608_13825.pomdpToInfoMdpTraj`,
  `Papers.arxiv_2608_13825.measurable_pomdpToInfoMdpTraj`: measurable map sending a POMDP sample
  path to its recursively filtered information-state MDP trajectory $t \mapsto (I_t, U_t)$.
* `Papers.arxiv_2608_13825.map_eval_zero_pomdpTrajMeasure`,
  `Papers.arxiv_2608_13825.map_frestrictLe_prod_succ_pomdpTrajMeasure`: stage-$0$ marginal and
  one-step prefix disintegration of `pomdpTrajMeasure`.
* `Papers.arxiv_2608_13825.obsBeliefKernel`,
  `Papers.arxiv_2608_13825.pomdpTrajMeasure_disintegration`: Markov belief kernel on observable
  histories and joint stage-$t$ disintegration of `pomdpTrajMeasure`.
* `Papers.arxiv_2608_13825.map_pomdpToInfoMdpTraj_eq_infoMdpTrajMeasure`,
  `Papers.arxiv_2608_13825.infoMdpTrajMeasure_obsToInfoPolicyRaw_infoToObsPolicyRaw`,
  `Papers.arxiv_2608_13825.infoMdpTrajMeasure_obsToInfoPolicy_eq`: bidirectional trajectory-law
  correspondence between the POMDP and the information-state MDP.

## Source correspondence

* Section 5.6 (, ,
  `arXiv:2608.13825v1`).
* Appendix B (, `arXiv:2608.13825v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Prefix characterization of Ionescu–Tulcea trajectory measures -/

private theorem measure_ext_of_frestrictLe_eq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure (ℕ → α)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, μ.map (Preorder.frestrictLe n) = ν.map (Preorder.frestrictLe n)) : μ = ν := by
  refine ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ α)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_) (by simp)
  obtain ⟨N, S, hS, rfl⟩ : ∃ N S, MeasurableSet S ∧ s = cylinder (Finset.Iic N) S := by
    simpa [measurableCylinders_nat] using hs
  change μ (Preorder.frestrictLe N ⁻¹' S) = ν (Preorder.frestrictLe N ⁻¹' S)
  rw [← Measure.map_apply (Preorder.measurable_frestrictLe N) hS, h N,
    Measure.map_apply (Preorder.measurable_frestrictLe N) hS]

private def frestrictLeSuccGlue {α : Type*} [MeasurableSpace α] (n : ℕ)
    (p : (Π _ : Finset.Iic n, α) × α) : Π _ : Finset.Iic (n + 1), α :=
  IicProdIoc (X := fun _ ↦ α) n (n + 1) (p.1, MeasurableEquiv.piSingleton (X := fun _ ↦ α) n p.2)

private theorem measurable_frestrictLeSuccGlue {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (frestrictLeSuccGlue (α := α) n) :=
  (measurable_IicProdIoc (X := fun _ ↦ α)).comp (measurable_fst.prodMk
    ((MeasurableEquiv.piSingleton (X := fun _ ↦ α) n).measurable.comp measurable_snd))

private theorem frestrictLeSuccGlue_comp {α : Type*} [MeasurableSpace α] (n : ℕ) (x : ℕ → α) :
    frestrictLeSuccGlue n (Preorder.frestrictLe n x, x (n + 1)) =
      Preorder.frestrictLe (n + 1) x := by
  funext ⟨i, hi⟩
  simp only [frestrictLeSuccGlue, IicProdIoc, Preorder.frestrictLe_apply]
  split_ifs with hle
  · rfl
  · have hi_eq : i = n + 1 :=
      le_antisymm (Finset.mem_Iic.mp hi) (Nat.succ_le_of_lt (not_le.mp hle))
    subst hi_eq; rfl

private theorem map_eval_zero_trajMeasure_const {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, α) α)
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map (fun x ↦ x 0) = μ₀ := by
  let e := MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ α
  have hf : (fun x : ℕ → α ↦ x 0) = e ∘ Preorder.frestrictLe 0 := rfl
  rw [hf, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0),
    Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map e.measurable e.symm.measurable]
  simp

private theorem map_frestrictLe_succ_trajMeasure_const {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, α) α) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map (Preorder.frestrictLe (n + 1)) =
      ((Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map (Preorder.frestrictLe n) ⊗ₘ κ n).map
        (frestrictLeSuccGlue n) := by
  rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ ↦ α),
    Measure.map_map (measurable_frestrictLeSuccGlue n)
      ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
  congr 1; funext x; exact (frestrictLeSuccGlue_comp n x).symm

/-- The stage-$0$ marginal of `pomdpTrajMeasure` equals `pomdpInitMeasure`. -/
theorem map_eval_zero_pomdpTrajMeasure {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (μ₀ : ProbabilityMeasure 𝒳)
    (π_o : ObsPolicy Part 𝒰) :
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map (fun ω ↦ ω 0) =
      pomdpInitMeasure Part ν_η ν_ε μ₀ π_o := by
  rw [pomdpTrajMeasure_def]
  exact map_eval_zero_trajMeasure_const _ _

/-- One-step prefix disintegration of `pomdpTrajMeasure` into its stage-$n$ prefix marginal
composed with `pomdpStepKernel`. -/
theorem map_frestrictLe_prod_succ_pomdpTrajMeasure {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (μ₀ : ProbabilityMeasure 𝒳)
    (π_o : ObsPolicy Part 𝒰) (n : ℕ) :
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) =
      (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map (Preorder.frestrictLe n) ⊗ₘ
        pomdpStepKernel Part G hG ν_η ν_ε π_o n := by
  rw [pomdpTrajMeasure_def]
  exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ 𝒳 × 𝒰 × E × V)
    (μ₀ := pomdpInitMeasure Part ν_η ν_ε μ₀ π_o)
    (κ := pomdpStepKernel Part G hG ν_η ν_ε π_o) (a := n)).symm

/-! ### Trajectory map from the POMDP sample space to the information-state MDP -/

/-- Canonical map sending a POMDP sample path to its recursively filtered information-state MDP
trajectory $t \mapsto (I_t(\omega), U_t(\omega))$. -/
noncomputable def pomdpToInfoMdpTraj {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (ω : PomdpSampleSpace 𝒳 𝒰 E V) (t : ℕ) :
    InfoSpace Part × 𝒰 :=
  (obsToInfoHistoryCurrent Part (stateKernel G hG ν_η ν_ε) Z μ₀ t
    (sampleObsHistory Part (pomdpState G) pomdpAction t ω), pomdpAction t ω)

@[simp]
theorem pomdpToInfoMdpTraj_apply {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (ω : PomdpSampleSpace 𝒳 𝒰 E V) (t : ℕ) :
    pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀ ω t =
      (obsToInfoHistoryCurrent Part (stateKernel G hG ν_η ν_ε) Z μ₀ t
        (sampleObsHistory Part (pomdpState G) pomdpAction t ω), pomdpAction t ω) := rfl

/-- `pomdpToInfoMdpTraj` is Borel measurable from `PomdpSampleSpace` to `InfoMdpSampleSpace`. -/
theorem measurable_pomdpToInfoMdpTraj {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) :
    Measurable (pomdpToInfoMdpTraj (𝒰 := 𝒰) Part G hG ν_η ν_ε Z μ₀) :=
  measurable_pi_iff.mpr fun t ↦
    ((measurable_obsToInfoHistoryCurrent Part (stateKernel G hG ν_η ν_ε) Z μ₀ t).comp
      (measurable_sampleObsHistory Part (measurable_pomdpState hG)
        measurable_pomdpAction t)).prodMk (measurable_pomdpAction t)

@[simp]
theorem sampleInfoMdpHistory_pomdpToInfoMdpTraj {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (ω : PomdpSampleSpace 𝒳 𝒰 E V) :
    sampleInfoMdpHistory Part t (pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀ ω) =
      obsToInfoHistory Part (stateKernel G hG ν_η ν_ε) Z μ₀ t
        (sampleObsHistory Part (pomdpState G) pomdpAction t ω) := by
  induction t with
  | zero => exact Prod.ext rfl (funext fun s ↦ Fin.elim0 s)
  | succ t ih =>
    have hobs : sampleObsHistory Part (pomdpState G) pomdpAction (t + 1) ω =
        obsHistoryAppend Part t
          ((sampleObsHistory Part (pomdpState G) pomdpAction t ω, pomdpAction t ω),
            NonemptyObsClass.ofPoint Part (pomdpState G (t + 1) ω)) := by
      refine Prod.ext rfl (funext fun i ↦ Fin.lastCases ?_ (fun s ↦ ?_) i)
      · simp [sampleObsHistory_apply, obsHistoryAppend_apply]
      · simp [sampleObsHistory_apply, obsHistoryAppend_apply]
    have hinfo : sampleInfoMdpHistory Part (t + 1)
          (pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀ ω) =
        infoHistoryAppend t
          ((sampleInfoMdpHistory Part t (pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀ ω),
            pomdpAction t ω),
            obsToInfoHistoryCurrent Part (stateKernel G hG ν_η ν_ε) Z μ₀ (t + 1)
              (sampleObsHistory Part (pomdpState G) pomdpAction (t + 1) ω)) := by
      refine Prod.ext rfl (funext fun i ↦ Fin.lastCases ?_ (fun s ↦ ?_) i)
      · simp only [infoHistoryAppend_apply, Fin.snoc_last]; rfl
      · simp only [infoHistoryAppend_apply, Fin.snoc_castSucc]; rfl
    rw [hinfo, ih, hobs, obsToInfoHistoryCurrent_obsHistoryAppend,
      obsToInfoHistory_obsHistoryAppend]

@[simp]
theorem infoMdpPrefixEquiv_frestrictLe_pomdpToInfoMdpTraj {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (ω : PomdpSampleSpace 𝒳 𝒰 E V) :
    infoMdpPrefixEquiv Part t
      (Preorder.frestrictLe t (pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀ ω)) =
      (obsToInfoHistory Part (stateKernel G hG ν_η ν_ε) Z μ₀ t
        (sampleObsHistory Part (pomdpState G) pomdpAction t ω), pomdpAction t ω) :=
  Prod.ext (sampleInfoMdpHistory_pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀ t ω) rfl

/-! ### Stage-wise disintegration and trajectory law equivalence -/

section TrajectoryDisintegration

variable {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E]
  [MeasurableSpace V] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)

private theorem map_prodAssoc_compProd_prod_const {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsSFiniteKernel κ] (ν : Measure γ) [SFinite ν] :
    (μ ⊗ₘ (κ ×ₖ Kernel.const α ν)).map MeasurableEquiv.prodAssoc.symm = (μ ⊗ₘ κ).prod ν := by
  rw [← Measure.compProd_const]
  ext S hS
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable hS,
    Measure.compProd_apply (MeasurableEquiv.prodAssoc.symm.measurable hS),
    Measure.compProd_apply hS, Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hS)]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.prod_apply, Kernel.const_apply,
    Measure.prod_apply (measurable_prodMk_left (MeasurableEquiv.prodAssoc.symm.measurable hS))]
  rfl

private theorem isProbMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩

private theorem map_swap_compProd_comap_fst {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (η : Kernel α γ) [IsMarkovKernel η] :
    ((μ ⊗ₘ κ) ⊗ₘ η.comap Prod.fst measurable_fst).map
        (fun q : (α × β) × γ ↦ ((q.1.1, q.2), q.1.2)) =
      (μ ⊗ₘ η) ⊗ₘ κ.comap Prod.fst measurable_fst := by
  let η' : Kernel (α × β) γ := η.comap Prod.fst measurable_fst
  let κ' : Kernel (α × γ) β := κ.comap Prod.fst measurable_fst
  let swap3 : (α × β) × γ → (α × γ) × β := fun q ↦ ((q.1.1, q.2), q.1.2)
  have hm_swap3 : Measurable swap3 :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have : IsProbabilityMeasure (((μ ⊗ₘ κ) ⊗ₘ η').map swap3) :=
    isProbMap _ hm_swap3
  refine Measure.ext_prod fun {AC} {B} hAC hB ↦ ?_
  rw [Measure.map_apply hm_swap3 (hAC.prod hB),
    Measure.compProd_apply (hm_swap3 (hAC.prod hB)),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hm_swap3 (hAC.prod hB))),
    Measure.compProd_apply_prod hAC hB, ← lintegral_indicator hAC,
    Measure.lintegral_compProd ((κ'.measurable_coe hB).indicator hAC)]
  refine lintegral_congr fun a ↦ ?_
  have h_lhs : (∫⁻ b : β, η' (a, b) (Prod.mk (a, b) ⁻¹' (swap3 ⁻¹' (AC ×ˢ B))) ∂κ a) =
      η a (Prod.mk a ⁻¹' AC) * κ a B := by
    have hcongr : ∀ b : β, η' (a, b) (Prod.mk (a, b) ⁻¹' (swap3 ⁻¹' (AC ×ˢ B))) =
        B.indicator (fun _ ↦ η a (Prod.mk a ⁻¹' AC)) b := fun b ↦ by
      by_cases hb : b ∈ B
      · have hpre : Prod.mk (a, b) ⁻¹' (swap3 ⁻¹' (AC ×ˢ B)) = Prod.mk a ⁻¹' AC := by
          ext c; simp [swap3, hb]
        rw [show η' (a, b) = η a from rfl, hpre, indicator_of_mem hb]
      · have hpre : Prod.mk (a, b) ⁻¹' (swap3 ⁻¹' (AC ×ˢ B)) = ∅ := by
          ext c; simp [swap3, hb]
        simp [hb, hpre]
    simp_rw [hcongr]
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
  have h_rhs : (∫⁻ c : γ, AC.indicator (fun ac : α × γ ↦ κ' ac B) (a, c) ∂η a) =
      κ a B * η a (Prod.mk a ⁻¹' AC) := by
    have hcongr : ∀ c : γ, AC.indicator (fun ac : α × γ ↦ κ' ac B) (a, c) =
        (Prod.mk a ⁻¹' AC).indicator (fun _ ↦ κ a B) c := fun c ↦ by
      by_cases hc : (a, c) ∈ AC <;> simp [κ', hc]
    simp_rw [hcongr]
    rw [lintegral_indicator (measurable_prodMk_left hAC), lintegral_const,
      Measure.restrict_apply_univ]
  exact h_lhs.trans ((mul_comm _ _).trans h_rhs.symm)

/-- Markov kernel mapping an observable history $h_o \in \mathsf{H}_t^{\mathrm{o}}$ to its
recursively filtered state belief $\pi_t \in \mathcal{P}(\mathcal{X})$. -/
noncomputable def obsBeliefKernel (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ) :
    Kernel (ObsHistorySpace Part 𝒰 t) 𝒳 :=
  ⟨fun h_o ↦ ((obsToInfoHistoryCurrent Part Q Z μ₀ t h_o).belief : Measure 𝒳),
    measurable_subtype_coe.comp
      (InfoSpace.measurable_belief.comp (measurable_obsToInfoHistoryCurrent Part Q Z μ₀ t))⟩

@[simp]
theorem obsBeliefKernel_apply (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (h_o : ObsHistorySpace Part 𝒰 t) :
    obsBeliefKernel Part Q Z μ₀ t h_o =
      ((obsToInfoHistoryCurrent Part Q Z μ₀ t h_o).belief : Measure 𝒳) := rfl

/-- `obsBeliefKernel` is a Markov probability kernel. -/
instance instIsMarkovKernelObsBeliefKernel (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ) :
    IsMarkovKernel (obsBeliefKernel Part Q Z μ₀ t) :=
  ⟨fun h_o ↦ (obsToInfoHistoryCurrent Part Q Z μ₀ t h_o).belief.prop⟩

private noncomputable def predObsBeliefMap (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (p : ObsHistorySpace Part 𝒰 t × 𝒰) : ProbabilityMeasure 𝒳 :=
  predictiveOp Q p.2 (obsToInfoHistoryCurrent Part Q Z μ₀ t p.1).belief

private theorem measurable_predObsBeliefMap (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ) :
    Measurable (predObsBeliefMap Part Q Z μ₀ t) :=
  let h1 : Measurable fun p : ObsHistorySpace Part 𝒰 t × 𝒰 ↦
      ((obsToInfoHistoryCurrent Part Q Z μ₀ t p.1).belief, p.2) :=
    ((InfoSpace.measurable_belief.comp
      (measurable_obsToInfoHistoryCurrent Part Q Z μ₀ t)).comp measurable_fst).prodMk
      measurable_snd
  fun _ hs ↦ h1 (measurable_predictiveOp Q hs)

private noncomputable def predObsBeliefKernel (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ) :
    Kernel (ObsHistorySpace Part 𝒰 t × 𝒰) 𝒳 :=
  ⟨fun p ↦ (predObsBeliefMap Part Q Z μ₀ t p : Measure 𝒳),
    measurable_subtype_coe.comp (measurable_predObsBeliefMap Part Q Z μ₀ t)⟩

@[simp]
private theorem predObsBeliefKernel_apply (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ)
    (p : ObsHistorySpace Part 𝒰 t × 𝒰) :
    predObsBeliefKernel Part Q Z μ₀ t p =
      (predictiveOp Q p.2 (obsToInfoHistoryCurrent Part Q Z μ₀ t p.1).belief : Measure 𝒳) := rfl

private instance instIsMarkovKernelPredObsBeliefKernel (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (t : ℕ) :
    IsMarkovKernel (predObsBeliefKernel Part Q Z μ₀ t) :=
  ⟨fun p ↦ (predObsBeliefMap Part Q Z μ₀ t p).prop⟩

private theorem map_ofPoint_predictiveOp_eq_infoObsKernel (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (I : InfoSpace Part) (u : 𝒰) :
    (predictiveOp Q u I.belief : Measure 𝒳).map (NonemptyObsClass.ofPoint Part) =
      infoObsKernel Part Q (I, u) := by
  ext S _
  rw [Measure.map_apply (measurable_nonemptyObsClass_ofPoint Part) MeasurableSet.of_discrete,
    infoObsKernel_apply]
  classical
  let J_S : Finset (NonemptyObsClass Part) := Finset.univ.filter (· ∈ S)
  have hpre : NonemptyObsClass.ofPoint Part ⁻¹' S = ⋃ k ∈ J_S, Part.obsClass k.1 := by
    ext x; simp only [mem_preimage, mem_iUnion, J_S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨NonemptyObsClass.ofPoint Part x, hx, Part.mem_obsClass_obsClassMap x⟩,
      fun ⟨k, hkS, hxk⟩ ↦ by rwa [show NonemptyObsClass.ofPoint Part x = k from
        NonemptyObsClass.ext (Part.obsClassMap_eq_iff.mpr hxk)]⟩
  rw [hpre, measure_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ Part.pairwiseDisjoint_obsClass fun h ↦ hne (NonemptyObsClass.ext h))
    (fun k _ ↦ Part.measurableSet_obsClass k.1),
    ← Finset.sum_subset (Finset.subset_univ J_S) (fun k _ hk ↦ by
      have hkS : k ∉ S := fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      simp [hkS])]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [indicator_of_mem (Finset.mem_filter.mp hk).2, Pi.one_apply, mul_one,
    ofReal_infoObsProb_eq_classProbENNReal, ← unnormClassOp_univ_eq, unnormClassOp_apply,
    Set.univ_inter]

private theorem pomdpTrajMeasure_disintegration_zero
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) :
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (fun ω ↦
          (((sampleObsHistory Part (pomdpState G) pomdpAction 0 ω, pomdpAction 0 ω),
            pomdpState G 0 ω), (pomdpEta 0 ω, pomdpEps 0 ω))) =
      ((((pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
          (sampleObsHistory Part (pomdpState G) pomdpAction 0)) ⊗ₘ π_o.kernel 0) ⊗ₘ
        (obsBeliefKernel Part (stateKernel G hG ν_η ν_ε) Z μ₀ 0).comap
          Prod.fst measurable_fst).prod (ν_η.prod ν_ε) := by
  let P := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let Q := stateKernel G hG ν_η ν_ε
  let H0 := sampleObsHistory Part (pomdpState G) pomdpAction 0
  have : IsProbabilityMeasure (P.map H0) :=
    isProbMap P (measurable_sampleObsHistory Part (measurable_pomdpState hG)
      measurable_pomdpAction 0)
  have h0 : P.map (fun ω ↦ ω 0) = pomdpInitMeasure Part ν_η ν_ε μ₀ π_o :=
    map_eval_zero_pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let e0 : NonemptyObsClass Part ≃ᵐ ObsHistorySpace Part 𝒰 0 :=
    { toFun := fun k ↦ (k, fun i ↦ Fin.elim0 i)
      invFun := Prod.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun h_o ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
      measurable_toFun := measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i)
      measurable_invFun := measurable_fst }
  have hH0 : P.map H0 = ((μ₀ : Measure 𝒳).map (NonemptyObsClass.ofPoint Part)).map e0 := by
    have hf0 : H0 = (e0 ∘ NonemptyObsClass.ofPoint Part ∘ Prod.fst) ∘ (fun ω ↦ ω 0) :=
      funext fun ω ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
    rw [hf0, ← Measure.map_map (e0.measurable.comp
      ((measurable_nonemptyObsClass_ofPoint Part).comp measurable_fst)) (measurable_pi_apply 0),
      h0, pomdpInitMeasure_def, ← Measure.map_map e0.measurable
        ((measurable_nonemptyObsClass_ofPoint Part).comp measurable_fst)]
    congr 1
    rw [← Measure.map_map (measurable_nonemptyObsClass_ofPoint Part) measurable_fst]
    exact congrArg (Measure.map _) (Measure.fst_compProd _ _)
  let κ₀ : Kernel 𝒳 𝒰 := (π_o.kernel 0).comap
    (fun x₀ ↦ (NonemptyObsClass.ofPoint Part x₀, fun s ↦ Fin.elim0 s))
    ((measurable_nonemptyObsClass_ofPoint Part).prodMk
      (measurable_pi_iff.mpr fun s ↦ Fin.elim0 s))
  let f0_fst : 𝒳 × 𝒰 → (ObsHistorySpace Part 𝒰 0 × 𝒰) × 𝒳 :=
    fun p ↦ ((e0 (NonemptyObsClass.ofPoint Part p.1), p.2), p.1)
  have hf0_fst_m : Measurable f0_fst :=
    ((e0.measurable.comp ((measurable_nonemptyObsClass_ofPoint Part).comp
      measurable_fst)).prodMk measurable_snd).prodMk measurable_fst
  let f0 : (𝒳 × 𝒰) × (E × V) → ((ObsHistorySpace Part 𝒰 0 × 𝒰) × 𝒳) × (E × V) :=
    Prod.map f0_fst id
  have hf0_m : Measurable f0 := hf0_fst_m.prodMap measurable_id
  have h0_assoc : (pomdpInitMeasure Part ν_η ν_ε μ₀ π_o).map
      MeasurableEquiv.prodAssoc.symm = ((μ₀ : Measure 𝒳) ⊗ₘ κ₀).prod (ν_η.prod ν_ε) := by
    rw [pomdpInitMeasure_def]
    exact map_prodAssoc_compProd_prod_const (μ₀ : Measure 𝒳) κ₀ (ν_η.prod ν_ε)
  have hpush0 := congrArg (Measure.map f0) h0_assoc
  have hlhs0 : ((pomdpInitMeasure Part ν_η ν_ε μ₀ π_o).map
      MeasurableEquiv.prodAssoc.symm).map f0 =
      P.map (fun ω ↦ (((H0 ω, pomdpAction 0 ω), pomdpState G 0 ω),
        (pomdpEta 0 ω, pomdpEps 0 ω))) := by
    rw [Measure.map_map hf0_m MeasurableEquiv.prodAssoc.symm.measurable, ← h0,
      Measure.map_map (hf0_m.comp MeasurableEquiv.prodAssoc.symm.measurable)
        (measurable_pi_apply 0)]
    congr 1; funext ω
    exact Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (funext fun i ↦ Fin.elim0 i)) rfl) rfl) rfl
  rw [hlhs0] at hpush0
  dsimp only [f0] at hpush0
  rw [← Measure.map_prod_map _ _ hf0_fst_m measurable_id, Measure.map_id] at hpush0
  rw [hpush0]; congr 1
  have : IsProbabilityMeasure ((μ₀ : Measure 𝒳).map (NonemptyObsClass.ofPoint Part)) :=
    isProbMap _ (measurable_nonemptyObsClass_ofPoint Part)
  have hinit_bel : initBeliefKernel Part Z μ₀ =
      (obsBeliefKernel Part Q Z μ₀ 0).comap e0 e0.measurable := by
    ext k C hC; simp [e0]
  have h1 := congrArg (Measure.map (Prod.map e0 id)) (compProd_initBeliefKernel_eq_map Part Z μ₀)
  have hm_pair0 : Measurable fun x : 𝒳 ↦ (NonemptyObsClass.ofPoint Part x, x) :=
    (measurable_nonemptyObsClass_ofPoint Part).prodMk measurable_id
  rw [hinit_bel, Measure.map_prodMap_compProd_comap _ _ e0.measurable, ← hH0,
    Measure.map_map (e0.measurable.prodMap measurable_id) hm_pair0] at h1
  let swap0 : (ObsHistorySpace Part 𝒰 0 × 𝒳) × 𝒰 → (ObsHistorySpace Part 𝒰 0 × 𝒰) × 𝒳 :=
    fun q ↦ ((q.1.1, q.2), q.1.2)
  have hm_swap0 : Measurable swap0 :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  rw [← map_swap_compProd_comap_fst (P.map H0) (obsBeliefKernel Part Q Z μ₀ 0) (π_o.kernel 0), h1]
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hf0_fst_m hS, Measure.compProd_apply (hf0_fst_m hS),
    Measure.map_apply hm_swap0 hS, Measure.compProd_apply (hm_swap0 hS),
    lintegral_map (Kernel.measurable_kernel_prodMk_left (hm_swap0 hS))
      ((e0.measurable.prodMap measurable_id).comp hm_pair0)]
  exact lintegral_congr fun _ ↦ rfl

private theorem pomdpTrajMeasure_nextHX_of_prev
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) (s : ℕ)
    (hprev : (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (fun ω ↦
          (((sampleObsHistory Part (pomdpState G) pomdpAction s ω, pomdpAction s ω),
            pomdpState G s ω), (pomdpEta s ω, pomdpEps s ω))) =
      ((((pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
          (sampleObsHistory Part (pomdpState G) pomdpAction s)) ⊗ₘ π_o.kernel s) ⊗ₘ
        (obsBeliefKernel Part (stateKernel G hG ν_η ν_ε) Z μ₀ s).comap
          Prod.fst measurable_fst).prod (ν_η.prod ν_ε)) :
    let P := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
    let Q := stateKernel G hG ν_η ν_ε
    let H := fun k ↦ sampleObsHistory Part (pomdpState G) pomdpAction k
    let κ_obs := (infoObsKernel Part Q).comap
      (fun p : ObsHistorySpace Part 𝒰 s × 𝒰 ↦ (obsToInfoHistoryCurrent Part Q Z μ₀ s p.1, p.2))
      (((measurable_obsToInfoHistoryCurrent Part Q Z μ₀ s).comp measurable_fst).prodMk
        measurable_snd)
    P.map (fun ω ↦ (H (s + 1) ω, pomdpState G (s + 1) ω)) =
      (((P.map (H s)) ⊗ₘ π_o.kernel s) ⊗ₘ κ_obs).map (obsHistoryAppend Part s) ⊗ₘ
        obsBeliefKernel Part Q Z μ₀ (s + 1) ∧
    P.map (H (s + 1)) =
      (((P.map (H s)) ⊗ₘ π_o.kernel s) ⊗ₘ κ_obs).map (obsHistoryAppend Part s) := by
  let P := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let Q := stateKernel G hG ν_η ν_ε
  let H := fun k ↦ sampleObsHistory Part (pomdpState G) pomdpAction k
  have : IsProbabilityMeasure (P.map (H s)) :=
    isProbMap P (measurable_sampleObsHistory Part (measurable_pomdpState hG)
      measurable_pomdpAction s)
  let μ_hu := (P.map (H s)) ⊗ₘ π_o.kernel s
  let μ_hux := μ_hu ⊗ₘ (obsBeliefKernel Part Q Z μ₀ s).comap Prod.fst measurable_fst
  let g_pred : ((ObsHistorySpace Part 𝒰 s × 𝒰) × 𝒳) × (E × V) →
      (ObsHistorySpace Part 𝒰 s × 𝒰) × 𝒳 :=
    fun q ↦ (q.1.1, G (q.1.2, q.1.1.2, q.2.1, q.2.2))
  have hg_pred : Measurable g_pred :=
    (measurable_fst.comp measurable_fst).prodMk
      (hG.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))
  let nextFromTuple : ((ObsHistorySpace Part 𝒰 s × 𝒰) × 𝒳) × (E × V) →
      ObsHistorySpace Part 𝒰 (s + 1) × 𝒳 := fun q ↦
    let x' := G (q.1.2, q.1.1.2, q.2.1, q.2.2)
    (obsHistoryAppend Part s (q.1.1, NonemptyObsClass.ofPoint Part x'), x')
  have hm_nextFromTuple : Measurable nextFromTuple := by
    have hm_x' : Measurable fun q : ((ObsHistorySpace Part 𝒰 s × 𝒰) × 𝒳) × (E × V) ↦
        G (q.1.2, q.1.1.2, q.2.1, q.2.2) :=
      hG.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
    exact ((measurable_obsHistoryAppend Part s).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_nonemptyObsClass_ofPoint Part).comp hm_x'))).prodMk hm_x'
  have hm_curr : Measurable fun ω : PomdpSampleSpace 𝒳 𝒰 E V ↦
      (((H s ω, pomdpAction s ω), pomdpState G s ω), (pomdpEta s ω, pomdpEps s ω)) :=
    (((measurable_sampleObsHistory Part (measurable_pomdpState hG)
      measurable_pomdpAction s).prodMk (measurable_pomdpAction s)).prodMk
      (measurable_pomdpState hG s)).prodMk
      ((measurable_pomdpEta s).prodMk (measurable_pomdpEps s))
  have hMapNextHX : P.map (fun ω ↦ (H (s + 1) ω, pomdpState G (s + 1) ω)) =
      (μ_hux.prod (ν_η.prod ν_ε)).map nextFromTuple := by
    have hcomp : (fun ω ↦ (H (s + 1) ω, pomdpState G (s + 1) ω)) =
        nextFromTuple ∘ fun ω ↦
          (((H s ω, pomdpAction s ω), pomdpState G s ω), (pomdpEta s ω, pomdpEps s ω)) := by
      funext ω
      refine Prod.ext (Prod.ext rfl (funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)) rfl
      · simp [H, sampleObsHistory_apply, nextFromTuple, obsHistoryAppend_apply, pomdpState_succ]
      · simp [H, sampleObsHistory_apply, nextFromTuple, obsHistoryAppend_apply]
    rw [hcomp, ← Measure.map_map hm_nextFromTuple hm_curr, hprev]
  have hPredStep : (μ_hux.prod (ν_η.prod ν_ε)).map g_pred =
      μ_hu ⊗ₘ predObsBeliefKernel Part Q Z μ₀ s := by
    have : IsProbabilityMeasure ((μ_hux.prod (ν_η.prod ν_ε)).map g_pred) :=
      isProbMap _ hg_pred
    refine Measure.ext_prod fun {AB} {C} hAB hC ↦ ?_
    dsimp only [μ_hux]
    rw [Measure.map_apply hg_pred (hAB.prod hC),
      Measure.prod_apply (hg_pred (hAB.prod hC)),
      Measure.compProd_apply_prod hAB hC, ← lintegral_indicator hAB,
      Measure.lintegral_compProd (measurable_measure_prodMk_left (hg_pred (hAB.prod hC)))]
    refine lintegral_congr fun hu ↦ ?_
    by_cases hhu : hu ∈ AB
    · have hpre : ∀ x : 𝒳,
          Prod.mk (hu, x) ⁻¹' (g_pred ⁻¹' (AB ×ˢ C)) =
            {ev : E × V | G (x, hu.2, ev.1, ev.2) ∈ C} := fun x ↦ by
        ext ev; simp [g_pred, hhu]
      simp_rw [hpre]
      rw [indicator_of_mem hhu, Kernel.comap_apply, obsBeliefKernel_apply,
        predObsBeliefKernel_apply, predictiveOp_toMeasure_apply Q hu.2 _ hC]
      refine lintegral_congr fun x ↦ ?_
      have hm_ev : Measurable fun ev : E × V ↦ G (x, hu.2, ev.1, ev.2) :=
        hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [stateKernel_apply_eq_map, Measure.map_apply hm_ev hC]; rfl
    · have hpre : ∀ x : 𝒳, Prod.mk (hu, x) ⁻¹' (g_pred ⁻¹' (AB ×ˢ C)) = ∅ := fun x ↦ by
        ext ev; simp [g_pred, hhu]
      simp [hhu, hpre]
  let κ_obs : Kernel (ObsHistorySpace Part 𝒰 s × 𝒰) (NonemptyObsClass Part) :=
    (infoObsKernel Part Q).comap
      (fun p ↦ (obsToInfoHistoryCurrent Part Q Z μ₀ s p.1, p.2))
      (((measurable_obsToInfoHistoryCurrent Part Q Z μ₀ s).comp measurable_fst).prodMk
        measurable_snd)
  have hNextHX : P.map (fun ω ↦ (H (s + 1) ω, pomdpState G (s + 1) ω)) =
      (μ_hu ⊗ₘ κ_obs).map (obsHistoryAppend Part s) ⊗ₘ
        obsBeliefKernel Part Q Z μ₀ (s + 1) := by
    let κ_upd_bel : Kernel ((ObsHistorySpace Part 𝒰 s × 𝒰) × NonemptyObsClass Part) 𝒳 :=
      (obsBeliefKernel Part Q Z μ₀ (s + 1)).comap (obsHistoryAppend Part s)
        (measurable_obsHistoryAppend Part s)
    have hm_pt : Measurable fun x' : 𝒳 ↦ (NonemptyObsClass.ofPoint Part x', x') :=
      (measurable_nonemptyObsClass_ofPoint Part).prodMk measurable_id
    have h1 : (μ_hu ⊗ₘ predObsBeliefKernel Part Q Z μ₀ s).map (Prod.map id
        (fun x' : 𝒳 ↦ (NonemptyObsClass.ofPoint Part x', x'))) =
        μ_hu ⊗ₘ (κ_obs ⊗ₖ κ_upd_bel) := by
      rw [← Measure.compProd_map hm_pt]
      refine Measure.compProd_congr (ae_of_all _ fun hu ↦ ?_)
      rw [Kernel.map_apply _ hm_pt, Kernel.compProd_apply_eq_compProd_sectR]
      have hobs_eq : κ_obs hu =
          (predictiveOp Q hu.2
            (obsToInfoHistoryCurrent Part Q Z μ₀ s hu.1).belief : Measure 𝒳).map
            (NonemptyObsClass.ofPoint Part) :=
        (map_ofPoint_predictiveOp_eq_infoObsKernel Part Q
          (obsToInfoHistoryCurrent Part Q Z μ₀ s hu.1) hu.2).symm
      have hsect_eq : Kernel.sectR κ_upd_bel hu =
          initBeliefKernel Part Z
            (predictiveOp Q hu.2 (obsToInfoHistoryCurrent Part Q Z μ₀ s hu.1).belief) := by
        ext k C hC
        have hbel : (infoUpdate Part Q Z (obsToInfoHistoryCurrent Part Q Z μ₀ s hu.1) hu.2
            k).belief =
            (initInfoState Part Z
              (predictiveOp Q hu.2 (obsToInfoHistoryCurrent Part Q Z μ₀ s hu.1).belief)
              k).belief := by
          classical
          by_cases h0 : (predictiveOp Q hu.2
              (obsToInfoHistoryCurrent Part Q Z μ₀ s hu.1).belief : Measure 𝒳)
              (Part.obsClass k.1) = 0
          · rw [infoUpdate_belief, filterUpdate_of_zero Part Q Z k.1 k.2
              ((classProb_eq_zero_iff Part Q _ hu.2 k.1).mpr h0),
              initInfoState_belief_of_eq_zero Part Z _ k h0]
          · rw [infoUpdate_belief, filterUpdate_of_ne_zero Part Q Z k.1 k.2 h0,
              initInfoState_belief_of_ne_zero Part Z _ k h0]
        rw [Kernel.sectR_apply]
        dsimp only [κ_upd_bel]
        rw [Kernel.comap_apply, obsBeliefKernel_apply,
          obsToInfoHistoryCurrent_obsHistoryAppend, hbel, initBeliefKernel_apply]
      rw [predObsBeliefKernel_apply, hobs_eq, hsect_eq, compProd_initBeliefKernel_eq_map]
    have hcomp_next : nextFromTuple =
        ((Prod.map (obsHistoryAppend Part s) id ∘ MeasurableEquiv.prodAssoc.symm) ∘
          Prod.map id (fun x' : 𝒳 ↦ (NonemptyObsClass.ofPoint Part x', x'))) ∘ g_pred := rfl
    rw [hMapNextHX, hcomp_next, ← Measure.map_map
      ((((measurable_obsHistoryAppend Part s).prodMap measurable_id).comp
        MeasurableEquiv.prodAssoc.symm.measurable).comp (measurable_id.prodMap hm_pt))
      hg_pred,
      hPredStep, ← Measure.map_map
        (((measurable_obsHistoryAppend Part s).prodMap measurable_id).comp
          MeasurableEquiv.prodAssoc.symm.measurable) (measurable_id.prodMap hm_pt),
      h1, ← Measure.map_map ((measurable_obsHistoryAppend Part s).prodMap measurable_id)
        MeasurableEquiv.prodAssoc.symm.measurable,
      Measure.compProd_assoc,
      Measure.map_prodMap_compProd_comap _ _ (measurable_obsHistoryAppend Part s)]
  have hNextH : P.map (H (s + 1)) = (μ_hu ⊗ₘ κ_obs).map (obsHistoryAppend Part s) := by
    have : IsProbabilityMeasure ((μ_hu ⊗ₘ κ_obs).map (obsHistoryAppend Part s)) :=
      isProbMap _ (measurable_obsHistoryAppend Part s)
    have hfst := congrArg Measure.fst hNextHX
    rw [Measure.fst_map_prodMk
      (measurable_sampleObsHistory Part (measurable_pomdpState hG) measurable_pomdpAction (s + 1))
      (measurable_pomdpState hG (s + 1)), Measure.fst_compProd] at hfst
    exact hfst
  exact ⟨hNextHX, hNextH⟩

private theorem pomdpTrajMeasure_disintegration_succ
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) (s : ℕ)
    (hNextHX : (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (fun ω ↦ (sampleObsHistory Part (pomdpState G) pomdpAction (s + 1) ω,
          pomdpState G (s + 1) ω)) =
      (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
          (sampleObsHistory Part (pomdpState G) pomdpAction (s + 1)) ⊗ₘ
        obsBeliefKernel Part (stateKernel G hG ν_η ν_ε) Z μ₀ (s + 1)) :
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (fun ω ↦
          (((sampleObsHistory Part (pomdpState G) pomdpAction (s + 1) ω,
            pomdpAction (s + 1) ω), pomdpState G (s + 1) ω),
            (pomdpEta (s + 1) ω, pomdpEps (s + 1) ω))) =
      ((((pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
          (sampleObsHistory Part (pomdpState G) pomdpAction (s + 1))) ⊗ₘ
          π_o.kernel (s + 1)) ⊗ₘ
        (obsBeliefKernel Part (stateKernel G hG ν_η ν_ε) Z μ₀ (s + 1)).comap
          Prod.fst measurable_fst).prod (ν_η.prod ν_ε) := by
  let P := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let Q := stateKernel G hG ν_η ν_ε
  let H_succ := sampleObsHistory Part (pomdpState G) pomdpAction (s + 1)
  have : IsProbabilityMeasure (P.map H_succ) :=
    isProbMap P (measurable_sampleObsHistory Part (measurable_pomdpState hG)
      measurable_pomdpAction (s + 1))
  have hstep_cp := map_frestrictLe_prod_succ_pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o s
  let wHX : (Π _ : Finset.Iic s, 𝒳 × 𝒰 × E × V) → ObsHistorySpace Part 𝒰 (s + 1) × 𝒳 :=
    fun w ↦ (pomdpNextObsHistory Part G s w, pomdpPrefixState G s (s + 1) le_rfl w)
  have hm_wHX : Measurable wHX :=
    (measurable_pomdpNextObsHistory Part hG s).prodMk
      (measurable_pomdpPrefixState hG s (s + 1) le_rfl)
  have hw_frestrict : wHX ∘ Preorder.frestrictLe s =
      fun ω ↦ (H_succ ω, pomdpState G (s + 1) ω) := by
    funext ω
    exact Prod.ext (pomdpNextObsHistory_frestrictLe Part G s ω)
      (pomdpPrefixState_frestrictLe G s (s + 1) le_rfl ω)
  let κ_from_hx : Kernel (ObsHistorySpace Part 𝒰 (s + 1) × 𝒳) (𝒳 × 𝒰 × E × V) :=
    Kernel.deterministic Prod.snd measurable_snd ×ₖ
      (((π_o.kernel (s + 1)).comap Prod.fst measurable_fst) ×ₖ Kernel.const _ (ν_η.prod ν_ε))
  have hstep_factor : pomdpStepKernel Part G hG ν_η ν_ε π_o s = κ_from_hx.comap wHX hm_wHX := by
    ext w A hA
    simp only [pomdpStepKernel_def, κ_from_hx, wHX, Kernel.comap_apply, Kernel.prod_apply]
    rfl
  have hstep_push := congrArg (Measure.map (Prod.map wHX id)) hstep_cp
  rw [Measure.map_map (hm_wHX.prodMap measurable_id)
      ((Preorder.measurable_frestrictLe s).prodMk (measurable_pi_apply (s + 1))),
    hstep_factor, Measure.map_prodMap_compProd_comap _ _ hm_wHX,
    Measure.map_map hm_wHX (Preorder.measurable_frestrictLe s), hw_frestrict] at hstep_push
  let proj_final : (ObsHistorySpace Part 𝒰 (s + 1) × 𝒳) × (𝒳 × 𝒰 × E × V) →
      ((ObsHistorySpace Part 𝒰 (s + 1) × 𝒰) × 𝒳) × (E × V) :=
    fun q ↦ (((q.1.1, q.2.2.1), q.1.2), q.2.2.2)
  have hm_final : Measurable proj_final :=
    (((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hfinal := congrArg (Measure.map proj_final) hstep_push
  rw [Measure.map_map hm_final
    ((hm_wHX.prodMap measurable_id).comp
      ((Preorder.measurable_frestrictLe s).prodMk (measurable_pi_apply (s + 1))))] at hfinal
  have hcomp_lhs : (proj_final ∘ Prod.map wHX id ∘
      fun ω : PomdpSampleSpace 𝒳 𝒰 E V ↦ (Preorder.frestrictLe s ω, ω (s + 1))) =
      fun ω ↦ (((H_succ ω, pomdpAction (s + 1) ω), pomdpState G (s + 1) ω),
        (pomdpEta (s + 1) ω, pomdpEps (s + 1) ω)) := by
    funext ω
    have hw1 : (wHX (Preorder.frestrictLe s ω)).1 = H_succ ω :=
      congrArg Prod.fst (congrFun hw_frestrict ω)
    have hw2 : (wHX (Preorder.frestrictLe s ω)).2 = pomdpState G (s + 1) ω :=
      congrArg Prod.snd (congrFun hw_frestrict ω)
    dsimp only [Function.comp_apply, proj_final, Prod.map_apply, id_eq]
    rw [hw1, hw2]; rfl
  rw [hcomp_lhs] at hfinal
  rw [hfinal, hNextHX]
  let μ_hx := P.map H_succ ⊗ₘ obsBeliefKernel Part Q Z μ₀ (s + 1)
  let swapMap : (ObsHistorySpace Part 𝒰 (s + 1) × 𝒳) × 𝒰 →
      (ObsHistorySpace Part 𝒰 (s + 1) × 𝒰) × 𝒳 :=
    fun p ↦ ((p.1.1, p.2), p.1.2)
  have hm_swapMap : Measurable swapMap :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have hproj_prod : (μ_hx ⊗ₘ κ_from_hx).map proj_final =
      ((μ_hx ⊗ₘ (π_o.kernel (s + 1)).comap Prod.fst measurable_fst).map swapMap).prod
        (ν_η.prod ν_ε) := by
    have : IsProbabilityMeasure ((μ_hx ⊗ₘ κ_from_hx).map proj_final) :=
      isProbMap _ hm_final
    have : IsProbabilityMeasure
        ((μ_hx ⊗ₘ (π_o.kernel (s + 1)).comap Prod.fst measurable_fst).map swapMap) :=
      isProbMap _ hm_swapMap
    refine Measure.ext_prod fun {AB} {EV} hAB hEV ↦ ?_
    rw [Measure.map_apply hm_final (hAB.prod hEV),
      Measure.compProd_apply (hm_final (hAB.prod hEV)),
      Measure.prod_prod, Measure.map_apply hm_swapMap hAB,
      Measure.compProd_apply (hm_swapMap hAB),
      ← lintegral_mul_const _ (Kernel.measurable_kernel_prodMk_left (hm_swapMap hAB))]
    refine lintegral_congr fun hx ↦ ?_
    have hpre : Prod.mk hx ⁻¹' (proj_final ⁻¹' (AB ×ˢ EV)) =
        Set.univ ×ˢ ((Prod.mk hx ⁻¹' (swapMap ⁻¹' AB)) ×ˢ EV) := by
      ext ⟨_, _, _, _⟩; simp [proj_final, swapMap]
    dsimp only [κ_from_hx]
    rw [hpre, Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul,
      Kernel.prod_apply, Measure.prod_prod, Kernel.comap_apply, Kernel.const_apply]
  rw [hproj_prod]; congr 1
  exact map_swap_compProd_comap_fst (P.map H_succ) (obsBeliefKernel Part Q Z μ₀ (s + 1))
    (π_o.kernel (s + 1))

/-- Stage-$t$ disintegration of `pomdpTrajMeasure` along observable histories, policy action
kernels, filtered belief kernels `obsBeliefKernel`, and observation kernels `infoObsKernel`. -/
theorem pomdpTrajMeasure_disintegration
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) (t : ℕ) :
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (fun ω ↦ (sampleObsHistory Part (pomdpState G) pomdpAction t ω, pomdpAction t ω)) =
      ((pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (sampleObsHistory Part (pomdpState G) pomdpAction t)) ⊗ₘ π_o.kernel t ∧
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (fun ω ↦ ((sampleObsHistory Part (pomdpState G) pomdpAction t ω, pomdpAction t ω),
          pomdpState G t ω)) =
      (((pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (sampleObsHistory Part (pomdpState G) pomdpAction t)) ⊗ₘ π_o.kernel t) ⊗ₘ
        (obsBeliefKernel Part (stateKernel G hG ν_η ν_ε) Z μ₀ t).comap Prod.fst measurable_fst ∧
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (sampleObsHistory Part (pomdpState G) pomdpAction (t + 1)) =
      ((((pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (sampleObsHistory Part (pomdpState G) pomdpAction t)) ⊗ₘ π_o.kernel t) ⊗ₘ
        (infoObsKernel Part (stateKernel G hG ν_η ν_ε)).comap
          (fun p ↦
            (obsToInfoHistoryCurrent Part (stateKernel G hG ν_η ν_ε) Z μ₀ t p.1, p.2))
          (((measurable_obsToInfoHistoryCurrent Part (stateKernel G hG ν_η ν_ε) Z μ₀ t).comp
            measurable_fst).prodMk measurable_snd)).map (obsHistoryAppend Part t) := by
  let P := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let Q := stateKernel G hG ν_η ν_ε
  let H := fun s ↦ sampleObsHistory Part (pomdpState G) pomdpAction s
  have hInd : ∀ s : ℕ,
      P.map (fun ω ↦ (((H s ω, pomdpAction s ω), pomdpState G s ω),
        (pomdpEta s ω, pomdpEps s ω))) =
      ((((P.map (H s)) ⊗ₘ π_o.kernel s) ⊗ₘ
        (obsBeliefKernel Part Q Z μ₀ s).comap Prod.fst measurable_fst)).prod (ν_η.prod ν_ε) := by
    intro s
    induction s with
    | zero => exact pomdpTrajMeasure_disintegration_zero Part G hG ν_η ν_ε Z μ₀ π_o
    | succ s ih =>
      obtain ⟨hNextHX, hNextH⟩ :=
        pomdpTrajMeasure_nextHX_of_prev Part G hG ν_η ν_ε Z μ₀ π_o s ih
      exact pomdpTrajMeasure_disintegration_succ Part G hG ν_η ν_ε Z μ₀ π_o s
        (hNextHX.trans (by rw [← hNextH]))
  have hcur := hInd t
  have hnext := (pomdpTrajMeasure_nextHX_of_prev Part G hG ν_η ν_ε Z μ₀ π_o t hcur).2
  have hm_H : Measurable (H t) :=
    measurable_sampleObsHistory Part (measurable_pomdpState hG) measurable_pomdpAction t
  have hm_Zhux : Measurable fun ω ↦ ((H t ω, pomdpAction t ω), pomdpState G t ω) :=
    (hm_H.prodMk (measurable_pomdpAction t)).prodMk (measurable_pomdpState hG t)
  have hHUX : P.map (fun ω ↦ ((H t ω, pomdpAction t ω), pomdpState G t ω)) =
      ((P.map (H t)) ⊗ₘ π_o.kernel t) ⊗ₘ
        (obsBeliefKernel Part Q Z μ₀ t).comap Prod.fst measurable_fst := by
    have hfst := congrArg Measure.fst hcur
    rw [Measure.fst_map_prodMk hm_Zhux ((measurable_pomdpEta t).prodMk (measurable_pomdpEps t)),
      Measure.fst_prod] at hfst
    exact hfst
  have hHU : P.map (fun ω ↦ (H t ω, pomdpAction t ω)) = (P.map (H t)) ⊗ₘ π_o.kernel t := by
    have hfst := congrArg Measure.fst hHUX
    rw [Measure.fst_map_prodMk (hm_H.prodMk (measurable_pomdpAction t))
      (measurable_pomdpState hG t), Measure.fst_compProd] at hfst
    exact hfst
  exact ⟨hHU, hHUX, hnext⟩

private theorem map_infoMdpPrefixEquiv_frestrictLe_succ
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) (t : ℕ) :
    (infoMdpTrajMeasure Part Q Z μ₀ γ).map
        (infoMdpPrefixEquiv Part (t + 1) ∘ Preorder.frestrictLe (t + 1)) =
      (((infoMdpTrajMeasure Part Q Z μ₀ γ).map
          (infoMdpPrefixEquiv Part t ∘ Preorder.frestrictLe t) ⊗ₘ
        (infoKernel Part Q Z).comap
          (fun hu : InfoHistorySpace Part 𝒰 t × 𝒰 ↦ (infoHistoryCurrent hu.1, hu.2))
          (((measurable_infoHistoryCurrent Part t).comp measurable_fst).prodMk
            measurable_snd)).map (infoHistoryAppend t)) ⊗ₘ γ.kernel (t + 1) := by
  rw [infoMdpTrajMeasure_def]
  have : IsProbabilityMeasure
      ((Kernel.trajMeasure (X := fun _ ↦ InfoSpace Part × 𝒰)
        (infoMdpInitMeasure Part Z μ₀ γ) (infoMdpStepKernel Part Q Z γ)).map
        (Preorder.frestrictLe t)) :=
    isProbMap _ (Preorder.measurable_frestrictLe t)
  have h1 := map_frestrictLe_succ_trajMeasure_const
    (infoMdpInitMeasure Part Z μ₀ γ) (infoMdpStepKernel Part Q Z γ) t
  have h2 := congrArg (Measure.map (infoMdpPrefixEquiv Part (t + 1))) h1
  rw [Measure.map_map (infoMdpPrefixEquiv Part (t + 1)).measurable
      (Preorder.measurable_frestrictLe (t + 1)),
    Measure.map_map (infoMdpPrefixEquiv Part (t + 1)).measurable
      (measurable_frestrictLeSuccGlue (α := InfoSpace Part × 𝒰) t)] at h2
  have hglue : infoMdpPrefixEquiv Part (t + 1) ∘
        frestrictLeSuccGlue (α := InfoSpace Part × 𝒰) t =
      (Prod.map (infoHistoryAppend t) id ∘ MeasurableEquiv.prodAssoc.symm) ∘
        Prod.map (infoMdpPrefixEquiv Part t) id := by
    funext ⟨w, I_next, u_next⟩
    let z := frestrictLeSuccGlue (α := InfoSpace Part × 𝒰) t (w, (I_next, u_next))
    refine Prod.ext (Prod.ext ?_ (funext fun i ↦ ?_)) ?_
    · change (z ⟨0, Finset.mem_Iic.mpr (Nat.zero_le (t + 1))⟩).1 =
        (w ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩).1
      simp [z, frestrictLeSuccGlue, IicProdIoc]
    · refine Fin.lastCases ?_ (fun s ↦ ?_) i
      · change ((z ⟨t, Finset.mem_Iic.mpr (Nat.le_succ t)⟩).2,
            (z ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1) =
          (infoHistoryAppend t ((infoMdpPrefixEquiv Part t) w, I_next)).2 (Fin.last t)
        rw [infoHistoryAppend_apply]; dsimp only; rw [Fin.snoc_last]
        change ((z ⟨t, Finset.mem_Iic.mpr (Nat.le_succ t)⟩).2,
            (z ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).1) =
          ((w ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2, I_next)
        simp [z, frestrictLeSuccGlue, IicProdIoc, MeasurableEquiv.piSingleton]
      · have hle1 : s.1 ≤ t := Nat.le_of_lt s.isLt
        have hle2 : s.1 + 1 ≤ t := s.isLt
        change ((z ⟨s.1, Finset.mem_Iic.mpr (Nat.le_of_lt s.castSucc.isLt)⟩).2,
            (z ⟨s.1 + 1, Finset.mem_Iic.mpr s.castSucc.isLt⟩).1) =
          (infoHistoryAppend t ((infoMdpPrefixEquiv Part t) w, I_next)).2 s.castSucc
        rw [infoHistoryAppend_apply]; dsimp only; rw [Fin.snoc_castSucc]
        change ((z ⟨s.1, Finset.mem_Iic.mpr (Nat.le_of_lt s.castSucc.isLt)⟩).2,
            (z ⟨s.1 + 1, Finset.mem_Iic.mpr s.castSucc.isLt⟩).1) =
          ((w ⟨s.1, Finset.mem_Iic.mpr (Nat.le_of_lt s.isLt)⟩).2,
            (w ⟨s.1 + 1, Finset.mem_Iic.mpr s.isLt⟩).1)
        simp [z, frestrictLeSuccGlue, IicProdIoc, hle1, hle2]
    · change (z ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩).2 = u_next
      simp [z, frestrictLeSuccGlue, IicProdIoc, MeasurableEquiv.piSingleton]
  rw [hglue, ← Measure.map_map
      (((measurable_infoHistoryAppend Part t).prodMap measurable_id).comp
        MeasurableEquiv.prodAssoc.symm.measurable)
      ((infoMdpPrefixEquiv Part t).measurable.prodMap measurable_id),
    infoMdpStepKernel_def,
    Measure.map_prodMap_compProd_comap _ _ (infoMdpPrefixEquiv Part t).measurable,
    Measure.map_map (infoMdpPrefixEquiv Part t).measurable
      (Preorder.measurable_frestrictLe t),
    ← Measure.map_map ((measurable_infoHistoryAppend Part t).prodMap measurable_id)
      MeasurableEquiv.prodAssoc.symm.measurable,
    Measure.compProd_assoc,
    Measure.map_prodMap_compProd_comap _ _ (measurable_infoHistoryAppend Part t)] at h2
  exact h2

/-- Under any observation-history policy $\pi_o$ and its pullback $\pi_o \circ \Lambda$, the
pushforward of `pomdpTrajMeasure` along `pomdpToInfoMdpTraj` coincides identically with
`infoMdpTrajMeasure`. -/
theorem map_pomdpToInfoMdpTraj_eq_infoMdpTrajMeasure
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) :
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
      (pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀) =
      infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀ (obsToInfoPolicyRaw π_o) := by
  let P_o := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let Q := stateKernel G hG ν_η ν_ε
  let γ := obsToInfoPolicyRaw π_o
  let P_I := infoMdpTrajMeasure Part Q Z μ₀ γ
  let H := fun s ↦ sampleObsHistory Part (pomdpState G) pomdpAction s
  have hm_traj := measurable_pomdpToInfoMdpTraj (𝒰 := 𝒰) Part G hG ν_η ν_ε Z μ₀
  have : IsProbabilityMeasure (P_o.map (pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀)) :=
    isProbMap P_o hm_traj
  refine measure_ext_of_frestrictLe_eq fun t ↦ ?_
  suffices hPair : P_o.map (fun ω ↦
      (obsToInfoHistory Part Q Z μ₀ t (H t ω), pomdpAction t ω)) =
      P_I.map (infoMdpPrefixEquiv Part t ∘ Preorder.frestrictLe t) by
    have h1 := congrArg (Measure.map (infoMdpPrefixEquiv Part t).symm) hPair
    have hm_lhs : Measurable fun ω ↦
        (obsToInfoHistory Part Q Z μ₀ t (H t ω), pomdpAction t ω) :=
      ((measurable_obsToInfoHistory Part Q Z μ₀ t).comp
        (measurable_sampleObsHistory Part (measurable_pomdpState hG)
          measurable_pomdpAction t)).prodMk (measurable_pomdpAction t)
    rw [Measure.map_map (infoMdpPrefixEquiv Part t).symm.measurable hm_lhs,
      Measure.map_map (infoMdpPrefixEquiv Part t).symm.measurable
        ((infoMdpPrefixEquiv Part t).measurable.comp (Preorder.measurable_frestrictLe t))] at h1
    rw [Measure.map_map (Preorder.measurable_frestrictLe t) hm_traj]
    convert h1 using 2
    · funext ω
      dsimp only [Function.comp_apply, H]
      rw [← infoMdpPrefixEquiv_frestrictLe_pomdpToInfoMdpTraj, MeasurableEquiv.symm_apply_apply]
    · funext ω
      exact (MeasurableEquiv.symm_apply_apply (infoMdpPrefixEquiv Part t)
        (Preorder.frestrictLe t ω)).symm
  induction t with
  | zero =>
    have hHU0 := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o 0).1
    have h0_o : P_o.map (fun ω ↦ ω 0) = pomdpInitMeasure Part ν_η ν_ε μ₀ π_o :=
      map_eval_zero_pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
    have h0_I : P_I.map (fun ω ↦ ω 0) = infoMdpInitMeasure Part Z μ₀ γ := by
      rw [show P_I = _ from infoMdpTrajMeasure_def Part Q Z μ₀ γ]
      exact map_eval_zero_trajMeasure_const _ _
    let eI0 : InfoSpace Part ≃ᵐ InfoHistorySpace Part 𝒰 0 :=
      { toFun := fun I ↦ (I, fun s ↦ Fin.elim0 s)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun h_I ↦ Prod.ext rfl (funext fun s ↦ Fin.elim0 s)
        measurable_toFun := measurable_id.prodMk (measurable_pi_iff.mpr fun s ↦ Fin.elim0 s)
        measurable_invFun := measurable_fst }
    have hH0_map : P_o.map (obsToInfoHistory Part Q Z μ₀ 0 ∘ H 0) =
        (initInfoMeasure Part Z μ₀).map eI0 := by
      have hf0 : obsToInfoHistory Part Q Z μ₀ 0 ∘ H 0 =
          (eI0 ∘ initInfoState Part Z μ₀ ∘ NonemptyObsClass.ofPoint Part ∘ Prod.fst) ∘
            (fun ω ↦ ω 0) :=
        funext fun ω ↦ Prod.ext rfl (funext fun s ↦ Fin.elim0 s)
      rw [hf0, ← Measure.map_map (eI0.measurable.comp ((measurable_initInfoState Part Z μ₀).comp
          ((measurable_nonemptyObsClass_ofPoint Part).comp measurable_fst)))
        (measurable_pi_apply 0), h0_o, pomdpInitMeasure_def,
        ← Measure.map_map eI0.measurable ((measurable_initInfoState Part Z μ₀).comp
          ((measurable_nonemptyObsClass_ofPoint Part).comp measurable_fst))]
      congr 1
      rw [initInfoMeasure_def,
        ← Measure.map_map (measurable_initInfoState Part Z μ₀)
          ((measurable_nonemptyObsClass_ofPoint Part).comp measurable_fst),
        ← Measure.map_map (measurable_nonemptyObsClass_ofPoint Part) measurable_fst,
        ← Measure.map_map (measurable_initInfoState Part Z μ₀)
          (measurable_nonemptyObsClass_ofPoint Part)]
      exact congrArg (Measure.map _) (congrArg (Measure.map _) (Measure.fst_compProd _ _))
    have hpi0 : π_o.kernel 0 =
        (γ.kernel 0).comap (obsToInfoHistory Part Q Z μ₀ 0)
          (measurable_obsToInfoHistory Part Q Z μ₀ 0) := by
      ext h_o D hD; simp [γ]
    have hlhs : P_o.map (fun ω ↦ (obsToInfoHistory Part Q Z μ₀ 0 (H 0 ω), pomdpAction 0 ω)) =
        ((initInfoMeasure Part Z μ₀).map eI0) ⊗ₘ γ.kernel 0 := by
      have hm_H0 : Measurable (H 0) :=
        measurable_sampleObsHistory Part (measurable_pomdpState hG) measurable_pomdpAction 0
      have : IsProbabilityMeasure (P_o.map (H 0)) := isProbMap P_o hm_H0
      have hpush := congrArg (Measure.map (Prod.map (obsToInfoHistory Part Q Z μ₀ 0) id)) hHU0
      rw [Measure.map_map ((measurable_obsToInfoHistory Part Q Z μ₀ 0).prodMap measurable_id)
          (hm_H0.prodMk (measurable_pomdpAction 0)),
        hpi0, Measure.map_prodMap_compProd_comap _ _ (measurable_obsToInfoHistory Part Q Z μ₀ 0),
        Measure.map_map (measurable_obsToInfoHistory Part Q Z μ₀ 0) hm_H0, hH0_map] at hpush
      exact hpush
    have hrhs : P_I.map (infoMdpPrefixEquiv Part 0 ∘ Preorder.frestrictLe 0) =
        ((initInfoMeasure Part Z μ₀).map eI0) ⊗ₘ γ.kernel 0 := by
      have hf : infoMdpPrefixEquiv Part 0 ∘ Preorder.frestrictLe 0 =
          Prod.map eI0 id ∘ (fun ω : InfoMdpSampleSpace Part 𝒰 ↦ ω 0) :=
        funext fun ω ↦ Prod.ext (Prod.ext rfl (funext fun s ↦ Fin.elim0 s)) rfl
      rw [hf, ← Measure.map_map (eI0.measurable.prodMap measurable_id) (measurable_pi_apply 0),
        h0_I, infoMdpInitMeasure_def]
      change ((initInfoMeasure Part Z μ₀) ⊗ₘ (γ.kernel 0).comap eI0 eI0.measurable).map
          (Prod.map eI0 id) = _
      rw [Measure.map_prodMap_compProd_comap _ _ eI0.measurable]
    exact hlhs.trans hrhs.symm
  | succ t ih =>
    have hdis_succ := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o (t + 1)).1
    have hnext_H := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o t).2.2
    have hHU_t := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o t).1
    let Γ_t := obsToInfoHistory Part Q Z μ₀ t
    let Γ_succ := obsToInfoHistory Part Q Z μ₀ (t + 1)
    have hm_Ht : Measurable (H t) :=
      measurable_sampleObsHistory Part (measurable_pomdpState hG) measurable_pomdpAction t
    have hm_Hsucc : Measurable (H (t + 1)) :=
      measurable_sampleObsHistory Part (measurable_pomdpState hG) measurable_pomdpAction (t + 1)
    have : IsProbabilityMeasure (P_o.map (H t)) := isProbMap P_o hm_Ht
    have : IsProbabilityMeasure (P_o.map (H (t + 1))) := isProbMap P_o hm_Hsucc
    have hMdpSucc := map_infoMdpPrefixEquiv_frestrictLe_succ Part Q Z μ₀ γ t
    have hpi_succ : π_o.kernel (t + 1) =
        (γ.kernel (t + 1)).comap Γ_succ (measurable_obsToInfoHistory Part Q Z μ₀ (t + 1)) := by
      ext h_o D hD; simp [γ, Γ_succ]
    have hlhs1 := congrArg (Measure.map (Prod.map Γ_succ id)) hdis_succ
    rw [Measure.map_map ((measurable_obsToInfoHistory Part Q Z μ₀ (t + 1)).prodMap measurable_id)
        (hm_Hsucc.prodMk (measurable_pomdpAction (t + 1))),
      hpi_succ, Measure.map_prodMap_compProd_comap _ _
        (measurable_obsToInfoHistory Part Q Z μ₀ (t + 1))] at hlhs1
    rw [hMdpSucc, ← ih]
    refine hlhs1.trans ?_
    congr 1
    rw [hnext_H, Measure.map_map (measurable_obsToInfoHistory Part Q Z μ₀ (t + 1))
      (measurable_obsHistoryAppend Part t)]
    have hpush_pair : P_o.map (fun ω ↦ (Γ_t (H t ω), pomdpAction t ω)) =
        (P_o.map (fun ω ↦ (H t ω, pomdpAction t ω))).map (Prod.map Γ_t id) :=
      (Measure.map_map ((measurable_obsToInfoHistory Part Q Z μ₀ t).prodMap measurable_id)
        (hm_Ht.prodMk (measurable_pomdpAction t))).symm
    rw [hpush_pair, hHU_t]
    let updMap : (ObsHistorySpace Part 𝒰 t × 𝒰) × NonemptyObsClass Part →
        (InfoHistorySpace Part 𝒰 t × 𝒰) × InfoSpace Part :=
      fun q ↦ ((Γ_t q.1.1, q.1.2),
        infoUpdate Part Q Z (obsToInfoHistoryCurrent Part Q Z μ₀ t q.1.1) q.1.2 q.2)
    have hm_updMap : Measurable updMap :=
      (((measurable_obsToInfoHistory Part Q Z μ₀ t).comp
        (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_infoUpdate Part Q Z).comp
          (((measurable_obsToInfoHistoryCurrent Part Q Z μ₀ t).comp
            (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hcomm : Γ_succ ∘ obsHistoryAppend Part t = infoHistoryAppend t ∘ updMap :=
      funext fun q ↦ obsToInfoHistory_obsHistoryAppend Part Q Z μ₀ t q
    rw [hcomm, ← Measure.map_map (measurable_infoHistoryAppend Part t) hm_updMap]
    congr 1
    have : IsProbabilityMeasure
        ((((P_o.map (H t)) ⊗ₘ π_o.kernel t) ⊗ₘ
          (infoObsKernel Part Q).comap
            (fun p ↦ (obsToInfoHistoryCurrent Part Q Z μ₀ t p.1, p.2))
            (((measurable_obsToInfoHistoryCurrent Part Q Z μ₀ t).comp measurable_fst).prodMk
              measurable_snd)).map updMap) :=
      isProbMap _ hm_updMap
    have : IsProbabilityMeasure (((P_o.map (H t)) ⊗ₘ π_o.kernel t).map (Prod.map Γ_t id)) :=
      isProbMap _ ((measurable_obsToInfoHistory Part Q Z μ₀ t).prodMap measurable_id)
    refine Measure.ext_prod fun {AB} {D} hAB hD ↦ ?_
    rw [Measure.map_apply hm_updMap (hAB.prod hD),
      Measure.compProd_apply (hm_updMap (hAB.prod hD)),
      Measure.compProd_apply_prod hAB hD, ← lintegral_indicator hAB,
      lintegral_map
        ((((infoKernel Part Q Z).comap
          (fun hu : InfoHistorySpace Part 𝒰 t × 𝒰 ↦ (infoHistoryCurrent hu.1, hu.2))
          (((measurable_infoHistoryCurrent Part t).comp measurable_fst).prodMk
            measurable_snd)).measurable_coe hD).indicator hAB)
        ((measurable_obsToInfoHistory Part Q Z μ₀ t).prodMap measurable_id)]
    refine lintegral_congr fun hu ↦ ?_
    by_cases hmem : (Γ_t hu.1, hu.2) ∈ AB
    · have hpre : Prod.mk hu ⁻¹' (updMap ⁻¹' (AB ×ˢ D)) =
          infoUpdate Part Q Z (obsToInfoHistoryCurrent Part Q Z μ₀ t hu.1) hu.2 ⁻¹' D := by
        ext k; simp [updMap, hmem]
      dsimp only [Q, Γ_t] at hpre ⊢
      rw [Prod.map_apply, id_eq, indicator_of_mem hmem, hpre, Kernel.comap_apply,
        Kernel.comap_apply, infoObsKernel_apply, ← obsToInfoHistoryCurrent_def,
        infoKernel_apply Part (stateKernel G hG ν_η ν_ε) Z _ hu.2 hD]
      rfl
    · have hpre : Prod.mk hu ⁻¹' (updMap ⁻¹' (AB ×ˢ D)) = ∅ := by ext k; simp [updMap, hmem]
      rw [hpre, measure_empty, Prod.map_apply, id_eq, indicator_of_notMem hmem]

private theorem ae_infoKernel_eq_infoUpdate [StandardBorelSpace 𝒳] (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (I : InfoSpace Part) (u : 𝒰) :
    ∀ᵐ I_next ∂(infoKernel Part Q Z (I, u)),
      infoUpdate Part Q Z I u I_next.obsLabel = I_next := by
  have hm : MeasurableSet {I_next : InfoSpace Part |
      infoUpdate Part Q Z I u I_next.obsLabel = I_next} :=
    measurableSet_eq_fun
      ((measurable_infoUpdate Part Q Z).comp
        (measurable_const.prodMk (measurable_const.prodMk InfoSpace.measurable_obsLabel)))
      measurable_id
  rw [ae_iff]
  change infoKernel Part Q Z (I, u)
      {I_next : InfoSpace Part | infoUpdate Part Q Z I u I_next.obsLabel = I_next}ᶜ = 0
  rw [infoKernel_apply Part Q Z I u hm.compl]
  simp

/-- Under any information-history policy $\boldsymbol{\gamma}$, implementing $\boldsymbol{\gamma}$
as an observation-history policy via $\Gamma_t$ induces the exact same MDP trajectory law. -/
theorem infoMdpTrajMeasure_obsToInfoPolicyRaw_infoToObsPolicyRaw
    [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) :
    infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicyRaw (infoToObsPolicyRaw Part (stateKernel G hG ν_η ν_ε) Z μ₀ γ)) =
      infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀ γ := by
  let Q := stateKernel G hG ν_η ν_ε
  let π_o := infoToObsPolicyRaw Part Q Z μ₀ γ
  let γ' := obsToInfoPolicyRaw π_o
  let P_I := infoMdpTrajMeasure Part Q Z μ₀ γ
  let P_I' := infoMdpTrajMeasure Part Q Z μ₀ γ'
  have hpush_eq : (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
      (pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀) = P_I' :=
    map_pomdpToInfoMdpTraj_eq_infoMdpTrajMeasure Part G hG ν_η ν_ε Z μ₀ π_o
  have hae_range : ∀ t : ℕ, ∀ᵐ ω ∂P_I',
      sampleInfoMdpHistory Part t ω ∈ Set.range (obsToInfoHistory Part Q Z μ₀ t (𝒰 := 𝒰)) := by
    intro t
    rw [← hpush_eq, ae_map_iff (measurable_pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀).aemeasurable
      ((measurableSet_range_obsToInfoHistory Part Q Z μ₀ t).preimage
        (measurable_sampleInfoMdpHistory Part t))]
    exact ae_of_all _ fun ω ↦ ⟨sampleObsHistory Part (pomdpState G) pomdpAction t ω,
      (sampleInfoMdpHistory_pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀ t ω).symm⟩
  refine measure_ext_of_frestrictLe_eq fun t ↦ ?_
  change P_I'.map (Preorder.frestrictLe t) = P_I.map (Preorder.frestrictLe t)
  induction t with
  | zero =>
    have h0_1 : P_I'.map (fun ω ↦ ω 0) = infoMdpInitMeasure Part Z μ₀ γ' := by
      rw [show P_I' = _ from infoMdpTrajMeasure_def Part Q Z μ₀ γ']
      exact map_eval_zero_trajMeasure_const _ _
    have h0_2 : P_I.map (fun ω ↦ ω 0) = infoMdpInitMeasure Part Z μ₀ γ := by
      rw [show P_I = _ from infoMdpTrajMeasure_def Part Q Z μ₀ γ]
      exact map_eval_zero_trajMeasure_const _ _
    suffices hinit : infoMdpInitMeasure Part Z μ₀ γ' = infoMdpInitMeasure Part Z μ₀ γ by
      let e := MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ InfoSpace Part × 𝒰
      have hf : Preorder.frestrictLe 0 =
          e.symm ∘ (fun ω : InfoMdpSampleSpace Part 𝒰 ↦ ω 0) := by
        funext ω ⟨i, hi⟩
        cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
        rfl
      rw [hf, ← Measure.map_map e.symm.measurable (measurable_pi_apply 0),
        ← Measure.map_map e.symm.measurable (measurable_pi_apply 0), h0_1, h0_2, hinit]
    rw [infoMdpInitMeasure_def, infoMdpInitMeasure_def]
    have hae_init : ∀ᵐ I₀ ∂(initInfoMeasure Part Z μ₀),
        initInfoState Part Z μ₀ I₀.obsLabel = I₀ := by
      have hm : MeasurableSet {I₀ : InfoSpace Part | initInfoState Part Z μ₀ I₀.obsLabel = I₀} :=
        measurableSet_eq_fun
          ((measurable_initInfoState Part Z μ₀).comp InfoSpace.measurable_obsLabel) measurable_id
      rw [ae_iff, initInfoMeasure_def]
      change ((μ₀ : Measure 𝒳).map (initInfoState Part Z μ₀ ∘ NonemptyObsClass.ofPoint Part))
          {I₀ : InfoSpace Part | initInfoState Part Z μ₀ I₀.obsLabel = I₀}ᶜ = 0
      rw [Measure.map_apply ((measurable_initInfoState Part Z μ₀).comp
          (measurable_nonemptyObsClass_ofPoint Part)) hm.compl]
      have hempty : (initInfoState Part Z μ₀ ∘ NonemptyObsClass.ofPoint Part) ⁻¹'
          {I₀ : InfoSpace Part | initInfoState Part Z μ₀ I₀.obsLabel = I₀}ᶜ = ∅ := by
        ext x; simp
      rw [hempty, measure_empty]
    refine Measure.compProd_congr (hae_init.mono fun I₀ hI₀ ↦ ?_)
    ext D hD
    have h0 : obsToInfoHistory Part Q Z μ₀ 0
        (infoToObsHistory Part 𝒰 0 (I₀, fun s ↦ Fin.elim0 s)) =
        (I₀, fun s ↦ Fin.elim0 s) :=
      Prod.ext hI₀ (funext fun s ↦ Fin.elim0 s)
    simp [γ', π_o, h0]
  | succ t ih =>
    have : IsProbabilityMeasure (P_I'.map (Preorder.frestrictLe t)) :=
      isProbMap P_I' (Preorder.measurable_frestrictLe t)
    have hstep1 : P_I'.map (Preorder.frestrictLe (t + 1)) =
        ((P_I'.map (Preorder.frestrictLe t)) ⊗ₘ infoMdpStepKernel Part Q Z γ' t).map
          (frestrictLeSuccGlue (α := InfoSpace Part × 𝒰) t) := by
      rw [show P_I' = _ from infoMdpTrajMeasure_def Part Q Z μ₀ γ']
      exact map_frestrictLe_succ_trajMeasure_const _ _ t
    have hstep2 : P_I.map (Preorder.frestrictLe (t + 1)) =
        ((P_I.map (Preorder.frestrictLe t)) ⊗ₘ infoMdpStepKernel Part Q Z γ t).map
          (frestrictLeSuccGlue (α := InfoSpace Part × 𝒰) t) := by
      rw [show P_I = _ from infoMdpTrajMeasure_def Part Q Z μ₀ γ]
      exact map_frestrictLe_succ_trajMeasure_const _ _ t
    rw [hstep1, hstep2, ← ih]
    congr 1
    have hae_w : ∀ᵐ w ∂(P_I'.map (Preorder.frestrictLe t)),
        (infoMdpPrefixEquiv Part t w).1 ∈
          Set.range (obsToInfoHistory Part Q Z μ₀ t (𝒰 := 𝒰)) := by
      have hm_set : MeasurableSet
          {w : Π _ : Finset.Iic t, InfoSpace Part × 𝒰 |
            (infoMdpPrefixEquiv Part t w).1 ∈
              Set.range (obsToInfoHistory Part Q Z μ₀ t (𝒰 := 𝒰))} :=
        (measurableSet_range_obsToInfoHistory Part Q Z μ₀ t).preimage
          (measurable_fst.comp (infoMdpPrefixEquiv Part t).measurable)
      exact (ae_map_iff (Preorder.measurable_frestrictLe t).aemeasurable hm_set).mpr (hae_range t)
    refine Measure.compProd_congr (hae_w.mono fun w ⟨h_o, h_eq⟩ ↦ ?_)
    rw [infoMdpStepKernel_def, infoMdpStepKernel_def, Kernel.comap_apply, Kernel.comap_apply,
      Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR]
    simp only [Kernel.comap_apply]
    refine Measure.compProd_congr
      ((ae_infoKernel_eq_infoUpdate Part Q Z
        (infoHistoryCurrent (infoMdpPrefixEquiv Part t w).1)
        (infoMdpPrefixEquiv Part t w).2).mono fun I_next hI_next ↦ ?_)
    have h_eq' : obsToInfoHistory Part Q Z μ₀ (t + 1)
        (infoToObsHistory Part 𝒰 (t + 1)
          (infoHistoryAppend t (infoMdpPrefixEquiv Part t w, I_next))) =
        infoHistoryAppend t (infoMdpPrefixEquiv Part t w, I_next) := by
      have h1 : infoToObsHistory Part 𝒰 t (infoMdpPrefixEquiv Part t w).1 = h_o := by
        rw [← h_eq, infoToObsHistory_obsToInfoHistory]
      have hcurr : obsToInfoHistoryCurrent Part Q Z μ₀ t h_o =
          infoHistoryCurrent (infoMdpPrefixEquiv Part t w).1 := by
        rw [obsToInfoHistoryCurrent_def, h_eq]
      rw [infoToObsHistory_infoHistoryAppend, h1, obsToInfoHistory_obsHistoryAppend, hcurr,
        h_eq, hI_next]
    ext D hD
    simp only [Kernel.sectR_apply, γ', π_o, obsToInfoPolicyRaw_kernel,
      infoToObsPolicyRaw_kernel, Kernel.comap_apply, h_eq']

/-- Under `obsToInfoPolicy π_o γ₀`, the induced MDP trajectory law coincides identically with
that of `obsToInfoPolicyRaw π_o.toObsPolicy`. -/
theorem infoMdpTrajMeasure_obsToInfoPolicy_eq
    [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) {admissibleActions : 𝒳 → Set 𝒰}
    (π_o : AdmissibleObsPolicy Part 𝒰 admissibleActions μ₀ (stateKernel G hG ν_η ν_ε) Z)
    (γ₀ : AdmissibleInfoPolicy Part 𝒰 admissibleActions) :
    infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicy Part (stateKernel G hG ν_η ν_ε) Z μ₀ π_o γ₀).toInfoPolicy =
      infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicyRaw π_o.toObsPolicy) := by
  let Q := stateKernel G hG ν_η ν_ε
  have h1 := infoMdpTrajMeasure_obsToInfoPolicyRaw_infoToObsPolicyRaw Part G hG ν_η ν_ε Z μ₀
    (obsToInfoPolicy Part Q Z μ₀ π_o γ₀).toInfoPolicy
  have h2 : infoToObsPolicyRaw Part Q Z μ₀
      (obsToInfoPolicy Part Q Z μ₀ π_o γ₀).toInfoPolicy = π_o.toObsPolicy :=
    congrArg AdmissibleObsPolicy.toObsPolicy
      (infoToObsPolicy_obsToInfoPolicy Part Q Z μ₀ π_o γ₀)
  rw [← h1, h2]

end TrajectoryDisintegration

end Papers.arxiv_2608_13825
