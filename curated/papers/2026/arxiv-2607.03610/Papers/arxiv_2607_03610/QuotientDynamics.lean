module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03610.Defs

/-!
# Observer-Quotient Security: Quotient Trace Lifting

Formalizes Section 8.2 (`Trace lifting`) of `main.tex`
(`arXiv:2607.03610v1`) on top of `Papers.arxiv_2607_03610.Defs`:

- `quotObsTrajectoryKernel`, `quotObsTrajectoryKernel_def`,
  `isMarkovKernel_quotObsTrajectoryKernel`, `quotObsTrajectoryKernel_zero`,
  `quotObsTrajectoryKernel_succ`: quotient-factored non-adaptive observer trajectory kernel.
- `transcriptLawFrom_eq_quotBind`, `map_quotientMap_markovChainLawFrom`: factorization of
  transcript laws and commutation of chain laws with `quotientMap Pi`.
- `quotient_trace_lifting`, `isOQSGSecure_zero_of_quotient_trace_lifting`,
  `adaptive_observer_lifting`: non-adaptive and adaptive quotient trace lifting theorems.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2607_03610

universe u v w

/-! ### Section 8.2: Quotient Trace Lifting -/

section TraceLifting

variable {X : Type u} [MeasurableSpace X]

private lemma measurable_finSnoc {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] :
    Measurable (fun p : (∀ i : Fin n, α i.castSucc) × α (Fin.last n) ↦
      Fin.snoc p.1 p.2) := by
  refine measurable_pi_iff.2 <| Fin.lastCases ?_ ?_
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private lemma measurable_finZeroCases {α : Fin 1 → Type*} [∀ i, MeasurableSpace (α i)] :
    Measurable (fun z : α 0 ↦ @Fin.cases 0 α z (fun i : Fin 0 ↦ Fin.elim0 i)) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  rcases Fin.eq_zero i with rfl
  exact measurable_id

private lemma measurable_prodFinSnoc {α : Type*} [MeasurableSpace α] {Out : Type w}
    [MeasurableSpace Out] {n : ℕ} :
    Measurable (fun q : (α × ((s : Fin (n + 1)) → Out)) × Out ↦
      (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out))) :=
  measurable_fst.fst.prodMk
    ((measurable_finSnoc (α := fun _ ↦ Out)).comp (measurable_fst.snd.prodMk measurable_snd))

/-- Non-adaptive observer-trajectory kernel factored through quotient trajectories
`((t : Fin (T + 1)) → ObsQuotient X Pi) → Kernel ... ((t : Fin (T + 1)) → (π t).Out)`. -/
noncomputable def quotObsTrajectoryKernel :
    (T : ℕ) → (Pi : Set (ObserverChannel.{u, v} X)) →
      (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X) → (∀ t, π t ∈ Pi) →
      Kernel ((t : Fin (T + 1)) → ObsQuotient X Pi) ((t : Fin (T + 1)) → (π t).Out)
  | 0, Pi, π, hπ =>
    ((quotientObserverKernel Pi (π 0) (hπ 0)).comap
      (fun q : Fin 1 → ObsQuotient X Pi ↦ q 0) (measurable_pi_apply 0)).map
      (fun z ↦ Fin.cases z (fun i : Fin 0 ↦ Fin.elim0 i))
  | n + 1, Pi, π, hπ =>
    ((quotObsTrajectoryKernel n Pi (fun t ↦ π t.castSucc) (fun t ↦ hπ t.castSucc)).comap
      (fun q : (t : Fin (n + 2)) → ObsQuotient X Pi ↦ fun t : Fin (n + 1) ↦ q t.castSucc)
      (Measurable.of_eval fun t ↦ measurable_pi_apply t.castSucc) ×ₖ
      (quotientObserverKernel Pi (π (Fin.last (n + 1))) (hπ (Fin.last (n + 1)))).comap
        (fun q : (t : Fin (n + 2)) → ObsQuotient X Pi ↦ q (Fin.last (n + 1)))
        (measurable_pi_apply (Fin.last (n + 1)))).map
      (fun p ↦ @Fin.snoc (n + 1) (fun t ↦ (π t).Out) p.1 p.2)

/-- Definitional unfolding of `quotObsTrajectoryKernel`. -/
theorem quotObsTrajectoryKernel_def :
    quotObsTrajectoryKernel.{u, v} (X := X) =
      fun T (Pi : Set (ObserverChannel.{u, v} X)) π hπ ↦
        match T with
        | 0 =>
          ((quotientObserverKernel Pi (π 0) (hπ 0)).comap
            (fun q : Fin 1 → ObsQuotient X Pi ↦ q 0) (measurable_pi_apply 0)).map
            (fun z ↦ Fin.cases z (fun i : Fin 0 ↦ Fin.elim0 i))
        | n + 1 =>
          ((quotObsTrajectoryKernel n Pi (fun t ↦ π t.castSucc) (fun t ↦ hπ t.castSucc)).comap
            (fun q : (t : Fin (n + 2)) → ObsQuotient X Pi ↦ fun t : Fin (n + 1) ↦ q t.castSucc)
            (Measurable.of_eval fun t ↦ measurable_pi_apply t.castSucc) ×ₖ
            (quotientObserverKernel Pi (π (Fin.last (n + 1))) (hπ (Fin.last (n + 1)))).comap
              (fun q : (t : Fin (n + 2)) → ObsQuotient X Pi ↦ q (Fin.last (n + 1)))
              (measurable_pi_apply (Fin.last (n + 1)))).map
            (fun p ↦ @Fin.snoc (n + 1) (fun t ↦ (π t).Out) p.1 p.2) := by
  funext T Pi π hπ
  cases T <;> rfl

/-- `quotObsTrajectoryKernel T Pi π hπ` is a Markov kernel when every `π t` is Markov. -/
theorem isMarkovKernel_quotObsTrajectoryKernel :
    ∀ (T : ℕ) (Pi : Set (ObserverChannel.{u, v} X))
      (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X) (hπ : ∀ t, π t ∈ Pi),
      (∀ t, IsMarkovKernel (π t).kernel) →
      IsMarkovKernel (quotObsTrajectoryKernel T Pi π hπ)
  | 0, Pi, π, hπ, hmk => by
    have h0 := hmk 0
    rw [quotObsTrajectoryKernel]
    exact Kernel.IsMarkovKernel.map _ (measurable_finZeroCases (α := fun t ↦ (π t).Out))
  | n + 1, Pi, π, hπ, hmk => by
    have ih := isMarkovKernel_quotObsTrajectoryKernel n Pi (fun t ↦ π t.castSucc)
      (fun t ↦ hπ t.castSucc) (fun t ↦ hmk t.castSucc)
    have hlast := hmk (Fin.last (n + 1))
    rw [quotObsTrajectoryKernel]
    exact Kernel.IsMarkovKernel.map _ (measurable_finSnoc (α := fun t ↦ (π t).Out))

/-- Base-case evaluation of `quotObsTrajectoryKernel` at horizon `0`. -/
@[simp]
theorem quotObsTrajectoryKernel_zero (Pi : Set (ObserverChannel.{u, v} X))
    (π : Fin 1 → ObserverChannel.{u, v} X) (hπ : ∀ t, π t ∈ Pi)
    (q : Fin 1 → ObsQuotient X Pi) :
    quotObsTrajectoryKernel 0 Pi π hπ q =
      ((quotientObserverKernel Pi (π 0) (hπ 0)) (q 0)).map
        (fun z ↦ Fin.cases z (fun i : Fin 0 ↦ Fin.elim0 i)) := by
  rw [quotObsTrajectoryKernel,
    Kernel.map_apply _ (measurable_finZeroCases (α := fun t ↦ (π t).Out)), Kernel.comap_apply]

/-- Step-case evaluation of `quotObsTrajectoryKernel` at horizon `n + 1`. -/
@[simp]
theorem quotObsTrajectoryKernel_succ (n : ℕ) (Pi : Set (ObserverChannel.{u, v} X))
    (π : Fin (n + 2) → ObserverChannel.{u, v} X) (hπ : ∀ t, π t ∈ Pi)
    (hmk : ∀ t, IsMarkovKernel (π t).kernel) (q : Fin (n + 2) → ObsQuotient X Pi) :
    quotObsTrajectoryKernel (n + 1) Pi π hπ q =
      ((quotObsTrajectoryKernel n Pi (fun t ↦ π t.castSucc) (fun t ↦ hπ t.castSucc)
        (fun t ↦ q t.castSucc)).prod
        ((quotientObserverKernel Pi (π (Fin.last (n + 1))) (hπ (Fin.last (n + 1))))
          (q (Fin.last (n + 1))))).map
          (fun p ↦ @Fin.snoc (n + 1) (fun t ↦ (π t).Out) p.1 p.2) := by
  have ih := isMarkovKernel_quotObsTrajectoryKernel n Pi (fun t ↦ π t.castSucc)
    (fun t ↦ hπ t.castSucc) (fun t ↦ hmk t.castSucc)
  have hlast := hmk (Fin.last (n + 1))
  rw [quotObsTrajectoryKernel,
    Kernel.map_apply _ (measurable_finSnoc (α := fun t ↦ (π t).Out)),
    Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]

private lemma obsTrajectoryKernel_eq_quotObsTrajectoryKernel :
    ∀ (T : ℕ) (Pi : Set (ObserverChannel.{u, v} X))
      (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X) (hπ : ∀ t, π t ∈ Pi),
      (∀ t, IsMarkovKernel (π t).kernel) → ∀ (x : (t : Fin (T + 1)) → X),
      obsTrajectoryKernel T π x =
        quotObsTrajectoryKernel T Pi π hπ (fun t ↦ quotientMap Pi (x t))
  | 0, Pi, π, hπ, _, x => by
    rw [obsTrajectoryKernel_zero, quotObsTrajectoryKernel_zero, quotientObserverKernel_apply]
  | n + 1, Pi, π, hπ, hmk, x => by
    have ih := obsTrajectoryKernel_eq_quotObsTrajectoryKernel n Pi (fun t ↦ π t.castSucc)
      (fun t ↦ hπ t.castSucc) (fun t ↦ hmk t.castSucc) (fun t ↦ x t.castSucc)
    rw [obsTrajectoryKernel_succ n π hmk, quotObsTrajectoryKernel_succ n Pi π hπ hmk, ih,
      quotientObserverKernel_apply]

/-- Factorization of `transcriptLawFrom` through the pushforward quotient-trajectory law and
`quotObsTrajectoryKernel`. -/
theorem transcriptLawFrom_eq_quotBind (μ₀ : Measure X)
    (K : Kernel X X) (T : ℕ) (Pi : Set (ObserverChannel.{u, v} X))
    (π : (t : Fin (T + 1)) → ObserverChannel.{u, v} X) (hπ : ∀ t, π t ∈ Pi)
    (hmk : ∀ t, IsMarkovKernel (π t).kernel) :
    transcriptLawFrom μ₀ K T π =
      ((markovChainLawFrom μ₀ K T).map (fun x t ↦ quotientMap Pi (x t))).bind
        (quotObsTrajectoryKernel T Pi π hπ) := by
  have hq : Measurable (fun x : (t : Fin (T + 1)) → X ↦ fun t ↦ quotientMap Pi (x t)) :=
    Measurable.of_eval fun t ↦ (measurable_quotientMap Pi).comp (measurable_pi_apply t)
  rw [transcriptLawFrom_def]
  ext S hS
  rw [Measure.bind_apply hS (obsTrajectoryKernel T π).aemeasurable,
    Measure.bind_apply hS (quotObsTrajectoryKernel T Pi π hπ).aemeasurable,
    lintegral_map ((quotObsTrajectoryKernel T Pi π hπ).measurable_coe hS) hq]
  exact lintegral_congr fun x ↦
    congrArg (· S) (obsTrajectoryKernel_eq_quotObsTrajectoryKernel T Pi π hπ hmk x)

/-- Pushing the finite-horizon Markov chain law forward coordinatewise by `quotientMap Pi`
yields the Markov chain law of `inducedQuotientKernel Pi K hK` from `μ₀.map (quotientMap Pi)`. -/
theorem map_quotientMap_markovChainLawFrom (Pi : Set (ObserverChannel.{u, v} X))
    (K : Kernel X X) [IsMarkovKernel K] (hK : IsQuotientCompatible Pi K)
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] :
    ∀ T : ℕ,
      (markovChainLawFrom μ₀ K T).map (fun x t ↦ quotientMap Pi (x t)) =
        markovChainLawFrom (μ₀.map (quotientMap Pi)) (inducedQuotientKernel Pi K hK) T
  | 0 => by
    have hq0 : Measurable (fun x : Fin 1 → X ↦ fun t ↦ quotientMap Pi (x t)) :=
      Measurable.of_eval fun t ↦ (measurable_quotientMap Pi).comp (measurable_pi_apply t)
    have hf1 : Measurable (fun x : X ↦ fun _ : Fin 1 ↦ x) :=
      Measurable.of_eval fun _ ↦ measurable_id
    have hf2 : Measurable (fun q : ObsQuotient X Pi ↦ fun _ : Fin 1 ↦ q) :=
      Measurable.of_eval fun _ ↦ measurable_id
    rw [markovChainLawFrom_zero, markovChainLawFrom_zero, Measure.map_map hq0 hf1,
      Measure.map_map hf2 (measurable_quotientMap Pi)]
    rfl
  | n + 1 => by
    let qn := fun (x : (t : Fin (n + 1)) → X) t ↦ quotientMap Pi (x t)
    let qn1 := fun (x : (t : Fin (n + 2)) → X) t ↦ quotientMap Pi (x t)
    have hqn : Measurable qn :=
      Measurable.of_eval fun t ↦ (measurable_quotientMap Pi).comp (measurable_pi_apply t)
    have hqn1 : Measurable qn1 :=
      Measurable.of_eval fun t ↦ (measurable_quotientMap Pi).comp (measurable_pi_apply t)
    have hstep : ∀ x : (t : Fin (n + 1)) → X,
        ((stateExtendKernel K n) x).map qn1 =
          (stateExtendKernel (inducedQuotientKernel Pi K hK) n) (qn x) := by
      intro x
      rw [stateExtendKernel_apply K n x,
        stateExtendKernel_apply (inducedQuotientKernel Pi K hK) n (qn x)]
      dsimp only [qn]
      have hf_x : Measurable (fun y : X ↦ (Fin.snoc x y : (t : Fin (n + 2)) → X)) :=
        (measurable_finSnoc (α := fun _ ↦ X)).comp measurable_prodMk_left
      have hf_q : Measurable (fun y : ObsQuotient X Pi ↦
          (Fin.snoc (fun t ↦ quotientMap Pi (x t)) y :
            (t : Fin (n + 2)) → ObsQuotient X Pi)) :=
        measurable_pi_iff.2 <| Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_id)
          (fun j ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const)
      rw [Measure.map_map hqn1 hf_x, inducedQuotientKernel_apply,
        Measure.map_map hf_q (measurable_quotientMap Pi)]
      congr 1
      refine funext fun y ↦ funext <| Fin.lastCases
        (by simp only [Function.comp_apply, Fin.snoc_last, qn1])
        (fun j ↦ by simp only [Function.comp_apply, Fin.snoc_castSucc, qn1])
    rw [markovChainLawFrom_succ, markovChainLawFrom_succ,
      Measure.map_bind (stateExtendKernel K n).aemeasurable hqn1.aemeasurable]
    simp_rw [hstep]
    rw [← Measure.bind_map hqn.aemeasurable
      (stateExtendKernel (inducedQuotientKernel Pi K hK) n).aemeasurable,
      map_quotientMap_markovChainLawFrom Pi K hK μ₀ n]

/-- **Quotient trace lifting**: if `K₀` and `K₁` are `Pi`-compatible with equal initial
quotient states and equal induced quotient kernels `K̄₀ = K̄₁`, then for every finite horizon and
every non-adaptive observer schedule in `Pi`, the transcript distributions coincide and the
unbounded distinguishing advantage is zero. -/
theorem quotient_trace_lifting (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    [IsMarkovKernel Exp₀.K] [IsMarkovKernel Exp₁.K]
    (hPi : IsMarkovObserverClass Exp₀.Pi)
    (hT : Exp₀.T = Exp₁.T) (hPiEq : Exp₀.Pi = Exp₁.Pi)
    (hK₀ : IsQuotientCompatible Exp₀.Pi Exp₀.K)
    (hK₁ : IsQuotientCompatible Exp₀.Pi Exp₁.K)
    (hx₀ : quotientMap Exp₀.Pi Exp₀.x₀ = quotientMap Exp₀.Pi Exp₁.x₀)
    (hKbar : inducedQuotientKernel Exp₀.Pi Exp₀.K hK₀ =
      inducedQuotientKernel Exp₀.Pi Exp₁.K hK₁)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi) :
    transcriptLawFrom (Measure.dirac Exp₀.x₀) Exp₀.K Exp₀.T (fun t ↦ (π t).1) =
      transcriptLawFrom (Measure.dirac Exp₁.x₀) Exp₁.K Exp₀.T (fun t ↦ (π t).1) ∧
      oqsgAdvantage Exp₀ Exp₁ hT hPiEq π {A | MeasurableSet A} = 0 := by
  have hmk : ∀ t, IsMarkovKernel (π t).1.kernel :=
    fun t ↦ (isMarkovObserverClass_iff.mp hPi) (π t).1 (π t).2
  have hlaw : transcriptLawFrom (Measure.dirac Exp₀.x₀) Exp₀.K Exp₀.T (fun t ↦ (π t).1) =
      transcriptLawFrom (Measure.dirac Exp₁.x₀) Exp₁.K Exp₀.T (fun t ↦ (π t).1) := by
    rw [transcriptLawFrom_eq_quotBind _ Exp₀.K Exp₀.T Exp₀.Pi _ (fun t ↦ (π t).2) hmk,
      transcriptLawFrom_eq_quotBind _ Exp₁.K Exp₀.T Exp₀.Pi _ (fun t ↦ (π t).2) hmk,
      map_quotientMap_markovChainLawFrom Exp₀.Pi Exp₀.K hK₀,
      map_quotientMap_markovChainLawFrom Exp₀.Pi Exp₁.K hK₁,
      Measure.map_dirac' (measurable_quotientMap Exp₀.Pi),
      Measure.map_dirac' (measurable_quotientMap Exp₀.Pi), hx₀, hKbar]
  refine ⟨hlaw, ?_⟩
  rw [oqsgAdvantage_allMeasurable_eq_probTvDist Exp₀ Exp₁ hPi hT hPiEq π]
  rcases Exp₀ with ⟨x0_0, K₀, Pi₀, T₀⟩
  rcases Exp₁ with ⟨x0_1, K₁, Pi₁, T₁⟩
  dsimp only at hT hPiEq
  subst hT hPiEq
  dsimp only at hlaw
  rw [transcriptLaw_def, transcriptLawOn_rfl, hlaw, probTvDist_self]

/-- Under the hypotheses of quotient trace lifting, `(Exp₀, Exp₁)` is `(Pi, 𝒜, T, 0)`-secure
for every class `𝒜` of transcript events. -/
theorem isOQSGSecure_zero_of_quotient_trace_lifting (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    [IsMarkovKernel Exp₀.K] [IsMarkovKernel Exp₁.K]
    (hPi : IsMarkovObserverClass Exp₀.Pi)
    (hT : Exp₀.T = Exp₁.T) (hPiEq : Exp₀.Pi = Exp₁.Pi)
    (hK₀ : IsQuotientCompatible Exp₀.Pi Exp₀.K)
    (hK₁ : IsQuotientCompatible Exp₀.Pi Exp₁.K)
    (hx₀ : quotientMap Exp₀.Pi Exp₀.x₀ = quotientMap Exp₀.Pi Exp₁.x₀)
    (hKbar : inducedQuotientKernel Exp₀.Pi Exp₀.K hK₀ =
      inducedQuotientKernel Exp₀.Pi Exp₁.K hK₁)
    (π : (t : Fin (Exp₀.T + 1)) → Exp₀.Pi)
    (𝒜 : Set (Set ((t : Fin (Exp₀.T + 1)) → (π t).1.Out))) :
    IsOQSGSecure Exp₀ Exp₁ hT hPiEq π 𝒜 0 := by
  have hlaw := (quotient_trace_lifting Exp₀ Exp₁ hPi hT hPiEq hK₀ hK₁ hx₀ hKbar π).1
  rw [isOQSGSecure_iff, oqsgAdvantage_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨A, -, rfl⟩
  rcases Exp₀ with ⟨x0_0, K₀, Pi₀, T₀⟩
  rcases Exp₁ with ⟨x0_1, K₁, Pi₁, T₁⟩
  dsimp only at hT hPiEq
  subst hT hPiEq
  dsimp only at hlaw ⊢
  rw [transcriptLaw_def, transcriptLawOn_rfl, hlaw, sub_self, abs_zero]
  exact min_le_right 1 0

private noncomputable def quotStepObsKernel {Pi : Set (ObserverChannel.{u, v} X)} {Out : Type w}
    [MeasurableSpace Out] (k : ℕ) (ρ_k : ((s : Fin k) → Out) → Kernel X Out)
    (hρ_k : ∀ z, ∃ π ∈ Pi, ∃ e : π.Out ≃ᵐ Out, ρ_k z = π.kernel.map e)
    (hmeas : ∀ B : Set Out, MeasurableSet B →
      ∃ g : ObsQuotient X Pi × ((s : Fin k) → Out) → ℝ≥0∞,
        Measurable g ∧ ∀ x z, ρ_k z x B = g (quotientMap Pi x, z)) :
    Kernel (ObsQuotient X Pi × ((s : Fin k) → Out)) Out :=
  let f (p : ObsQuotient X Pi × ((s : Fin k) → Out)) : Measure Out :=
    Quotient.lift (fun x ↦ ρ_k p.2 x) (fun x x' hxx' ↦ by
      obtain ⟨π, hπ, e, hEq⟩ := hρ_k p.2
      rw [hEq, Kernel.map_apply _ e.measurable, Kernel.map_apply _ e.measurable,
        (obsEquiv_iff.mp hxx') π hπ]) p.1
  { toFun := f
    measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
      obtain ⟨g, hg, hgx⟩ := hmeas B hB
      have heq : (fun p ↦ f p B) = g :=
        funext fun ⟨q, z⟩ ↦ Quotient.inductionOn q fun x ↦ hgx x z
      rwa [heq] }

private lemma map_adaptiveJointLawFrom (Pi : Set (ObserverChannel.{u, v} X))
    (K : Kernel X X) [IsMarkovKernel K] (hK : IsQuotientCompatible Pi K)
    (Out : Type w) [MeasurableSpace Out] :
    ∀ (T : ℕ) (ρ : (t : Fin (T + 1)) → ((s : Fin t) → Out) → Kernel X Out),
      IsAdmissibleAdaptivePolicy Pi Out ρ →
      (∀ t z, IsMarkovKernel (ρ t z)) →
      ∀ (μ₀ : Measure X) [IsProbabilityMeasure μ₀],
      ∃ ν : Measure (ObsQuotient X Pi × ((s : Fin (T + 1)) → Out)),
        (adaptiveJointLawFrom μ₀ K Out T ρ).map (Prod.map (quotientMap Pi) id) = ν ∧
        ∀ (K' : Kernel X X) [IsMarkovKernel K'] (hK' : IsQuotientCompatible Pi K'),
          inducedQuotientKernel Pi K hK = inducedQuotientKernel Pi K' hK' →
          ∀ (μ₀' : Measure X) [IsProbabilityMeasure μ₀'],
            μ₀.map (quotientMap Pi) = μ₀'.map (quotientMap Pi) →
            (adaptiveJointLawFrom μ₀' K' Out T ρ).map (Prod.map (quotientMap Pi) id) = ν := by
  intro T
  induction T with
  | zero =>
    intro ρ hρ hmk μ₀ _
    let q0 : Kernel (ObsQuotient X Pi) Out :=
      (quotStepObsKernel 0 (ρ 0) ((isAdmissibleAdaptivePolicy_iff.mp hρ).1 0)
        ((isAdmissibleAdaptivePolicy_iff.mp hρ).2 0)).comap
        (fun q ↦ (q, Fin.elim0)) (measurable_id.prodMk measurable_const)
    have hq0 : IsMarkovKernel q0 :=
      ⟨fun q ↦ Quotient.inductionOn q fun x ↦ (hmk 0 Fin.elim0).isProbabilityMeasure x⟩
    have hbase : ∀ (K1 : Kernel X X) (μ : Measure X) [IsProbabilityMeasure μ],
        (adaptiveJointLawFrom μ K1 Out 0 ρ).map (Prod.map (quotientMap Pi) id) =
          ((μ.map (quotientMap Pi)).bind (Kernel.id ×ₖ q0)).map
            (fun p ↦ (p.1, fun _ : Fin 1 ↦ p.2)) := by
      intro K1 μ _
      have h0 := hmk 0 Fin.elim0
      have hm1 : Measurable (fun p : X × Out ↦ (p.1, fun _ : Fin 1 ↦ p.2)) :=
        measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)
      have hm2 : Measurable (fun p : ObsQuotient X Pi × Out ↦ (p.1, fun _ : Fin 1 ↦ p.2)) :=
        measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)
      have hqp : Measurable (Prod.map (quotientMap Pi) (id : (Fin 1 → Out) → Fin 1 → Out)) :=
        (measurable_quotientMap Pi).prodMap measurable_id
      have hqp0 : Measurable (Prod.map (quotientMap Pi) (id : Out → Out)) :=
        (measurable_quotientMap Pi).prodMap measurable_id
      have hcomp : Prod.map (quotientMap Pi) (id : (Fin 1 → Out) → Fin 1 → Out) ∘
          (fun p : X × Out ↦ (p.1, fun _ : Fin 1 ↦ p.2)) =
          (fun p : ObsQuotient X Pi × Out ↦ (p.1, fun _ : Fin 1 ↦ p.2)) ∘
            Prod.map (quotientMap Pi) (id : Out → Out) := rfl
      rw [adaptiveJointLawFrom_zero, Measure.map_map hqp hm1, hcomp, ← Measure.map_map hm2 hqp0,
        Measure.map_bind (Kernel.id ×ₖ ρ 0 Fin.elim0).aemeasurable hqp0.aemeasurable]
      have hker : ∀ x : X,
          ((Kernel.id ×ₖ ρ 0 Fin.elim0) x).map (Prod.map (quotientMap Pi) (id : Out → Out)) =
            (Kernel.id ×ₖ q0) (quotientMap Pi x) := by
        intro x
        simp only [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
        rw [Measure.map_map hqp0 measurable_prodMk_left]
        rfl
      simp_rw [hker]
      rw [← Measure.bind_map (measurable_quotientMap Pi).aemeasurable
          (Kernel.id ×ₖ q0).aemeasurable,
        Measure.map_bind (Kernel.id ×ₖ q0).aemeasurable hm2.aemeasurable]
    refine ⟨((μ₀.map (quotientMap Pi)).bind (Kernel.id ×ₖ q0)).map
      (fun p ↦ (p.1, fun _ : Fin 1 ↦ p.2)), hbase K μ₀, ?_⟩
    intro K' _ _ _ μ₀' _ hμ₀
    rw [hbase K' μ₀', hμ₀]
  | succ n ih =>
    intro ρ hρ hmk μ₀ _
    have hρ1 := (isAdmissibleAdaptivePolicy_iff.mp hρ).1
    have hρ2 := (isAdmissibleAdaptivePolicy_iff.mp hρ).2
    have hρ_pref : IsAdmissibleAdaptivePolicy Pi Out
        (fun (t : Fin (n + 1)) z ↦ ρ t.castSucc z) :=
      isAdmissibleAdaptivePolicy_iff.mpr
        ⟨fun t z ↦ hρ1 t.castSucc z, fun t B hB ↦ hρ2 t.castSucc B hB⟩
    obtain ⟨ν_prev, hν_prev, hν_uniq⟩ :=
      ih (fun (t : Fin (n + 1)) z ↦ ρ t.castSucc z) hρ_pref (fun t z ↦ hmk t.castSucc z) μ₀
    have hmeas1 : ∀ B : Set Out, MeasurableSet B →
        Measurable (fun q : X × ((s : Fin (n + 1)) → Out) ↦ ρ (Fin.last (n + 1)) q.2 q.1 B) :=
      fun _ hB ↦ admissibleAdaptivePolicy_jointMeas hρ (Fin.last (n + 1)) hB
    let obsK : Kernel (X × ((s : Fin (n + 1)) → Out)) Out :=
      { toFun := fun q ↦ ρ (Fin.last (n + 1)) q.2 q.1
        measurable' := Measure.measurable_of_measurable_coe _ hmeas1 }
    have hobs : IsMarkovKernel obsK :=
      ⟨fun q ↦ (hmk (Fin.last (n + 1)) q.2).isProbabilityMeasure q.1⟩
    let quotObs := quotStepObsKernel (n + 1) (ρ (Fin.last (n + 1)))
      (hρ1 (Fin.last (n + 1))) (hρ2 (Fin.last (n + 1)))
    have hqobs : IsMarkovKernel quotObs := ⟨fun ⟨q, w⟩ ↦
      Quotient.inductionOn q fun y ↦ (hmk (Fin.last (n + 1)) w).isProbabilityMeasure y⟩
    let qstep : Kernel (ObsQuotient X Pi × ((s : Fin (n + 1)) → Out))
        (ObsQuotient X Pi × ((s : Fin (n + 2)) → Out)) :=
      ((inducedQuotientKernel Pi K hK ∥ₖ Kernel.id) ⊗ₖ
        (quotObs.comap Prod.snd measurable_snd)).map
        (fun q ↦ (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out)))
    have hqp : Measurable (Prod.map (quotientMap Pi) (id : (Fin (n + 2) → Out) → _)) :=
      (measurable_quotientMap Pi).prodMap measurable_id
    have hqp1 : Measurable (Prod.map (quotientMap Pi) (id : (Fin (n + 1) → Out) → _)) :=
      (measurable_quotientMap Pi).prodMap measurable_id
    have hstep_comm : ∀ (K1 : Kernel X X) [IsMarkovKernel K1] (hK1 : IsQuotientCompatible Pi K1),
        inducedQuotientKernel Pi K hK = inducedQuotientKernel Pi K1 hK1 →
        ∀ p : X × ((s : Fin (n + 1)) → Out),
          ((adaptiveStepKernel K1 Out n (ρ (Fin.last (n + 1)))) p).map
            (Prod.map (quotientMap Pi) id) = qstep (quotientMap Pi p.1, p.2) := by
      intro K1 _ hK1 hK1_eq ⟨x, z⟩
      rw [adaptiveStepKernel_eq_of_measurable K1 Out n (ρ (Fin.last (n + 1))) hmeas1]
      change (((((K1 ∥ₖ Kernel.id) ⊗ₖ obsK.comap Prod.snd measurable_snd).map _) (x, z))).map _ =
        qstep (quotientMap Pi x, z)
      rw [Kernel.map_apply _ measurable_prodFinSnoc, Measure.map_map hqp measurable_prodFinSnoc]
      dsimp only [qstep]
      rw [Kernel.map_apply _ measurable_prodFinSnoc]
      have hcomp_eq : (((K1 ∥ₖ Kernel.id) ⊗ₖ obsK.comap Prod.snd measurable_snd) (x, z)).map
          (Prod.map (Prod.map (quotientMap Pi) id) id) =
          ((inducedQuotientKernel Pi K hK ∥ₖ Kernel.id) ⊗ₖ
            quotObs.comap Prod.snd measurable_snd) (quotientMap Pi x, z) := by
        ext S hS
        rw [Measure.map_apply (hqp1.prodMap measurable_id) hS,
          Kernel.compProd_apply ((hqp1.prodMap measurable_id) hS), Kernel.compProd_apply hS,
          Kernel.parallelComp_apply, Kernel.parallelComp_apply, Kernel.id_apply, hK1_eq,
          inducedQuotientKernel_apply]
        have hm_id : Measurable (fun y : X ↦ (y, z)) := measurable_id.prodMk measurable_const
        have hm_q0 : Measurable (fun q : ObsQuotient X Pi ↦ (q, z)) :=
          measurable_id.prodMk measurable_const
        have hm_q := hm_q0.comp (measurable_quotientMap Pi)
        rw [Measure.prod_dirac, Measure.prod_dirac,
          Measure.map_map hm_q0 (measurable_quotientMap Pi),
          lintegral_map (Kernel.measurable_kernel_prodMk_left'
            ((hqp1.prodMap measurable_id) hS) (x, z)) hm_id,
          lintegral_map (Kernel.measurable_kernel_prodMk_left' hS (quotientMap Pi x, z)) hm_q]
        exact lintegral_congr fun y ↦ by
          simp only [Kernel.comap_apply, obsK, quotObs, quotStepObsKernel]; rfl
      rw [← hcomp_eq, Measure.map_map measurable_prodFinSnoc (hqp1.prodMap measurable_id)]
      rfl
    have hbind : ∀ (K1 : Kernel X X) [IsMarkovKernel K1] (hK1 : IsQuotientCompatible Pi K1),
        inducedQuotientKernel Pi K hK = inducedQuotientKernel Pi K1 hK1 →
        ∀ (μ : Measure X) [IsProbabilityMeasure μ],
          (adaptiveJointLawFrom μ K1 Out (n + 1) ρ).map (Prod.map (quotientMap Pi) id) =
            ((adaptiveJointLawFrom μ K1 Out n (fun t z ↦ ρ t.castSucc z)).map
              (Prod.map (quotientMap Pi) id)).bind qstep := by
      intro K1 _ hK1 hK1_eq μ _
      rw [adaptiveJointLawFrom_succ, Measure.map_bind
        (adaptiveStepKernel K1 Out n (ρ (Fin.last (n + 1)))).aemeasurable hqp.aemeasurable]
      simp_rw [hstep_comm K1 hK1 hK1_eq]
      exact (Measure.bind_map hqp1.aemeasurable qstep.aemeasurable).symm
    refine ⟨ν_prev.bind qstep, ?_, ?_⟩
    · rw [hbind K hK rfl μ₀, hν_prev]
    · intro K' _ hK' hK'_eq μ₀' _ hμ₀
      rw [hbind K' hK' hK'_eq μ₀', hν_uniq K' hK' hK'_eq μ₀' hμ₀]

/-- **Adaptive observer lifting**: under the hypotheses of quotient trace lifting, any admissible
adaptive observer policy `ρ` depending on the transcript prefix `Z_{<t}` induces identical
adaptive transcript distributions in both experiments. -/
theorem adaptive_observer_lifting (Exp₀ Exp₁ : OQSGExperiment.{u, v} X)
    [IsMarkovKernel Exp₀.K] [IsMarkovKernel Exp₁.K]
    (hK₀ : IsQuotientCompatible Exp₀.Pi Exp₀.K)
    (hK₁ : IsQuotientCompatible Exp₀.Pi Exp₁.K)
    (hx₀ : quotientMap Exp₀.Pi Exp₀.x₀ = quotientMap Exp₀.Pi Exp₁.x₀)
    (hKbar : inducedQuotientKernel Exp₀.Pi Exp₀.K hK₀ =
      inducedQuotientKernel Exp₀.Pi Exp₁.K hK₁)
    (hPi : IsMarkovObserverClass Exp₀.Pi)
    (Out : Type w) [MeasurableSpace Out]
    (ρ : (t : Fin (Exp₀.T + 1)) → ((s : Fin t) → Out) → Kernel X Out)
    (hρ : IsAdmissibleAdaptivePolicy Exp₀.Pi Out ρ) :
    adaptiveTranscriptLaw Exp₀ Out ρ =
      (adaptiveJointLawFrom (Measure.dirac Exp₁.x₀) Exp₁.K Out Exp₀.T ρ).map Prod.snd := by
  have hmk : ∀ t z, IsMarkovKernel (ρ t z) := fun t z ↦ by
    rcases (isAdmissibleAdaptivePolicy_iff.mp hρ).1 t z with ⟨π, hπ, e, hEq⟩
    have hπmk := (isMarkovObserverClass_iff.mp hPi) π hπ
    rw [hEq]
    exact Kernel.IsMarkovKernel.map _ e.measurable
  obtain ⟨ν, hν₀, hν_uniq⟩ :=
    map_adaptiveJointLawFrom Exp₀.Pi Exp₀.K hK₀ Out Exp₀.T ρ hρ hmk (Measure.dirac Exp₀.x₀)
  have hν₁ := hν_uniq Exp₁.K hK₁ hKbar (Measure.dirac Exp₁.x₀) (by
    rw [Measure.map_dirac' (measurable_quotientMap Exp₀.Pi),
      Measure.map_dirac' (measurable_quotientMap Exp₀.Pi), hx₀])
  have hqp : Measurable (Prod.map (quotientMap Exp₀.Pi) (id : (Fin (Exp₀.T + 1) → Out) → _)) :=
    (measurable_quotientMap Exp₀.Pi).prodMap measurable_id
  have hsnd : (Prod.snd : ObsQuotient X Exp₀.Pi × ((s : Fin (Exp₀.T + 1)) → Out) →
      (s : Fin (Exp₀.T + 1)) → Out) ∘ Prod.map (quotientMap Exp₀.Pi) id = Prod.snd := rfl
  rw [adaptiveTranscriptLaw_def, ← hsnd, ← Measure.map_map measurable_snd hqp, hν₀, ← hν₁,
    Measure.map_map measurable_snd hqp, hsnd]

end TraceLifting

end Papers.arxiv_2607_03610
