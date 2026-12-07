module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Farhad Farokhi, "Measuring
   Information Leakage in Non-stochastic Brute-Force Guessing", arXiv:2107.01113 (v1),
   https://arxiv.org/abs/2107.01113. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Nonstochastic.ChannelSuprema
public import Papers.arxiv_2107_01113.LeakageAndVoting

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# One-Shot Maximin Information, Stochastic Bridge, Capacity, and Quantization

Formalization of Section V-A (non-stochastic one-shot guessing, maximin information on the
majority-vote channel, and zero-error capacity bounds), Section V-B (stochastic maximal leakage,
Sibson order-$\infty$ mutual information bridge, fixed-input kernel suprema, and channel suprema
comparison), Section VI (uniform quantizer distortion, non-stochastic and stochastic leakage
monotonicity, strict privacy-utility separation witness, and pointwise/step-size
counterexamples), and Appendix A (axiomatic properties and DPI counterexample) from Ni Ding and
Farhad Farokhi, *"Measuring Information Leakage in Non-stochastic Brute-Force Guessing"*
(`arXiv:2107.01113v1`).

## Main declarations

- **Section V-A, Proposition 5 & Example 2 (One-shot maximin information)**:
  `maximinInfoBase_bounds_oneShot`, `maximinInfo_bounds_oneShot`, `overlapConnected_id_iff`,
  `overlapPartition_majorityVote`, `maximinInfoBase_majorityVote_eq_one`,
  `maximinInfo_majorityVote_eq_log_two`, `maximinInfoBase_majorityVote_lt_maximal_of_ge_two`.
- **Section V-A, Remark 2 (Zero-error capacity bounds)**:
  `zeroErrorCapacity_le_sup_maximalLeakageBase`, `zeroErrorCapacity_le_sup_maximalLeakage`,
  `zeroErrorCapacity_identifiable_bound`.
- **Section V-B (Stochastic maximal leakage, Sibson bridge, and channel suprema)**:
  `stochasticMaximalLeakageBase_eval`, `stochasticMaximalLeakage_eval`,
  `stochasticMaximalLeakage_eq_sibson_top`, `sup_stochasticMaximalLeakageBase_kernel`,
  `sup_stochasticMaximalLeakage_kernel`, `sup_stochasticMaximalLeakageBase_kernel_fullSupport`,
  `sup_stochasticMaximalLeakage_kernel_fullSupport`, `sup_stochasticMaximalLeakage_fullSupport`,
  `channel_suprema_comparison_eq9`.
- **Section VI & Appendix A (Uniform quantizer tradeoffs, counterexamples, and axioms)**:
  `quantizer_distortion_bound`, `quantizer_nonstochastic_tradeoff`,
  `quantizer_stochastic_tradeoff`, `exists_quantizer_strict_privacy_utility_witness`,
  `sec6_pointwise_stochastic_le_maximin_counterexample`,
  `quantizer_step_size_nonmonotone_counterexample`, `axiomatic_properties_summary`,
  `appA_dpi_equality_counterexample`.

## Formalization Notes

4. **Section V-B, Equation (9) and Channel Suprema Displays (`arXiv:2107.01113v1`, lines 590–605)**:
   Line 592 omits the logarithm in $\min\{|\llbracket X \rrbracket|, |\llbracket Y \rrbracket|\}$
   (the value is $\min\{\log |\mathrm{supp}(P_X)|, \log |\mathbb{Y}|\}$). In addition, line 596
   states $\sup_{\llbracket Y \mid X \rrbracket} \mathcal{L}_\star(X \to Y) = H_0(X)$, which fails
   when $|\mathbb{Y}| = 1$ and $|\mathbb{X}| \ge 2$ (where every nonempty channel is constant and
   yields leakage $0 < \log |\mathbb{X}|$), and line 605 omits cardinality bars in
   $\llbracket X \rrbracket \le \llbracket Y \rrbracket$; equality
   $\sup_{\llbracket Y \mid X \rrbracket} I_\star(X; Y) =
   \sup_{\llbracket Y \mid X \rrbracket} \mathcal{L}_\star(X \to Y)$ holds if and only if
   $|\mathbb{X}| \le |\mathbb{Y}|$ or $|\mathbb{Y}| = 1$ (see
   `sec6_pointwise_stochastic_le_maximin_counterexample` and `channel_suprema_comparison_eq9`).
5. **Section VI, Pointwise Comparison (`arXiv:2107.01113v1`, line 638)**: Line 638 claims that
   Equation (9) implies $\widetilde{\mathcal{L}}_\star(X \to \hat{Y}) \le I_\star(X; \hat{Y})$
   pointwise. A full-support binary symmetric distribution on $\mathrm{Bool} \times \mathrm{Bool}$
   with diagonal entries $3 / 8$ and off-diagonal entries $1 / 8$ quantized at $\delta = 1$ gives
   $I_\star(X; \hat{Y}_1) = 0 < \log(3 / 2) = \widetilde{\mathcal{L}}_\star(X \to \hat{Y}_1)$
   (`sec6_pointwise_stochastic_le_maximin_counterexample`).
6. **Section VI, Quantizer Step-Size and Maximum-Distortion Monotonicity (`arXiv:2107.01113v1`,
   lines 629–634)**: Monotonicity of $\mathcal{L}_\star(X \to \hat{Y}_\delta)$,
   $I_\star(X; \hat{Y}_\delta)$, and $\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_\delta)$ holds
   for positive integer step-size multiples $\delta' = m\delta$ ($m \in \mathbb{N}_{\ge 1}$, proved
   in `quantizer_nonstochastic_tradeoff` and `quantizer_stochastic_tradeoff`), but fails for
   arbitrary real step sizes $0 < \delta_1 < \delta_2$ and under increasing maximum distortion
   (`quantizer_step_size_nonmonotone_counterexample`, where $\delta_1 = 7/10 < \delta_2 = 1$ on
   $Y \in \{4/5, 6/5\}$ increases both maximum distortion from $1/4$ to $3/10$ and all three
   leakage measures from $0$ to $\log 2$).
7. **Appendix A, Data Processing Inequality Misprint (`arXiv:2107.01113v1`, line 680)**: Item R3(a)
   misprints the data processing inequality for a Markov chain $X - Y - Z$ as the equality
   $\mathcal{L}(X \to Y) = \min\{\mathcal{L}(X \to Z), \mathcal{L}(Y \to Z)\}$ rather than the
   inequality $\mathcal{L}(X \to Z) \le \min\{\mathcal{L}(X \to Y), \mathcal{L}(Y \to Z)\}$
   (`appA_dpi_equality_counterexample` and `axiomatic_properties_summary`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open PaperLib.InformationTheory InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2107_01113

/-! ### Section V-A: Non-Stochastic One-Shot Guessing and Maximin Information -/

section OneShotAndCapacity

variable {Ω α β : Type*}

/-- **Base-$b$ maximal guessing leakage bounds one-shot maximin information** ($b > 1$):
$I_{\star, b}(X; Y) =
\sup_{U : U - X - Y,\, |\llbracket U \mid Y = y \rrbracket| = 1\,\forall y}
\mathcal{L}_b(U \to Y) \le \mathcal{L}_{\star, b}(X \to Y)$. -/
theorem maximinInfoBase_bounds_oneShot {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfoBase b X Y hX =
      sSup { r : ℝ | ∃ (U : Ω → ℕ) (hU : (marginalRange U).Finite),
        UncertainMarkov U X Y ∧
        (∀ y ∈ marginalRange Y, (condFinset U Y hU y).card = 1) ∧
        r = guessingLeakageBase b U Y hU hY } ∧
      maximinInfoBase b X Y hX ≤ maximalGuessingLeakageBase b X Y hX hY :=
  ⟨maximinInfoBase_eq_sup_oneShot_markov hb X Y hX hY,
    maximinInfoBase_le_maximalGuessingLeakageBase hb X Y hX hY⟩

/-- **Maximal guessing leakage bounds one-shot maximin information**:
$I_\star(X; Y) =
\sup_{U : U - X - Y,\, |\llbracket U \mid Y = y \rrbracket| = 1\,\forall y}
\mathcal{L}(U \to Y) \le \mathcal{L}_\star(X \to Y)$. -/
theorem maximinInfo_bounds_oneShot
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfo X Y hX =
      sSup { r : ℝ | ∃ (U : Ω → ℕ) (hU : (marginalRange U).Finite),
        UncertainMarkov U X Y ∧
        (∀ y ∈ marginalRange Y, (condFinset U Y hU y).card = 1) ∧
        r = guessingLeakage U Y hU hY } ∧
      maximinInfo X Y hX ≤ maximalGuessingLeakage X Y hX hY :=
  ⟨maximinInfo_eq_sup_oneShot_markov X Y hX hY,
    maximinInfo_le_maximalGuessingLeakage X Y hX hY⟩

/-- For any deterministic channel $f : \alpha \to \beta$, two inputs $x, x' \in \alpha$ are
overlap-connected under `(id, f)` if and only if $f(x) = f(x')$. -/
theorem overlapConnected_id_iff (f : α → β) (x x' : α) :
    OverlapConnected (id : α → α) f x x' ↔ f x = f x' := by
  constructor
  · intro h
    rw [overlapConnected_def] at h
    rcases h with ⟨n, y, _, hx, hx', hover⟩
    rcases (mem_condRange _ _ _ _).mp hx with ⟨_, rfl, hy₀⟩
    rcases (mem_condRange _ _ _ _).mp hx' with ⟨_, rfl, hyn⟩
    have hconst : ∀ i : ℕ, (hi : i < n + 1) → y ⟨i, hi⟩ = y 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          obtain ⟨w, hw₁, hw₂⟩ := hover ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          rcases (mem_condRange _ _ _ _).mp hw₁ with ⟨a, haw, ha⟩
          rcases (mem_condRange _ _ _ _).mp hw₂ with ⟨b, hbw, hb⟩
          have hab : a = b := haw.trans hbw.symm
          calc
            y ⟨k + 1, hk⟩ = f b := hb.symm
            _ = f a := hab ▸ rfl
            _ = y ⟨k, Nat.lt_of_succ_lt hk⟩ := ha
            _ = y 0 := ih (Nat.lt_of_succ_lt hk)
    dsimp only [id_eq]
    rw [hy₀, hyn, hconst n (Nat.lt_succ_self n)]
  · intro hfx
    rw [overlapConnected_def]
    exact ⟨0, fun _ ↦ f x, fun _ ↦ ⟨x, rfl⟩, ⟨x, rfl, rfl⟩, ⟨x', rfl, hfx.symm⟩,
      fun i ↦ i.elim0⟩

/-- For $n \ge 1$ voters, the overlap partition $\llbracket X \mid Y \rrbracket_\star$ of the
majority-vote channel consists of the two threshold level sets
$\{x \mid \mathfrak{q}(x) = 0\}$ and $\{x \mid \mathfrak{q}(x) = 1\}$. -/
theorem overlapPartition_majorityVote {n : ℕ} (hn : 1 ≤ n) :
    overlapPartition (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) =
      { {x : Fin n → Fin 2 | majorityVoteThreshold n x = 0},
        {x : Fin n → Fin 2 | majorityVoteThreshold n x = 1} } := by
  ext A
  rw [mem_overlapPartition]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, _, rfl⟩
    have hq : majorityVoteThreshold n x = 0 ∨ majorityVoteThreshold n x = 1 := by omega
    rcases hq with hx | hx
    · left
      ext x'
      rw [mem_overlapClass, overlapConnected_id_iff, hx]
      simp [eq_comm]
    · right
      ext x'
      rw [mem_overlapClass, overlapConnected_id_iff, hx]
      simp [eq_comm]
  · rintro (rfl | rfl)
    · refine ⟨fun _ ↦ 0, ⟨fun _ ↦ 0, rfl⟩, ?_⟩
      ext x'
      rw [mem_overlapClass, overlapConnected_id_iff, majorityVoteThreshold_zero n hn]
      simp [eq_comm]
    · refine ⟨fun _ ↦ 1, ⟨fun _ ↦ 1, rfl⟩, ?_⟩
      ext x'
      rw [mem_overlapClass, overlapConnected_id_iff, majorityVoteThreshold_one n]
      simp [eq_comm]

/-- **One-shot maximin information of the majority-vote channel**: for every $n \ge 1$,
$I_{\star, 2}(X; Y) = 1$ (independent of $n$). -/
theorem maximinInfoBase_majorityVote_eq_one {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    maximinInfoBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
      (majorityVoteThreshold n) hX = 1 := by
  let A₀ : Set (Fin n → Fin 2) := {x | majorityVoteThreshold n x = 0}
  let A₁ : Set (Fin n → Fin 2) := {x | majorityVoteThreshold n x = 1}
  have hne : A₀ ≠ A₁ := by
    intro heq
    have h0 : majorityVoteThreshold n (fun _ ↦ 0) = 0 := majorityVoteThreshold_zero n hn
    have h0' : (fun _ : Fin n ↦ (0 : Fin 2)) ∈ A₀ := h0
    rw [heq] at h0'
    have h1 : majorityVoteThreshold n (fun _ ↦ 0) = 1 := h0'
    rw [h0] at h1
    contradiction
  have hcoe :
      (overlapPartitionFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX : Set (Set (Fin n → Fin 2))) =
        ({A₀, A₁} : Finset (Set (Fin n → Fin 2))) := by
    rw [coe_overlapPartitionFinset, overlapPartition_majorityVote hn]
    simp [A₀, A₁]
  have hfin :
      overlapPartitionFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX = {A₀, A₁} :=
    Finset.coe_inj.mp hcoe
  rw [maximinInfoBase_def, hfin, Finset.card_pair hne]
  norm_num

/-- **Natural-logarithm maximin information of the majority-vote channel**: for every $n \ge 1$,
$I_\star(X; Y) = \log 2$. -/
theorem maximinInfo_majorityVote_eq_log_two {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    maximinInfo (id : (Fin n → Fin 2) → (Fin n → Fin 2))
      (majorityVoteThreshold n) hX = Real.log 2 := by
  have h := maximinInfoBase_majorityVote_eq_one hn hX
  rw [maximinInfoBase_eq_div_log] at h
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  exact (div_eq_one_iff_eq hlog2).mp h

/-- For every $n \ge 2$, the one-shot maximin information $I_{\star, 2}(X; Y) = 1$ of the
majority-vote channel is strictly less than the brute-force maximal guessing leakage
$\mathcal{L}_{\star, 2}(X \to Y)$. -/
theorem maximinInfoBase_majorityVote_lt_maximal_of_ge_two {n : ℕ} (hn : 2 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    maximinInfoBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX <
      maximalGuessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX hY := by
  rw [maximinInfoBase_majorityVote_eq_one (by omega) hX]
  have h1 :
      maximalGuessingLeakageBase 2 (id : (Fin 1 → Fin 2) → (Fin 1 → Fin 2))
        (majorityVoteThreshold 1) (Set.toFinite _) (Set.toFinite _) = 1 := by
    rw [maximalGuessingLeakageBase_majorityVote_eq le_rfl]
    norm_num
  rw [← h1]
  exact maximalGuessingLeakageBase_majorityVote_strictMono le_rfl (by omega)
    (Set.toFinite _) (Set.toFinite _) hX hY

/-- **Zero-error capacity upper bound via maximal guessing leakage** ($b > 1$):
$C_{0, b}^{(1)}(K) \le
\sup_{\emptyset \ne S \subseteq \alpha} \mathcal{L}_{\star, b}(X_S \to Y_S)$. -/
theorem zeroErrorCapacity_le_sup_maximalLeakageBase
    {b : ℝ} (hb : 1 < b) (K : α → Finset β) [Finite α] [Nonempty α]
    (hK : ∀ x, (K x).Nonempty) :
    singleLetterZeroErrorCapBase b K ≤
      sSup { r : ℝ | ∃ (S : Finset α) (hS : S.Nonempty) (hK' : ∀ x ∈ S, (K x).Nonempty),
        let _ := nonempty_uncertainChannelOmega hS hK'
        r = maximalGuessingLeakageBase b (uncertainChannelInput K S)
          (uncertainChannelOutput K S) (uncertainChannelInput_finite K S)
          (uncertainChannelOutput_finite K S) } :=
  singleLetterZeroErrorCapBase_le_sup_maximalGuessingLeakageBase hb K hK

/-- **Natural-logarithm zero-error capacity upper bound via maximal guessing leakage**:
$C_0^{(1)}(K) \le
\sup_{\emptyset \ne S \subseteq \alpha} \mathcal{L}_\star(X_S \to Y_S)$. -/
theorem zeroErrorCapacity_le_sup_maximalLeakage
    (K : α → Finset β) [Finite α] [Nonempty α] (hK : ∀ x, (K x).Nonempty) :
    singleLetterZeroErrorCap K ≤
      sSup { r : ℝ | ∃ (S : Finset α) (hS : S.Nonempty) (hK' : ∀ x ∈ S, (K x).Nonempty),
        let _ := nonempty_uncertainChannelOmega hS hK'
        r = maximalGuessingLeakage (uncertainChannelInput K S)
          (uncertainChannelOutput K S) (uncertainChannelInput_finite K S)
          (uncertainChannelOutput_finite K S) } :=
  singleLetterZeroErrorCap_le_sup_maximalGuessingLeakage K hK

/-- **Zero-error capacity bound under $\varepsilon$-non-stochastic identifiability**: if the
full-input channel pair $(X_\alpha, Y_\alpha)$ is $\varepsilon$-identifiable, then
$C_0^{(1)}(K) \le \log\bigl(|\alpha|(1 - e^{-\varepsilon}) + 1\bigr)$. -/
theorem zeroErrorCapacity_identifiable_bound
    {ε : ℝ} (K : α → Finset β) [Fintype α] [Nonempty α]
    (hK : ∀ x, (K x).Nonempty)
    (hId :
      let _ := nonempty_uncertainChannelOmega
        (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty) (fun x _ ↦ hK x)
      IsNonstochasticIdentifiable ε (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ)) :
    singleLetterZeroErrorCap K ≤
      Real.log (Fintype.card α * (1 - Real.exp (-ε)) + 1) :=
  singleLetterZeroErrorCap_le_of_identifiable K hK hId

end OneShotAndCapacity

/-! ### Section V-B: Stochastic Maximal Leakage, Sibson Bridge, and Channel Suprema -/

section StochasticBridgeSection

/-- **Issa–Wagner–Kamath closed-form formula for base-$b$ stochastic maximal leakage** ($b > 1$):
$\widetilde{\mathcal{L}}_{\star, b}(P_{XY}) =
\log_b\Bigl(\sum_{y \in \beta} \max_{x \in \mathrm{supp}(P_X)} P_{Y \mid X}(y \mid x)\Bigr)$. -/
theorem stochasticMaximalLeakageBase_eval {α β : Type*} [Fintype α] [Fintype β]
    {b : ℝ} (hb : 1 < b) (P : PMF (α × β)) :
    stochasticMaximalLeakageBase b P =
      Real.logb b (∑ y : β, ⨆ x : α,
        if P.map Prod.fst x = 0 then 0 else (P (x, y)).toReal / (P.map Prod.fst x).toReal) :=
  stochasticMaximalLeakageBase_eq hb P

/-- **Issa–Wagner–Kamath closed-form formula for stochastic maximal leakage**:
$\widetilde{\mathcal{L}}_\star(P_{XY}) =
\log\Bigl(\sum_{y \in \beta} \max_{x \in \mathrm{supp}(P_X)} P_{Y \mid X}(y \mid x)\Bigr)$. -/
theorem stochasticMaximalLeakage_eval {α β : Type*} [Fintype α] [Fintype β] (P : PMF (α × β)) :
    stochasticMaximalLeakage P =
      Real.log (∑ y : β, ⨆ x : α,
        if P.map Prod.fst x = 0 then 0 else (P (x, y)).toReal / (P.map Prod.fst x).toReal) :=
  stochasticMaximalLeakage_eq P

/-- **Coincidence of stochastic maximal leakage with Sibson $\infty$-mutual information**:
$I_\infty(\mu_X, \kappa_{Y \mid X}) = \widetilde{\mathcal{L}}_\star(P_{XY})$. -/
theorem stochasticMaximalLeakage_eq_sibson_top {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : PMF (α × β)) :
    sibsonMutualInfo ⊤ (P.map Prod.fst).toMeasure (condKernel P) =
      ENNReal.ofReal (stochasticMaximalLeakage P) :=
  sibsonMutualInfo_top_eq_stochasticMaximalLeakage P

/-- **Fixed-input stochastic channel kernel supremum** (base $b > 1$): for any fixed input
distribution $P_X : \mathrm{PMF}\,\alpha$, maximizing
$\widetilde{\mathcal{L}}_{\star, b}(P_X \otimes W)$ over all stochastic transition kernels
$W : \alpha \to \mathrm{PMF}\,\beta$ yields
$\min\{\log_b |\mathrm{supp}(P_X)|, \log_b |\beta|\}$. -/
theorem sup_stochasticMaximalLeakageBase_kernel {α β : Type*}
    [Fintype α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b)
    (PX : PMF α) [DecidablePred (fun x : α ↦ PX x ≠ 0)] :
    sSup { r : ℝ | ∃ W : α → PMF β,
      r = stochasticMaximalLeakageBase b (jointPMFOfKernel PX W) } =
      min (Real.logb b (Finset.univ.filter (fun x : α ↦ PX x ≠ 0)).card)
        (Real.logb b (Fintype.card β)) :=
  sup_stochasticMaximalLeakageBase_kernel_eq hb PX

/-- **Fixed-input stochastic channel kernel supremum** (Section V-B): for any fixed input
distribution $P_X : \mathrm{PMF}\,\alpha$, maximizing $\widetilde{\mathcal{L}}_\star(P_X \otimes W)$
over all stochastic transition kernels $W : \alpha \to \mathrm{PMF}\,\beta$ yields
$\min\{\log |\mathrm{supp}(P_X)|, \log |\beta|\}$. -/
theorem sup_stochasticMaximalLeakage_kernel {α β : Type*}
    [Fintype α] [Fintype β] [Nonempty β]
    (PX : PMF α) [DecidablePred (fun x : α ↦ PX x ≠ 0)] :
    sSup { r : ℝ | ∃ W : α → PMF β,
      r = stochasticMaximalLeakage (jointPMFOfKernel PX W) } =
      min (Real.log (Finset.univ.filter (fun x : α ↦ PX x ≠ 0)).card)
        (Real.log (Fintype.card β)) :=
  sup_stochasticMaximalLeakage_kernel_eq PX

/-- **Full-support fixed-input stochastic channel kernel supremum** (base $b > 1$): when
$\mathrm{supp}(P_X) = \alpha$, maximizing $\widetilde{\mathcal{L}}_{\star, b}(P_X \otimes W)$
over all transition kernels $W : \alpha \to \mathrm{PMF}\,\beta$ yields
$\min\{\log_b |\alpha|, \log_b |\beta|\}$. -/
theorem sup_stochasticMaximalLeakageBase_kernel_fullSupport {α β : Type*}
    [Fintype α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b)
    (PX : PMF α) (hsupp : PX.support = Set.univ) :
    sSup { r : ℝ | ∃ W : α → PMF β,
      r = stochasticMaximalLeakageBase b (jointPMFOfKernel PX W) } =
      min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)) :=
  sup_stochasticMaximalLeakageBase_kernel_eq_of_fullSupport hb PX hsupp

/-- **Full-support fixed-input stochastic channel kernel supremum** (Section V-B): when
$\mathrm{supp}(P_X) = \alpha$, maximizing $\widetilde{\mathcal{L}}_\star(P_X \otimes W)$
over all transition kernels $W : \alpha \to \mathrm{PMF}\,\beta$ yields
$\min\{\log |\alpha|, \log |\beta|\}$. -/
theorem sup_stochasticMaximalLeakage_kernel_fullSupport {α β : Type*}
    [Fintype α] [Fintype β] [Nonempty β]
    (PX : PMF α) (hsupp : PX.support = Set.univ) :
    sSup { r : ℝ | ∃ W : α → PMF β,
      r = stochasticMaximalLeakage (jointPMFOfKernel PX W) } =
      min (Real.log (Fintype.card α)) (Real.log (Fintype.card β)) :=
  sup_stochasticMaximalLeakage_kernel_eq_of_fullSupport PX hsupp

/-- **Worst-case stochastic channel leakage**: maximizing $\widetilde{\mathcal{L}}_\star(P_{XY})$
over all joint distributions with full input support $\mathrm{supp}(P_X) = \alpha$ (or over all
joint distributions) yields $\min\{\log |\alpha|, \log |\beta|\}$. -/
theorem sup_stochasticMaximalLeakage_fullSupport {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    sSup { r : ℝ | ∃ P : PMF (α × β),
        (P.map Prod.fst).support = Set.univ ∧ r = stochasticMaximalLeakage P } =
      min (Real.log (Fintype.card α)) (Real.log (Fintype.card β)) :=
  sup_stochasticMaximalLeakage_fullSupport_eq

/-- **Channel suprema comparison** (Equation (9)):
$$\sup_{P_{XY}} \widetilde{\mathcal{L}}_\star(P_{XY})
  = \sup_{P_{XY} : \mathrm{supp}(P_X) = \alpha} \widetilde{\mathcal{L}}_\star(P_{XY})
  = \sup_W \widetilde{\mathcal{L}}_\star(P_X \otimes W)
  = \sup_K I_\star(X_K; Y_K)
  \le \sup_K \mathcal{L}_\star(X_K \to Y_K),$$
for every full-support input law $P_X$, with equality
$\sup_K I_\star(X_K; Y_K) = \sup_K \mathcal{L}_\star(X_K \to Y_K)$
if and only if $|\alpha| \le |\beta|$ or $|\beta| = 1$. -/
theorem channel_suprema_comparison_eq9 {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    let supStoch := sSup { r : ℝ | ∃ P : PMF (α × β), r = stochasticMaximalLeakage P }
    let supStochFull := sSup { r : ℝ | ∃ P : PMF (α × β),
      (P.map Prod.fst).support = Set.univ ∧ r = stochasticMaximalLeakage P }
    let supMaximin := sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximinInfo (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ) }
    let supMaximal := sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximalGuessingLeakage (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) }
    supStoch = supStochFull ∧
      (∀ PX : PMF α, PX.support = Set.univ →
        sSup { r : ℝ | ∃ W : α → PMF β,
          r = stochasticMaximalLeakage (jointPMFOfKernel PX W) } = supStochFull) ∧
      supStochFull = supMaximin ∧
      supMaximin ≤ supMaximal ∧
      (supMaximin = supMaximal ↔ Fintype.card α ≤ Fintype.card β ∨ Fintype.card β = 1) :=
  channel_suprema_comparison

end StochasticBridgeSection

/-! ### Section VI & Appendix A: Uniform Quantization, Counterexample, and Axioms -/

section QuantizerAndAxioms

/-- **Uniform scalar quantizer distortion bounds** (Equation (10), $\delta > 0$):
$|y - \hat{c}_\delta(y)| \le \delta / 2$ for every $y \in \mathbb{R}$, and
$\max_{y \in \llbracket Y \rrbracket} |y - \hat{c}_\delta(y)| \le \delta / 2$ for any
real-valued uncertain variable $Y$ with finite nonempty range. -/
theorem quantizer_distortion_bound {Ω : Type*} [Nonempty Ω] {δ : ℝ} (hδ : 0 < δ)
    (Y : Ω → ℝ) (hY : (marginalRange Y).Finite) :
    (∀ y : ℝ, |y - uniformQuantizer δ y| ≤ δ / 2) ∧
      (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
        (fun y ↦ |y - uniformQuantizer δ y|) ≤ δ / 2 :=
  ⟨fun y ↦ abs_sub_uniformQuantizer_le hδ y,
    sup_abs_sub_uniformQuantizer_le hδ Y hY⟩

/-- **Privacy-utility tradeoff for non-stochastic leakages under uniform quantization**
(Figures 2(a)–(b)): for any uncertain variables $X : \Omega \to \alpha$ and
$Y : \Omega \to \mathbb{R}$ with finite ranges, step size $\delta \in \mathbb{R}$, and integer
step-size multiplier $m : \mathbb{N}$,
1. $I_\star(X; \hat{c}_\delta \circ Y) \le \mathcal{L}_\star(X \to \hat{c}_\delta \circ Y)$,
2. $\mathcal{L}_\star(X \to \hat{c}_{m\delta} \circ Y) \le
   \mathcal{L}_\star(X \to \hat{c}_\delta \circ Y) \le \mathcal{L}_\star(X \to Y)$, and
3. $I_\star(X; \hat{c}_{m\delta} \circ Y) \le
   I_\star(X; \hat{c}_\delta \circ Y) \le I_\star(X; Y)$. -/
theorem quantizer_nonstochastic_tradeoff {Ω α : Type*} [Nonempty Ω]
    (m : ℕ) (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ)
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfo X (uniformQuantizer δ ∘ Y) hX ≤
        maximalGuessingLeakage X (uniformQuantizer δ ∘ Y)
          hX (marginalRange_finite_comp (uniformQuantizer δ) hY) ∧
      maximalGuessingLeakage X (uniformQuantizer ((m : ℝ) * δ) ∘ Y)
        hX (marginalRange_finite_comp (uniformQuantizer ((m : ℝ) * δ)) hY) ≤
        maximalGuessingLeakage X (uniformQuantizer δ ∘ Y)
          hX (marginalRange_finite_comp (uniformQuantizer δ) hY) ∧
      maximalGuessingLeakage X (uniformQuantizer δ ∘ Y)
        hX (marginalRange_finite_comp (uniformQuantizer δ) hY) ≤
        maximalGuessingLeakage X Y hX hY ∧
      maximinInfo X (uniformQuantizer ((m : ℝ) * δ) ∘ Y) hX ≤
        maximinInfo X (uniformQuantizer δ ∘ Y) hX ∧
      maximinInfo X (uniformQuantizer δ ∘ Y) hX ≤ maximinInfo X Y hX :=
  ⟨maximinInfo_le_maximalGuessingLeakage X (uniformQuantizer δ ∘ Y)
      hX (marginalRange_finite_comp (uniformQuantizer δ) hY),
    maximalGuessingLeakage_uniformQuantizer_mul_le m δ X Y hX hY,
    maximalGuessingLeakage_uniformQuantizer_le δ X Y hX hY,
    maximinInfo_uniformQuantizer_mul_le m δ X Y hX,
    maximinInfo_uniformQuantizer_le δ X Y hX⟩

/-- **Privacy-utility tradeoff for stochastic maximal leakage under uniform quantization**
(Figure 3): for any joint probability mass function $P_{XY}$ on finite alphabets
$\alpha \times \beta$, real observable $\mathrm{val} : \beta \to \mathbb{R}$, step size
$\delta \in \mathbb{R}$, and integer multiplier $m : \mathbb{N}$,
$\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_{m\delta}) \le
\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_\delta) \le
\widetilde{\mathcal{L}}_\star(X \to Y)$. -/
theorem quantizer_stochastic_tradeoff {α β : Type*} [Fintype α] [Fintype β]
    (m : ℕ) (δ : ℝ) (P : PMF (α × β)) (val : β → ℝ) :
    stochasticMaximalLeakage (quantizePMF ((m : ℝ) * δ) P val) ≤
        stochasticMaximalLeakage (quantizePMF δ P val) ∧
      stochasticMaximalLeakage (quantizePMF δ P val) ≤ stochasticMaximalLeakage P :=
  ⟨stochasticMaximalLeakage_quantizePMF_mul_le m δ P val,
    stochasticMaximalLeakage_quantizePMF_le δ P val⟩

private def witnessX (i : Fin 6) : Fin 5 :=
  if h : i.1 ≤ 1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩

private def witnessY : Fin 6 → ℝ :=
  ![0.2, 0.8, 1.2, 1.8, 3.2, 3.8]

private lemma witnessY_quantized (i : Fin 6) :
    uniformQuantizer 1 (witnessY i) =
      if i.1 ≤ 1 then 0.5 else if i.1 ≤ 3 then 1.5 else 3.5 := by
  have hfl : ∀ y r : ℝ, ∀ k : ℤ, (k : ℝ) ≤ y → y < (k : ℝ) + 1 → (k : ℝ) + 0.5 = r →
      uniformQuantizer 1 y = r := by
    intro y r k hk1 hk2 hr
    rw [uniformQuantizer_def, div_one, Int.floor_eq_iff.mpr ⟨hk1, hk2⟩]
    linarith
  fin_cases i
  · exact hfl 0.2 0.5 0 (by norm_num) (by norm_num) (by norm_num)
  · exact hfl 0.8 0.5 0 (by norm_num) (by norm_num) (by norm_num)
  · exact hfl 1.2 1.5 1 (by norm_num) (by norm_num) (by norm_num)
  · exact hfl 1.8 1.5 1 (by norm_num) (by norm_num) (by norm_num)
  · exact hfl 3.2 3.5 3 (by norm_num) (by norm_num) (by norm_num)
  · exact hfl 3.8 3.5 3 (by norm_num) (by norm_num) (by norm_num)

private lemma overlapConnected_eq_of_fiber_eq {Ω α β : Type*} {X : Ω → α} {Y : Ω → β}
    {γ : Type*} (f : α → γ)
    (hf : ∀ y ∈ marginalRange Y, ∀ x₁ ∈ condRange X Y y, ∀ x₂ ∈ condRange X Y y, f x₁ = f x₂)
    {x₁ x₂ : α} (h : OverlapConnected X Y x₁ x₂) : f x₁ = f x₂ := by
  rw [overlapConnected_def] at h
  rcases h with ⟨n, yseq, hyseq, hx₁, hx₂, hchain⟩
  induction n generalizing x₁ x₂ with
  | zero =>
      have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
      rw [h0] at hx₂
      exact hf (yseq 0) (hyseq 0) x₁ hx₁ x₂ hx₂
  | succ n ih =>
      obtain ⟨z, hz1, hz2⟩ := hchain ⟨n, Nat.lt_succ_self n⟩
      exact (ih (fun i ↦ yseq i.castSucc) (fun i ↦ hyseq i.castSucc) hx₁ hz1
        (fun i ↦ hchain i.castSucc)).trans
        (hf (yseq ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
          (hyseq ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) z hz2 x₂ hx₂)

/-- **Concrete privacy-utility separation witness** for uniform quantization: on
$\Omega = \mathrm{Fin}\, 6$ with $X : \Omega \to \mathrm{Fin}\, 5$ and $Y : \Omega \to \mathbb{R}$
quantized at step size $\delta = 1$,
$$0 < I_\star(X; \hat{Y}_1) = \log 2 < \mathcal{L}_\star(X \to \hat{Y}_1) = \log 4 <
\mathcal{L}_\star(X \to Y) = \log 5,$$
and $I_\star(X; \hat{Y}_1) < I_\star(X; Y) = \log 5$. -/
theorem exists_quantizer_strict_privacy_utility_witness :
    ∃ (X : Fin 6 → Fin 5) (Y : Fin 6 → ℝ)
      (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
      (hYh : (marginalRange (uniformQuantizer 1 ∘ Y)).Finite),
      (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
        (fun y ↦ |y - uniformQuantizer 1 y|) ≤ 1 / 2 ∧
      0 < maximinInfo X (uniformQuantizer 1 ∘ Y) hX ∧
      maximinInfo X (uniformQuantizer 1 ∘ Y) hX <
        maximalGuessingLeakage X (uniformQuantizer 1 ∘ Y) hX hYh ∧
      maximalGuessingLeakage X (uniformQuantizer 1 ∘ Y) hX hYh <
        maximalGuessingLeakage X Y hX hY ∧
      maximinInfo X (uniformQuantizer 1 ∘ Y) hX < maximinInfo X Y hX := by
  let X := witnessX
  let Y := witnessY
  let Yh := uniformQuantizer 1 ∘ Y
  have hX : (marginalRange X).Finite := Set.finite_range X
  have hY : (marginalRange Y).Finite := Set.finite_range Y
  have hYh : (marginalRange Yh).Finite := Set.finite_range Yh
  have hmargX : marginalFinset X hX = Finset.univ := by
    ext x
    simp only [mem_marginalFinset, mem_marginalRange, Finset.mem_univ, iff_true]
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  have hcardX : (marginalFinset X hX).card = 5 := by
    rw [hmargX, Finset.card_univ, Fintype.card_fin]
  have hcondY0 : condFinset X Y hX (Y 0) = {0} := by
    ext x
    rw [mem_condFinset, mem_condRange, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl, hi⟩
      fin_cases i
      · rfl
      all_goals
        dsimp [Y, witnessY] at hi
        norm_num at hi
    · rintro rfl
      exact ⟨0, rfl, rfl⟩
  have hminY : minCondCard X Y hX hY = 1 := le_antisymm
    ((minCondCard_le X Y hX hY ⟨0, rfl⟩).trans_eq (by rw [hcondY0, Finset.card_singleton]))
    (one_le_minCondCard X Y hX hY)
  have hLY : maximalGuessingLeakage X Y hX hY = Real.log 5 := by
    rw [maximalGuessingLeakage_eq, hcardX, hminY]
    norm_num
  have hY_inj : Function.Injective Y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [Y, witnessY] at hij <;> first | rfl | norm_num at hij
  have hIY : maximinInfo X Y hX = Real.log 5 := by
    have hsingle : ∀ y ∈ marginalRange Y,
        ∀ x₁ ∈ condRange X Y y, ∀ x₂ ∈ condRange X Y y, x₁ = x₂ := by
      rintro y _ x₁ ⟨i, rfl, hi⟩ x₂ ⟨j, rfl, hj⟩
      have hij : i = j := hY_inj (hi.trans hj.symm)
      rw [hij]
    have hconn : ∀ x₁ x₂ : Fin 5, OverlapConnected X Y x₁ x₂ ↔ x₁ = x₂ := by
      intro x₁ x₂
      refine ⟨overlapConnected_eq_of_fiber_eq id hsingle, ?_⟩
      rintro rfl
      have hx₁_mem : x₁ ∈ marginalRange X := by
        rw [← coe_marginalFinset X hX, hmargX]
        simp
      exact overlapConnected_self hx₁_mem
    have hpart : overlapPartitionFinset X Y hX =
        Finset.univ.image (fun x : Fin 5 ↦ ({x} : Set (Fin 5))) := by
      rw [← Finset.coe_inj, coe_overlapPartitionFinset, Finset.coe_image, Finset.coe_univ]
      ext A
      simp only [mem_overlapPartition, mem_marginalRange, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨x, _, rfl⟩
        exact ⟨x, by ext z; rw [mem_overlapClass, hconn, eq_comm]; rfl⟩
      · rintro ⟨x, rfl⟩
        have hx_mem : x ∈ marginalRange X := by
          rw [← coe_marginalFinset X hX, hmargX]
          simp
        rcases (mem_marginalRange X x).mp hx_mem with ⟨i, rfl⟩
        exact ⟨X i, ⟨i, rfl⟩, by ext z; rw [mem_overlapClass, hconn, eq_comm]; rfl⟩
    rw [maximinInfo_def, hpart, Finset.card_image_of_injective Finset.univ
      (fun a b h ↦ Set.eq_of_mem_singleton (h ▸ Set.mem_singleton a)),
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hcondYh05 : condFinset X Yh hX 0.5 = {0, 1} := by
    ext x
    rw [mem_condFinset, mem_condRange, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl, hi⟩
      change uniformQuantizer 1 (Y i) = 0.5 at hi
      rw [witnessY_quantized i] at hi
      fin_cases i <;> simp [X, witnessX] at hi ⊢ <;> norm_num at hi
    · rintro (rfl | rfl)
      · exact ⟨0, rfl, witnessY_quantized 0⟩
      · exact ⟨1, rfl, witnessY_quantized 1⟩
  have hcondYh15 : condFinset X Yh hX 1.5 = {1, 2} := by
    ext x
    rw [mem_condFinset, mem_condRange, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl, hi⟩
      change uniformQuantizer 1 (Y i) = 1.5 at hi
      rw [witnessY_quantized i] at hi
      fin_cases i <;> simp [X, witnessX] at hi ⊢ <;> norm_num at hi
    · rintro (rfl | rfl)
      · exact ⟨2, rfl, witnessY_quantized 2⟩
      · exact ⟨3, rfl, witnessY_quantized 3⟩
  have hcondYh35 : condFinset X Yh hX 3.5 = {3, 4} := by
    ext x
    rw [mem_condFinset, mem_condRange, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl, hi⟩
      change uniformQuantizer 1 (Y i) = 3.5 at hi
      rw [witnessY_quantized i] at hi
      fin_cases i <;> simp [X, witnessX] at hi ⊢ <;> norm_num at hi
    · rintro (rfl | rfl)
      · exact ⟨4, rfl, witnessY_quantized 4⟩
      · exact ⟨5, rfl, witnessY_quantized 5⟩
  have hminYh : minCondCard X Yh hX hYh = 2 := by
    obtain ⟨y, hy, hy_eq⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard X Yh hX hYh
    rcases (mem_marginalRange Yh y).mp hy with ⟨i, rfl⟩
    rw [← hy_eq]
    change (condFinset X Yh hX (uniformQuantizer 1 (Y i))).card = 2
    rw [witnessY_quantized i]
    fin_cases i <;> simp [hcondYh05, hcondYh15, hcondYh35]
  have hLYh : maximalGuessingLeakage X Yh hX hYh = Real.log 4 := by
    rw [maximalGuessingLeakage_eq, hcardX, hminYh]
    norm_num
  have hIYh : maximinInfo X Yh hX = Real.log 2 := by
    let blk : Fin 5 → Bool := fun x ↦ decide (x.1 ≤ 2)
    have hblk_eq : ∀ i : Fin 6, blk (X i) = decide (Yh i ≤ 2) := by
      intro i
      change blk (X i) = decide (uniformQuantizer 1 (Y i) ≤ 2)
      rw [witnessY_quantized i]
      fin_cases i <;> simp [X, witnessX, blk] <;> norm_num
    have hblk_fiber : ∀ y ∈ marginalRange Yh,
        ∀ x₁ ∈ condRange X Yh y, ∀ x₂ ∈ condRange X Yh y, blk x₁ = blk x₂ := by
      rintro y _ x₁ ⟨i, rfl, hi⟩ x₂ ⟨j, rfl, hj⟩
      rw [hblk_eq i, hblk_eq j, hi, hj]
    have hblk_conn : ∀ {x₁ x₂ : Fin 5}, OverlapConnected X Yh x₁ x₂ → blk x₁ = blk x₂ :=
      overlapConnected_eq_of_fiber_eq blk hblk_fiber
    have h01 : OverlapConnected X Yh 0 1 := by
      rw [overlapConnected_def]
      refine ⟨0, fun _ ↦ 0.5, fun _ ↦ ⟨0, witnessY_quantized 0⟩,
        ⟨0, rfl, witnessY_quantized 0⟩, ⟨1, rfl, witnessY_quantized 1⟩, fun i ↦ i.elim0⟩
    have h12 : OverlapConnected X Yh 1 2 := by
      rw [overlapConnected_def]
      refine ⟨0, fun _ ↦ 1.5, fun _ ↦ ⟨2, witnessY_quantized 2⟩,
        ⟨2, rfl, witnessY_quantized 2⟩, ⟨3, rfl, witnessY_quantized 3⟩, fun i ↦ i.elim0⟩
    have h34 : OverlapConnected X Yh 3 4 := by
      rw [overlapConnected_def]
      refine ⟨0, fun _ ↦ 3.5, fun _ ↦ ⟨4, witnessY_quantized 4⟩,
        ⟨4, rfl, witnessY_quantized 4⟩, ⟨5, rfl, witnessY_quantized 5⟩, fun i ↦ i.elim0⟩
    have hconn_true : ∀ z : Fin 5, blk z = true → OverlapConnected X Yh 0 z := by
      intro z hz
      fin_cases z
      · exact overlapConnected_self ⟨0, rfl⟩
      · exact h01
      · exact overlapConnected_trans h01 h12
      · simp [blk] at hz
      · simp [blk] at hz
    have hconn_false : ∀ z : Fin 5, blk z = false → OverlapConnected X Yh 3 z := by
      intro z hz
      fin_cases z
      · simp [blk] at hz
      · simp [blk] at hz
      · simp [blk] at hz
      · exact overlapConnected_self ⟨4, rfl⟩
      · exact h34
    let B₀ : Set (Fin 5) := {x : Fin 5 | blk x = true}
    let B₁ : Set (Fin 5) := {x : Fin 5 | blk x = false}
    have hne : B₀ ≠ B₁ := by
      intro heq
      have h0 : (0 : Fin 5) ∈ B₀ := by simp [B₀, blk]
      rw [heq] at h0
      simp [B₁, blk] at h0
    have hpart : overlapPartitionFinset X Yh hX = {B₀, B₁} := by
      rw [← Finset.coe_inj, coe_overlapPartitionFinset]
      simp only [Finset.coe_insert, Finset.coe_singleton]
      ext A
      rw [mem_overlapPartition]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩
        cases hbx : blk x
        · right
          ext z
          rw [mem_overlapClass]
          refine ⟨fun hxz ↦ ?_, fun hz ↦ ?_⟩
          · change blk z = false
            rw [← hbx]
            exact (hblk_conn hxz).symm
          · exact overlapConnected_trans
              (overlapConnected_symm (hconn_false x hbx)) (hconn_false z hz)
        · left
          ext z
          rw [mem_overlapClass]
          refine ⟨fun hxz ↦ ?_, fun hz ↦ ?_⟩
          · change blk z = true
            rw [← hbx]
            exact (hblk_conn hxz).symm
          · exact overlapConnected_trans
              (overlapConnected_symm (hconn_true x hbx)) (hconn_true z hz)
      · rintro (hA | hA) <;> rw [hA]
        · refine ⟨(0 : Fin 5), ⟨0, rfl⟩, ?_⟩
          ext z
          rw [mem_overlapClass]
          exact ⟨fun hz ↦ hconn_true z hz, fun h0z ↦ (hblk_conn h0z).symm⟩
        · refine ⟨(3 : Fin 5), ⟨4, rfl⟩, ?_⟩
          ext z
          rw [mem_overlapClass]
          exact ⟨fun hz ↦ hconn_false z hz, fun h3z ↦ (hblk_conn h3z).symm⟩
    rw [maximinInfo_def, hpart, Finset.card_pair hne]
    norm_num
  refine ⟨X, Y, hX, hY, hYh, sup_abs_sub_uniformQuantizer_le (by norm_num) Y hY, ?_, ?_, ?_, ?_⟩
  · rw [hIYh]
    exact Real.log_pos (by norm_num)
  · rw [hIYh, hLYh]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [hLYh, hLY]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [hIYh, hIY]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **Counterexample to pointwise comparison $\widetilde{\mathcal{L}}_\star(X \to \hat{Y}) \le
I_\star(X; \hat{Y})$ and trivial-output channel supremum** (Section V-B, Equation (9), and
Section VI):
1. For a full-support binary symmetric joint distribution $P_{XY}$ on $\mathrm{Bool} \times
   \mathrm{Bool}$ with crossover probability $1 / 4$ and real encoding $\mathrm{val}(0) = 0$,
   $\mathrm{val}(1) = 1$ quantized at step size $\delta = 1$, every pair $(x, b)$ has positive
   probability, so the induced non-stochastic uncertain channel has $I_\star(X; \hat{Y}_1) = 0$
   whereas $\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_1) = \log(3 / 2) > 0$.
2. When $|\alpha| = 2$ (`Bool`) and $|\beta| = 1$ (`Unit`), every nonempty non-stochastic channel
   $K : \mathrm{Bool} \to \mathrm{Finset}\,\mathrm{Unit}$ satisfies
   $\mathcal{L}_\star(X_K \to Y_K) = 0 < \log 2 = \log |\mathrm{Bool}|$. -/
theorem sec6_pointwise_stochastic_le_maximin_counterexample :
    (∃ (P : PMF (Bool × Bool)) (val : Bool → ℝ),
      (∀ x y : Bool, P (x, y) ≠ 0) ∧
      let X : Bool × Bool → Bool := Prod.fst
      let Yh : Bool × Bool → ℝ := uniformQuantizer 1 ∘ val ∘ Prod.snd
      maximinInfo X Yh (Set.toFinite _) = 0 ∧
      stochasticMaximalLeakage (quantizePMF 1 P val) = Real.log (3 / 2) ∧
      maximinInfo X Yh (Set.toFinite _) < stochasticMaximalLeakage (quantizePMF 1 P val)) ∧
    (∀ (K : Bool → Finset Unit) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      maximalGuessingLeakage (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) = 0 ∧
      maximalGuessingLeakage (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) < Real.log (Fintype.card Bool)) := by
  refine ⟨?_, ?_⟩
  · let raw : Bool × Bool → ℝ≥0
      | (true, true) => 3 / 8
      | (false, false) => 3 / 8
      | (true, false) => 1 / 8
      | (false, true) => 1 / 8
    have hsum : ∑ t : Bool × Bool, (raw t : ℝ≥0∞) = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← ENNReal.coe_add]
      rw [← ENNReal.coe_one]
      congr 1
      simp only [raw]
      norm_num
    let P : PMF (Bool × Bool) := PMF.ofFintype (fun t ↦ (raw t : ℝ≥0∞)) hsum
    let val : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hq0 : uniformQuantizer 1 (val false) = 1 / 2 := by
      simp [val, uniformQuantizer_zero]
    have hq1 : uniformQuantizer 1 (val true) = 3 / 2 := by
      rw [uniformQuantizer_def]
      simp [val]
      norm_num
    have hP_ne : ∀ x y : Bool, P (x, y) ≠ 0 := by
      intro x y
      cases x <;> cases y <;> simp [P, raw]
    let X : Bool × Bool → Bool := Prod.fst
    let Yh : Bool × Bool → ℝ := uniformQuantizer 1 ∘ val ∘ Prod.snd
    have hI0 : maximinInfo X Yh (Set.toFinite _) = 0 := by
      have htf : OverlapConnected X Yh true false := by
        rw [overlapConnected_def]
        refine ⟨0, fun _ ↦ 1 / 2, fun _ ↦ ⟨(true, false), hq0⟩,
          ⟨(true, false), rfl, hq0⟩, ⟨(false, false), rfl, hq0⟩, fun i ↦ i.elim0⟩
      have hall : ∀ x x' : Bool, OverlapConnected X Yh x x' := by
        intro x x'
        cases x <;> cases x'
        · exact overlapConnected_self ⟨(false, false), rfl⟩
        · exact overlapConnected_symm htf
        · exact htf
        · exact overlapConnected_self ⟨(true, false), rfl⟩
      have hpart : overlapPartitionFinset X Yh (Set.toFinite _) = {Set.univ} := by
        rw [← Finset.coe_inj, coe_overlapPartitionFinset, Finset.coe_singleton]
        ext A
        rw [mem_overlapPartition, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, _, rfl⟩
          ext z
          simp only [mem_overlapClass, Set.mem_univ, iff_true]
          exact hall x z
        · rintro rfl
          refine ⟨true, ⟨(true, false), rfl⟩, ?_⟩
          ext z
          simp only [Set.mem_univ, mem_overlapClass, true_iff]
          exact hall true z
      rw [maximinInfo_def, hpart, Finset.card_singleton, Nat.cast_one, Real.log_one]
    let Q := quantizePMF 1 P val
    have hQ_eq : stochasticMaximalLeakage Q = Real.log (3 / 2) := by
      let ψ : Bool → quantizedSupport 1 val := fun b ↦
        ⟨uniformQuantizer 1 (val b), (mem_quantizedSupport 1 val _).mpr ⟨b, rfl⟩⟩
      have hψ_inj : Function.Injective ψ := by
        intro a b hab
        have hval : uniformQuantizer 1 (val a) = uniformQuantizer 1 (val b) :=
          congrArg Subtype.val hab
        cases a <;> cases b <;> rw [hq0, hq1] at * <;> norm_num at hval
      let e : quantizedSupport 1 val ≃ Bool :=
        { toFun := fun z ↦ decide (z.1 = 3 / 2)
          invFun := ψ
          left_inv := fun z ↦ by
            rcases (mem_quantizedSupport 1 val z.1).mp z.2 with ⟨b, hb⟩
            cases b
            · have hz : z.1 = 1 / 2 := hb.symm.trans hq0
              have hdf : decide (z.1 = 3 / 2) = false := decide_eq_false (by rw [hz]; norm_num)
              apply Subtype.ext
              change uniformQuantizer 1 (val (decide (z.1 = 3 / 2))) = z.1
              rw [hdf, hq0, hz]
            · have hz : z.1 = 3 / 2 := hb.symm.trans hq1
              have hdt : decide (z.1 = 3 / 2) = true := decide_eq_true (by rw [hz])
              apply Subtype.ext
              change uniformQuantizer 1 (val (decide (z.1 = 3 / 2))) = z.1
              rw [hdt, hq1, hz]
          right_inv := fun b ↦ by
            cases b
            · simp only [ψ, hq0]
              exact decide_eq_false (by norm_num)
            · simp only [ψ, hq1]
              exact decide_eq_true (by norm_num) }
      have hQ_apply : ∀ x b : Bool, Q (x, ψ b) = P (x, b) := by
        intro x b
        dsimp only [Q]
        rw [quantizePMF_def, PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single (x, b)]
        · simp [ψ]
        · rintro ⟨x', b'⟩ _ hne
          have hpair : (x, ψ b) ≠ (x', ψ b') := fun heq ↦
            hne (Prod.ext (congrArg Prod.fst heq).symm (hψ_inj (congrArg Prod.snd heq).symm))
          simp [ψ, hpair]
        · intro hx
          exact absurd (Finset.mem_univ (x, b)) hx
      have hfst : ∀ x : Bool, Q.map Prod.fst x = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        intro x
        dsimp only [Q]
        rw [quantizePMF_def, PMF.map_comp]
        have hcomp : Prod.fst ∘ (fun p : Bool × Bool ↦
            (p.1, (⟨uniformQuantizer 1 (val p.2),
              (mem_quantizedSupport 1 val _).mpr ⟨p.2, rfl⟩⟩ : quantizedSupport 1 val))) =
            Prod.fst := rfl
        rw [hcomp, PMF.map_fst_apply_fintype, Fintype.sum_bool]
        simp only [P, PMF.ofFintype_apply, ← ENNReal.coe_add]
        congr 1
        cases x <;> simp [raw] <;> norm_num
      have ciSup_bool : ∀ f : Bool → ℝ, (⨆ x : Bool, f x) = max (f true) (f false) := fun f ↦
        le_antisymm (ciSup_le fun x ↦ by cases x <;> simp)
          (max_le (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) true)
            (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) false))
      have hne : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
      rw [stochasticMaximalLeakage_eq Q, (Fintype.sum_equiv e.symm
        (fun b : Bool ↦ ⨆ x : Bool,
          if Q.map Prod.fst x = 0 then 0 else (Q (x, ψ b)).toReal / (Q.map Prod.fst x).toReal)
        _ (fun _ ↦ rfl)).symm]
      congr 1
      simp only [hQ_apply, hfst, ite_eq_right hne]
      rw [Fintype.sum_bool, ciSup_bool, ciSup_bool]
      simp only [P, PMF.ofFintype_apply, ENNReal.coe_toReal, raw]
      norm_num
    refine ⟨P, val, hP_ne, hI0, hQ_eq, ?_⟩
    rw [hI0, hQ_eq]
    exact Real.log_pos (by norm_num)
  · intro K hK
    let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
    let X := uncertainChannelInput K Finset.univ
    let Y := uncertainChannelOutput K Finset.univ
    have hle := maximalGuessingLeakageBase_le_channel_bound
      (Real.one_lt_exp_iff.mpr zero_lt_one) X Y
    have hβ : ¬ (2 ≤ Fintype.card Unit) := by decide
    rw [ite_eq_right hβ, ← maximalGuessingLeakage_def] at hle
    have h0 : maximalGuessingLeakage X Y (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) = 0 :=
      le_antisymm hle (maximalGuessingLeakage_nonneg X Y _ _)
    refine ⟨h0, ?_⟩
    rw [h0, Fintype.card_bool]
    exact Real.log_pos (by norm_num)

/-- **Counterexample to arbitrary step-size and maximum-distortion monotonicity** (Section VI,
lines 629–634): on $\Omega = \mathrm{Bool}$ with $X = \mathrm{id}$,
$Y(\mathrm{false}) = 4 / 5$, $Y(\mathrm{true}) = 6 / 5$, and uniform diagonal law $P$ on
$\mathrm{Bool} \times \mathrm{Bool}$, increasing the step size from $\delta_1 = 7 / 10$ to
$\delta_2 = 1$ strictly increases the maximum distortion from $1 / 4$ to $3 / 10$ while
strictly increasing $\mathcal{L}_\star(X \to \hat{c}_\delta \circ Y)$,
$I_\star(X; \hat{c}_\delta \circ Y)$, and $\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_\delta)$
from $0$ to $\log 2$. -/
theorem quantizer_step_size_nonmonotone_counterexample :
    ∃ (X : Bool → Bool) (Y : Bool → ℝ) (P : PMF (Bool × Bool))
      (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
      (hY1 : (marginalRange (uniformQuantizer (7 / 10) ∘ Y)).Finite)
      (hY2 : (marginalRange (uniformQuantizer 1 ∘ Y)).Finite),
      let d1 := (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
        (fun y ↦ |y - uniformQuantizer (7 / 10) y|)
      let d2 := (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
        (fun y ↦ |y - uniformQuantizer 1 y|)
      d1 = 1 / 4 ∧ d2 = 3 / 10 ∧ d1 < d2 ∧
        maximalGuessingLeakage X (uniformQuantizer (7 / 10) ∘ Y) hX hY1 = 0 ∧
        maximalGuessingLeakage X (uniformQuantizer 1 ∘ Y) hX hY2 = Real.log 2 ∧
        maximalGuessingLeakage X (uniformQuantizer (7 / 10) ∘ Y) hX hY1 <
          maximalGuessingLeakage X (uniformQuantizer 1 ∘ Y) hX hY2 ∧
        maximinInfo X (uniformQuantizer (7 / 10) ∘ Y) hX = 0 ∧
        maximinInfo X (uniformQuantizer 1 ∘ Y) hX = Real.log 2 ∧
        maximinInfo X (uniformQuantizer (7 / 10) ∘ Y) hX <
          maximinInfo X (uniformQuantizer 1 ∘ Y) hX ∧
        stochasticMaximalLeakage (quantizePMF (7 / 10) P Y) = 0 ∧
        stochasticMaximalLeakage (quantizePMF 1 P Y) = Real.log 2 ∧
        stochasticMaximalLeakage (quantizePMF (7 / 10) P Y) <
          stochasticMaximalLeakage (quantizePMF 1 P Y) := by
  let X : Bool → Bool := id
  let Y : Bool → ℝ := fun b ↦ if b then 6 / 5 else 4 / 5
  let raw : Bool × Bool → ℝ≥0
    | (true, true) => 1 / 2
    | (false, false) => 1 / 2
    | (true, false) => 0
    | (false, true) => 0
  have hsum : ∑ t : Bool × Bool, (raw t : ℝ≥0∞) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← ENNReal.coe_add]
    rw [← ENNReal.coe_one]
    congr 1
    simp only [raw]
    norm_num
  let P : PMF (Bool × Bool) := PMF.ofFintype (fun t ↦ (raw t : ℝ≥0∞)) hsum
  have hX : (marginalRange X).Finite := Set.finite_range X
  have hY : (marginalRange Y).Finite := Set.finite_range Y
  let Yh1 : Bool → ℝ := uniformQuantizer (7 / 10) ∘ Y
  let Yh2 : Bool → ℝ := uniformQuantizer 1 ∘ Y
  have hY1 : (marginalRange Yh1).Finite := Set.finite_range Yh1
  have hY2 : (marginalRange Yh2).Finite := Set.finite_range Yh2
  have hfl : ∀ δ y r : ℝ, ∀ k : ℤ,
      (k : ℝ) ≤ y / δ → y / δ < (k : ℝ) + 1 → δ * ((k : ℝ) + 1 / 2) = r →
        uniformQuantizer δ y = r := by
    intro δ y r k hk1 hk2 hr
    rw [uniformQuantizer_def, Int.floor_eq_iff.mpr ⟨hk1, hk2⟩, hr]
  have hq1_false : uniformQuantizer (7 / 10) (Y false) = 21 / 20 := by
    dsimp only [Y]
    exact hfl (7 / 10) (4 / 5) (21 / 20) 1 (by norm_num) (by norm_num) (by norm_num)
  have hq1_true : uniformQuantizer (7 / 10) (Y true) = 21 / 20 := by
    dsimp only [Y]
    exact hfl (7 / 10) (6 / 5) (21 / 20) 1 (by norm_num) (by norm_num) (by norm_num)
  have hq2_false : uniformQuantizer 1 (Y false) = 1 / 2 := by
    dsimp only [Y]
    exact hfl 1 (4 / 5) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
  have hq2_true : uniformQuantizer 1 (Y true) = 3 / 2 := by
    dsimp only [Y]
    exact hfl 1 (6 / 5) (3 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  have hyf_mem : Y false ∈ marginalFinset Y hY := (mem_marginalFinset Y hY _).mpr ⟨false, rfl⟩
  have hd1 : (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
      (fun y ↦ |y - uniformQuantizer (7 / 10) y|) = 1 / 4 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (marginalFinset_nonempty Y hY) _ fun y hy ↦ ?_
      rcases (mem_marginalFinset Y hY y).mp hy with ⟨b, rfl⟩
      cases b
      · rw [hq1_false]; dsimp only [Y]; norm_num
      · rw [hq1_true]; dsimp only [Y]; norm_num
    · have hle := Finset.le_sup' (fun y ↦ |y - uniformQuantizer (7 / 10) y|) hyf_mem
      have hval : |Y false - uniformQuantizer (7 / 10) (Y false)| = 1 / 4 := by
        rw [hq1_false]; dsimp only [Y]; norm_num
      exact hval.symm.trans_le hle
  have hd2 : (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
      (fun y ↦ |y - uniformQuantizer 1 y|) = 3 / 10 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (marginalFinset_nonempty Y hY) _ fun y hy ↦ ?_
      rcases (mem_marginalFinset Y hY y).mp hy with ⟨b, rfl⟩
      cases b
      · rw [hq2_false]; dsimp only [Y]; norm_num
      · rw [hq2_true]; dsimp only [Y]; norm_num
    · have hle := Finset.le_sup' (fun y ↦ |y - uniformQuantizer 1 y|) hyf_mem
      have hval : |Y false - uniformQuantizer 1 (Y false)| = 3 / 10 := by
        rw [hq2_false]; dsimp only [Y]; norm_num
      exact hval.symm.trans_le hle
  have hYh1_const : ∀ b : Bool, Yh1 b = 21 / 20 := fun b ↦ by
    cases b <;> [exact hq1_false; exact hq1_true]
  have hunrel1 : Unrelated X Yh1 := by
    rw [unrelated_def]
    intro y hy
    rcases (mem_marginalRange Yh1 y).mp hy with ⟨b₀, rfl⟩
    ext x
    rw [mem_condRange, mem_marginalRange]
    exact ⟨fun ⟨b, hx, _⟩ ↦ ⟨b, hx⟩,
      fun ⟨b, hx⟩ ↦ ⟨b, hx, (hYh1_const b).trans (hYh1_const b₀).symm⟩⟩
  have hL1 : maximalGuessingLeakage X Yh1 hX hY1 = 0 :=
    (maximalGuessingLeakage_eq_zero_iff X Yh1 hX hY1).mpr hunrel1
  have hI1 : maximinInfo X Yh1 hX = 0 :=
    le_antisymm ((maximinInfo_le_maximalGuessingLeakage X Yh1 hX hY1).trans_eq hL1)
      (maximinInfo_nonneg X Yh1 hX)
  have hmargX : marginalFinset X hX = Finset.univ := by
    ext b
    simp only [mem_marginalFinset, mem_marginalRange, Finset.mem_univ, iff_true]
    exact ⟨b, rfl⟩
  have hcardX : (marginalFinset X hX).card = 2 := by
    rw [hmargX, Finset.card_univ, Fintype.card_bool]
  have hcond_false : condFinset X Yh2 hX (1 / 2) = {false} := by
    ext b
    rw [mem_condFinset, mem_condRange, Finset.mem_singleton]
    constructor
    · rintro ⟨b', rfl, hb'⟩
      cases b'
      · rfl
      · change uniformQuantizer 1 (Y true) = 1 / 2 at hb'
        rw [hq2_true] at hb'
        norm_num at hb'
    · rintro rfl
      exact ⟨false, rfl, hq2_false⟩
  have hmin2 : minCondCard X Yh2 hX hY2 = 1 := le_antisymm
    ((minCondCard_le X Yh2 hX hY2 ⟨false, hq2_false⟩).trans_eq
      (by rw [hcond_false, Finset.card_singleton]))
    (one_le_minCondCard X Yh2 hX hY2)
  have hL2 : maximalGuessingLeakage X Yh2 hX hY2 = Real.log 2 := by
    rw [maximalGuessingLeakage_eq, hcardX, hmin2]
    norm_num
  have hI2 : maximinInfo X Yh2 hX = Real.log 2 := by
    have hsingle : ∀ y ∈ marginalRange Yh2,
        ∀ x₁ ∈ condRange X Yh2 y, ∀ x₂ ∈ condRange X Yh2 y, x₁ = x₂ := by
      rintro y _ x₁ ⟨b₁, rfl, hy₁⟩ x₂ ⟨b₂, rfl, hy₂⟩
      change uniformQuantizer 1 (Y b₁) = y at hy₁
      change uniformQuantizer 1 (Y b₂) = y at hy₂
      cases b₁ <;> cases b₂
      · rfl
      · rw [hq2_false] at hy₁; rw [hq2_true] at hy₂; linarith
      · rw [hq2_true] at hy₁; rw [hq2_false] at hy₂; linarith
      · rfl
    have hconn : ∀ x₁ x₂ : Bool, OverlapConnected X Yh2 x₁ x₂ ↔ x₁ = x₂ := by
      intro x₁ x₂
      refine ⟨overlapConnected_eq_of_fiber_eq id hsingle, ?_⟩
      rintro rfl
      exact overlapConnected_self ⟨x₁, rfl⟩
    have hpart : overlapPartitionFinset X Yh2 hX =
        Finset.univ.image (fun x : Bool ↦ ({x} : Set Bool)) := by
      rw [← Finset.coe_inj, coe_overlapPartitionFinset, Finset.coe_image, Finset.coe_univ]
      ext A
      simp only [mem_overlapPartition, mem_marginalRange, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨x, _, rfl⟩
        exact ⟨x, by ext z; rw [mem_overlapClass, hconn, eq_comm]; rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, ⟨x, rfl⟩, by ext z; rw [mem_overlapClass, hconn, eq_comm]; rfl⟩
    have hcard_part : (overlapPartitionFinset X Yh2 hX).card = 2 := by
      rw [hpart, Finset.card_image_of_injective Finset.univ
        (fun a b h ↦ Set.eq_of_mem_singleton (h ▸ Set.mem_singleton a)),
        Finset.card_univ, Fintype.card_bool]
    rw [maximinInfo_def, hcard_part]
    norm_num
  let Q1 := quantizePMF (7 / 10) P Y
  have hQ1 : stochasticMaximalLeakage Q1 = 0 := by
    refine le_antisymm ?_ (stochasticMaximalLeakage_nonneg Q1)
    rw [stochasticMaximalLeakage_eq Q1]
    let z₀ : quantizedSupport (7 / 10) Y :=
      ⟨21 / 20, (mem_quantizedSupport (7 / 10) Y _).mpr ⟨false, hq1_false⟩⟩
    have hz_uniq : ∀ z : quantizedSupport (7 / 10) Y, z = z₀ := by
      intro z
      rcases (mem_quantizedSupport (7 / 10) Y z.1).mp z.2 with ⟨b, hb⟩
      apply Subtype.ext
      cases b
      · exact hb.symm.trans hq1_false
      · exact hb.symm.trans hq1_true
    have huniv : (Finset.univ : Finset (quantizedSupport (7 / 10) Y)) = {z₀} := by
      ext z
      simp [hz_uniq z]
    rw [huniv, Finset.sum_singleton]
    have hnn_term : ∀ x : Bool, (0 : ℝ) ≤
        if Q1.map Prod.fst x = 0 then 0 else (Q1 (x, z₀)).toReal / (Q1.map Prod.fst x).toReal :=
      fun x ↦ by split_ifs <;> positivity
    refine Real.log_nonpos
      (le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) true (hnn_term true)) ?_
    refine ciSup_le fun x ↦ ?_
    split_ifs with hx
    · exact zero_le_one
    · have hpx_pos : 0 < (Q1.map Prod.fst x).toReal :=
        ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
      rw [div_le_one hpx_pos]
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      rw [PMF.map_fst_apply_fintype]
      exact Finset.single_le_sum (f := fun z : quantizedSupport (7 / 10) Y ↦ Q1 (x, z))
        (fun _ _ ↦ zero_le) (Finset.mem_univ z₀)
  let Q2 := quantizePMF 1 P Y
  have hQ2 : stochasticMaximalLeakage Q2 = Real.log 2 := by
    let ψ : Bool → quantizedSupport 1 Y := fun b ↦
      ⟨uniformQuantizer 1 (Y b), (mem_quantizedSupport 1 Y _).mpr ⟨b, rfl⟩⟩
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      have hval : uniformQuantizer 1 (Y a) = uniformQuantizer 1 (Y b) :=
        congrArg Subtype.val hab
      cases a <;> cases b <;> rw [hq2_false, hq2_true] at * <;> norm_num at hval
    let e : quantizedSupport 1 Y ≃ Bool :=
      { toFun := fun z ↦ decide (z.1 = 3 / 2)
        invFun := ψ
        left_inv := fun z ↦ by
          rcases (mem_quantizedSupport 1 Y z.1).mp z.2 with ⟨b, hb⟩
          cases b
          · have hz : z.1 = 1 / 2 := hb.symm.trans hq2_false
            have hdf : decide (z.1 = 3 / 2) = false := decide_eq_false (by rw [hz]; norm_num)
            apply Subtype.ext
            change uniformQuantizer 1 (Y (decide (z.1 = 3 / 2))) = z.1
            rw [hdf, hq2_false, hz]
          · have hz : z.1 = 3 / 2 := hb.symm.trans hq2_true
            have hdt : decide (z.1 = 3 / 2) = true := decide_eq_true (by rw [hz])
            apply Subtype.ext
            change uniformQuantizer 1 (Y (decide (z.1 = 3 / 2))) = z.1
            rw [hdt, hq2_true, hz]
        right_inv := fun b ↦ by
          cases b
          · simp only [ψ, hq2_false]
            exact decide_eq_false (by norm_num)
          · simp only [ψ, hq2_true]
            exact decide_eq_true (by norm_num) }
    have hQ2_apply : ∀ x b : Bool, Q2 (x, ψ b) = P (x, b) := by
      intro x b
      dsimp only [Q2]
      rw [quantizePMF_def, PMF.map_apply, tsum_fintype]
      rw [Finset.sum_eq_single (x, b)]
      · simp [ψ]
      · rintro ⟨x', b'⟩ _ hne
        have hpair : (x, ψ b) ≠ (x', ψ b') := fun heq ↦
          hne (Prod.ext (congrArg Prod.fst heq).symm (hψ_inj (congrArg Prod.snd heq).symm))
        simp [ψ, hpair]
      · intro hx
        exact absurd (Finset.mem_univ (x, b)) hx
    have hfst : ∀ x : Bool, Q2.map Prod.fst x = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      intro x
      dsimp only [Q2]
      rw [quantizePMF_def, PMF.map_comp]
      have hcomp : Prod.fst ∘ (fun p : Bool × Bool ↦
          (p.1, (⟨uniformQuantizer 1 (Y p.2),
            (mem_quantizedSupport 1 Y _).mpr ⟨p.2, rfl⟩⟩ : quantizedSupport 1 Y))) =
          Prod.fst := rfl
      rw [hcomp, PMF.map_fst_apply_fintype, Fintype.sum_bool]
      simp only [P, PMF.ofFintype_apply, ← ENNReal.coe_add]
      congr 1
      cases x <;> simp [raw]
    have ciSup_bool : ∀ f : Bool → ℝ, (⨆ x : Bool, f x) = max (f true) (f false) := fun f ↦
      le_antisymm (ciSup_le fun x ↦ by cases x <;> simp)
        (max_le (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) true)
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) false))
    have hne : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
    rw [stochasticMaximalLeakage_eq Q2, (Fintype.sum_equiv e.symm
      (fun b : Bool ↦ ⨆ x : Bool,
        if Q2.map Prod.fst x = 0 then 0 else (Q2 (x, ψ b)).toReal / (Q2.map Prod.fst x).toReal)
      _ (fun _ ↦ rfl)).symm]
    congr 1
    simp only [hQ2_apply, hfst, ite_eq_right hne]
    rw [Fintype.sum_bool, ciSup_bool, ciSup_bool]
    simp only [P, PMF.ofFintype_apply, ENNReal.coe_toReal, raw]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨X, Y, P, hX, hY, hY1, hY2, hd1, hd2, by linarith,
    hL1, hL2, by linarith, hI1, hI2, by linarith, hQ1, hQ2, by linarith⟩

/-- **Summary of axiomatic properties for brute-force guessing leakage**:
data processing inequality along $U - X - Y - Z$ and vanishing on unrelated variables. -/
theorem axiomatic_properties_summary {Ω α β γ δ : Type*} [Nonempty Ω]
    {U : Ω → δ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hU : (marginalRange U).Finite)
    (hY : (marginalRange Y).Finite) (hZ : (marginalRange Z).Finite) :
    (UncertainMarkov4 U X Y Z → guessingLeakage U Z hU hZ ≤ guessingLeakage U Y hU hY) ∧
      (UncertainMarkov U X Y → Unrelated X Y → guessingLeakage U Y hU hY = 0) :=
  ⟨fun hM ↦ guessingLeakage_dpi hU hY hZ hM,
    fun hM hXY ↦ guessingLeakage_eq_zero_of_unrelated hU hY hM hXY⟩

/-- **Counterexample to Appendix A data processing equality** (Appendix A, line 680):
on $\Omega = \mathrm{Bool}$ with $X = Y = \mathrm{id}$ and constant
$Z : \mathrm{Bool} \to \mathrm{Unit}$, the triple $(X, Y, Z)$ forms an uncertain Markov chain
(`UncertainMarkov X Y Z`), whereas
$\mathcal{L}(X \to Y) = \log 2 \ne 0 = \min\{\mathcal{L}(X \to Z), \mathcal{L}(Y \to Z)\}$. -/
theorem appA_dpi_equality_counterexample :
    ∃ (X Y : Bool → Bool) (Z : Bool → Unit)
      (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
      (hZ : (marginalRange Z).Finite),
      UncertainMarkov X Y Z ∧
        guessingLeakage X Y hX hY = Real.log 2 ∧
        min (guessingLeakage X Z hX hZ) (guessingLeakage Y Z hY hZ) = 0 ∧
        guessingLeakage X Y hX hY ≠
          min (guessingLeakage X Z hX hZ) (guessingLeakage Y Z hY hZ) := by
  let X : Bool → Bool := id
  let Y : Bool → Bool := id
  let Z : Bool → Unit := fun _ ↦ ()
  have hX : (marginalRange X).Finite := Set.finite_range X
  have hY : (marginalRange Y).Finite := Set.finite_range Y
  have hZ : (marginalRange Z).Finite := Set.finite_range Z
  have hM : UncertainMarkov X Y Z := uncertainMarkov_of_comp_left id Y Z
  have hmargX : marginalFinset X hX = Finset.univ := by
    ext b
    simp only [mem_marginalFinset, mem_marginalRange, Finset.mem_univ, iff_true]
    exact ⟨b, rfl⟩
  have hcardX : (marginalFinset X hX).card = 2 := by
    rw [hmargX, Finset.card_univ, Fintype.card_bool]
  have hcondXY : condFinset X Y hX true = {true} := by
    ext b
    simp [X, Y, mem_condFinset, mem_condRange]
  have hminXY : minCondCard X Y hX hY = 1 := le_antisymm
    ((minCondCard_le X Y hX hY ⟨true, rfl⟩).trans_eq
      (by change (condFinset X Y hX true).card = 1; rw [hcondXY, Finset.card_singleton]))
    (one_le_minCondCard X Y hX hY)
  have hLXY : guessingLeakage X Y hX hY = Real.log 2 := by
    rw [guessingLeakage_def, hcardX, hminXY]
    norm_num
  have hcondXZ : condFinset X Z hX () = Finset.univ := by
    ext b
    simp [X, Z, mem_condFinset, mem_condRange]
  have hminXZ : minCondCard X Z hX hZ = 2 := by
    obtain ⟨u, _, hu⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard X Z hX hZ
    rcases Subsingleton.elim u () with rfl
    rw [← hu, hcondXZ, Finset.card_univ, Fintype.card_bool]
  have hLXZ : guessingLeakage X Z hX hZ = 0 := by
    rw [guessingLeakage_def, hcardX, hminXZ]
    norm_num
  have hmin_eq : min (guessingLeakage X Z hX hZ) (guessingLeakage Y Z hY hZ) = 0 := by
    rw [hLXZ, min_self]
  have hne : guessingLeakage X Y hX hY ≠
      min (guessingLeakage X Z hX hZ) (guessingLeakage Y Z hY hZ) := by
    rw [hLXY, hmin_eq]
    exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  exact ⟨X, Y, Z, hX, hY, hZ, hM, hLXY, hmin_eq, hne⟩

end QuantizerAndAxioms

end Papers.arxiv_2107_01113
