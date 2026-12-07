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

public import PaperLib.InformationTheory.Entropy.Nonstochastic.MaximalLeakage
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Measuring Information Leakage in Non-Stochastic Brute-Force Guessing

Formalization of non-stochastic brute-force guessing leakage, maximal guessing leakage,
non-stochastic $\varepsilon$-identifiability, and the majority-vote privacy analysis from Ni Ding
and Farhad Farokhi, *"Measuring Information Leakage in Non-stochastic Brute-Force Guessing"*
(`arXiv:2107.01113v1`, Sections II, III, IV, and Appendices A–C).

## Main declarations

- **Sections II–III (Guessing leakage, maximal leakage, product tuples, and asymmetry)**:
  `condRangeEvent_eq_biUnion`, `card_marginalFinset_comp_le`, `zeroMutualInfoBase_nonneg`,
  `guessingLeakageBase_comp_dataProcessing`, `guessingLeakage_comp_dataProcessing`,
  `guessingLeakageBase_comp_eq_zero_of_unrelated`, `guessingLeakage_comp_eq_zero_of_unrelated`,
  `guessingLeakageBase_eq_zero_iff`, `guessingLeakageBase_le_maximal_of_factors`,
  `worstCaseAttribute_attains_maximalBase`, `worstCaseAttribute_attains_maximal`,
  `maximalGuessingLeakage_properties`, `prop3e_counterexample`,
  `maximalGuessingLeakageBase_asymmetry_of_jointRange`,
  `maximalGuessingLeakage_asymmetry_of_jointRange`.
- **Section IV & Appendix C (Non-stochastic identifiability and inversion formula)**:
  `isNonstochasticIdentifiableBase_pointwise`, `isNonstochasticIdentifiable_pointwise`,
  `isNonstochasticIdentifiableBase_iff_card_le`,
  `rpow_maximalLeakageBase_add_card_mul_rpow_neg`,
  `exp_maximalLeakage_add_card_mul_exp_neg`, `maximalLeakageBase_le_of_identifiable`,
  `maximalLeakage_le_of_identifiable`, `tendsto_identifiabilityBound_zero`,
  `inversion_denom_pos`, `guessingLeakageBase_eq_logb_inversion`,
  `guessingLeakage_eq_log_inversion`, `maximalLeakageBase_eq_logb_inversion`,
  `guessingLeakageBase_mono_in_maximal`.
- **Section III, Example 1 & Figure 1 (Majority-vote leakage curves and worst-case attribute)**:
  `majorityVoteThreshold`, `majorityVoteThreshold_eq_zero_iff`,
  `majorityVoteThreshold_eq_one_iff`, `guessingLeakageBase_singleVote_eq_one_of_eq_one`,
  `guessingLeakageBase_singleVote_eq_one_of_eq_two`,
  `guessingLeakageBase_singleVote_eq_zero_of_ge_three`, `guessingLeakageBase_singleVote_eq`,
  `card_majorityVote_condFinset_zero`, `card_majorityVote_condFinset_one`,
  `card_majorityVote_condFinset_zero_eq_one_of_odd`,
  `card_majorityVote_condFinset_zero_lt_one_of_even`, `card_majorityVote_condFinset_zero_le_one`,
  `guessingLeakageBase_majorityVote_all_eq`, `guessingLeakageBase_majorityVote_all_odd`,
  `guessingLeakageBase_majorityVote_all_even_bounds`,
  `guessingLeakageBase_majorityVote_all_mem_Icc`, `majorityVoteWorstCaseAttr`,
  `majorityVoteWorstCaseAttr_eq_worstCaseAttribute`,
  `maximalGuessingLeakageBase_majorityVote_eq`,
  `maximalGuessingLeakageBase_majorityVote_eq_condOne`,
  `guessingLeakageBase_majorityVoteWorstCaseAttr_eq`,
  `maximalGuessingLeakageBase_majorityVote_strictMono`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2107.01113v1`):
- **Section II**: `InformationTheory.marginalRange`, `InformationTheory.jointRange`,
  `InformationTheory.condRangeEvent`, `InformationTheory.condRange`, `InformationTheory.Unrelated`,
  `InformationTheory.UncertainMarkov`, `InformationTheory.hartleyEntropy`,
  `InformationTheory.condHartleyEntropy`, `InformationTheory.zeroMutualInfo`,
  `condRangeEvent_eq_biUnion`, `zeroMutualInfoBase_nonneg`.
- **Section III, Definitions 1–2 & Propositions 1–4**: `InformationTheory.guessingLeakage`,
  `InformationTheory.guessingLeakage_eq_sup`, `InformationTheory.guessingLeakage_dpi`,
  `InformationTheory.guessingLeakage_nonneg`,
  `InformationTheory.guessingLeakage_eq_zero_of_unrelated`,
  `InformationTheory.maximalGuessingLeakageBase_eq`, `InformationTheory.maximalGuessingLeakage_eq`,
  `InformationTheory.worstCaseAttribute`, `maximalGuessingLeakage_properties`,
  `InformationTheory.sum_maximalGuessingLeakage_le_pi`,
  `InformationTheory.sum_maximalGuessingLeakage_eq_pi_iff`,
  `InformationTheory.guessingLeakage_pi_product_eq_sum`, `prop3e_counterexample`.
- **Section III, Example 1 & Figure 1**: `majorityVoteThreshold`,
  `majorityVoteThreshold_eq_zero_iff`, `guessingLeakageBase_singleVote_eq`,
  `card_majorityVote_condFinset_zero`, `card_majorityVote_condFinset_one`,
  `guessingLeakageBase_majorityVote_all_eq`, `guessingLeakageBase_majorityVote_all_odd`,
  `guessingLeakageBase_majorityVote_all_even_bounds`, `majorityVoteWorstCaseAttr`,
  `maximalGuessingLeakageBase_majorityVote_eq`,
  `maximalGuessingLeakageBase_majorityVote_strictMono`.
- **Section III, Remark 1**: `maximalGuessingLeakageBase_asymmetry_of_jointRange`,
  `maximalGuessingLeakage_asymmetry_of_jointRange`,
  `InformationTheory.exists_maximalGuessingLeakage_ne_swap`.
- **Section IV, Definition 3, Equation (6) & Corollary 1**:
  `InformationTheory.IsNonstochasticIdentifiableBase`, `isNonstochasticIdentifiableBase_pointwise`,
  `rpow_maximalLeakageBase_add_card_mul_rpow_neg`, `exp_maximalLeakage_add_card_mul_exp_neg`,
  `maximalLeakageBase_le_of_identifiable`, `maximalLeakage_le_of_identifiable`.
- **Appendix C & Figure 4**: `guessingLeakageBase_eq_logb_inversion`,
  `guessingLeakage_eq_log_inversion`, `maximalGuessingLeakageBase_eq_logb_inversion`,
  `guessingLeakageBase_mono_in_maximal`.

## Formalization Notes

1. **Section III, Proposition 3(e) and Appendix B (`arXiv:2107.01113v1`)**: Proposition 3(e)
   states equality of $\mathcal{L}_\star((X_1, \dots, X_n) \to (Y_1, \dots, Y_n))$ with
   $\sum_{i=1}^n \mathcal{L}(X_i \to Y_i)$ for unrelated pairs $(X_i, Y_i)$, and Appendix B sums
   $\mathcal{L}(U_i \to Y_i)$ over product attributes $(U_i)_{i=1}^n$ as if exhausting all joint
   attributes $g(X_1, \dots, X_n)$. In general, even with $\mathcal{L}_\star(X_i \to Y_i)$ on the
   right-hand side, only superadditivity holds
   (`InformationTheory.sum_maximalGuessingLeakage_le_pi`), with equality characterized by
   `InformationTheory.sum_maximalGuessingLeakage_eq_pi_iff` and exact additivity holding on
   product attributes (`InformationTheory.guessingLeakage_pi_product_eq_sum`);
   `prop3e_counterexample` gives a counterexample on $\mathrm{Fin}\, 4 \times \mathrm{Fin}\, 4$.
2. **Section III, Example 1, individual-vote conditional range for $n = 1$ (`arXiv:2107.01113v1`)**:
   Prints $\llbracket U \mid Y(\omega) = 1 \rrbracket = \{0\}$ for $U = X_i$ at $n = 1$, whereas
   $Y(x) = x_0$ gives $\llbracket X_i \mid Y(\omega) = 1 \rrbracket = \{1\}$
   (`majorityVote_singleVote_condFinset_one_of_eq_one`); its cardinality remains $1$, so
   $\mathcal{L}_2(X_i \to Y) = 1$ is unchanged.
3. **Section III, Example 1, parity comparison for $U = X$ (`arXiv:2107.01113v1`)**: States
   $|\llbracket X \mid Y(\omega) = 0 \rrbracket| - |\llbracket X \mid Y(\omega) = 1 \rrbracket| < 0$
   for odd $n$ and $= 0$ for even $n$, reversing the parity cases. Actually equality holds for odd
   $n \ge 1$ (`card_majorityVote_condFinset_zero_eq_one_of_odd`) and strict inequality holds for
   even $n \ge 2$ (`card_majorityVote_condFinset_zero_lt_one_of_even`), while the minimum over
   $y \in \{0, 1\}$ is still achieved at $y = 0$ for all $n \ge 1$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open PaperLib.InformationTheory

namespace Papers.arxiv_2107_01113

/-! ### Sections II & III: Brute-Force Guessing Leakage and Maximal Guessing Leakage -/

section LeakageFoundations

variable {Ω α β γ δ : Type*}

/-- Decomposition of an event-conditioned range into singleton conditional ranges:
$\llbracket X \mid Y(\omega) \in S \rrbracket =
\bigcup_{y \in S} \llbracket X \mid Y(\omega) = y \rrbracket$. -/
theorem condRangeEvent_eq_biUnion (X : Ω → α) (Y : Ω → β) (S : Set β) :
    condRangeEvent X Y S = ⋃ y ∈ S, condRange X Y y := by
  ext x
  simp only [mem_condRangeEvent, Set.mem_iUnion, mem_condRange, exists_prop]
  exact ⟨fun ⟨ω, hx, hy⟩ ↦ ⟨Y ω, hy, ω, hx, rfl⟩,
    fun ⟨_, hy, ω, hx, hω⟩ ↦ ⟨ω, hx, hω ▸ hy⟩⟩

/-- Post-composition cannot increase the cardinality of the marginal range:
$|\llbracket g \circ X \rrbracket| \le |\llbracket X \rrbracket|$. -/
theorem card_marginalFinset_comp_le (g : α → δ) (X : Ω → α) (hX : (marginalRange X).Finite) :
    (marginalFinset (g ∘ X) (marginalRange_finite_comp g hX)).card ≤
      (marginalFinset X hX).card := by
  classical
  rw [marginalFinset_comp]
  exact Finset.card_image_le

/-- Base-$b$ $0$-mutual information is nonnegative for $b > 1$: $0 \le I_{0, b}(X; Y)$. -/
theorem zeroMutualInfoBase_nonneg {b : ℝ} (hb : 1 < b) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    0 ≤ zeroMutualInfoBase b X Y hX hY := by
  rw [zeroMutualInfoBase_def, sub_nonneg, condHartleyEntropyBase_def, hartleyEntropyBase_def]
  refine Finset.sup'_le (marginalFinset_nonempty Y hY) _ fun y hy ↦ ?_
  refine (Real.logb_le_logb hb ?_ ?_).mpr ?_
  · exact_mod_cast card_condFinset_pos X Y hX ((mem_marginalFinset Y hY y).mp hy)
  · exact_mod_cast card_marginalFinset_pos X hX
  · exact_mod_cast card_condFinset_le X Y hX y

/-- **Data processing inequality for functional attributes** ($b > 1$): if $X - Y - Z$ forms an
uncertain Markov chain and $U = g \circ X$, then
$\mathcal{L}_b(g \circ X \to Z) \le \mathcal{L}_b(g \circ X \to Y)$. -/
theorem guessingLeakageBase_comp_dataProcessing {b : ℝ} (hb : 1 < b) (g : α → δ)
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} [Nonempty Ω] (hX : (marginalRange X).Finite)
    (hY : (marginalRange Y).Finite) (hZ : (marginalRange Z).Finite)
    (hXYZ : UncertainMarkov X Y Z) :
    guessingLeakageBase b (g ∘ X) Z (marginalRange_finite_comp g hX) hZ ≤
      guessingLeakageBase b (g ∘ X) Y (marginalRange_finite_comp g hX) hY :=
  guessingLeakageBase_dpi hb (marginalRange_finite_comp g hX) hY hZ
    (uncertainMarkov4_of_comp_left g hXYZ)

/-- **Data processing inequality for functional attributes** (natural logarithm): if $X - Y - Z$
forms an uncertain Markov chain and $U = g \circ X$, then
$\mathcal{L}(g \circ X \to Z) \le \mathcal{L}(g \circ X \to Y)$. -/
theorem guessingLeakage_comp_dataProcessing (g : α → δ)
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} [Nonempty Ω] (hX : (marginalRange X).Finite)
    (hY : (marginalRange Y).Finite) (hZ : (marginalRange Z).Finite)
    (hXYZ : UncertainMarkov X Y Z) :
    guessingLeakage (g ∘ X) Z (marginalRange_finite_comp g hX) hZ ≤
      guessingLeakage (g ∘ X) Y (marginalRange_finite_comp g hX) hY :=
  guessingLeakage_dpi (marginalRange_finite_comp g hX) hY hZ
    (uncertainMarkov4_of_comp_left g hXYZ)

/-- If $X$ and $Y$ are unrelated, then every attribute $U = g \circ X$ has zero base-$b$
guessing leakage: $\mathcal{L}_b(g \circ X \to Y) = 0$. -/
theorem guessingLeakageBase_comp_eq_zero_of_unrelated (b : ℝ) (g : α → δ)
    {X : Ω → α} {Y : Ω → β} [Nonempty Ω] (hX : (marginalRange X).Finite)
    (hY : (marginalRange Y).Finite) (hXY : Unrelated X Y) :
    guessingLeakageBase b (g ∘ X) Y (marginalRange_finite_comp g hX) hY = 0 :=
  guessingLeakageBase_eq_zero_of_unrelated b (marginalRange_finite_comp g hX) hY
    (uncertainMarkov_of_comp_left g X Y) hXY

/-- If $X$ and $Y$ are unrelated, then every attribute $U = g \circ X$ has zero natural-logarithm
guessing leakage: $\mathcal{L}(g \circ X \to Y) = 0$. -/
theorem guessingLeakage_comp_eq_zero_of_unrelated (g : α → δ)
    {X : Ω → α} {Y : Ω → β} [Nonempty Ω] (hX : (marginalRange X).Finite)
    (hY : (marginalRange Y).Finite) (hXY : Unrelated X Y) :
    guessingLeakage (g ∘ X) Y (marginalRange_finite_comp g hX) hY = 0 :=
  guessingLeakage_eq_zero_of_unrelated (marginalRange_finite_comp g hX) hY
    (uncertainMarkov_of_comp_left g X Y) hXY

/-- Base-$b$ brute-force guessing leakage vanishes if and only if $U$ and $Y$ are unrelated
($b > 1$). -/
theorem guessingLeakageBase_eq_zero_iff {b : ℝ} (hb : 1 < b) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakageBase b U Y hU hY = 0 ↔ Unrelated U Y := by
  rw [guessingLeakageBase_def]
  have hM_pos : (0 : ℝ) < (marginalFinset U hU).card := by
    exact_mod_cast card_marginalFinset_pos U hU
  have hm_pos : (0 : ℝ) < minCondCard U Y hU hY := by
    exact_mod_cast minCondCard_pos U Y hU hY
  rw [Real.logb_eq_iff_rpow_eq (zero_lt_one.trans hb) hb.ne' (div_pos hM_pos hm_pos),
    Real.rpow_zero, eq_comm, div_eq_one_iff_eq hm_pos.ne', Nat.cast_inj, eq_comm, unrelated_def]
  constructor
  · intro hcard y hy
    have hfin : condFinset U Y hU y = marginalFinset U hU :=
      Finset.eq_of_subset_of_card_le (condFinset_subset_marginalFinset U Y hU y)
        (hcard ▸ minCondCard_le U Y hU hY hy)
    rw [← coe_condFinset U Y hU y, ← coe_marginalFinset U hU, hfin]
  · intro hunrel
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard U Y hU hY
    have hfin : condFinset U Y hU y₀ = marginalFinset U hU := by
      rw [← Finset.coe_inj, coe_condFinset, coe_marginalFinset]; exact hunrel y₀ hy₀
    rw [← hy₀_eq, hfin]

/-- Any finite-range uncertain variable $U : \Omega \to \delta$ that factors through $X$ on $\Omega$
(i.e. $X(\omega_1) = X(\omega_2) \implies U(\omega_1) = U(\omega_2)$) satisfies
$\mathcal{L}_b(U \to Y) \le \mathcal{L}_{\star, b}(X \to Y)$ for $b > 1$. -/
theorem guessingLeakageBase_le_maximal_of_factors {b : ℝ} (hb : 1 < b)
    (U : Ω → δ) (X : Ω → α) (Y : Ω → β) [Nonempty Ω] (hU : (marginalRange U).Finite)
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hfac : ∀ ω₁ ω₂, X ω₁ = X ω₂ → U ω₁ = U ω₂) :
    guessingLeakageBase b U Y hU hY ≤ maximalGuessingLeakageBase b X Y hX hY := by
  classical
  have hex : ∀ x : α, x ∈ marginalRange X → ∃ u : δ, ∀ ω, X ω = x → U ω = u := by
    rintro x ⟨ω₀, rfl⟩; exact ⟨U ω₀, fun ω hω ↦ hfac ω ω₀ hω⟩
  let g : α → δ := fun x ↦
    if hx : x ∈ marginalRange X then Classical.choose (hex x hx) else U (Classical.arbitrary Ω)
  have hcomp : g ∘ X = U := by
    ext ω; have hx : X ω ∈ marginalRange X := ⟨ω, rfl⟩
    dsimp only [g, Function.comp_apply]; rw [dite_eq_left hx]
    exact (Classical.choose_spec (hex (X ω) hx) ω rfl).symm
  have hg_fin : (marginalRange (g ∘ X)).Finite := hcomp ▸ hU
  have hle := guessingLeakageBase_comp_le_maximal hb X Y hX hY g hg_fin
  have hL_eq : guessingLeakageBase b (g ∘ X) Y hg_fin hY = guessingLeakageBase b U Y hU hY := by
    congr 1
  exact hL_eq ▸ hle

/-- The collapsed worst-case attribute `worstCaseAttribute X Y hX yStar uStar h` attains
$\mathcal{L}_{\star, b}(X \to Y)$ whenever $y^* \in \llbracket Y \rrbracket$ minimizes
$|\llbracket X \mid Y(\omega) = y \rrbracket|$ ($b > 1$). -/
theorem worstCaseAttribute_attains_maximalBase {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    {yStar : β} (hyStar : yStar ∈ marginalRange Y)
    (hyStar_min : (condFinset X Y hX yStar).card = minCondCard X Y hX hY)
    (uStar : δ) (h : α → δ)
    (hh_inj : Set.InjOn h ((marginalFinset X hX : Set α) \ (condFinset X Y hX yStar : Set α)))
    (huStar_disj : ∀ x, x ∈ marginalFinset X hX → x ∉ condFinset X Y hX yStar → h x ≠ uStar) :
    guessingLeakageBase b (worstCaseAttribute X Y hX yStar uStar h ∘ X) Y
      (marginalRange_finite_comp _ hX) hY = maximalGuessingLeakageBase b X Y hX hY := by
  rw [guessingLeakageBase_worstCaseAttribute_eq b X Y hX hY hyStar hyStar_min uStar h hh_inj
    huStar_disj, maximalGuessingLeakageBase_eq hb X Y hX hY]

/-- The collapsed worst-case attribute `worstCaseAttribute X Y hX yStar uStar h` attains
$\mathcal{L}_\star(X \to Y)$ whenever $y^* \in \llbracket Y \rrbracket$ minimizes
$|\llbracket X \mid Y(\omega) = y \rrbracket|$. -/
theorem worstCaseAttribute_attains_maximal
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    {yStar : β} (hyStar : yStar ∈ marginalRange Y)
    (hyStar_min : (condFinset X Y hX yStar).card = minCondCard X Y hX hY)
    (uStar : δ) (h : α → δ)
    (hh_inj : Set.InjOn h ((marginalFinset X hX : Set α) \ (condFinset X Y hX yStar : Set α)))
    (huStar_disj : ∀ x, x ∈ marginalFinset X hX → x ∉ condFinset X Y hX yStar → h x ≠ uStar) :
    guessingLeakage (worstCaseAttribute X Y hX yStar uStar h ∘ X) Y
      (marginalRange_finite_comp _ hX) hY = maximalGuessingLeakage X Y hX hY := by
  rw [← guessingLeakageBase_exp_one, maximalGuessingLeakage_def]
  exact worstCaseAttribute_attains_maximalBase (Real.one_lt_exp_iff.mpr zero_lt_one)
    X Y hX hY hyStar hyStar_min uStar h hh_inj huStar_disj

/-- **Fundamental axiomatic properties of maximal guessing leakage**:
(a) nonnegativity $\mathcal{L}_\star(X \to Y) \ge 0$,
(b) zero characterization $\mathcal{L}_\star(X \to Y) = 0 \iff \mathrm{Unrelated}\, X\, Y$,
(c) Hartley entropy bound $\mathcal{L}_\star(X \to Y) \le H_0(X)$ with equality when $Y = X$, and
(d) data processing inequality along $X - Y - Z$. -/
theorem maximalGuessingLeakage_properties (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hZ : (marginalRange Z).Finite) :
    0 ≤ maximalGuessingLeakage X Y hX hY ∧
      (maximalGuessingLeakage X Y hX hY = 0 ↔ Unrelated X Y) ∧
      maximalGuessingLeakage X Y hX hY ≤ hartleyEntropy X hX ∧
      maximalGuessingLeakage X X hX hX = hartleyEntropy X hX ∧
      (UncertainMarkov X Y Z →
        maximalGuessingLeakage X Z hX hZ ≤ maximalGuessingLeakage X Y hX hY) :=
  ⟨maximalGuessingLeakage_nonneg X Y hX hY, maximalGuessingLeakage_eq_zero_iff X Y hX hY,
    maximalGuessingLeakage_le_hartleyEntropy X Y hX hY, maximalGuessingLeakage_self X hX,
    maximalGuessingLeakage_dpi X Y Z hX hY hZ⟩

private def ceX0 (a : Fin 4) : Fin 3 :=
  if a.1 = 0 then 0 else if a.1 ≤ 2 then 1 else 2

private def ceY0 (a : Fin 4) : Bool :=
  decide (2 ≤ a.1)

private lemma ce_marginalX {Ω : Type*} (p : Ω → Fin 4) (hp : Function.Surjective p)
    (hX : (marginalRange (ceX0 ∘ p)).Finite) :
    marginalFinset (ceX0 ∘ p) hX = Finset.univ := by
  ext x
  simp only [mem_marginalFinset, mem_marginalRange, Function.comp_apply, Finset.mem_univ, iff_true]
  fin_cases x
  · obtain ⟨ω, hω⟩ := hp 0; exact ⟨ω, by simp [ceX0, hω]⟩
  · obtain ⟨ω, hω⟩ := hp 1; exact ⟨ω, by simp [ceX0, hω]⟩
  · obtain ⟨ω, hω⟩ := hp 3; exact ⟨ω, by simp [ceX0, hω]⟩

private lemma ce_cond_false {Ω : Type*} (p : Ω → Fin 4) (hp : Function.Surjective p)
    (hX : (marginalRange (ceX0 ∘ p)).Finite) :
    condFinset (ceX0 ∘ p) (ceY0 ∘ p) hX false = {0, 1} := by
  ext x
  rw [mem_condFinset, mem_condRange, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ω, rfl, hy⟩
    have ha : (p ω).1 < 2 := by simpa [ceY0] using hy
    have hp0 : p ω = 0 ∨ p ω = 1 ∨ p ω = 2 ∨ p ω = 3 := by omega
    rcases hp0 with h | h | h | h <;> simp_all [ceX0]
  · rintro (rfl | rfl)
    · obtain ⟨ω, hω⟩ := hp 0; exact ⟨ω, by simp [ceX0, hω], by simp [ceY0, hω]⟩
    · obtain ⟨ω, hω⟩ := hp 1; exact ⟨ω, by simp [ceX0, hω], by simp [ceY0, hω]⟩

private lemma ce_cond_true {Ω : Type*} (p : Ω → Fin 4) (hp : Function.Surjective p)
    (hX : (marginalRange (ceX0 ∘ p)).Finite) :
    condFinset (ceX0 ∘ p) (ceY0 ∘ p) hX true = {1, 2} := by
  ext x
  rw [mem_condFinset, mem_condRange, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ω, rfl, hy⟩
    have ha : 2 ≤ (p ω).1 := by simpa [ceY0] using hy
    dsimp only [Function.comp_apply, ceX0]; split_ifs <;> omega
  · rintro (rfl | rfl)
    · obtain ⟨ω, hω⟩ := hp 2; exact ⟨ω, by simp [ceX0, hω], by simp [ceY0, hω]⟩
    · obtain ⟨ω, hω⟩ := hp 3; exact ⟨ω, by simp [ceX0, hω], by simp [ceY0, hω]⟩

private lemma ce_minCondCard {Ω : Type*} [Nonempty Ω] (p : Ω → Fin 4) (hp : Function.Surjective p)
    (hX : (marginalRange (ceX0 ∘ p)).Finite) (hY : (marginalRange (ceY0 ∘ p)).Finite) :
    minCondCard (ceX0 ∘ p) (ceY0 ∘ p) hX hY = 2 := by
  obtain ⟨y, _, hy_eq⟩ :=
    exists_mem_marginalRange_card_condFinset_eq_minCondCard (ceX0 ∘ p) (ceY0 ∘ p) hX hY
  rw [← hy_eq]; cases y <;> [rw [ce_cond_false p hp hX]; rw [ce_cond_true p hp hX]] <;> decide

/-- **Counterexample to exact additivity on unrelated pairs**: on
$\Omega = \mathrm{Fin}\, 4 \times \mathrm{Fin}\, 4$, there exist unrelated uncertain variable pairs
$(X_0, Y_0)$ and $(X_1, Y_1)$ such that
$\mathcal{L}_\star((X_0, X_1) \to (Y_0, Y_1)) = \log 6$, whereas
$\sum_{i=0}^1 \mathcal{L}(X_i \to Y_i) = \log(9/4)$ and
$\sum_{i=0}^1 \mathcal{L}_\star(X_i \to Y_i) = \log 4$. -/
theorem prop3e_counterexample :
    ∃ (X : Fin 2 → (Fin 4 × Fin 4) → Fin 3) (Y : Fin 2 → (Fin 4 × Fin 4) → Bool),
      FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω)) ∧
      Unrelated (fun ω ↦ (X 0 ω, Y 0 ω)) (fun ω ↦ (X 1 ω, Y 1 ω)) ∧
      maximalGuessingLeakage (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω)
        (pi_tuple_finite X fun _ ↦ Set.toFinite _)
        (pi_tuple_finite Y fun _ ↦ Set.toFinite _) = Real.log 6 ∧
      (∑ i : Fin 2, guessingLeakage (X i) (Y i) (Set.toFinite _) (Set.toFinite _)) =
        Real.log (9 / 4) ∧
      (∑ i : Fin 2, maximalGuessingLeakage (X i) (Y i) (Set.toFinite _) (Set.toFinite _)) =
        Real.log 4 ∧
      maximalGuessingLeakage (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω)
        (pi_tuple_finite X fun _ ↦ Set.toFinite _)
        (pi_tuple_finite Y fun _ ↦ Set.toFinite _) ≠
        ∑ i : Fin 2, guessingLeakage (X i) (Y i) (Set.toFinite _) (Set.toFinite _) ∧
      ∑ i : Fin 2, maximalGuessingLeakage (X i) (Y i) (Set.toFinite _) (Set.toFinite _) <
        maximalGuessingLeakage (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω)
          (pi_tuple_finite X fun _ ↦ Set.toFinite _)
          (pi_tuple_finite Y fun _ ↦ Set.toFinite _) := by
  let p : Fin 2 → (Fin 4 × Fin 4) → Fin 4 := Fin.cases Prod.fst (Fin.cases Prod.snd finZeroElim)
  let X : Fin 2 → (Fin 4 × Fin 4) → Fin 3 := fun i ↦ ceX0 ∘ p i
  let Y : Fin 2 → (Fin 4 × Fin 4) → Bool := fun i ↦ ceY0 ∘ p i
  have hp_surj : ∀ i : Fin 2, Function.Surjective (p i) := by
    intro i a; fin_cases i <;> [exact ⟨(a, 0), rfl⟩; exact ⟨(0, a), rfl⟩]
  have hFam : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω)) := by
    rw [familyUnrelated_iff]; intro f hf
    rcases (mem_marginalRange _ (f 0)).mp (hf 0) with ⟨ω₀, hω₀⟩
    rcases (mem_marginalRange _ (f 1)).mp (hf 1) with ⟨ω₁, hω₁⟩
    refine ⟨(ω₀.1, ω₁.2), funext fun i ↦ ?_⟩; fin_cases i <;> assumption
  have hPair : Unrelated (fun ω ↦ (X 0 ω, Y 0 ω)) (fun ω ↦ (X 1 ω, Y 1 ω)) := by
    rw [unrelated_iff_jointRange_eq_prod]
    refine Set.Subset.antisymm (jointRange_subset_prod _ _) ?_
    rintro ⟨u, v⟩ ⟨⟨ω₀, rfl⟩, ⟨ω₁, rfl⟩⟩; exact ⟨(ω₀.1, ω₁.2), rfl⟩
  have hX : ∀ i, (marginalRange (X i)).Finite := fun _ ↦ Set.toFinite _
  have hY : ∀ i, (marginalRange (Y i)).Finite := fun _ ↦ Set.toFinite _
  have hcardX : ∀ i, (marginalFinset (X i) (hX i)).card = 3 := fun i ↦ by
    rw [ce_marginalX (p i) (hp_surj i) (hX i), Finset.card_univ, Fintype.card_fin]
  have hmin : ∀ i, minCondCard (X i) (Y i) (hX i) (hY i) = 2 :=
    fun i ↦ ce_minCondCard (p i) (hp_surj i) (hX i) (hY i)
  have hTup :
      maximalGuessingLeakage (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω)
        (pi_tuple_finite X hX) (pi_tuple_finite Y hY) = Real.log 6 := by
    rw [maximalGuessingLeakage_pi_of_familyUnrelated X Y hX hY hFam]
    simp only [Fin.prod_univ_two, hcardX 0, hcardX 1, hmin 0, hmin 1]; norm_num
  have hSumL :
      (∑ i : Fin 2, guessingLeakage (X i) (Y i) (hX i) (hY i)) = Real.log (9 / 4) := by
    have hterm : ∀ i : Fin 2, guessingLeakage (X i) (Y i) (hX i) (hY i) = Real.log (3 / 2) :=
      fun i ↦ by rw [guessingLeakage_def, hcardX i, hmin i]; norm_num
    simp_rw [hterm, Fin.sum_univ_two]; rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hSumMax :
      (∑ i : Fin 2, maximalGuessingLeakage (X i) (Y i) (hX i) (hY i)) = Real.log 4 := by
    have hterm :
        ∀ i : Fin 2, maximalGuessingLeakage (X i) (Y i) (hX i) (hY i) = Real.log 2 :=
      fun i ↦ by rw [maximalGuessingLeakage_eq, hcardX i, hmin i]; norm_num
    simp_rw [hterm, Fin.sum_univ_two]; rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  refine ⟨X, Y, hFam, hPair, hTup, hSumL, hSumMax, ?_, ?_⟩
  · rw [hTup, hSumL]; exact ne_of_gt (Real.log_lt_log (by norm_num) (by norm_num))
  · rw [hSumMax, hTup]; exact Real.log_lt_log (by norm_num) (by norm_num)

end LeakageFoundations

/-! ### Section III (Remark 1): Asymmetry of Maximal Guessing Leakage -/

section Asymmetry

variable {Ω α β : Type*}

/-- **Asymmetry of base-$b$ maximal guessing leakage** ($b > 1$): if $X$ and $Y$ have joint range
$\{(x_1, y_1), (x_2, y_1), (x_3, y_2)\}$ with $x_1, x_2, x_3$ pairwise distinct and $y_1 \ne y_2$,
then $\mathcal{L}_{\star, b}(X \to Y) = \log_b 3 \ne \log_b 2 = \mathcal{L}_{\star, b}(Y \to X)$. -/
theorem maximalGuessingLeakageBase_asymmetry_of_jointRange {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    {x₁ x₂ x₃ : α} {y₁ y₂ : β}
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃) (hy₁₂ : y₁ ≠ y₂)
    (hjoint : jointRange X Y = {(x₁, y₁), (x₂, y₁), (x₃, y₂)}) :
    maximalGuessingLeakageBase b X Y hX hY = Real.logb b 3 ∧
      maximalGuessingLeakageBase b Y X hY hX = Real.logb b 2 ∧
      maximalGuessingLeakageBase b X Y hX hY ≠ maximalGuessingLeakageBase b Y X hY hX := by
  classical
  have hmem : ∀ x y, (x, y) ∈ jointRange X Y ↔
      (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₁) ∨ (x = x₃ ∧ y = y₂) := by
    intro x y; rw [hjoint]; simp [Prod.ext_iff]
  have hex : ∀ x y, (x, y) ∈ jointRange X Y → ∃ ω, X ω = x ∧ Y ω = y := fun x y h ↦ by
    rcases (mem_jointRange X Y _).mp h with ⟨ω, hω⟩; exact ⟨ω, Prod.ext_iff.mp hω⟩
  have hxy₁ := hex x₁ y₁ ((hmem x₁ y₁).mpr (Or.inl ⟨rfl, rfl⟩))
  have hxy₂ := hex x₂ y₁ ((hmem x₂ y₁).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hxy₃ := hex x₃ y₂ ((hmem x₃ y₂).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hmargX : marginalFinset X hX = {x₁, x₂, x₃} := by
    ext x; rw [mem_marginalFinset, mem_marginalRange]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ω, rfl⟩
      rcases (hmem (X ω) (Y ω)).mp ((mem_jointRange X Y _).mpr ⟨ω, rfl⟩) with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    · rintro (rfl | rfl | rfl)
      · obtain ⟨ω, hω, _⟩ := hxy₁; exact ⟨ω, hω⟩
      · obtain ⟨ω, hω, _⟩ := hxy₂; exact ⟨ω, hω⟩
      · obtain ⟨ω, hω, _⟩ := hxy₃; exact ⟨ω, hω⟩
  have hmargY : marginalFinset Y hY = {y₁, y₂} := by
    ext y; rw [mem_marginalFinset, mem_marginalRange]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ω, rfl⟩
      rcases (hmem (X ω) (Y ω)).mp ((mem_jointRange X Y _).mpr ⟨ω, rfl⟩) with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    · rintro (rfl | rfl)
      · obtain ⟨ω, _, hω⟩ := hxy₁; exact ⟨ω, hω⟩
      · obtain ⟨ω, _, hω⟩ := hxy₃; exact ⟨ω, hω⟩
  have hcardX : (marginalFinset X hX).card = 3 := by
    rw [hmargX, Finset.card_insert_of_notMem (by simp [hx₁₂, hx₁₃]), Finset.card_pair hx₂₃]
  have hcardY : (marginalFinset Y hY).card = 2 := by rw [hmargY, Finset.card_pair hy₁₂]
  have hcondXY : condFinset X Y hX y₂ = {x₃} := by
    ext x; rw [mem_condFinset, mem_condRange, Finset.mem_singleton]
    constructor
    · rintro ⟨ω, rfl, hy⟩
      rcases (hmem (X ω) (Y ω)).mp ((mem_jointRange X Y _).mpr ⟨ω, rfl⟩) with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨hx, _⟩
      · exact absurd (hy.symm.trans h) hy₁₂.symm
      · exact absurd (hy.symm.trans h) hy₁₂.symm
      · exact hx
    · rintro rfl; exact hxy₃
  have hcondYX : condFinset Y X hY x₁ = {y₁} := by
    ext y; rw [mem_condFinset, mem_condRange, Finset.mem_singleton]
    constructor
    · rintro ⟨ω, rfl, hx⟩
      rcases (hmem (X ω) (Y ω)).mp ((mem_jointRange X Y _).mpr ⟨ω, rfl⟩) with
        ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hy
      · exact absurd (hx.symm.trans h) hx₁₂
      · exact absurd (hx.symm.trans h) hx₁₃
    · rintro rfl; obtain ⟨ω, h1, h2⟩ := hxy₁; exact ⟨ω, h2, h1⟩
  have hminXY : minCondCard X Y hX hY = 1 := le_antisymm
    ((minCondCard_le X Y hX hY ((mem_marginalFinset Y hY y₂).mp (by rw [hmargY]; simp))).trans_eq
      (by rw [hcondXY, Finset.card_singleton]))
    (one_le_minCondCard X Y hX hY)
  have hminYX : minCondCard Y X hY hX = 1 := le_antisymm
    ((minCondCard_le Y X hY hX ((mem_marginalFinset X hX x₁).mp (by rw [hmargX]; simp))).trans_eq
      (by rw [hcondYX, Finset.card_singleton]))
    (one_le_minCondCard Y X hY hX)
  have hLXY : maximalGuessingLeakageBase b X Y hX hY = Real.logb b 3 := by
    rw [maximalGuessingLeakageBase_eq hb, hcardX, hminXY]; norm_num
  have hLYX : maximalGuessingLeakageBase b Y X hY hX = Real.logb b 2 := by
    rw [maximalGuessingLeakageBase_eq hb, hcardY, hminYX]; norm_num
  exact ⟨hLXY, hLYX, hLXY ▸ hLYX ▸ ne_of_gt (Real.logb_lt_logb hb (by norm_num) (by norm_num))⟩

/-- **Asymmetry of natural-logarithm maximal guessing leakage**: if $X$ and $Y$ have joint
range $\{(x_1, y_1), (x_2, y_1), (x_3, y_2)\}$ with $x_1, x_2, x_3$ pairwise distinct and
$y_1 \ne y_2$, then
$\mathcal{L}_\star(X \to Y) = \log 3 \ne \log 2 = \mathcal{L}_\star(Y \to X)$. -/
theorem maximalGuessingLeakage_asymmetry_of_jointRange
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    {x₁ x₂ x₃ : α} {y₁ y₂ : β}
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃) (hy₁₂ : y₁ ≠ y₂)
    (hjoint : jointRange X Y = {(x₁, y₁), (x₂, y₁), (x₃, y₂)}) :
    maximalGuessingLeakage X Y hX hY = Real.log 3 ∧
      maximalGuessingLeakage Y X hY hX = Real.log 2 ∧
      maximalGuessingLeakage X Y hX hY ≠ maximalGuessingLeakage Y X hY hX := by
  have h := maximalGuessingLeakageBase_asymmetry_of_jointRange
    (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX hY hx₁₂ hx₁₃ hx₂₃ hy₁₂ hjoint
  simp only [maximalGuessingLeakage_def, Real.logb, Real.log_exp, div_one] at h ⊢
  exact h

end Asymmetry

/-! ### Section IV & Appendix C: Non-Stochastic Identifiability and Inversion Formula -/

section IdentifiabilityAndInversion

variable {Ω α β : Type*}

/-- Pointwise characterization of base-$b$ $\varepsilon$-non-stochastic identifiability ($b > 1$):
$\mathcal{L}_b(U \to Y) \le \varepsilon$ holds if and only if
$\log_b\bigl(|\llbracket U \rrbracket| /
|\llbracket U \mid Y(\omega) = y \rrbracket|\bigr) \le \varepsilon$
for every $y \in \llbracket Y \rrbracket$. -/
theorem isNonstochasticIdentifiableBase_pointwise {b ε : ℝ} (hb : 1 < b)
    (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    IsNonstochasticIdentifiableBase b ε U Y hU hY ↔
      ∀ y ∈ marginalRange Y,
        Real.logb b ((marginalFinset U hU).card / (condFinset U Y hU y).card) ≤ ε :=
  isNonstochasticIdentifiableBase_iff_forall hb U Y hU hY

/-- Pointwise characterization of natural-logarithm $\varepsilon$-non-stochastic identifiability:
$\mathcal{L}(U \to Y) \le \varepsilon$ holds if and only if
$\log\bigl(|\llbracket U \rrbracket| /
|\llbracket U \mid Y(\omega) = y \rrbracket|\bigr) \le \varepsilon$
for every $y \in \llbracket Y \rrbracket$. -/
theorem isNonstochasticIdentifiable_pointwise (ε : ℝ) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    IsNonstochasticIdentifiable ε U Y hU hY ↔
      ∀ y ∈ marginalRange Y,
        Real.log ((marginalFinset U hU).card / (condFinset U Y hU y).card) ≤ ε :=
  isNonstochasticIdentifiable_iff_forall ε U Y hU hY

/-- Multiplicative cardinality characterization of base-$b$ $\varepsilon$-identifiability ($b > 1$):
$|\llbracket U \rrbracket| \le b^\varepsilon |\llbracket U \mid Y(\omega) = y \rrbracket|$
for every $y \in \llbracket Y \rrbracket$. -/
theorem isNonstochasticIdentifiableBase_iff_card_le {b ε : ℝ} (hb : 1 < b)
    (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    IsNonstochasticIdentifiableBase b ε U Y hU hY ↔
      ∀ y ∈ marginalRange Y,
        ((marginalFinset U hU).card : ℝ) ≤ b ^ ε * (condFinset U Y hU y).card := by
  rw [isNonstochasticIdentifiableBase_iff_forall hb U Y hU hY]
  have hM_pos : (0 : ℝ) < (marginalFinset U hU).card := by
    exact_mod_cast card_marginalFinset_pos U hU
  refine forall_congr' fun y ↦ imp_congr_right fun hy ↦ ?_
  have hc_pos : (0 : ℝ) < (condFinset U Y hU y).card := by
    exact_mod_cast card_condFinset_pos U Y hU hy
  rw [Real.logb_le_iff_le_rpow hb (div_pos hM_pos hc_pos), div_le_iff₀ hc_pos]

/-- Exact base-$b$ exponential identity ($b > 1$) relating $\mathcal{L}_{\star, b}(X \to Y)$ and
$\mathcal{L}_b(X \to Y)$:
$b^{\mathcal{L}_{\star, b}(X \to Y)} + |\llbracket X \rrbracket|\, b^{-\mathcal{L}_b(X \to Y)} =
|\llbracket X \rrbracket| + 1$. -/
theorem rpow_maximalLeakageBase_add_card_mul_rpow_neg {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    b ^ maximalGuessingLeakageBase b X Y hX hY +
        (marginalFinset X hX).card * b ^ (-guessingLeakageBase b X Y hX hY) =
      (marginalFinset X hX).card + 1 := by
  rw [maximalGuessingLeakageBase_eq hb, guessingLeakageBase_def]
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hM_pos : (0 : ℝ) < (marginalFinset X hX).card := by
    exact_mod_cast card_marginalFinset_pos X hX
  have hm_pos : (0 : ℝ) < minCondCard X Y hX hY := by
    exact_mod_cast minCondCard_pos X Y hX hY
  have hm_le : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset X Y hX hY
  rw [Real.rpow_logb hb_pos hb.ne' (by linarith), Real.rpow_neg hb_pos.le,
    Real.rpow_logb hb_pos hb.ne' (div_pos hM_pos hm_pos), inv_div]
  field_simp [hM_pos.ne']
  ring

/-- Exact natural-logarithm exponential identity relating $\mathcal{L}_\star(X \to Y)$ and
$\mathcal{L}(X \to Y)$:
$e^{\mathcal{L}_\star(X \to Y)} + |\llbracket X \rrbracket|\, e^{-\mathcal{L}(X \to Y)} =
|\llbracket X \rrbracket| + 1$. -/
theorem exp_maximalLeakage_add_card_mul_exp_neg
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    Real.exp (maximalGuessingLeakage X Y hX hY) +
        (marginalFinset X hX).card * Real.exp (-guessingLeakage X Y hX hY) =
      (marginalFinset X hX).card + 1 :=
  exp_maximalGuessingLeakage_add_card_mul_exp_neg X Y hX hY

/-- **Base-$b$ identifiability upper bound** ($b > 1$): if $Y$ is $\varepsilon$-non-stochastically
identifiable on $X$ in base $b$, then
$\mathcal{L}_{\star, b}(X \to Y) \le
\log_b\bigl(|\llbracket X \rrbracket|(1 - b^{-\varepsilon}) + 1\bigr)$. -/
theorem maximalLeakageBase_le_of_identifiable {b ε : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hId : IsNonstochasticIdentifiableBase b ε X Y hX hY) :
    maximalGuessingLeakageBase b X Y hX hY ≤
      Real.logb b ((marginalFinset X hX).card * (1 - b ^ (-ε)) + 1) :=
  maximalGuessingLeakageBase_le_of_identifiable hb X Y hX hY hId

/-- **Identifiability upper bound**: if $Y$ is $\varepsilon$-non-stochastically identifiable on
$X$, then
$\mathcal{L}_\star(X \to Y) \le
\log\bigl(|\llbracket X \rrbracket|(1 - e^{-\varepsilon}) + 1\bigr)$. -/
theorem maximalLeakage_le_of_identifiable {ε : ℝ}
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hId : IsNonstochasticIdentifiable ε X Y hX hY) :
    maximalGuessingLeakage X Y hX hY ≤
      Real.log ((marginalFinset X hX).card * (1 - Real.exp (-ε)) + 1) :=
  maximalGuessingLeakage_le_of_identifiable X Y hX hY hId

/-- As the privacy budget $\varepsilon \to 0^+$, the identifiability upper bound
$\log\bigl(|\llbracket X \rrbracket|(1 - e^{-\varepsilon}) + 1\bigr)$ converges to $0$. -/
theorem tendsto_identifiabilityBound_zero (X : Ω → α)
    (hX : (marginalRange X).Finite) :
    Filter.Tendsto
      (fun ε : ℝ ↦ Real.log ((marginalFinset X hX).card * (1 - Real.exp (-ε)) + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : ContinuousOn
      (fun ε : ℝ ↦ Real.log ((marginalFinset X hX).card * (1 - Real.exp (-ε)) + 1))
      (Set.Ici 0) := by
    refine ContinuousOn.log (by fun_prop) fun ε hε ↦ ?_
    have hprod : 0 ≤ ((marginalFinset X hX).card : ℝ) * (1 - Real.exp (-ε)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)))
    linarith
  have h0 :
      Real.log ((marginalFinset X hX).card * (1 - Real.exp (-(0 : ℝ))) + 1) = 0 := by
    simp
  simpa [h0] using (hcont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Positivity of the inversion denominator
$|\llbracket X \rrbracket| + 1 - b^{\mathcal{L}_{\star, b}(X \to Y)} > 0$ for $b > 1$. -/
theorem inversion_denom_pos {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    (0 : ℝ) < (marginalFinset X hX).card + 1 - b ^ maximalGuessingLeakageBase b X Y hX hY := by
  rw [maximalGuessingLeakageBase_eq hb]
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hm_pos : (0 : ℝ) < minCondCard X Y hX hY := by
    exact_mod_cast minCondCard_pos X Y hX hY
  have hm_le : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset X Y hX hY
  rw [Real.rpow_logb hb_pos hb.ne' (by linarith)]
  linarith

/-- **Inversion formula** ($b > 1$): expressing $\mathcal{L}_b(X \to Y)$ in terms of
$\mathcal{L}_{\star, b}(X \to Y)$,
$\mathcal{L}_b(X \to Y) =
\log_b\bigl(|\llbracket X \rrbracket| /
(|\llbracket X \rrbracket| + 1 - b^{\mathcal{L}_{\star, b}(X \to Y)})\bigr)$. -/
theorem guessingLeakageBase_eq_logb_inversion {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakageBase b X Y hX hY =
      Real.logb b ((marginalFinset X hX).card /
        ((marginalFinset X hX).card + 1 - b ^ maximalGuessingLeakageBase b X Y hX hY)) := by
  rw [maximalGuessingLeakageBase_eq hb, guessingLeakageBase_def]
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hm_le : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset X Y hX hY
  rw [Real.rpow_logb hb_pos hb.ne' (by linarith)]
  congr 1; field_simp; ring

/-- **Natural-logarithm inversion formula**: expressing $\mathcal{L}(X \to Y)$ in terms of
$\mathcal{L}_\star(X \to Y)$,
$\mathcal{L}(X \to Y) =
\log\bigl(|\llbracket X \rrbracket| /
(|\llbracket X \rrbracket| + 1 - e^{\mathcal{L}_\star(X \to Y)})\bigr)$. -/
theorem guessingLeakage_eq_log_inversion
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakage X Y hX hY =
      Real.log ((marginalFinset X hX).card /
        ((marginalFinset X hX).card + 1 - Real.exp (maximalGuessingLeakage X Y hX hY))) := by
  rw [maximalGuessingLeakage_eq, guessingLeakage_def]
  have hm_le : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset X Y hX hY
  rw [Real.exp_log (by linarith)]
  congr 1; field_simp; ring

/-- **Converse inversion formula** ($b > 1$): expressing $\mathcal{L}_{\star, b}(X \to Y)$ in terms
of $\mathcal{L}_b(X \to Y)$,
$\mathcal{L}_{\star, b}(X \to Y) =
\log_b\bigl(|\llbracket X \rrbracket|(1 - b^{-\mathcal{L}_b(X \to Y)}) + 1\bigr)$. -/
theorem maximalLeakageBase_eq_logb_inversion {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakageBase b X Y hX hY =
      Real.logb b ((marginalFinset X hX).card *
        (1 - b ^ (-guessingLeakageBase b X Y hX hY)) + 1) := by
  have hid := rpow_maximalLeakageBase_add_card_mul_rpow_neg hb X Y hX hY
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hval :
      b ^ maximalGuessingLeakageBase b X Y hX hY =
        (marginalFinset X hX).card * (1 - b ^ (-guessingLeakageBase b X Y hX hY)) + 1 := by
    linarith
  rw [← hval, Real.logb_rpow hb_pos hb.ne']

/-- **Monotonicity of $\mathcal{L}_b(X \to Y)$ in $\mathcal{L}_{\star, b}(X \to Y)$** ($b > 1$):
for fixed input alphabet cardinality $|\llbracket X_1 \rrbracket| = |\llbracket X_2 \rrbracket|$,
$\mathcal{L}_b(X_1 \to Y_1) \le \mathcal{L}_b(X_2 \to Y_2)$ if and only if
$\mathcal{L}_{\star, b}(X_1 \to Y_1) \le \mathcal{L}_{\star, b}(X_2 \to Y_2)$. -/
theorem guessingLeakageBase_mono_in_maximal {b : ℝ} (hb : 1 < b)
    {Ω₁ Ω₂ α₁ α₂ β₁ β₂ : Type*} [Nonempty Ω₁] [Nonempty Ω₂]
    (X₁ : Ω₁ → α₁) (Y₁ : Ω₁ → β₁) (hX₁ : (marginalRange X₁).Finite)
    (hY₁ : (marginalRange Y₁).Finite)
    (X₂ : Ω₂ → α₂) (Y₂ : Ω₂ → β₂) (hX₂ : (marginalRange X₂).Finite)
    (hY₂ : (marginalRange Y₂).Finite)
    (hcard : (marginalFinset X₁ hX₁).card = (marginalFinset X₂ hX₂).card) :
    guessingLeakageBase b X₁ Y₁ hX₁ hY₁ ≤ guessingLeakageBase b X₂ Y₂ hX₂ hY₂ ↔
      maximalGuessingLeakageBase b X₁ Y₁ hX₁ hY₁ ≤
        maximalGuessingLeakageBase b X₂ Y₂ hX₂ hY₂ := by
  rw [guessingLeakageBase_eq_logb_inversion hb X₁ Y₁ hX₁ hY₁,
    guessingLeakageBase_eq_logb_inversion hb X₂ Y₂ hX₂ hY₂]
  have hN_pos : (0 : ℝ) < (marginalFinset X₁ hX₁).card := by
    exact_mod_cast card_marginalFinset_pos X₁ hX₁
  have hd₁ : (0 : ℝ) < (marginalFinset X₁ hX₁).card + 1 -
      b ^ maximalGuessingLeakageBase b X₁ Y₁ hX₁ hY₁ :=
    inversion_denom_pos hb X₁ Y₁ hX₁ hY₁
  have hd₂ : (0 : ℝ) < (marginalFinset X₂ hX₂).card + 1 -
      b ^ maximalGuessingLeakageBase b X₂ Y₂ hX₂ hY₂ :=
    inversion_denom_pos hb X₂ Y₂ hX₂ hY₂
  rw [hcard] at hN_pos hd₁ ⊢
  rw [Real.logb_le_logb hb (div_pos hN_pos hd₁) (div_pos hN_pos hd₂),
    div_le_div_iff₀ hd₁ hd₂, mul_le_mul_iff_right₀ hN_pos]
  constructor
  · intro hden; exact (Real.rpow_le_rpow_left_iff hb).mp (by linarith)
  · intro hL; have hpow := (Real.rpow_le_rpow_left_iff hb).mpr hL; linarith

end IdentifiabilityAndInversion

/-! ### Section III (Example 1 & Figure 1): Majority Vote Privacy Analysis -/

section MajorityVote

/-- Majority-vote threshold function $\mathfrak{q} : \{0, 1\}^n \to \{0, 1\}$, returning $0$ when
$2 \sum_{i=1}^n x_i < n$ and $1$ otherwise. -/
def majorityVoteThreshold (n : ℕ) (x : Fin n → Fin 2) : Fin 2 :=
  if (∑ i : Fin n, (x i : ℕ)) * 2 < n then 0 else 1

/-- Definitional unfolding of `majorityVoteThreshold`. -/
lemma majorityVoteThreshold_def (n : ℕ) (x : Fin n → Fin 2) :
    majorityVoteThreshold n x = if (∑ i : Fin n, (x i : ℕ)) * 2 < n then 0 else 1 :=
  rfl

/-- Natural-number characterization of `majorityVoteThreshold n x = 0`. -/
@[simp]
lemma majorityVoteThreshold_eq_zero_iff_nat (n : ℕ) (x : Fin n → Fin 2) :
    majorityVoteThreshold n x = 0 ↔ (∑ i : Fin n, (x i : ℕ)) * 2 < n := by
  rw [majorityVoteThreshold_def]; split_ifs with h <;> simp [h]

/-- Natural-number characterization of `majorityVoteThreshold n x = 1`. -/
@[simp]
lemma majorityVoteThreshold_eq_one_iff_nat (n : ℕ) (x : Fin n → Fin 2) :
    majorityVoteThreshold n x = 1 ↔ n ≤ (∑ i : Fin n, (x i : ℕ)) * 2 := by
  rw [majorityVoteThreshold_def]
  split_ifs with h
  · simp [Nat.not_le.mpr h]
  · simp [Nat.not_lt.mp h]

/-- On the all-zero vote vector with $n \ge 1$ voters, `majorityVoteThreshold` evaluates to $0$. -/
@[simp]
lemma majorityVoteThreshold_zero (n : ℕ) (hn : 1 ≤ n) :
    majorityVoteThreshold n (fun _ ↦ 0) = 0 := by
  rw [majorityVoteThreshold_eq_zero_iff_nat]; simp; omega

/-- On the all-one vote vector, `majorityVoteThreshold` evaluates to $1$. -/
@[simp]
lemma majorityVoteThreshold_one (n : ℕ) :
    majorityVoteThreshold n (fun _ ↦ 1) = 1 := by
  rw [majorityVoteThreshold_eq_one_iff_nat]; simp; omega

/-- Real-valued threshold characterization: `majorityVoteThreshold n x = 0` if and only if
$\sum_{i=1}^n x_i < n / 2$. -/
theorem majorityVoteThreshold_eq_zero_iff (n : ℕ) (x : Fin n → Fin 2) :
    majorityVoteThreshold n x = 0 ↔ (∑ i : Fin n, (x i : ℝ)) < (n : ℝ) / 2 := by
  rw [majorityVoteThreshold_eq_zero_iff_nat, lt_div_iff₀ (by norm_num)]
  have hcast : (((∑ i : Fin n, (x i : ℕ)) * 2 : ℕ) : ℝ) = (∑ i : Fin n, (x i : ℝ)) * 2 := by
    push_cast; rfl
  rw [← Nat.cast_lt (α := ℝ), hcast]

/-- Real-valued threshold characterization: `majorityVoteThreshold n x = 1` if and only if
$n / 2 \le \sum_{i=1}^n x_i$. -/
theorem majorityVoteThreshold_eq_one_iff (n : ℕ) (x : Fin n → Fin 2) :
    majorityVoteThreshold n x = 1 ↔ (n : ℝ) / 2 ≤ ∑ i : Fin n, (x i : ℝ) := by
  rw [majorityVoteThreshold_eq_one_iff_nat, div_le_iff₀ (by norm_num)]
  have hcast : (((∑ i : Fin n, (x i : ℕ)) * 2 : ℕ) : ℝ) = (∑ i : Fin n, (x i : ℝ)) * 2 := by
    push_cast; rfl
  rw [← Nat.cast_le (α := ℝ), hcast]

private lemma card_majorityVote_marginalFinset_all (n : ℕ)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    (marginalFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) hX).card = 2 ^ n := by
  have hset : marginalFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) hX = Finset.univ := by
    ext x; simp [mem_marginalFinset, mem_marginalRange]
  rw [hset, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma majorityVote_singleVote_marginalFinset {n : ℕ} (i : Fin n)
    (hU : (marginalRange (fun x : Fin n → Fin 2 ↦ x i)).Finite) :
    marginalFinset (fun x : Fin n → Fin 2 ↦ x i) hU = Finset.univ := by
  ext b; rw [mem_marginalFinset, mem_marginalRange]; simp only [Finset.mem_univ, iff_true]
  fin_cases b <;> [exact ⟨fun _ ↦ 0, rfl⟩; exact ⟨fun _ ↦ 1, rfl⟩]

private lemma sum_update_zero_one {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, ((Function.update (fun _ : Fin n ↦ (0 : Fin 2)) i 1 j : Fin 2) : ℕ)) = 1 := by
  have hfun :
      (fun j : Fin n ↦ ((Function.update (fun _ : Fin n ↦ (0 : Fin 2)) i 1 j : Fin 2) : ℕ)) =
        fun j : Fin n ↦ if j = i then 1 else 0 := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hfun]; simp

private lemma sum_update_one_zero {n : ℕ} (i : Fin n) :
    (∑ j : Fin n,
      ((Function.update (fun _ : Fin n ↦ (1 : Fin 2)) i 0 j : Fin 2) : ℕ)) = n - 1 := by
  have hfun :
      (fun j : Fin n ↦ ((Function.update (fun _ : Fin n ↦ (1 : Fin 2)) i 0 j : Fin 2) : ℕ)) =
        fun j : Fin n ↦ if j = i then 0 else 1 := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hfun, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

private lemma singleVote_condFinset_eq_univ {n : ℕ} (i : Fin n)
    (hU : (marginalRange (fun x : Fin n → Fin 2 ↦ x i)).Finite) (y : Fin 2)
    (x₀ x₁ : Fin n → Fin 2) (hx₀ : x₀ i = 0) (hy₀ : majorityVoteThreshold n x₀ = y)
    (hx₁ : x₁ i = 1) (hy₁ : majorityVoteThreshold n x₁ = y) :
    condFinset (fun x : Fin n → Fin 2 ↦ x i) (majorityVoteThreshold n) hU y = Finset.univ := by
  ext b; rw [mem_condFinset, mem_condRange]; simp only [Finset.mem_univ, iff_true]
  fin_cases b <;> [exact ⟨x₀, hx₀, hy₀⟩; exact ⟨x₁, hx₁, hy₁⟩]

/-- Conditional range of an individual vote $X_i$ given $Y = 0$ for $n = 1$ voter:
$\llbracket X_i \mid Y(\omega) = 0 \rrbracket = \{0\}$. -/
theorem majorityVote_singleVote_condFinset_zero_of_eq_one (i : Fin 1)
    (hU : (marginalRange (fun x : Fin 1 → Fin 2 ↦ x i)).Finite) :
    condFinset (fun x : Fin 1 → Fin 2 ↦ x i) (majorityVoteThreshold 1) hU 0 = {0} := by
  ext b; rw [mem_condFinset, mem_condRange, Finset.mem_singleton]
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  constructor
  · rintro ⟨x, rfl, hy⟩
    rw [majorityVoteThreshold_eq_zero_iff_nat, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at hy
    omega
  · rintro rfl; exact ⟨fun _ ↦ 0, rfl, majorityVoteThreshold_zero 1 le_rfl⟩

/-- Conditional range of an individual vote $X_i$ given $Y = 1$ for $n = 1$ voter:
$\llbracket X_i \mid Y(\omega) = 1 \rrbracket = \{1\}$. -/
theorem majorityVote_singleVote_condFinset_one_of_eq_one (i : Fin 1)
    (hU : (marginalRange (fun x : Fin 1 → Fin 2 ↦ x i)).Finite) :
    condFinset (fun x : Fin 1 → Fin 2 ↦ x i) (majorityVoteThreshold 1) hU 1 = {1} := by
  ext b; rw [mem_condFinset, mem_condRange, Finset.mem_singleton]
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  constructor
  · rintro ⟨x, rfl, hy⟩
    rw [majorityVoteThreshold_eq_one_iff_nat, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at hy
    omega
  · rintro rfl; exact ⟨fun _ ↦ 1, rfl, majorityVoteThreshold_one 1⟩

/-- Conditional range of an individual vote $X_i$ given $Y = 0$ for $n = 2$ voters:
$\llbracket X_i \mid Y(\omega) = 0 \rrbracket = \{0\}$. -/
theorem majorityVote_singleVote_condFinset_zero_of_eq_two (i : Fin 2)
    (hU : (marginalRange (fun x : Fin 2 → Fin 2 ↦ x i)).Finite) :
    condFinset (fun x : Fin 2 → Fin 2 ↦ x i) (majorityVoteThreshold 2) hU 0 = {0} := by
  ext b; rw [mem_condFinset, mem_condRange, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl, hy⟩
    rw [majorityVoteThreshold_eq_zero_iff_nat] at hy
    have hle : (x i : ℕ) ≤ ∑ j : Fin 2, (x j : ℕ) :=
      Finset.single_le_sum (f := fun j : Fin 2 ↦ (x j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  · rintro rfl; exact ⟨fun _ ↦ 0, rfl, majorityVoteThreshold_zero 2 (by omega)⟩

/-- Conditional range of an individual vote $X_i$ given $Y = 1$ for $n = 2$ voters:
$\llbracket X_i \mid Y(\omega) = 1 \rrbracket = \{0, 1\}$. -/
theorem majorityVote_singleVote_condFinset_one_of_eq_two (i : Fin 2)
    (hU : (marginalRange (fun x : Fin 2 → Fin 2 ↦ x i)).Finite) :
    condFinset (fun x : Fin 2 → Fin 2 ↦ x i) (majorityVoteThreshold 2) hU 1 = Finset.univ :=
  singleVote_condFinset_eq_univ i hU 1
    (Function.update (fun _ ↦ 1) i 0) (fun _ ↦ 1) (Function.update_self i 0 _)
    (by rw [majorityVoteThreshold_eq_one_iff_nat, sum_update_one_zero])
    rfl (majorityVoteThreshold_one 2)

/-- Conditional range of an individual vote $X_i$ given $Y = 0$ for $n \ge 3$ voters:
$\llbracket X_i \mid Y(\omega) = 0 \rrbracket = \{0, 1\}$. -/
theorem majorityVote_singleVote_condFinset_zero_of_ge_three {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    (hU : (marginalRange (fun x : Fin n → Fin 2 ↦ x i)).Finite) :
    condFinset (fun x : Fin n → Fin 2 ↦ x i) (majorityVoteThreshold n) hU 0 = Finset.univ :=
  singleVote_condFinset_eq_univ i hU 0
    (fun _ ↦ 0) (Function.update (fun _ ↦ 0) i 1) rfl (majorityVoteThreshold_zero n (by omega))
    (Function.update_self i 1 _)
    (by rw [majorityVoteThreshold_eq_zero_iff_nat, sum_update_zero_one]; omega)

/-- Conditional range of an individual vote $X_i$ given $Y = 1$ for $n \ge 3$ voters:
$\llbracket X_i \mid Y(\omega) = 1 \rrbracket = \{0, 1\}$. -/
theorem majorityVote_singleVote_condFinset_one_of_ge_three {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    (hU : (marginalRange (fun x : Fin n → Fin 2 ↦ x i)).Finite) :
    condFinset (fun x : Fin n → Fin 2 ↦ x i) (majorityVoteThreshold n) hU 1 = Finset.univ :=
  singleVote_condFinset_eq_univ i hU 1
    (Function.update (fun _ ↦ 1) i 0) (fun _ ↦ 1) (Function.update_self i 0 _)
    (by rw [majorityVoteThreshold_eq_one_iff_nat, sum_update_one_zero]; omega)
    rfl (majorityVoteThreshold_one n)

/-- Base-$2$ guessing leakage about an individual vote $X_i$ for $n = 1$ voter:
$\mathcal{L}_2(X_i \to Y) = 1$. -/
theorem guessingLeakageBase_singleVote_eq_one_of_eq_one (i : Fin 1)
    (hU : (marginalRange (fun x : Fin 1 → Fin 2 ↦ x i)).Finite)
    (hY : (marginalRange (majorityVoteThreshold 1)).Finite) :
    guessingLeakageBase 2 (fun x : Fin 1 → Fin 2 ↦ x i) (majorityVoteThreshold 1) hU hY = 1 := by
  have hmin : minCondCard (fun x : Fin 1 → Fin 2 ↦ x i) (majorityVoteThreshold 1) hU hY = 1 :=
    le_antisymm
      ((minCondCard_le _ _ hU hY ⟨fun _ ↦ 0, majorityVoteThreshold_zero 1 le_rfl⟩).trans_eq
        (by rw [majorityVote_singleVote_condFinset_zero_of_eq_one i hU, Finset.card_singleton]))
      (one_le_minCondCard _ _ hU hY)
  rw [guessingLeakageBase_def, majorityVote_singleVote_marginalFinset i hU, hmin]; norm_num

/-- Base-$2$ guessing leakage about an individual vote $X_i$ for $n = 2$ voters:
$\mathcal{L}_2(X_i \to Y) = 1$. -/
theorem guessingLeakageBase_singleVote_eq_one_of_eq_two (i : Fin 2)
    (hU : (marginalRange (fun x : Fin 2 → Fin 2 ↦ x i)).Finite)
    (hY : (marginalRange (majorityVoteThreshold 2)).Finite) :
    guessingLeakageBase 2 (fun x : Fin 2 → Fin 2 ↦ x i) (majorityVoteThreshold 2) hU hY = 1 := by
  have hmin : minCondCard (fun x : Fin 2 → Fin 2 ↦ x i) (majorityVoteThreshold 2) hU hY = 1 :=
    le_antisymm
      ((minCondCard_le _ _ hU hY ⟨fun _ ↦ 0, majorityVoteThreshold_zero 2 (by omega)⟩).trans_eq
        (by rw [majorityVote_singleVote_condFinset_zero_of_eq_two i hU, Finset.card_singleton]))
      (one_le_minCondCard _ _ hU hY)
  rw [guessingLeakageBase_def, majorityVote_singleVote_marginalFinset i hU, hmin]; norm_num

/-- Base-$2$ guessing leakage about an individual vote $X_i$ for $n \ge 3$ voters:
$\mathcal{L}_2(X_i \to Y) = 0$. -/
theorem guessingLeakageBase_singleVote_eq_zero_of_ge_three {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    (hU : (marginalRange (fun x : Fin n → Fin 2 ↦ x i)).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    guessingLeakageBase 2 (fun x : Fin n → Fin 2 ↦ x i) (majorityVoteThreshold n) hU hY = 0 := by
  have hunrel : Unrelated (fun x : Fin n → Fin 2 ↦ x i) (majorityVoteThreshold n) := by
    rw [unrelated_def]; intro y _
    rw [← coe_condFinset _ _ hU y, ← coe_marginalFinset _ hU,
      majorityVote_singleVote_marginalFinset i hU]
    fin_cases y
    · exact congrArg (fun s : Finset (Fin 2) ↦ (s : Set (Fin 2)))
        (majorityVote_singleVote_condFinset_zero_of_ge_three hn i hU)
    · exact congrArg (fun s : Finset (Fin 2) ↦ (s : Set (Fin 2)))
        (majorityVote_singleVote_condFinset_one_of_ge_three hn i hU)
  exact (guessingLeakageBase_eq_zero_iff (by norm_num) _ _ hU hY).mpr hunrel

/-- Piecewise formula for base-$2$ guessing leakage about an individual vote $X_i$:
$\mathcal{L}_2(X_i \to Y) = 1$ for $n \in \{1, 2\}$ and $0$ for $n \ge 3$. -/
theorem guessingLeakageBase_singleVote_eq (n : ℕ) (i : Fin n)
    (hU : (marginalRange (fun x : Fin n → Fin 2 ↦ x i)).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    guessingLeakageBase 2 (fun x : Fin n → Fin 2 ↦ x i) (majorityVoteThreshold n) hU hY =
      if n ≤ 2 then 1 else 0 := by
  have hn_pos : 0 < n := Fin.pos i
  rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn3
  · have hn_eq : n = 1 := by omega
    subst hn_eq; rw [ite_eq_left (by omega)]
    exact guessingLeakageBase_singleVote_eq_one_of_eq_one i hU hY
  · rw [ite_eq_left (by omega)]; exact guessingLeakageBase_singleVote_eq_one_of_eq_two i hU hY
  · rw [ite_eq_right (by omega)]
    exact guessingLeakageBase_singleVote_eq_zero_of_ge_three hn3 i hU hY

private def votesEquivFinset (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun i ↦ x i = 1
  invFun s := fun i ↦ if i ∈ s then 1 else 0
  left_inv x := by
    ext i; have hxi : x i = 0 ∨ x i = 1 := by omega
    rcases hxi with h | h <;> simp [h]
  right_inv s := by ext i; simp

private lemma card_votesEquivFinset (n : ℕ) (x : Fin n → Fin 2) :
    (votesEquivFinset n x).card = ∑ i : Fin n, (x i : ℕ) := by
  have hfun : (fun i : Fin n ↦ (x i : ℕ)) = fun i : Fin n ↦ if x i = 1 then 1 else 0 := by
    ext i; have hxi : x i = 0 ∨ x i = 1 := by omega
    rcases hxi with h | h <;> simp [h]
  rw [hfun]; simp [votesEquivFinset]

private lemma range_succ_eq_Icc_zero (m : ℕ) : Finset.range (m + 1) = Finset.Icc 0 m := by
  ext k; simp

private lemma ico_succ_right_eq_Icc (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext k; simp

private lemma card_filter_card_mem (n : ℕ) (I : Finset ℕ) :
    (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ∈ I)).card =
      ∑ k ∈ I, Nat.choose n k := by
  let S : Finset (Finset (Fin n)) := Finset.univ.filter fun s ↦ s.card ∈ I
  rw [Finset.card_eq_sum_card_fiberwise (s := S) fun s hs ↦ (Finset.mem_filter.mp hs).2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfib : S.filter (fun s ↦ s.card = k) = Finset.univ.powersetCard k := by
    ext s; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ _]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hk, h⟩⟩
  rw [hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Equivalence between $n_0 = \lceil n / 2 \rceil - 1$ and $(n - 1) / 2$ for $n \ge 1$. -/
theorem ceil_half_sub_one_eq {n : ℕ} (hn : 1 ≤ n) :
    Int.ceil ((n : ℝ) / 2) - 1 = (((n - 1) / 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hdiv : (((k + 1) + (k + 1) : ℕ) : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hnat : ((k + 1) + (k + 1) - 1) / 2 = k := by omega
    rw [hdiv, Int.ceil_natCast, hnat]; push_cast; ring
  · have hdiv : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    have hceil : Int.ceil ((m : ℝ) + 1 / 2) = (m : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]; constructor <;> push_cast <;> linarith
    have hnat : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hdiv, hceil, hnat]; ring

/-- Conditional cardinality of all votes $X$ given $Y = 0$ for $n \ge 1$ voters:
$|\llbracket X \mid Y(\omega) = 0 \rrbracket| = \sum_{k=0}^{n_0} \binom{n}{k}$,
where $n_0 = (n - 1) / 2$. -/
theorem card_majorityVote_condFinset_zero {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 0).card =
      ∑ k ∈ Finset.Icc 0 ((n - 1) / 2), Nat.choose n k := by
  have hbij :
      (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 0).card =
        (Finset.univ.filter (fun s : Finset (Fin n) ↦
          s.card ∈ Finset.Icc 0 ((n - 1) / 2))).card := by
    refine Finset.card_equiv (votesEquivFinset n) fun x ↦ ?_
    simp only [mem_condFinset, mem_condRange, id_eq, exists_eq_left,
      majorityVoteThreshold_eq_zero_iff_nat, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc, card_votesEquivFinset]
    omega
  rw [hbij, card_filter_card_mem]

/-- Conditional cardinality of all votes $X$ given $Y = 1$ for $n \ge 1$ voters:
$|\llbracket X \mid Y(\omega) = 1 \rrbracket| = \sum_{k=n_0+1}^{n} \binom{n}{k}$, where
$n_0 = (n - 1) / 2$. -/
theorem card_majorityVote_condFinset_one {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 1).card =
      ∑ k ∈ Finset.Icc ((n - 1) / 2 + 1) n, Nat.choose n k := by
  have hbij :
      (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 1).card =
        (Finset.univ.filter (fun s : Finset (Fin n) ↦
          s.card ∈ Finset.Icc ((n - 1) / 2 + 1) n)).card := by
    refine Finset.card_equiv (votesEquivFinset n) fun x ↦ ?_
    have hle : (votesEquivFinset n x).card ≤ n := by
      simpa using Finset.card_le_univ (votesEquivFinset n x)
    rw [card_votesEquivFinset] at hle
    simp only [mem_condFinset, mem_condRange, id_eq, exists_eq_left,
      majorityVoteThreshold_eq_one_iff_nat, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc, card_votesEquivFinset]
    omega
  rw [hbij, card_filter_card_mem]

private lemma sum_cond_zero_add_cond_one {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 0).card +
      (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 1).card =
      2 ^ n := by
  rw [card_majorityVote_condFinset_zero hn hX, card_majorityVote_condFinset_one hn hX,
    ← range_succ_eq_Icc_zero, ← ico_succ_right_eq_Icc,
    Finset.sum_range_add_sum_Ico (Nat.choose n) (by omega), Nat.sum_range_choose]

/-- For odd $n \ge 1$, the two conditional ranges for $U = X$ have equal cardinality
$|\llbracket X \mid Y(\omega) = 0 \rrbracket| = |\llbracket X \mid Y(\omega) = 1 \rrbracket| =
2^{n - 1}$. -/
theorem card_majorityVote_condFinset_zero_eq_one_of_odd {n : ℕ} (hn : Odd n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 0).card =
      2 ^ (n - 1) ∧
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 1).card =
      2 ^ (n - 1) := by
  rcases hn with ⟨m, rfl⟩
  have hn1 : 1 ≤ 2 * m + 1 := by omega
  have hpow4 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm]
  have hc0 :
      (condFinset (id : (Fin (2 * m + 1) → Fin 2) → (Fin (2 * m + 1) → Fin 2))
        (majorityVoteThreshold (2 * m + 1)) hX 0).card = 2 ^ (2 * m) := by
    rw [card_majorityVote_condFinset_zero hn1 hX, show (2 * m + 1 - 1) / 2 = m by omega,
      ← range_succ_eq_Icc_zero, Nat.sum_range_choose_halfway m, hpow4]
  have hsum := sum_cond_zero_add_cond_one hn1 hX
  rw [hc0, show 2 ^ (2 * m + 1) = 2 ^ (2 * m) + 2 ^ (2 * m) by ring] at hsum
  rw [show 2 * m + 1 - 1 = 2 * m by omega]
  exact ⟨hc0, Nat.add_left_cancel hsum⟩

/-- For even $n \ge 2$, the conditional range given $Y = 1$ exceeds that given $Y = 0$ by the
central binomial coefficient $\binom{n}{n / 2}$:
$|\llbracket X \mid Y(\omega) = 1 \rrbracket| =
|\llbracket X \mid Y(\omega) = 0 \rrbracket| + \binom{n}{n / 2}$. -/
theorem card_majorityVote_condFinset_one_eq_zero_add_central_of_even {n : ℕ}
    (hne : Even n) (hn : 2 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 1).card =
      (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 0).card +
        Nat.choose n (n / 2) := by
  obtain ⟨k, rfl⟩ := hne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have hn1 : 1 ≤ (m + 1) + (m + 1) := by omega
  rw [card_majorityVote_condFinset_one hn1 hX, card_majorityVote_condFinset_zero hn1 hX,
    show ((m + 1) + (m + 1) - 1) / 2 = m by omega,
    show ((m + 1) + (m + 1)) / 2 = m + 1 by omega,
    ← range_succ_eq_Icc_zero, ← ico_succ_right_eq_Icc,
    Finset.sum_eq_sum_Ico_succ_bot (by omega), add_comm]
  congr 1
  have hsymm :
      ∑ j ∈ Finset.Ico (m + 2) ((m + 1) + (m + 1) + 1), ((m + 1) + (m + 1)).choose j =
        ∑ j ∈ Finset.Ico (m + 2) ((m + 1) + (m + 1) + 1),
          ((m + 1) + (m + 1)).choose (((m + 1) + (m + 1)) - j) :=
    Finset.sum_congr rfl fun j hj ↦
      (Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)).symm
  rw [hsymm, Finset.sum_Ico_reflect (fun j ↦ ((m + 1) + (m + 1)).choose j) (m + 2) le_rfl,
    show (m + 1) + (m + 1) + 1 - ((m + 1) + (m + 1) + 1) = 0 by omega,
    show (m + 1) + (m + 1) + 1 - (m + 2) = m + 1 by omega, Nat.Ico_zero_eq_range]

/-- For even $n \ge 2$,
$|\llbracket X \mid Y(\omega) = 0 \rrbracket| < |\llbracket X \mid Y(\omega) = 1 \rrbracket|$. -/
theorem card_majorityVote_condFinset_zero_lt_one_of_even {n : ℕ}
    (hne : Even n) (hn : 2 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX 0).card <
      (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX 1).card := by
  rw [card_majorityVote_condFinset_one_eq_zero_add_central_of_even hne hn hX]
  exact Nat.lt_add_of_pos_right (Nat.choose_pos (Nat.div_le_self n 2))

/-- For every $n \ge 1$,
$|\llbracket X \mid Y(\omega) = 0 \rrbracket| \le |\llbracket X \mid Y(\omega) = 1 \rrbracket|$. -/
theorem card_majorityVote_condFinset_zero_le_one {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX 0).card ≤
      (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX 1).card := by
  rcases Nat.even_or_odd n with hne | hno
  · obtain ⟨k, rfl⟩ := hne
    exact le_of_lt (card_majorityVote_condFinset_zero_lt_one_of_even ⟨k, rfl⟩ (by omega) hX)
  · obtain ⟨h0, h1⟩ := card_majorityVote_condFinset_zero_eq_one_of_odd hno hX
    rw [h0, h1]

private lemma minCondCard_majorityVote_all {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    minCondCard (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX hY =
      (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX 0).card := by
  obtain ⟨y, _, hy_eq⟩ :=
    exists_mem_marginalRange_card_condFinset_eq_minCondCard
      (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX hY
  fin_cases y
  · exact hy_eq.symm
  · refine le_antisymm ?_ ?_
    · exact minCondCard_le _ _ hX hY ⟨fun _ ↦ 0, majorityVoteThreshold_zero n hn⟩
    · rw [← hy_eq]; exact card_majorityVote_condFinset_zero_le_one hn hX

/-- **Base-$2$ guessing leakage for all votes $U = X$**: for every $n \ge 1$ with
$n_0 = (n - 1) / 2$,
$\mathcal{L}_2(X \to Y) = n - \log_2 \sum_{k=0}^{n_0} \binom{n}{k}$. -/
theorem guessingLeakageBase_majorityVote_all_eq {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    guessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
      (majorityVoteThreshold n) hX hY =
      (n : ℝ) - Real.logb 2 (∑ k ∈ Finset.Icc 0 ((n - 1) / 2), Nat.choose n k) := by
  have hsum_pos : (0 : ℝ) < (∑ k ∈ Finset.Icc 0 ((n - 1) / 2), Nat.choose n k : ℕ) := by
    rw [← card_majorityVote_condFinset_zero hn hX]
    exact_mod_cast card_condFinset_pos
      (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX
      ⟨fun _ ↦ 0, majorityVoteThreshold_zero n hn⟩
  rw [guessingLeakageBase_def, card_majorityVote_marginalFinset_all n hX,
    minCondCard_majorityVote_all hn hX hY, card_majorityVote_condFinset_zero hn hX]
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hcast2 : (((2 ^ n : ℕ) : ℝ)) = (2 : ℝ) ^ n := by push_cast; rfl
  rw [hcast2, Real.logb_div h2_pos.ne' hsum_pos.ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
  push_cast; rfl

/-- For odd $n \ge 1$, the base-$2$ guessing leakage of all votes $U = X$ equals $1$:
$\mathcal{L}_2(X \to Y) = 1$. -/
theorem guessingLeakageBase_majorityVote_all_odd {n : ℕ} (hn : Odd n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    guessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
      (majorityVoteThreshold n) hX hY = 1 := by
  have hn1 : 1 ≤ n := by rcases hn with ⟨m, rfl⟩; omega
  rw [guessingLeakageBase_def, card_majorityVote_marginalFinset_all n hX,
    minCondCard_majorityVote_all hn1 hX hY,
    (card_majorityVote_condFinset_zero_eq_one_of_odd hn hX).1]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
    conv_lhs => rw [hsplit, pow_succ]
  push_cast
  rw [hpow, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
  exact Real.logb_self_eq_one (by norm_num)

private lemma choose_le_choose_succ_left (m k : ℕ) :
    Nat.choose m k ≤ Nat.choose (m + 1) k := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.choose_succ_succ m k]; exact Nat.le_add_left _ _

/-- For even $n \ge 2$, the base-$2$ guessing leakage of all votes $U = X$ satisfies
$1 < \mathcal{L}_2(X \to Y) \le 2$. -/
theorem guessingLeakageBase_majorityVote_all_even_bounds {n : ℕ} (hne : Even n) (hn : 2 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    1 < guessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX hY ∧
      guessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX hY ≤ 2 := by
  have hn1 : 1 ≤ n := by omega
  set c₀ : ℕ :=
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 0).card
  set c₁ : ℕ :=
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 1).card
  have hsum : c₀ + c₁ = 2 ^ n := sum_cond_zero_add_cond_one hn1 hX
  have hlt : c₀ < c₁ := card_majorityVote_condFinset_zero_lt_one_of_even hne hn hX
  have hc₀_pos : (0 : ℝ) < c₀ := by
    exact_mod_cast card_condFinset_pos
      (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX
      ⟨fun _ ↦ 0, majorityVoteThreshold_zero n hn1⟩
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hlt_real : (2 : ℝ) * c₀ < (2 : ℝ) ^ n := by exact_mod_cast (by omega : 2 * c₀ < 2 ^ n)
  have hgt1 : 1 < guessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
      (majorityVoteThreshold n) hX hY := by
    rw [guessingLeakageBase_def, card_majorityVote_marginalFinset_all n hX,
      minCondCard_majorityVote_all hn1 hX hY]
    push_cast
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    refine Real.logb_lt_logb (by norm_num) (by norm_num) ?_
    rw [lt_div_iff₀ hc₀_pos]
    linarith
  have hle2 : guessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
      (majorityVoteThreshold n) hX hY ≤ 2 := by
    obtain ⟨k, rfl⟩ := hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    have hpow4 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm]
    have hc₀_ge : 2 ^ (2 * m) ≤ c₀ := by
      rw [show c₀ = (condFinset (id : (Fin ((m + 1) + (m + 1)) → Fin 2) →
        (Fin ((m + 1) + (m + 1)) → Fin 2)) (majorityVoteThreshold ((m + 1) + (m + 1))) hX 0).card
        from rfl, card_majorityVote_condFinset_zero hn1 hX,
        show ((m + 1) + (m + 1) - 1) / 2 = m by omega, ← range_succ_eq_Icc_zero, ← hpow4,
        ← Nat.sum_range_choose_halfway m]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show (m + 1) + (m + 1) = (2 * m + 1) + 1 by omega]
      exact choose_le_choose_succ_left (2 * m + 1) j
    have hc₀_ge_real : (2 : ℝ) ^ (2 * m) ≤ c₀ := by exact_mod_cast hc₀_ge
    have h2_eq : (2 : ℝ) ^ ((m + 1) + (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by ring
    rw [guessingLeakageBase_def, card_majorityVote_marginalFinset_all _ hX,
      minCondCard_majorityVote_all hn1 hX hY]
    push_cast
    calc
      Real.logb 2 ((2 : ℝ) ^ ((m + 1) + (m + 1)) / c₀)
          ≤ Real.logb 2 4 :=
            (Real.logb_le_logb (by norm_num) (div_pos h2_pos hc₀_pos) (by norm_num)).mpr
              (by rw [div_le_iff₀ hc₀_pos, h2_eq]; linarith)
      _ = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]
            norm_num
  exact ⟨hgt1, hle2⟩

/-- For every $n \ge 1$, the base-$2$ guessing leakage of all votes $U = X$ lies in $[1, 2]$
(and in particular in $[0, 2]$). -/
theorem guessingLeakageBase_majorityVote_all_mem_Icc {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    guessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
      (majorityVoteThreshold n) hX hY ∈ Set.Icc 1 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hno
  · obtain ⟨hgt1, hle2⟩ :=
      guessingLeakageBase_majorityVote_all_even_bounds ⟨k, rfl⟩ (by omega) hX hY
    exact ⟨le_of_lt hgt1, hle2⟩
  · rw [guessingLeakageBase_majorityVote_all_odd hno hX hY]
    exact ⟨le_rfl, by norm_num⟩

/-- Worst-case private attribute $g : \{0, 1\}^n \to \mathrm{Option}(\{0, 1\}^n)$ for the
majority-vote channel, collapsing all inputs with output $0$ to `none` and mapping all inputs with
output $1$ injectively to `some x`. -/
def majorityVoteWorstCaseAttr (n : ℕ) (x : Fin n → Fin 2) : Option (Fin n → Fin 2) :=
  if majorityVoteThreshold n x = 0 then none else some x

/-- Definitional unfolding of `majorityVoteWorstCaseAttr`. -/
lemma majorityVoteWorstCaseAttr_def (n : ℕ) (x : Fin n → Fin 2) :
    majorityVoteWorstCaseAttr n x = if majorityVoteThreshold n x = 0 then none else some x :=
  rfl

/-- Evaluation of `majorityVoteWorstCaseAttr` when the threshold output is $0$. -/
@[simp]
lemma majorityVoteWorstCaseAttr_apply_of_eq_zero {n : ℕ} {x : Fin n → Fin 2}
    (hx : majorityVoteThreshold n x = 0) :
    majorityVoteWorstCaseAttr n x = none := by
  rw [majorityVoteWorstCaseAttr_def]
  exact ite_eq_left hx

/-- Evaluation of `majorityVoteWorstCaseAttr` when the threshold output is $1$. -/
@[simp]
lemma majorityVoteWorstCaseAttr_apply_of_eq_one {n : ℕ} {x : Fin n → Fin 2}
    (hx : majorityVoteThreshold n x = 1) :
    majorityVoteWorstCaseAttr n x = some x := by
  rw [majorityVoteWorstCaseAttr_def]
  have hne : majorityVoteThreshold n x ≠ 0 := by rw [hx]; decide
  exact ite_eq_right hne

/-- `majorityVoteWorstCaseAttr` coincides with the canonical collapsed attribute
`worstCaseAttribute` at the conditional-range minimizer $y^* = 0$. -/
theorem majorityVoteWorstCaseAttr_eq_worstCaseAttribute (n : ℕ)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite) :
    majorityVoteWorstCaseAttr n =
      worstCaseAttribute (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX 0 none some := by
  ext x
  rw [majorityVoteWorstCaseAttr_def, worstCaseAttribute_def]
  dsimp only
  have hmem :
      x ∈ condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX 0 ↔
        majorityVoteThreshold n x = 0 := by
    rw [mem_condFinset, mem_condRange]
    exact ⟨fun ⟨_, rfl, hy⟩ ↦ hy, fun hx ↦ ⟨x, rfl, hx⟩⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hmem.mpr h1) h2
  · exact absurd (hmem.mp h2) h1
  · rfl

/-- **Base-$2$ maximal guessing leakage for the majority-vote channel**: for every $n \ge 1$ with
$n_0 = (n - 1) / 2$,
$\mathcal{L}_{\star, 2}(X \to Y) = \log_2\bigl(2^n - \sum_{k=0}^{n_0} \binom{n}{k} + 1\bigr)$. -/
theorem maximalGuessingLeakageBase_majorityVote_eq {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    maximalGuessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
      (majorityVoteThreshold n) hX hY =
      Real.logb 2 ((2 : ℝ) ^ n -
        (∑ k ∈ Finset.Icc 0 ((n - 1) / 2), Nat.choose n k : ℕ) + 1) := by
  rw [maximalGuessingLeakageBase_eq (by norm_num), card_majorityVote_marginalFinset_all n hX,
    minCondCard_majorityVote_all hn hX hY, card_majorityVote_condFinset_zero hn hX]
  push_cast; rfl

/-- **Maximal guessing leakage in terms of the conditional range given $Y = 1$**:
$\mathcal{L}_{\star, 2}(X \to Y) =
\log_2\bigl(|\llbracket X \mid Y(\omega) = 1 \rrbracket| + 1\bigr)$. -/
theorem maximalGuessingLeakageBase_majorityVote_eq_condOne {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    maximalGuessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
      (majorityVoteThreshold n) hX hY =
      Real.logb 2 ((condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX 1).card + 1) := by
  rw [maximalGuessingLeakageBase_eq (by norm_num), card_majorityVote_marginalFinset_all n hX,
    minCondCard_majorityVote_all hn hX hY]
  have hsum :
      (((condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
          (majorityVoteThreshold n) hX 0).card : ℕ) : ℝ) +
        (((condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
          (majorityVoteThreshold n) hX 1).card : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast sum_cond_zero_add_cond_one hn hX
  push_cast; rw [← hsum]; ring_nf

/-- The attribute `majorityVoteWorstCaseAttr n` attains the maximal base-$2$ guessing leakage
$\mathcal{L}_{\star, 2}(X \to Y)$ for every $n \ge 1$. -/
theorem guessingLeakageBase_majorityVoteWorstCaseAttr_eq {n : ℕ} (hn : 1 ≤ n)
    (hX : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hY : (marginalRange (majorityVoteThreshold n)).Finite) :
    guessingLeakageBase 2
      (majorityVoteWorstCaseAttr n ∘ (id : (Fin n → Fin 2) → (Fin n → Fin 2)))
      (majorityVoteThreshold n) (marginalRange_finite_comp _ hX) hY =
      maximalGuessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hX hY := by
  have hle :
      guessingLeakageBase 2
        (majorityVoteWorstCaseAttr n ∘ (id : (Fin n → Fin 2) → (Fin n → Fin 2)))
        (majorityVoteThreshold n) (marginalRange_finite_comp _ hX) hY =
        guessingLeakageBase 2
          (worstCaseAttribute (id : (Fin n → Fin 2) → (Fin n → Fin 2))
            (majorityVoteThreshold n) hX 0 none some ∘
            (id : (Fin n → Fin 2) → (Fin n → Fin 2)))
          (majorityVoteThreshold n) (marginalRange_finite_comp _ hX) hY := by
    congr 1; rw [majorityVoteWorstCaseAttr_eq_worstCaseAttribute n hX]
  rw [hle]
  exact worstCaseAttribute_attains_maximalBase (by norm_num)
    (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hX hY
    ⟨fun _ ↦ 0, majorityVoteThreshold_zero n hn⟩ (minCondCard_majorityVote_all hn hX hY).symm
    none some (fun _ _ _ _ h ↦ Option.some.inj h) (fun x _ _ h ↦ Option.some_ne_none x h)

private lemma card_majorityVote_condFinset_one_strictMono_succ {n : ℕ} (hn : 1 ≤ n)
    (hXn : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hXn1 : (marginalRange (id : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → Fin 2))).Finite) :
    (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2)) (majorityVoteThreshold n) hXn 1).card <
      (condFinset (id : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → Fin 2))
        (majorityVoteThreshold (n + 1)) hXn1 1).card := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    have hsum := sum_cond_zero_add_cond_one hn hXn
    have hc0_pos :
        0 < (condFinset (id : (Fin ((m + 1) + (m + 1)) → Fin 2) →
          (Fin ((m + 1) + (m + 1)) → Fin 2))
          (majorityVoteThreshold ((m + 1) + (m + 1))) hXn 0).card :=
      card_condFinset_pos _ _ hXn ⟨fun _ ↦ 0, majorityVoteThreshold_zero _ hn⟩
    have hc1_next := (card_majorityVote_condFinset_zero_eq_one_of_odd ⟨m + 1, by ring⟩ hXn1).2
    rw [show (m + 1) + (m + 1) + 1 - 1 = (m + 1) + (m + 1) by omega] at hc1_next
    exact (Nat.lt_add_of_pos_left hc0_pos).trans_eq (hsum.trans hc1_next.symm)
  · have hc1_cur := (card_majorityVote_condFinset_zero_eq_one_of_odd ⟨m, rfl⟩ hXn).2
    rw [show 2 * m + 1 - 1 = 2 * m by omega] at hc1_cur
    have hc1_next := card_majorityVote_condFinset_one_eq_zero_add_central_of_even
      ⟨m + 1, by ring⟩ (by omega) hXn1
    have hpow4 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm]
    have hc0_ge :
        2 ^ (2 * m) ≤
          (condFinset (id : (Fin (2 * m + 1 + 1) → Fin 2) → (Fin (2 * m + 1 + 1) → Fin 2))
            (majorityVoteThreshold (2 * m + 1 + 1)) hXn1 0).card := by
      rw [card_majorityVote_condFinset_zero (by omega) hXn1,
        show (2 * m + 1 + 1 - 1) / 2 = m by omega, ← range_succ_eq_Icc_zero, ← hpow4,
        ← Nat.sum_range_choose_halfway m]
      exact Finset.sum_le_sum fun j _ ↦ choose_le_choose_succ_left (2 * m + 1) j
    have hcent_pos : 0 < Nat.choose (2 * m + 1 + 1) ((2 * m + 1 + 1) / 2) :=
      Nat.choose_pos (Nat.div_le_self _ 2)
    omega

/-- **Strict monotonicity of maximal guessing leakage in the number of voters**: for all
$1 \le m < n$, the base-$2$ maximal guessing leakage of the $m$-voter majority vote is strictly
less than that of the $n$-voter majority vote. -/
theorem maximalGuessingLeakageBase_majorityVote_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hXm : (marginalRange (id : (Fin m → Fin 2) → (Fin m → Fin 2))).Finite)
    (hYm : (marginalRange (majorityVoteThreshold m)).Finite)
    (hXn : (marginalRange (id : (Fin n → Fin 2) → (Fin n → Fin 2))).Finite)
    (hYn : (marginalRange (majorityVoteThreshold n)).Finite) :
    maximalGuessingLeakageBase 2 (id : (Fin m → Fin 2) → (Fin m → Fin 2))
        (majorityVoteThreshold m) hXm hYm <
      maximalGuessingLeakageBase 2 (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hXn hYn := by
  have hcard_lt :
      ∀ {a b : ℕ}, 1 ≤ a → a < b →
        (condFinset (id : (Fin a → Fin 2) → (Fin a → Fin 2))
          (majorityVoteThreshold a) (Set.toFinite _) 1).card <
        (condFinset (id : (Fin b → Fin 2) → (Fin b → Fin 2))
          (majorityVoteThreshold b) (Set.toFinite _) 1).card := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base =>
        exact card_majorityVote_condFinset_one_strictMono_succ ha (Set.toFinite _) (Set.toFinite _)
    | succ k hak ih =>
        exact lt_trans ih
          (card_majorityVote_condFinset_one_strictMono_succ (by omega)
            (Set.toFinite _) (Set.toFinite _))
  have hlt_nat :
      (condFinset (id : (Fin m → Fin 2) → (Fin m → Fin 2))
        (majorityVoteThreshold m) hXm 1).card <
      (condFinset (id : (Fin n → Fin 2) → (Fin n → Fin 2))
        (majorityVoteThreshold n) hXn 1).card := by
    rw [Subsingleton.elim hXm (Set.toFinite _), Subsingleton.elim hXn (Set.toFinite _)]
    exact hcard_lt hm hmn
  rw [maximalGuessingLeakageBase_majorityVote_eq_condOne hm hXm hYm,
    maximalGuessingLeakageBase_majorityVote_eq_condOne (by omega) hXn hYn]
  have hm_pos :
      (0 : ℝ) <
        ((condFinset (id : (Fin m → Fin 2) → (Fin m → Fin 2))
          (majorityVoteThreshold m) hXm 1).card : ℝ) + 1 := by
    positivity
  exact Real.logb_lt_logb (by norm_num) hm_pos (by exact_mod_cast Nat.succ_lt_succ hlt_nat)

end MajorityVote

end Papers.arxiv_2107_01113
