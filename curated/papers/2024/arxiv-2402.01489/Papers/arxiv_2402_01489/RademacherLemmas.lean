module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Lin, Erick Delage, and Timothy C. Y. Chan, "Conformal Inverse Optimization",
arXiv:2402.01489 (NeurIPS 2024 preprint), https://arxiv.org/abs/2402.01489.
Original paper copyright (c) 2024 Bo Lin, Erick Delage, and Timothy C. Y. Chan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.Shattering

/-!
# Rademacher Complexity, Massart's Lemma, and Uniform Deviation Bounds

This module formalizes the Rademacher complexity definitions, growth function, Massart's
finite-class lemma, and uniform deviation bounds from Appendix B.1–B.2 of Lin–Delage–Chan.

Empirical and population Rademacher complexities are reused directly from `ProbabilityTheory`
(`ProbabilityTheory.empiricalRademacherComplexity`,
`ProbabilityTheory.populationRademacherComplexity`,
`ProbabilityTheory.absEmpiricalRademacherComplexity`,
`ProbabilityTheory.absPopulationRademacherComplexity`), together with set-family growth functions
(`ProbabilityTheory.growthFunction`).

## Main declarations

* `signGrowthFunction`, `signGrowthFunction_def`, `card_restrict_le_signGrowthFunction`,
  `signGrowthFunction_le_two_pow`, `signGrowthFunction_le_iff`, `signGrowthFunction_empty`,
  `signGrowthFunction_mono`, `one_le_signGrowthFunction`,
  `signGrowthFunction_zero_of_nonempty`: growth function $\Pi_{\mathcal{H}}$ for
  $\{-1, 1\}$-valued function classes and its finiteness/monotonicity API.
* `signClass`, `signClass_def`, `mem_signClass_iff`, `signClass_empty`,
  `signClass_nonempty_iff`, `signClass_values`, `measurable_of_mem_signClass`,
  `countable_signClass`, `hasCountablePointwiseDense_signClass`,
  `signGrowthFunction_eq_growthFunction`: the $\{-1, 1\}$-valued encoding of a set family and
  exact identification with `ProbabilityTheory.growthFunction`.
* `empiricalRademacherComplexity_le_sqrt_two_log_signGrowthFunction`,
  `populationRademacherComplexity_le_sqrt_two_log_signGrowthFunction`,
  `absEmpiricalRademacherComplexity_le_sqrt_two_log_two_mul_signGrowthFunction`,
  `absPopulationRademacherComplexity_le_sqrt_two_log_two_mul_signGrowthFunction`:
  empirical and population forms of Massart's finite-class lemma via the growth function.
* `measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge_exp`,
  `measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_exp_of_neg_eq`,
  `measureReal_empiricalSupExcess_le_two_mul_rad_add_ge_exp`:
  two-sided uniform deviation bound (with `ProbabilityTheory.absPopulationRademacherComplexity`
  or symmetry $-\mathcal{F} = \mathcal{F}$) and one-sided uniform excess bound (with
  `ProbabilityTheory.populationRademacherComplexity`).
* `exists_counterexample_unsigned_rademacher_bound`: explicit counterexample on `Bool` showing
  that the two-sided uniform deviation bound fails if the unsigned
  `ProbabilityTheory.populationRademacherComplexity` is used without absolute values or symmetry.

## Source correspondence

Formalizes `paper.tex` (`arXiv:2402.01489`, Appendix B.1–B.2):

* Appendix B.1: empirical and population Rademacher complexities reuse
  `ProbabilityTheory.empiricalRademacherComplexity` and
  `ProbabilityTheory.populationRademacherComplexity`; the growth function is formalized as
  `signGrowthFunction`,
  together with the equivalence `Papers.arxiv_2402_01489.signGrowthFunction_eq_growthFunction`.
* Appendix B.2: `\label{lemma:massert}` (empirical and population forms
  `empiricalRademacherComplexity_le_sqrt_two_log_signGrowthFunction` and
  `populationRademacherComplexity_le_sqrt_two_log_signGrowthFunction`) and
  `\label{lemma:rademacher}` (`measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge_exp`,
  symmetric-class and one-sided variants, and
  `exists_counterexample_unsigned_rademacher_bound`).

## Formalization Notes

* Statement discrepancy in `\label{lemma:rademacher}` (`arXiv:2402.01489`, Appendix B.2): the
  two-sided uniform deviation bound is stated with `2 * \mathfrak{R}_N(\mathcal{F}) + \delta`,
  where `\mathfrak{R}_N(\mathcal{F})` is defined in `\label{def:rad_comp}` without an absolute
  value inside the supremum (`ProbabilityTheory.populationRademacherComplexity`). On non-symmetric
  classes, this two-sided inequality can fail (`exists_counterexample_unsigned_rademacher_bound`
  constructs a `1`-uniformly bounded singleton class on `Bool` where the unsigned complexity is
  `0`, the two-sided empirical discrepancy is identically `1`, and the probability of the
  deviation bound holding is `0`). Using `ProbabilityTheory.absPopulationRademacherComplexity`
  (or assuming symmetry $-\mathcal{F} = \mathcal{F}$, or restricting to the one-sided excess
  `ProbabilityTheory.empiricalSupExcess`) yields valid bounds.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2402_01489

/-! ### Function-Class Growth Function and Sign Encoding -/

section SignGrowthFunction

private lemma finite_restrict_of_sign {α : Type*} {ℋ : Set (α → ℝ)}
    (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) {n : ℕ} (x : Fin n → α) :
    let T : Set (Fin n → ℝ) := (fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ
    T.Finite ∧ T.ncard ≤ 2 ^ n := by
  classical
  intro T
  let decode : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else -1
  let S : Finset (Fin n → ℝ) := Finset.univ.image decode
  have hsub : T ⊆ (S : Set (Fin n → ℝ)) := by
    rintro _ ⟨h, hh, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun i ↦ decide (h (x i) = 1),
      Finset.mem_univ _, ?_⟩)
    ext i
    rcases hval h hh (x i) with hi | hi
    · simp [decode, hi]
    · simp [decode, hi]
      norm_num
  have hfin : T.Finite := (Finset.finite_toSet S).subset hsub
  have hcard : T.ncard ≤ 2 ^ n := by
    calc T.ncard ≤ (S : Set (Fin n → ℝ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet S)
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by simp
  exact ⟨hfin, hcard⟩

/-- Growth function $\Pi_{\mathcal{H}}(n)$ of a $\{-1, 1\}$-valued function class
$\mathcal{H} \subseteq (\alpha \to \mathbb{R})$ at sample size $n \in \mathbb{N}$: the maximum
number of distinct restriction vectors $(h(x_0), \dots, h(x_{n-1}))$ realized by $h \in \mathcal{H}$
over $n$-tuples $x : \mathrm{Fin}\,n \to \alpha$ ($0$ when $\mathcal{H}$ is empty or when $\alpha$
is empty and $n \ge 1$). -/
def signGrowthFunction {α : Type*} (ℋ : Set (α → ℝ)) (n : ℕ) : ℕ :=
  sSup (Set.range fun x : Fin n → α ↦
    ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ).ncard)

/-- Definitional expansion of `signGrowthFunction`. -/
lemma signGrowthFunction_def {α : Type*} (ℋ : Set (α → ℝ)) (n : ℕ) :
    signGrowthFunction ℋ n =
      sSup (Set.range fun x : Fin n → α ↦
        ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ).ncard) := rfl

private lemma bddAbove_card_restrict_of_sign {α : Type*} {ℋ : Set (α → ℝ)}
    (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) (n : ℕ) :
    BddAbove (Set.range fun x : Fin n → α ↦
      ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ).ncard) :=
  ⟨2 ^ n, fun _ ⟨x, hEq⟩ ↦ hEq ▸ (finite_restrict_of_sign hval x).2⟩

private lemma sSup_range_le_nat {α : Type*} {n : ℕ} (f : (Fin n → α) → ℕ) {m : ℕ}
    (hf : ∀ x, f x ≤ m) : sSup (Set.range f) ≤ m := by
  rcases Set.eq_empty_or_nonempty (Set.range f) with hemp | hne
  · simp [hemp]
  · exact csSup_le hne fun _ ⟨x, hEq⟩ ↦ hEq ▸ hf x

/-- For any $\{-1, 1\}$-valued class $\mathcal{H}$ and sample tuple $x : \mathrm{Fin}\,n \to
\alpha$, the number of realized restriction vectors on $x$ is at most `signGrowthFunction ℋ n`. -/
theorem card_restrict_le_signGrowthFunction {α : Type*} {ℋ : Set (α → ℝ)}
    (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) {n : ℕ} (x : Fin n → α) :
    ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ).ncard ≤ signGrowthFunction ℋ n :=
  le_csSup (bddAbove_card_restrict_of_sign hval n) ⟨x, rfl⟩

/-- Exponential ceiling $\Pi_{\mathcal{H}}(n) \le 2^n$ for every $\{-1, 1\}$-valued function
class $\mathcal{H}$. -/
theorem signGrowthFunction_le_two_pow {α : Type*} {ℋ : Set (α → ℝ)}
    (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) (n : ℕ) :
    signGrowthFunction ℋ n ≤ 2 ^ n := by
  rw [signGrowthFunction_def]
  exact sSup_range_le_nat _ fun x ↦ (finite_restrict_of_sign hval x).2

/-- Least-upper-bound characterization of `signGrowthFunction ℋ n ≤ m` for $\{-1, 1\}$-valued
classes. -/
theorem signGrowthFunction_le_iff {α : Type*} {ℋ : Set (α → ℝ)}
    (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) {n m : ℕ} :
    signGrowthFunction ℋ n ≤ m ↔
      ∀ x : Fin n → α, ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ).ncard ≤ m := by
  refine ⟨fun h x ↦ (card_restrict_le_signGrowthFunction hval x).trans h, fun h ↦ ?_⟩
  rw [signGrowthFunction_def]
  exact sSup_range_le_nat _ h

/-- The growth function of the empty function class vanishes at every sample size $n$. -/
@[simp, grind =]
theorem signGrowthFunction_empty {α : Type*} (n : ℕ) :
    signGrowthFunction (∅ : Set (α → ℝ)) n = 0 := by
  rw [signGrowthFunction_def]
  exact Nat.eq_zero_of_le_zero (sSup_range_le_nat _ fun _ ↦ by simp)

/-- Monotonicity of `signGrowthFunction` under $\mathcal{H}_1 \subseteq \mathcal{H}_2$ when
$\mathcal{H}_2$ is $\{-1, 1\}$-valued. -/
theorem signGrowthFunction_mono {α : Type*} {ℋ₁ ℋ₂ : Set (α → ℝ)} (hsub : ℋ₁ ⊆ ℋ₂)
    (hval : ∀ h ∈ ℋ₂, ∀ z, h z = 1 ∨ h z = -1) (n : ℕ) :
    signGrowthFunction ℋ₁ n ≤ signGrowthFunction ℋ₂ n := by
  refine (signGrowthFunction_le_iff (fun h hh ↦ hval h (hsub hh))).mpr fun x ↦ ?_
  exact (Set.ncard_le_ncard (Set.image_mono hsub) (finite_restrict_of_sign hval x).1).trans
    (card_restrict_le_signGrowthFunction hval x)

/-- Every nonempty $\{-1, 1\}$-valued class on a nonempty domain satisfies
$1 \le \Pi_{\mathcal{H}}(n)$ for all $n \in \mathbb{N}$. -/
theorem one_le_signGrowthFunction {α : Type*} [Nonempty α] {ℋ : Set (α → ℝ)}
    (hne : ℋ.Nonempty) (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) (n : ℕ) :
    1 ≤ signGrowthFunction ℋ n := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let x : Fin n → α := fun _ ↦ a₀
  have hT_ne : ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ).Nonempty := hne.image _
  have hT_pos : 0 < ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ).ncard :=
    (Set.ncard_pos (finite_restrict_of_sign hval x).1).mpr hT_ne
  exact hT_pos.trans_le (card_restrict_le_signGrowthFunction hval x)

/-- At sample size $n = 0$, every nonempty $\{-1, 1\}$-valued function class satisfies
$\Pi_{\mathcal{H}}(0) = 1$. -/
theorem signGrowthFunction_zero_of_nonempty {α : Type*} {ℋ : Set (α → ℝ)}
    (hne : ℋ.Nonempty) (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) :
    signGrowthFunction ℋ 0 = 1 := by
  refine le_antisymm ((signGrowthFunction_le_two_pow hval 0).trans_eq (by simp)) ?_
  have hT_ne : ((fun h : α → ℝ ↦ fun i : Fin 0 ↦ h (Fin.elim0 i)) '' ℋ).Nonempty := hne.image _
  have hT_pos : 0 < ((fun h : α → ℝ ↦ fun i : Fin 0 ↦ h (Fin.elim0 i)) '' ℋ).ncard :=
    (Set.ncard_pos (finite_restrict_of_sign hval Fin.elim0).1).mpr hT_ne
  exact hT_pos.trans_le (card_restrict_le_signGrowthFunction hval Fin.elim0)

/-- The $\{-1, 1\}$-valued encoding $\{2 \cdot \mathbf{1}_C - 1 : C \in \mathcal{C}\}$ of a set
family $\mathcal{C} \subseteq \mathcal{P}(\alpha)$. -/
def signClass {α : Type*} (𝒞 : Set (Set α)) : Set (α → ℝ) :=
  (fun C : Set α ↦ fun z : α ↦ 2 * C.indicator (1 : α → ℝ) z - 1) '' 𝒞

/-- Definitional expansion of `signClass`. -/
lemma signClass_def {α : Type*} (𝒞 : Set (Set α)) :
    signClass 𝒞 = (fun C : Set α ↦ fun z : α ↦ 2 * C.indicator (1 : α → ℝ) z - 1) '' 𝒞 := rfl

/-- Membership characterization for `signClass`. -/
@[simp, grind =]
theorem mem_signClass_iff {α : Type*} {𝒞 : Set (Set α)} {h : α → ℝ} :
    h ∈ signClass 𝒞 ↔ ∃ C ∈ 𝒞, (fun z : α ↦ 2 * C.indicator (1 : α → ℝ) z - 1) = h :=
  Iff.rfl

/-- `signClass` of the empty set family is empty. -/
@[simp, grind =]
theorem signClass_empty {α : Type*} : signClass (∅ : Set (Set α)) = ∅ := by
  simp [signClass_def]

/-- `signClass 𝒞` is nonempty if and only if $\mathcal{C}$ is nonempty. -/
@[simp]
theorem signClass_nonempty_iff {α : Type*} {𝒞 : Set (Set α)} :
    (signClass 𝒞).Nonempty ↔ 𝒞.Nonempty :=
  Set.image_nonempty

/-- Every function in `signClass 𝒞` takes values in $\{-1, 1\}$. -/
theorem signClass_values {α : Type*} {𝒞 : Set (Set α)} {h : α → ℝ}
    (hh : h ∈ signClass 𝒞) (z : α) : h z = 1 ∨ h z = -1 := by
  obtain ⟨C, _, rfl⟩ := mem_signClass_iff.mp hh
  by_cases hz : z ∈ C
  · left; simp [hz]; norm_num
  · right; simp [hz]

/-- Every function in `signClass 𝒞` is measurable when all sets in $\mathcal{C}$ are
measurable. -/
theorem measurable_of_mem_signClass {α : Type*} [MeasurableSpace α] {𝒞 : Set (Set α)}
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {h : α → ℝ} (hh : h ∈ signClass 𝒞) : Measurable h := by
  obtain ⟨C, hC, rfl⟩ := mem_signClass_iff.mp hh
  exact (measurable_const.mul (measurable_one.indicator (hmeas C hC))).sub measurable_const

/-- Countability transfers from $\mathcal{C}$ to `signClass 𝒞`. -/
theorem countable_signClass {α : Type*} {𝒞 : Set (Set α)} (hcount : 𝒞.Countable) :
    (signClass 𝒞).Countable :=
  hcount.image _

/-- Pointwise separability transfers from `indicatorClass 𝒞` to `signClass 𝒞`. -/
theorem hasCountablePointwiseDense_signClass {α : Type*} {𝒞 : Set (Set α)}
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞)) :
    HasCountablePointwiseDense (signClass 𝒞) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  let lift : (α → ℝ) → (α → ℝ) := fun f z ↦ 2 * f z - 1
  have hsign_eq : signClass 𝒞 = lift '' indicatorClass 𝒞 := by
    rw [signClass_def, indicatorClass_def, Set.image_image]
  refine ⟨lift '' ℱ₀, hsign_eq ▸ Set.image_mono hsub, hcnt.image lift, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨u, hu, hlim_u⟩ := hlim (C.indicator 1) (indicator_mem_indicatorClass hC)
  refine ⟨fun k ↦ lift (u k), fun k ↦ Set.mem_image_of_mem lift (hu k), fun z ↦ ?_⟩
  exact ((tendsto_const_nhds.mul (hlim_u z)).sub tendsto_const_nhds)

/-- For every set family $\mathcal{C} \subseteq \mathcal{P}(\alpha)$ and sample size
$n \in \mathbb{N}$, the sign growth function of `signClass 𝒞` equals
`ProbabilityTheory.growthFunction 𝒞 n`. -/
theorem signGrowthFunction_eq_growthFunction {α : Type*} (𝒞 : Set (Set α)) (n : ℕ) :
    signGrowthFunction (signClass 𝒞) n = growthFunction 𝒞 n := by
  classical
  have hcard : ∀ x : Fin n → α,
      ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' signClass 𝒞).ncard =
        (tupleTrace 𝒞 x).card := fun x ↦ by
    let encode : Finset (Fin n) → (Fin n → ℝ) := fun s i ↦ if i ∈ s then 1 else -1
    have henc_inj : Function.Injective encode := fun s₁ s₂ h ↦ by
      ext i
      have hi := congr_fun h i
      by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [encode, h1, h2] at hi ⊢ <;>
        norm_num at hi
    have himg : ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' signClass 𝒞) =
        encode '' (tupleTrace 𝒞 x : Set (Finset (Fin n))) := by
      ext v
      simp only [Set.mem_image, mem_signClass_iff, Finset.mem_coe, mem_tupleTrace_iff]
      constructor
      · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
        refine ⟨Finset.univ.filter (fun i : Fin n ↦ x i ∈ C), ⟨C, hC, fun i ↦ by simp⟩, ?_⟩
        ext i
        by_cases hi : x i ∈ C
        · simp [encode, hi]; norm_num
        · simp [encode, hi]
      · rintro ⟨s, ⟨C, hC, hEq⟩, rfl⟩
        refine ⟨fun z ↦ 2 * C.indicator (1 : α → ℝ) z - 1, ⟨C, hC, rfl⟩, ?_⟩
        ext i
        by_cases hi : x i ∈ C
        · simp [encode, hi, (hEq i).mpr hi]
          norm_num
        · simp [encode, hi, mt (hEq i).mp hi]
    rw [himg, Set.ncard_image_of_injective _ henc_inj, Set.ncard_coe_finset]
  rw [signGrowthFunction_def, growthFunction_def, Set.image_univ]
  simp_rw [hcard]

end SignGrowthFunction

/-! ### Massart's Finite-Class Lemma via the Growth Function -/

section MassartLemma

private lemma abs_le_one_of_sign {α : Type*} {ℋ : Set (α → ℝ)}
    (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) :
    ∀ h ∈ ℋ, ∀ z, |h z| ≤ (1 : ℝ) := by
  intro h hh z
  rcases hval h hh z with hz | hz <;> simp [hz]

private lemma sqrt_n_mul_sqrt_div_n {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 ≤ B) :
    √(n : ℝ) * √B / (n : ℝ) = √(B / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Real.sqrt_div hB, eq_div_iff hsqrt_pos.ne']
  calc √(n : ℝ) * √B / (n : ℝ) * √(n : ℝ)
      = (√(n : ℝ) * √(n : ℝ)) * √B / (n : ℝ) := by ring
    _ = (n : ℝ) * √B / (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
    _ = √B := mul_div_cancel_left₀ _ hn_pos.ne'

private lemma rademacher_finset_setup {α : Type*} {n : ℕ} {ℋ : Set (α → ℝ)}
    (hne : ℋ.Nonempty) (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) (x : Fin n → α) :
    ∃ A : Finset (Fin n → ℝ),
      (A : Set (Fin n → ℝ)) = ((fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ) ∧
      A.Nonempty ∧ A.card ≤ signGrowthFunction ℋ n ∧ 1 ≤ A.card ∧
      ∀ a ∈ A, √(∑ i : Fin n, (a i) ^ 2) ≤ √(n : ℝ) := by
  let T : Set (Fin n → ℝ) := (fun h : α → ℝ ↦ fun i : Fin n ↦ h (x i)) '' ℋ
  let A : Finset (Fin n → ℝ) := (finite_restrict_of_sign hval x).1.toFinset
  have hcoe : (A : Set (Fin n → ℝ)) = T := (finite_restrict_of_sign hval x).1.coe_toFinset
  have hA : A.Nonempty := by
    rw [← Finset.coe_nonempty, hcoe]
    exact hne.image _
  have hcard_eq : A.card = T.ncard :=
    (Set.ncard_coe_finset A).symm.trans (congrArg Set.ncard hcoe)
  have hcard_le : A.card ≤ signGrowthFunction ℋ n :=
    hcard_eq ▸ card_restrict_le_signGrowthFunction hval x
  have hnorm : ∀ a ∈ A, √(∑ i : Fin n, (a i) ^ 2) ≤ √(n : ℝ) := fun a ha ↦ by
    have haT : a ∈ T := hcoe ▸ Finset.mem_coe.mp ha
    obtain ⟨h, hh, rfl⟩ := haT
    have hsq : ∀ i : Fin n, (h (x i)) ^ 2 = (1 : ℝ) := fun i ↦ by
      rcases hval h hh (x i) with hi | hi <;> simp [hi]
    simp [hsq]
  exact ⟨A, hcoe, hA, hcard_le, hA.card_pos, hnorm⟩

/-- Empirical Massart finite-class bound via the growth function: for $n \ge 1$, any nonempty
$\{-1, 1\}$-valued class $\mathcal{H}$, and any sample $x : \mathrm{Fin}\,n \to \alpha$,
$\widehat{\mathfrak{R}}_x(\mathcal{H}) \le \sqrt{2 \log \Pi_{\mathcal{H}}(n) / n}$. -/
theorem empiricalRademacherComplexity_le_sqrt_two_log_signGrowthFunction {α : Type*}
    {n : ℕ} (hn : 1 ≤ n) {ℋ : Set (α → ℝ)} (hne : ℋ.Nonempty)
    (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) (x : Fin n → α) :
    empiricalRademacherComplexity ℋ x ≤ √(2 * Real.log (signGrowthFunction ℋ n) / n) := by
  obtain ⟨A, hcoe, hA, hcard_le, hcard_pos, hnorm⟩ := rademacher_finset_setup hne hval x
  have h1 := rademacherComplexity_finset_le A hA (Real.sqrt_nonneg n) hnorm
  rw [Fintype.card_fin, hcoe, ← empiricalRademacherComplexity_eq_rademacherComplexity] at h1
  have hlog_nn : 0 ≤ 2 * Real.log (A.card : ℝ) :=
    mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast hcard_pos))
  refine h1.trans ((sqrt_n_mul_sqrt_div_n hn hlog_nn).le.trans ?_)
  have hlog_le : Real.log (A.card : ℝ) ≤ Real.log (signGrowthFunction ℋ n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hcard_pos) (by exact_mod_cast hcard_le)
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog_le zero_le_two) (Nat.cast_nonneg n))

/-- **Massart's finite-class lemma via the growth function**: for $n \ge 1$ and any nonempty,
pointwise-separable, measurable, $\{-1, 1\}$-valued function class $\mathcal{H}$,
$\mathfrak{R}_n(\mathcal{H}) \le \sqrt{2 \log \Pi_{\mathcal{H}}(n) / n}$. -/
theorem populationRademacherComplexity_le_sqrt_two_log_signGrowthFunction {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {ℋ : Set (α → ℝ)} (hne : ℋ.Nonempty) (hsep : HasCountablePointwiseDense ℋ)
    (hmeas : ∀ h ∈ ℋ, Measurable h) (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) :
    populationRademacherComplexity (Fin n) P ℋ ≤
      √(2 * Real.log (signGrowthFunction ℋ n) / n) := by
  obtain ⟨ℋ₀, hsub, hcnt, hlim⟩ := hsep
  have hbdd : ∀ h ∈ ℋ, ∀ z, |h z| ≤ (1 : ℝ) := abs_le_one_of_sign hval
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
    populationRademacherComplexity_def]
  refine (integral_mono
    (integrable_empiricalRademacherComplexity_of_bdd P hcnt (fun h hh ↦ hmeas h (hsub hh))
      zero_le_one (fun h hh ↦ hbdd h (hsub hh)))
    (integrable_const √(2 * Real.log (signGrowthFunction ℋ n) / n)) fun x ↦ ?_).trans_eq
      (by simp)
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
  exact empiricalRademacherComplexity_le_sqrt_two_log_signGrowthFunction hn hne hval x

/-- Two-sided empirical Massart bound via the growth function: for $n \ge 1$ and any nonempty
$\{-1, 1\}$-valued class $\mathcal{H}$,
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{H}) \le
\sqrt{2 \log (2 \Pi_{\mathcal{H}}(n)) / n}$. -/
theorem absEmpiricalRademacherComplexity_le_sqrt_two_log_two_mul_signGrowthFunction {α : Type*}
    {n : ℕ} (hn : 1 ≤ n) {ℋ : Set (α → ℝ)} (hne : ℋ.Nonempty)
    (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) (x : Fin n → α) :
    absEmpiricalRademacherComplexity ℋ x ≤
      √(2 * Real.log (2 * signGrowthFunction ℋ n) / n) := by
  obtain ⟨A, hcoe, hA, hcard_le, hcard_pos, hnorm⟩ := rademacher_finset_setup hne hval x
  have h1 := absRademacherComplexity_finset_le A hA (Real.sqrt_nonneg n) hnorm
  rw [Fintype.card_fin, hcoe, ← absEmpiricalRademacherComplexity_eq_absRademacherComplexity] at h1
  have h2card_ge : 1 ≤ 2 * A.card := by omega
  have hlog_nn : 0 ≤ 2 * Real.log (2 * (A.card : ℝ)) :=
    mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast h2card_ge))
  refine h1.trans ((sqrt_n_mul_sqrt_div_n hn hlog_nn).le.trans ?_)
  have hlog_le : Real.log (2 * (A.card : ℝ)) ≤ Real.log (2 * (signGrowthFunction ℋ n : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hcard_le)
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog_le zero_le_two) (Nat.cast_nonneg n))

/-- Two-sided population Massart bound via the growth function: for $n \ge 1$ and any nonempty,
pointwise-separable, measurable, $\{-1, 1\}$-valued function class $\mathcal{H}$,
$\mathfrak{R}_n^{\mathrm{abs}}(\mathcal{H}) \le
\sqrt{2 \log (2 \Pi_{\mathcal{H}}(n)) / n}$. -/
theorem absPopulationRademacherComplexity_le_sqrt_two_log_two_mul_signGrowthFunction {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {ℋ : Set (α → ℝ)} (hne : ℋ.Nonempty) (hsep : HasCountablePointwiseDense ℋ)
    (hmeas : ∀ h ∈ ℋ, Measurable h) (hval : ∀ h ∈ ℋ, ∀ z, h z = 1 ∨ h z = -1) :
    absPopulationRademacherComplexity (Fin n) P ℋ ≤
      √(2 * Real.log (2 * signGrowthFunction ℋ n) / n) := by
  obtain ⟨ℋ₀, hsub, hcnt, hlim⟩ := hsep
  have hbdd : ∀ h ∈ ℋ, ∀ z, |h z| ≤ (1 : ℝ) := abs_le_one_of_sign hval
  rw [absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
    absPopulationRademacherComplexity_def]
  refine (integral_mono
    (integrable_absEmpiricalRademacherComplexity_of_bdd P hcnt (fun h hh ↦ hmeas h (hsub hh))
      zero_le_one (fun h hh ↦ hbdd h (hsub hh)))
    (integrable_const √(2 * Real.log (2 * signGrowthFunction ℋ n) / n)) fun x ↦ ?_).trans_eq
      (by simp)
  rw [← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
  exact absEmpiricalRademacherComplexity_le_sqrt_two_log_two_mul_signGrowthFunction hn hne hval x

end MassartLemma

/-! ### Uniform Deviation Inequality and Unsigned-Complexity Counterexample -/

section UniformDeviation

private lemma measureReal_le_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {M r : ℝ}
    (hB : μ.real {ω | M ≤ f ω} ≤ r) :
    1 - r ≤ μ.real {ω | f ω ≤ M} := by
  have hun : 1 ≤ μ.real {ω | f ω ≤ M} + μ.real {ω | M ≤ f ω} := by
    have hcov : Set.univ ⊆ {ω | f ω ≤ M} ∪ {ω | M ≤ f ω} := fun ω _ ↦
      (le_total (f ω) M).elim Or.inl Or.inr
    exact (probReal_univ (μ := μ)).symm.le.trans
      ((measureReal_mono hcov).trans (measureReal_union_le _ _))
  linarith

/-- Two-sided uniform deviation inequality (Wainwright 2019, form
with `ProbabilityTheory.absPopulationRademacherComplexity`): for any $b$-uniformly bounded,
pointwise-separable, measurable function class $\mathcal{F}$, integer $n \ge 1$, and $\delta \ge 0$,
with probability at least $1 - \exp(-n \delta^2 / (2 b^2))$ over $P^{\otimes n}$,
$\sup_{f \in \mathcal{F}} |\hat{P}_x f - \mathbb{E}[f]| \le
2 \mathfrak{R}_n^{\mathrm{abs}}(\mathcal{F}) + \delta$. -/
theorem measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge_exp {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {b : ℝ} (hb : 0 < b) (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ b) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - Real.exp (-(n : ℝ) * δ ^ 2 / (2 * b ^ 2)) ≤
      (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | empiricalSupDiscrepancy P ℱ x ≤
          2 * absPopulationRademacherComplexity (Fin n) P ℱ + δ} :=
  measureReal_le_of_compl_le
    (measureReal_empiricalSupDiscrepancy_ge_two_mul_absRad_add_le P hn hsep hmeas hb hbdd hδ)

/-- Symmetric-class specialization ($-\mathcal{F} = \mathcal{F}$) of the two-sided uniform deviation
bound, where `ProbabilityTheory.absPopulationRademacherComplexity` coincides with the unsigned
`ProbabilityTheory.populationRademacherComplexity`. -/
theorem measureReal_empiricalSupDiscrepancy_le_two_mul_rad_add_ge_exp_of_neg_eq {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsym : (-·) '' ℱ = ℱ) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {b : ℝ} (hb : 0 < b) (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ b)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - Real.exp (-(n : ℝ) * δ ^ 2 / (2 * b ^ 2)) ≤
      (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | empiricalSupDiscrepancy P ℱ x ≤
          2 * populationRademacherComplexity (Fin n) P ℱ + δ} := by
  have heq : absPopulationRademacherComplexity (Fin n) P ℱ =
      populationRademacherComplexity (Fin n) P ℱ := by
    simp_rw [absPopulationRademacherComplexity_def, populationRademacherComplexity_def,
      absEmpiricalRademacherComplexity_eq_of_neg_eq hsym]
  simpa only [heq] using
    measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge_exp P hn hsep hmeas hb hbdd hδ

/-- One-sided uniform excess bound using the unsigned
`ProbabilityTheory.populationRademacherComplexity`: for any $b$-uniformly bounded,
pointwise-separable, measurable class $\mathcal{F}$, integer $n \ge 1$, and $\delta \ge 0$, with
probability at least $1 - \exp(-n \delta^2 / (2 b^2))$,
$\sup_{f \in \mathcal{F}} (\hat{P}_x f - \mathbb{E}[f]) \le
2 \mathfrak{R}_n(\mathcal{F}) + \delta$. -/
theorem measureReal_empiricalSupExcess_le_two_mul_rad_add_ge_exp {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {b : ℝ} (hb : 0 < b) (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ b) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - Real.exp (-(n : ℝ) * δ ^ 2 / (2 * b ^ 2)) ≤
      (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | empiricalSupExcess P ℱ x ≤
          2 * populationRademacherComplexity (Fin n) P ℱ + δ} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hbd₀ : ∀ f ∈ ℱ₀, ∀ z, |f z| ≤ b := fun f hf ↦ hbdd f (hsub hf)
  have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hb.le hbd₀
  have hsubg := hasSubgaussianMGF_empiricalSupExcess_of_bdd (κ := Fin n) P hcnt hm₀ hb.le hbd₀
  have htail := hsubg.measure_ge_le hδ
  have hexp_eq : -δ ^ 2 / (2 * ((b.toNNReal ^ 2 / (Fintype.card (Fin n) : ℝ≥0) : ℝ≥0) : ℝ)) =
      -(n : ℝ) * δ ^ 2 / (2 * b ^ 2) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    push_cast
    rw [Fintype.card_fin, Real.coe_toNNReal _ hb.le]
    field_simp
  rw [hexp_eq] at htail
  have heq_exc := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin n) P hsub hmeas hbdd hlim
  have heq_rad := populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim
  have hset : {x : Fin n → α | 2 * populationRademacherComplexity (Fin n) P ℱ + δ ≤
      empiricalSupExcess P ℱ x} ⊆
      {x : Fin n → α | δ ≤ empiricalSupExcess P ℱ₀ x -
        ∫ y, empiricalSupExcess P ℱ₀ y ∂Measure.pi (fun _ : Fin n ↦ P)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, heq_exc, heq_rad] at hx ⊢
    linarith
  exact measureReal_le_of_compl_le ((measureReal_mono hset).trans htail)

/-- Compiling counterexample showing that the two-sided uniform deviation bound fails if the
unsigned `ProbabilityTheory.populationRademacherComplexity` (without absolute value inside the
supremum) is used on a non-symmetric class: for the uniform probability measure $P$ on `Bool` and
the $1$-uniformly bounded singleton class $\mathcal{F} = \{f\}$ with $f(\mathrm{true}) = 1$,
$f(\mathrm{false}) = -1$, at $n = 1$, $b = 1$, $\delta = 1/2$, we have
$\mathfrak{R}_1(\mathcal{F}) = 0$ and $\|\hat{P}_x - P\|_{\mathcal{F}} = 1$ for every $x$, so the
event $\|\hat{P}_x - P\|_{\mathcal{F}} \le 2\mathfrak{R}_1(\mathcal{F}) + \delta$ has
probability $0 < 1 - \exp(-n \delta^2 / (2 b^2))$. -/
theorem exists_counterexample_unsigned_rademacher_bound :
    ∃ (P : Measure Bool) (ℱ : Set (Bool → ℝ)) (n : ℕ) (b δ : ℝ),
      IsProbabilityMeasure P ∧ 0 < n ∧ 0 < b ∧ 0 ≤ δ ∧
      ℱ.Nonempty ∧ HasCountablePointwiseDense ℱ ∧
      (∀ f ∈ ℱ, Measurable f) ∧ (∀ f ∈ ℱ, ∀ z, |f z| ≤ b) ∧
      populationRademacherComplexity (Fin n) P ℱ = 0 ∧
      (∀ x : Fin n → Bool, empiricalSupDiscrepancy P ℱ x = 1) ∧
      (Measure.pi fun _ : Fin n ↦ P).real
          {x : Fin n → Bool | empiricalSupDiscrepancy P ℱ x ≤
            2 * populationRademacherComplexity (Fin n) P ℱ + δ} = 0 ∧
      (Measure.pi fun _ : Fin n ↦ P).real
          {x : Fin n → Bool | empiricalSupDiscrepancy P ℱ x ≤
            2 * populationRademacherComplexity (Fin n) P ℱ + δ} <
        1 - Real.exp (-(n : ℝ) * δ ^ 2 / (2 * b ^ 2)) := by
  let P : Measure Bool :=
    (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
  let f : Bool → ℝ := fun z ↦ if z then 1 else -1
  let ℱ : Set (Bool → ℝ) := {f}
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hmeas : ∀ g ∈ ℱ, Measurable g := by
    rintro g rfl
    exact measurable_of_countable f
  have hbdd : ∀ g ∈ ℱ, ∀ z, |g z| ≤ (1 : ℝ) := by
    rintro g rfl z
    cases z <;> norm_num [f]
  have hint_t : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (integrable_dirac (by simp [f])).smul_measure (by norm_num)
  have hint_f : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (integrable_dirac (by simp [f])).smul_measure (by norm_num)
  have hmean : ∫ z, f z ∂P = 0 := by
    change ∫ z, f z ∂((1 / 2 : ENNReal) • Measure.dirac true +
      (1 / 2 : ENNReal) • Measure.dirac false) = 0
    rw [integral_add_measure hint_t hint_f, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [f]
  have hdisc : ∀ x : Fin 1 → Bool, empiricalSupDiscrepancy P ℱ x = 1 := fun x ↦ by
    rw [empiricalSupDiscrepancy_singleton, hmean, sub_zero, empiricalExpectation_def,
      Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    cases x 0 <;> norm_num [f]
  have hrad : populationRademacherComplexity (Fin 1) P ℱ = 0 :=
    populationRademacherComplexity_singleton (Fin 1) P f
  have hemp : {x : Fin 1 → Bool | empiricalSupDiscrepancy P ℱ x ≤
      2 * populationRademacherComplexity (Fin 1) P ℱ + (1 / 2 : ℝ)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, hdisc x, hrad, mul_zero, zero_add, Set.mem_empty_iff_false,
      iff_false, not_le]
    norm_num
  have hprob_zero : (Measure.pi fun _ : Fin 1 ↦ P).real
      {x : Fin 1 → Bool | empiricalSupDiscrepancy P ℱ x ≤
        2 * populationRademacherComplexity (Fin 1) P ℱ + (1 / 2 : ℝ)} = 0 := by
    rw [hemp, measureReal_empty]
  have hexp_lt : 0 < 1 - Real.exp (-((1 : ℕ) : ℝ) * (1 / 2) ^ 2 / (2 * 1 ^ 2)) := by
    have h1 : Real.exp (-((1 : ℕ) : ℝ) * (1 / 2) ^ 2 / (2 * 1 ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  refine ⟨P, ℱ, 1, 1, 1 / 2, hP, Nat.one_pos, zero_lt_one, by norm_num, Set.singleton_nonempty f,
    hasCountablePointwiseDense_singleton f, hmeas, hbdd, hrad, hdisc, hprob_zero, ?_⟩
  rw [hprob_zero]
  exact hexp_lt

end UniformDeviation

end Papers.arxiv_2402_01489
