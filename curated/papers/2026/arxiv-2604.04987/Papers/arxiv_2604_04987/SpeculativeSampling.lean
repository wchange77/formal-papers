module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchang Hao, Lili Mou, "Cactus:
   Accelerating Auto-Regressive Decoding with Constrained Acceptance Speculative Sampling",
   arXiv:2604.04987 (v1), https://arxiv.org/abs/2604.04987. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Generalized Speculative Sampling and Exact Target-Matching Analysis

Formalization of the generalized draft-and-verify speculative sampling framework of Hao and Mou
(`arXiv:2604.04987v1`), covering acceptance rates, recover distributions, the one-step sampling
law and its optimality, multi-token autoregressive generation, and a disproof of exact target
matching for the literal multi-step algorithm alongside its repaired bonus-token rule, proved in
standard Lean axioms.

## Main declarations

- `specAcceptRate`, `expectedAcceptRate`, `expectedRejectRate`, `specRecoverDist`: optimal
  per-token acceptance rate, expected acceptance and rejection rates, and residual recover PMF.
- `specOneStep`, `specOneStep_eq_target`, `specAcceptRate_le_of_specOneStep`,
  `expectedAcceptRate_le_of_specOneStep`: one-step speculative sampling law, exact target
  recovery, and pointwise and expected optimality of `specAcceptRate`.
- `autoregressiveLaw`, `literalAlgBlock`, `literalAlgGenerate`, `repairedAlgBlock`,
  `repairedAlgGenerate`, `repairedAlgGenerate_eq_autoregressiveLaw`: autoregressive target law,
  literal and repaired block/sequence samplers, and exact equivalence for the repaired algorithm.
- `literalAlgGenerate_counterexample_marginal`, `literalAlgGenerate_counterexample`: `Fin 2`
  counterexample showing the literal post-block recover rule fails to match `autoregressiveLaw`.

## Source correspondence

Source file: `content.tex`:

- Acceptance rate and recover distribution: `specAcceptRate`, `expectedAcceptRate`,
  `expectedRejectRate`, `specRecoverDist`, `specRecoverDist_apply_of_ne`.
- `\label{thm:generalization}`: `specOneStep`, `specOneStep_apply`, `specOneStep_eq_target`,
  `specAcceptRate_le_of_specOneStep`, `expectedAcceptRate_le_of_specOneStep`.
- `\label{alg:generalization}`: `autoregressiveLaw`, `literalAlgBlock`, `literalAlgGenerate`,
  `repairedAlgBlock`, `repairedAlgGenerate`, `repairedAlgGenerate_eq_autoregressiveLaw`.

## Formalization Notes

- In `\label{alg:generalization}`, when all $m$ draft tokens are accepted ($c = m$), the
  post-block token $x_{t+c}$ is drawn from $g(\cdot \mid x_{<t+c})$ rather than
  $h(\cdot \mid x_{<t+c})$. On `Fin 2` with $m = 1$, $K = 2$, constant draft prior $(1/2, 1/2)$,
  and constant target prior $(9/10, 1/10)$, this shifts the position-$1$ probability of token $0$
  from $9/10$ to $24/25$ (`literalAlgGenerate_counterexample_marginal`,
  `literalAlgGenerate_counterexample`). Sampling the bonus token from $h$ when $c = m$
  (`repairedAlgBlock`, `repairedAlgGenerate`) restores exact equivalence
  (`repairedAlgGenerate_eq_autoregressiveLaw`).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2604_04987

section BernoulliHelper

/-- Bernoulli coin-flip PMF on `Bool` assigning mass `q` to `true` and `1 - q` to `false`. -/
noncomputable def bernoulliPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

/-- Pointwise evaluation of `bernoulliPMF`. -/
lemma bernoulliPMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    bernoulliPMF q hq0 hq1 b = if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q) := rfl

/-- Evaluation of `bernoulliPMF` at `true`. -/
@[simp]
lemma bernoulliPMF_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliPMF q hq0 hq1 true = ENNReal.ofReal q := rfl

/-- Evaluation of `bernoulliPMF` at `false`. -/
@[simp]
lemma bernoulliPMF_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliPMF q hq0 hq1 false = ENNReal.ofReal (1 - q) := rfl

/-- A Bernoulli coin with probability `1` is the point mass at `true`. -/
@[simp]
lemma bernoulliPMF_one (hq0 : 0 ≤ (1 : ℝ)) (hq1 : (1 : ℝ) ≤ 1) :
    bernoulliPMF 1 hq0 hq1 = PMF.pure true := by
  ext b; cases b <;> simp

end BernoulliHelper

section AcceptanceAndRecover

variable {V : Type*}

/-- Optimal per-token acceptance rate $\min\{h(x) / p(x), 1\}$, guarded to `1` when $p(x) = 0$. -/
noncomputable def specAcceptRate (p h : PMF V) (x : V) : ℝ :=
  if p x = 0 then 1 else min ((h x).toReal / (p x).toReal) 1

/-- Unfolding formula for `specAcceptRate`. -/
lemma specAcceptRate_def (p h : PMF V) (x : V) :
    specAcceptRate p h x = if p x = 0 then 1 else min ((h x).toReal / (p x).toReal) 1 := rfl

/-- When $p(x) = 0$, the guarded acceptance rate `specAcceptRate p h x` equals `1`. -/
@[simp]
lemma specAcceptRate_apply_of_zero (p h : PMF V) {x : V} (hp : p x = 0) :
    specAcceptRate p h x = 1 :=
  ite_eq_left_iff.mpr fun hne ↦ absurd hp hne

/-- When $p(x) \ne 0$, `specAcceptRate p h x` equals $\min\{h(x) / p(x), 1\}$. -/
lemma specAcceptRate_apply_of_ne_zero (p h : PMF V) {x : V} (hp : p x ≠ 0) :
    specAcceptRate p h x = min ((h x).toReal / (p x).toReal) 1 :=
  ite_eq_right_iff.mpr fun heq ↦ absurd heq hp

/-- When $p(x) > 0$ in $\mathbb{R}$, `specAcceptRate p h x` equals $\min\{h(x) / p(x), 1\}$. -/
lemma specAcceptRate_apply_of_pos (p h : PMF V) {x : V} (hp : 0 < (p x).toReal) :
    specAcceptRate p h x = min ((h x).toReal / (p x).toReal) 1 :=
  specAcceptRate_apply_of_ne_zero p h fun h0 ↦ by simp [h0] at hp

/-- Every value of `specAcceptRate` is nonnegative. -/
lemma specAcceptRate_nonneg (p h : PMF V) (x : V) : 0 ≤ specAcceptRate p h x := by
  by_cases hp : p x = 0
  · rw [specAcceptRate_apply_of_zero p h hp]; exact zero_le_one
  · rw [specAcceptRate_apply_of_ne_zero p h hp]
    exact le_min (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) zero_le_one

/-- Every value of `specAcceptRate` is at most `1`. -/
lemma specAcceptRate_le_one (p h : PMF V) (x : V) : specAcceptRate p h x ≤ 1 := by
  by_cases hp : p x = 0
  · rw [specAcceptRate_apply_of_zero p h hp]
  · rw [specAcceptRate_apply_of_ne_zero p h hp]; exact min_le_right _ _

/-- Product identity $p(x)\,\phi(x) = \min\{p(x), h(x)\}$ for `specAcceptRate`. -/
lemma mul_specAcceptRate_eq_min (p h : PMF V) (x : V) :
    (p x).toReal * specAcceptRate p h x = min (p x).toReal (h x).toReal := by
  by_cases hp : p x = 0
  · simp [hp]
  · have hp_pos := ENNReal.toReal_pos hp (p.apply_ne_top x)
    rw [specAcceptRate_apply_of_ne_zero p h hp, mul_min_of_nonneg _ _ hp_pos.le,
      mul_div_cancel₀ _ hp_pos.ne', mul_one, min_comm]

/-- When draft and target coincide, `specAcceptRate p p x = 1` everywhere. -/
@[simp]
lemma specAcceptRate_self (p : PMF V) (x : V) : specAcceptRate p p x = 1 := by
  by_cases hp : p x = 0
  · exact specAcceptRate_apply_of_zero p p hp
  · have hp_pos := ENNReal.toReal_pos hp (p.apply_ne_top x)
    rw [specAcceptRate_apply_of_ne_zero p p hp, div_self hp_pos.ne', min_self]

/-- Expected acceptance rate $\mathbb{E}_{x \sim p}[\phi(x)]$ on a finite vocabulary $V$. -/
noncomputable def expectedAcceptRate [Fintype V] (p : PMF V) (φ : V → ℝ) : ℝ :=
  ∑ x : V, (p x).toReal * φ x

/-- Unfolding formula for `expectedAcceptRate`. -/
lemma expectedAcceptRate_def [Fintype V] (p : PMF V) (φ : V → ℝ) :
    expectedAcceptRate p φ = ∑ x : V, (p x).toReal * φ x := rfl

/-- Expected rejection rate $\mathbb{E}_{x \sim p}[1 - \phi(x)]$ on a finite vocabulary $V$. -/
noncomputable def expectedRejectRate [Fintype V] (p : PMF V) (φ : V → ℝ) : ℝ :=
  ∑ x : V, (p x).toReal * (1 - φ x)

/-- Unfolding formula for `expectedRejectRate`. -/
lemma expectedRejectRate_def [Fintype V] (p : PMF V) (φ : V → ℝ) :
    expectedRejectRate p φ = ∑ x : V, (p x).toReal * (1 - φ x) := rfl

/-- The expected acceptance and rejection rates sum to `1`. -/
lemma expectedAcceptRate_add_expectedRejectRate [Fintype V] (p : PMF V) (φ : V → ℝ) :
    expectedAcceptRate p φ + expectedRejectRate p φ = 1 := by
  rw [expectedAcceptRate_def, expectedRejectRate_def, ← Finset.sum_add_distrib]
  have hsum : ∑ x : V, ((p x).toReal * φ x + (p x).toReal * (1 - φ x)) = ∑ x : V, (p x).toReal :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, PMF.sum_toReal_eq_one]

/-- The expected rejection rate equals `1 - expectedAcceptRate p φ`. -/
lemma expectedRejectRate_eq_one_sub [Fintype V] (p : PMF V) (φ : V → ℝ) :
    expectedRejectRate p φ = 1 - expectedAcceptRate p φ := by
  linarith [expectedAcceptRate_add_expectedRejectRate p φ]

/-- The expected acceptance rate is nonnegative whenever `φ` is nonnegative. -/
lemma expectedAcceptRate_nonneg [Fintype V] (p : PMF V) {φ : V → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ expectedAcceptRate p φ :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hφ0 x)

/-- The expected rejection rate is nonnegative whenever `φ ≤ 1` pointwise. -/
lemma expectedRejectRate_nonneg [Fintype V] (p : PMF V) {φ : V → ℝ} (hφ1 : ∀ x, φ x ≤ 1) :
    0 ≤ expectedRejectRate p φ :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hφ1 x))

/-- The expected rejection rate of `specAcceptRate p h` as $\sum_x (p(x) - \min\{p(x), h(x)\})$. -/
lemma expectedRejectRate_specAcceptRate_eq_sum_sub_min [Fintype V] (p h : PMF V) :
    expectedRejectRate p (specAcceptRate p h) =
      ∑ x : V, ((p x).toReal - min (p x).toReal (h x).toReal) := by
  rw [expectedRejectRate_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_sub, mul_one, mul_specAcceptRate_eq_min]

/-- The expected rejection rate under `specAcceptRate p h` is strictly positive iff `p ≠ h`. -/
lemma expectedRejectRate_specAcceptRate_pos_iff [Fintype V] (p h : PMF V) :
    0 < expectedRejectRate p (specAcceptRate p h) ↔ p ≠ h := by
  rw [expectedRejectRate_specAcceptRate_eq_sum_sub_min]
  constructor
  · intro hpos heq; subst heq; simp at hpos
  · intro hne
    have hlt : ∃ x : V, (h x).toReal < (p x).toReal := by
      by_contra! hle
      have hdiff_zero : ∑ x : V, ((h x).toReal - (p x).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
      have hdiff_eq := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        fun x _ ↦ sub_nonneg.mpr (hle x)).mp hdiff_zero
      apply hne; ext x
      have hx : (h x).toReal = (p x).toReal := sub_eq_zero.mp (hdiff_eq x (Finset.mem_univ x))
      exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (h.apply_ne_top x)).mp hx.symm
    obtain ⟨x₀, hx₀⟩ := hlt
    refine Finset.sum_pos' (fun x _ ↦ sub_nonneg.mpr (min_le_left _ _))
      ⟨x₀, Finset.mem_univ x₀, ?_⟩
    rw [min_eq_right hx₀.le]; exact sub_pos.mpr hx₀

/-- The expected rejection rate under `specAcceptRate p h` vanishes if and only if `p = h`. -/
lemma expectedRejectRate_specAcceptRate_eq_zero_iff [Fintype V] (p h : PMF V) :
    expectedRejectRate p (specAcceptRate p h) = 0 ↔ p = h := by
  have h0 := expectedRejectRate_nonneg p (specAcceptRate_le_one p h)
  constructor
  · intro hz; by_contra hne
    have hpos := (expectedRejectRate_specAcceptRate_pos_iff p h).mpr hne; linarith
  · intro heq; subst heq; simp [expectedRejectRate_specAcceptRate_eq_sum_sub_min]

/-- Normalized real-valued weights for the residual recover distribution. -/
noncomputable def specRecoverWeights [Fintype V] (p h : PMF V) (x : V) : ℝ :=
  ((h x).toReal - (p x).toReal * specAcceptRate p h x) /
    expectedRejectRate p (specAcceptRate p h)

/-- Unfolding formula for `specRecoverWeights`. -/
lemma specRecoverWeights_def [Fintype V] (p h : PMF V) (x : V) :
    specRecoverWeights p h x =
      ((h x).toReal - (p x).toReal * specAcceptRate p h x) /
        expectedRejectRate p (specAcceptRate p h) := rfl

/-- When `p ≠ h`, `specRecoverWeights p h` forms a finite probability distribution. -/
lemma isProbDist_specRecoverWeights [Fintype V] {p h : PMF V} (hpne : p ≠ h) :
    ProbabilityTheory.IsProbDist (specRecoverWeights p h) := by
  have hr_pos := (expectedRejectRate_specAcceptRate_pos_iff p h).mpr hpne
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ div_nonneg ?_ hr_pos.le, ?_⟩
  · rw [mul_specAcceptRate_eq_min, sub_nonneg]; exact min_le_right _ _
  · simp only [specRecoverWeights_def, ← Finset.sum_div, Finset.sum_sub_distrib,
      PMF.sum_toReal_eq_one]
    change (1 - expectedAcceptRate p (specAcceptRate p h)) /
      expectedRejectRate p (specAcceptRate p h) = 1
    rw [← expectedRejectRate_eq_one_sub, div_self hr_pos.ne']

/-- Residual recover distribution $g$ defined via `ProbabilityTheory.IsProbDist.toPMF` when
`p ≠ h`, falling back to `h` when `p = h`. -/
noncomputable def specRecoverDist [Fintype V] (p h : PMF V) : PMF V :=
  @dite (PMF V) (p = h) (Classical.propDecidable _) (fun _ ↦ h)
    (fun hp ↦ (isProbDist_specRecoverWeights hp).toPMF)

/-- Unfolding formula for `specRecoverDist`. -/
lemma specRecoverDist_def [Fintype V] (p h : PMF V) :
    specRecoverDist p h =
      @dite (PMF V) (p = h) (Classical.propDecidable _) (fun _ ↦ h)
        (fun hp ↦ (isProbDist_specRecoverWeights hp).toPMF) := rfl

/-- When `p = h`, `specRecoverDist p h` equals `h`. -/
lemma specRecoverDist_apply_of_eq [Fintype V] {p h : PMF V} (heq : p = h) :
    specRecoverDist p h = h := by
  rw [specRecoverDist_def]; split_ifs; rfl

/-- Self-recovery: `specRecoverDist p p = p`. -/
@[simp]
lemma specRecoverDist_self [Fintype V] (p : PMF V) : specRecoverDist p p = p :=
  specRecoverDist_apply_of_eq rfl

/-- When `p ≠ h`, `specRecoverDist p h` evaluates in $\mathbb{R}$ to the normalized residual
formula. -/
lemma specRecoverDist_apply_of_ne [Fintype V] {p h : PMF V} (hpne : p ≠ h) (x : V) :
    (specRecoverDist p h x).toReal =
      ((h x).toReal - (p x).toReal * specAcceptRate p h x) /
        expectedRejectRate p (specAcceptRate p h) := by
  have hd : specRecoverDist p h = (isProbDist_specRecoverWeights hpne).toPMF := by
    rw [specRecoverDist_def]; split_ifs with h'
    · exact absurd h' hpne
    · rfl
  rw [hd, ProbabilityTheory.IsProbDist.toReal_toPMF_apply, specRecoverWeights_def]

end AcceptanceAndRecover

section OneStep

variable {V : Type*}

/-- One-step speculative sampling law: sample `x ~ p`, flip a Bernoulli coin with acceptance
probability `φ x`, return `x` on acceptance, or resample from `g` on rejection. -/
noncomputable def specOneStep (p : PMF V) (φ : V → ℝ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (g : PMF V) : PMF V :=
  p.bind fun x ↦ (bernoulliPMF (φ x) (hφ0 x) (hφ1 x)).bind fun b ↦
    if b then PMF.pure x else g

/-- Unfolding formula for `specOneStep`. -/
lemma specOneStep_def (p : PMF V) (φ : V → ℝ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (g : PMF V) :
    specOneStep p φ hφ0 hφ1 g =
      p.bind fun x ↦ (bernoulliPMF (φ x) (hφ0 x) (hφ1 x)).bind fun b ↦
        if b then PMF.pure x else g := rfl

/-- Exact point-mass formula in $\mathbb{R}$ for one-step speculative sampling. -/
lemma specOneStep_apply [Fintype V] (p : PMF V) (φ : V → ℝ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (g : PMF V) (x : V) :
    (specOneStep p φ hφ0 hφ1 g x).toReal =
      (p x).toReal * φ x + expectedRejectRate p φ * (g x).toReal := by
  classical
  have h1 : specOneStep p φ hφ0 hφ1 g x =
      ∑ z : V, p z * (ENNReal.ofReal (φ z) * PMF.pure z x + ENNReal.ofReal (1 - φ z) * g x) := by
    rw [specOneStep_def, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun z _ ↦ congrArg (p z * ·) ?_
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, bernoulliPMF_false, bernoulliPMF_true]
  have hne_top : ∀ z ∈ (Finset.univ : Finset V),
      p z * (ENNReal.ofReal (φ z) * PMF.pure z x + ENNReal.ofReal (1 - φ z) * g x) ≠ ⊤ :=
    fun z _ ↦ ENNReal.mul_ne_top (p.apply_ne_top z) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((PMF.pure z).apply_ne_top x),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.apply_ne_top x)⟩)
  have hterm : ∀ z : V,
      (p z * (ENNReal.ofReal (φ z) * PMF.pure z x + ENNReal.ofReal (1 - φ z) * g x)).toReal =
        (if x = z then (p z).toReal * φ z else 0) + (p z).toReal * (1 - φ z) * (g x).toReal := by
    intro z
    rw [ENNReal.toReal_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((PMF.pure z).apply_ne_top x))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hφ0 z),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hφ1 z)), PMF.pure_apply]
    split_ifs <;> · simp; ring
  rw [h1, ENNReal.toReal_sum hne_top]; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp [← Finset.sum_mul, expectedRejectRate_def]

/-- Exact distribution-matching theorem: with `specAcceptRate p h` and `specRecoverDist p h`,
one-step speculative sampling reproduces the target distribution `h` for all `p` and `h`. -/
theorem specOneStep_eq_target [Fintype V] (p h : PMF V) :
    specOneStep p (specAcceptRate p h) (specAcceptRate_nonneg p h)
      (specAcceptRate_le_one p h) (specRecoverDist p h) = h := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ x) (h.apply_ne_top x)).mp
  rw [specOneStep_apply]
  by_cases hp : p = h
  · subst hp; simp [(expectedRejectRate_specAcceptRate_eq_zero_iff p p).mpr rfl]
  · have hr_ne := ((expectedRejectRate_specAcceptRate_pos_iff p h).mpr hp).ne'
    rw [specRecoverDist_apply_of_ne hp x, mul_div_cancel₀ _ hr_ne]; ring

/-- Pointwise optimality: any acceptance rate `φ : V → [0, 1]` and recover distribution `g`
reproducing `h` via `specOneStep` satisfies `φ x ≤ specAcceptRate p h x` for every `x`. -/
theorem specAcceptRate_le_of_specOneStep (p h : PMF V) (φ : V → ℝ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (g : PMF V)
    (hmatch : specOneStep p φ hφ0 hφ1 g = h) (x : V) :
    φ x ≤ specAcceptRate p h x := by
  by_cases hp : p x = 0
  · rw [specAcceptRate_apply_of_zero p h hp]; exact hφ1 x
  · have hp_pos := ENNReal.toReal_pos hp (p.apply_ne_top x)
    have hinner : ENNReal.ofReal (φ x) ≤
        ((bernoulliPMF (φ x) (hφ0 x) (hφ1 x)).bind fun b ↦
          if b then PMF.pure x else g) x := by
      rw [PMF.bind_apply, tsum_bool]
      simp
    have hle : p x * ENNReal.ofReal (φ x) ≤ h x := by
      rw [← hmatch, specOneStep_def, PMF.bind_apply]
      exact (mul_le_mul_of_nonneg_left hinner zero_le).trans
        (le_tsum (fun z ↦ p z * ((bernoulliPMF (φ z) (hφ0 z) (hφ1 z)).bind
          fun b ↦ if b then PMF.pure z else g) x) x)
    have hpt : (p x).toReal * φ x ≤ (h x).toReal := by
      have hmono := ENNReal.toReal_mono (h.apply_ne_top x) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hφ0 x)] at hmono
    rw [specAcceptRate_apply_of_ne_zero p h hp]
    exact le_min ((le_div_iff₀' hp_pos).mpr (by linarith)) (hφ1 x)

/-- Expected optimality: any acceptance rate `φ : V → [0, 1]` and recover distribution `g`
reproducing `h` via `specOneStep` has expected acceptance rate at most
`expectedAcceptRate p (specAcceptRate p h)`. -/
theorem expectedAcceptRate_le_of_specOneStep [Fintype V] (p h : PMF V) (φ : V → ℝ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (g : PMF V)
    (hmatch : specOneStep p φ hφ0 hφ1 g = h) :
    expectedAcceptRate p φ ≤ expectedAcceptRate p (specAcceptRate p h) := by
  rw [expectedAcceptRate_def, expectedAcceptRate_def]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
    (specAcceptRate_le_of_specOneStep p h φ hφ0 hφ1 g hmatch x) ENNReal.toReal_nonneg

end OneStep

section MultiToken

variable {V : Type*}

/-- Autoregressive sequence law drawing `K` tokens sequentially from `h` starting at `pfx`. -/
noncomputable def autoregressiveLaw (h : List V → PMF V) : ℕ → List V → PMF (List V)
  | 0, _ => PMF.pure []
  | K + 1, pfx => (h pfx).bind fun x ↦
      (autoregressiveLaw h K (pfx ++ [x])).map fun xs ↦ x :: xs

/-- Unfolding formula at `0` for `autoregressiveLaw`. -/
@[simp]
lemma autoregressiveLaw_zero (h : List V → PMF V) (pfx : List V) :
    autoregressiveLaw h 0 pfx = PMF.pure [] := rfl

/-- Unfolding formula at `K + 1` for `autoregressiveLaw`. -/
lemma autoregressiveLaw_succ (h : List V → PMF V) (K : ℕ) (pfx : List V) :
    autoregressiveLaw h (K + 1) pfx =
      (h pfx).bind fun x ↦ (autoregressiveLaw h K (pfx ++ [x])).map fun xs ↦ x :: xs := rfl

/-- Single-block speculative sampling parameterized by remaining draft budget `r` and
post-exhaustion bonus distribution `bonus`. -/
noncomputable def algBlockAux [Fintype V] (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g bonus : List V → PMF V) : ℕ → List V → PMF (List V)
  | 0, curPfx => (bonus curPfx).map fun y ↦ [y]
  | r + 1, curPfx => (p curPfx).bind fun x ↦
      (bernoulliPMF (φ curPfx x) (hφ0 curPfx x) (hφ1 curPfx x)).bind fun acc ↦
        if acc then
          (algBlockAux p φ hφ0 hφ1 g bonus r (curPfx ++ [x])).map fun rest ↦ x :: rest
        else
          (g curPfx).map fun y ↦ [y]

/-- Unfolding formula at `0` for `algBlockAux`. -/
@[simp]
lemma algBlockAux_zero [Fintype V] (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g bonus : List V → PMF V) (curPfx : List V) :
    algBlockAux p φ hφ0 hφ1 g bonus 0 curPfx = (bonus curPfx).map fun y ↦ [y] := rfl

/-- Unfolding formula at `r + 1` for `algBlockAux`. -/
lemma algBlockAux_succ [Fintype V] (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g bonus : List V → PMF V) (r : ℕ) (curPfx : List V) :
    algBlockAux p φ hφ0 hφ1 g bonus (r + 1) curPfx =
      (p curPfx).bind fun x ↦
        (bernoulliPMF (φ curPfx x) (hφ0 curPfx x) (hφ1 curPfx x)).bind fun acc ↦
          if acc then
            (algBlockAux p φ hφ0 hφ1 g bonus r (curPfx ++ [x])).map fun rest ↦ x :: rest
          else
            (g curPfx).map fun y ↦ [y] := rfl

/-- Every block generated in the support of `algBlockAux` has length at least `1`. -/
lemma algBlockAux_length_pos [Fintype V] (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g bonus : List V → PMF V) :
    ∀ (r : ℕ) (curPfx block : List V),
      block ∈ (algBlockAux p φ hφ0 hφ1 g bonus r curPfx).support → 1 ≤ block.length
  | 0, curPfx, block, hmem => by
    simp only [algBlockAux_zero, PMF.mem_support_map_iff] at hmem
    obtain ⟨y, _, rfl⟩ := hmem; simp
  | r + 1, curPfx, block, hmem => by
    simp only [algBlockAux_succ, PMF.mem_support_bind_iff] at hmem
    obtain ⟨x, _, acc, _, hacc⟩ := hmem
    cases acc <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hacc
    · obtain ⟨y, _, rfl⟩ := hacc; simp
    · obtain ⟨rest, _, rfl⟩ := hacc; simp

/-- Literal single-block speculative sampler: runs `m` draft steps and samples the post-block
token from `g` both on first rejection and when all `m` draft tokens are accepted. -/
noncomputable def literalAlgBlock [Fintype V] (m : ℕ) (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g : List V → PMF V) (pfx : List V) : PMF (List V) :=
  algBlockAux p φ hφ0 hφ1 g g m pfx

/-- Unfolding formula for `literalAlgBlock`. -/
lemma literalAlgBlock_def [Fintype V] (m : ℕ) (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g : List V → PMF V) (pfx : List V) :
    literalAlgBlock m p φ hφ0 hφ1 g pfx = algBlockAux p φ hφ0 hφ1 g g m pfx := rfl

/-- Repaired single-block speculative sampler: samples the final bonus token from `h` instead of
`g` when all `m` draft tokens are accepted. -/
noncomputable def repairedAlgBlock [Fintype V] (m : ℕ) (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g h : List V → PMF V) (pfx : List V) : PMF (List V) :=
  algBlockAux p φ hφ0 hφ1 g h m pfx

/-- Unfolding formula for `repairedAlgBlock`. -/
lemma repairedAlgBlock_def [Fintype V] (m : ℕ) (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g h : List V → PMF V) (pfx : List V) :
    repairedAlgBlock m p φ hφ0 hφ1 g h pfx = algBlockAux p φ hφ0 hφ1 g h m pfx := rfl

/-- General multi-token speculative generator iterating `algBlockAux` until `K` tokens are
produced, parameterized by the post-exhaustion bonus distribution `bonus`. -/
noncomputable def algGenerate [Fintype V] (m : ℕ) (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g bonus : List V → PMF V) : ℕ → List V → PMF (List V)
  | 0, _ => PMF.pure []
  | K + 1, pfx =>
      (algBlockAux p φ hφ0 hφ1 g bonus m pfx).bindOnSupport fun block _hblock ↦
        if K + 1 ≤ block.length then PMF.pure (block.take (K + 1))
        else (algGenerate m p φ hφ0 hφ1 g bonus (K + 1 - block.length) (pfx ++ block)).map
          (block ++ ·)
termination_by K _ => K
decreasing_by
  have hlen := algBlockAux_length_pos p φ hφ0 hφ1 g bonus m pfx block _hblock; omega

/-- Base case `K = 0` for `algGenerate`. -/
@[simp]
lemma algGenerate_zero [Fintype V] (m : ℕ) (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g bonus : List V → PMF V) (pfx : List V) :
    algGenerate m p φ hφ0 hφ1 g bonus 0 pfx = PMF.pure [] := by rw [algGenerate]

/-- Recursive equation at `K + 1` for `algGenerate`, expressed using `PMF.bind`. -/
lemma algGenerate_succ [Fintype V] (m : ℕ) (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g bonus : List V → PMF V) (K : ℕ) (pfx : List V) :
    algGenerate m p φ hφ0 hφ1 g bonus (K + 1) pfx =
      (algBlockAux p φ hφ0 hφ1 g bonus m pfx).bind fun block ↦
        if K + 1 ≤ block.length then PMF.pure (block.take (K + 1))
        else (algGenerate m p φ hφ0 hφ1 g bonus (K + 1 - block.length) (pfx ++ block)).map
          (block ++ ·) := by
  conv_lhs => rw [algGenerate]; exact PMF.bindOnSupport_eq_bind _ _

/-- Literal `K`-token speculative sampling generator iterating `literalAlgBlock`. -/
noncomputable def literalAlgGenerate [Fintype V] (m K : ℕ) (p : List V → PMF V)
    (φ : List V → V → ℝ) (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g : List V → PMF V) (pfx : List V) : PMF (List V) :=
  algGenerate m p φ hφ0 hφ1 g g K pfx

/-- Unfolding formula for `literalAlgGenerate`. -/
lemma literalAlgGenerate_def [Fintype V] (m K : ℕ) (p : List V → PMF V)
    (φ : List V → V → ℝ) (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g : List V → PMF V) (pfx : List V) :
    literalAlgGenerate m K p φ hφ0 hφ1 g pfx = algGenerate m p φ hφ0 hφ1 g g K pfx := rfl

/-- Base case `K = 0` for `literalAlgGenerate`. -/
@[simp]
lemma literalAlgGenerate_zero [Fintype V] (m : ℕ) (p : List V → PMF V)
    (φ : List V → V → ℝ) (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g : List V → PMF V) (pfx : List V) :
    literalAlgGenerate m 0 p φ hφ0 hφ1 g pfx = PMF.pure [] :=
  algGenerate_zero m p φ hφ0 hφ1 g g pfx

/-- Recursive equation at `K + 1` for `literalAlgGenerate`. -/
lemma literalAlgGenerate_succ [Fintype V] (m K : ℕ) (p : List V → PMF V)
    (φ : List V → V → ℝ) (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g : List V → PMF V) (pfx : List V) :
    literalAlgGenerate m (K + 1) p φ hφ0 hφ1 g pfx =
      (literalAlgBlock m p φ hφ0 hφ1 g pfx).bind fun block ↦
        if K + 1 ≤ block.length then PMF.pure (block.take (K + 1))
        else (literalAlgGenerate m (K + 1 - block.length) p φ hφ0 hφ1 g (pfx ++ block)).map
          (block ++ ·) :=
  algGenerate_succ m p φ hφ0 hφ1 g g K pfx

/-- Repaired `K`-token speculative sampling generator iterating `repairedAlgBlock`. -/
noncomputable def repairedAlgGenerate [Fintype V] (m K : ℕ) (p : List V → PMF V)
    (φ : List V → V → ℝ) (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g h : List V → PMF V) (pfx : List V) : PMF (List V) :=
  algGenerate m p φ hφ0 hφ1 g h K pfx

/-- Unfolding formula for `repairedAlgGenerate`. -/
lemma repairedAlgGenerate_def [Fintype V] (m K : ℕ) (p : List V → PMF V)
    (φ : List V → V → ℝ) (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g h : List V → PMF V) (pfx : List V) :
    repairedAlgGenerate m K p φ hφ0 hφ1 g h pfx = algGenerate m p φ hφ0 hφ1 g h K pfx := rfl

/-- Base case `K = 0` for `repairedAlgGenerate`. -/
@[simp]
lemma repairedAlgGenerate_zero [Fintype V] (m : ℕ) (p : List V → PMF V)
    (φ : List V → V → ℝ) (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g h : List V → PMF V) (pfx : List V) :
    repairedAlgGenerate m 0 p φ hφ0 hφ1 g h pfx = PMF.pure [] :=
  algGenerate_zero m p φ hφ0 hφ1 g h pfx

/-- Recursive equation at `K + 1` for `repairedAlgGenerate`. -/
lemma repairedAlgGenerate_succ [Fintype V] (m K : ℕ) (p : List V → PMF V)
    (φ : List V → V → ℝ) (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g h : List V → PMF V) (pfx : List V) :
    repairedAlgGenerate m (K + 1) p φ hφ0 hφ1 g h pfx =
      (repairedAlgBlock m p φ hφ0 hφ1 g h pfx).bind fun block ↦
        if K + 1 ≤ block.length then PMF.pure (block.take (K + 1))
        else (repairedAlgGenerate m (K + 1 - block.length) p φ hφ0 hφ1 g h (pfx ++ block)).map
          (block ++ ·) :=
  algGenerate_succ m p φ hφ0 hφ1 g h K pfx

private lemma repairedAlgBlock_cont_eq [Fintype V] (m k : ℕ) (p : List V → PMF V)
    (φ : List V → V → ℝ) (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g h : List V → PMF V)
    (hmatch : ∀ ctx, specOneStep (p ctx) (φ ctx) (hφ0 ctx) (hφ1 ctx) (g ctx) = h ctx)
    (ih : ∀ m' < k + 1, ∀ ctx, algGenerate m p φ hφ0 hφ1 g h m' ctx = autoregressiveLaw h m' ctx) :
    ∀ (r rem : ℕ), 1 ≤ rem → rem ≤ k + 1 → ∀ ctx : List V,
      ((algBlockAux p φ hφ0 hφ1 g h r ctx).bind fun block ↦
        if rem ≤ block.length then PMF.pure (block.take rem)
        else (algGenerate m p φ hφ0 hφ1 g h (rem - block.length) (ctx ++ block)).map
          (block ++ ·)) = autoregressiveLaw h rem ctx
  | 0, rem, hrem1, hrem_le, ctx => by
    cases rem with
    | zero => omega
    | succ rem' =>
      rw [algBlockAux_zero, PMF.bind_map, autoregressiveLaw_succ]
      refine congrArg (PMF.bind (h ctx)) (funext fun y ↦ ?_)
      cases rem' with
      | zero => simp [PMF.pure_map]
      | succ rem'' => simp [ih (rem'' + 1) (by omega) (ctx ++ [y])]
  | r + 1, rem, hrem1, hrem_le, ctx => by
    cases rem with
    | zero => omega
    | succ rem' =>
      let cont : V → PMF (List V) := fun z ↦
        (autoregressiveLaw h rem' (ctx ++ [z])).map fun zs ↦ z :: zs
      have haccept : ∀ x : V,
          ((algBlockAux p φ hφ0 hφ1 g h r (ctx ++ [x])).map fun rest ↦ x :: rest).bind
            (fun block ↦ if rem' + 1 ≤ block.length then PMF.pure (block.take (rem' + 1))
              else (algGenerate m p φ hφ0 hφ1 g h (rem' + 1 - block.length)
                (ctx ++ block)).map (block ++ ·)) = cont x := by
        intro x; rw [PMF.bind_map]
        cases rem' with
        | zero =>
          simp only [Function.comp_def, List.length_cons, Nat.le_add_left, ↓reduceIte,
            List.take_succ_cons, List.take_zero, PMF.bind_const, cont, autoregressiveLaw_zero,
            PMF.pure_map]
        | succ rem'' =>
          have hr_eq := repairedAlgBlock_cont_eq m k p φ hφ0 hφ1 g h hmatch ih r (rem'' + 1)
            (by omega) (by omega) (ctx ++ [x])
          have hstep : ((algBlockAux p φ hφ0 hφ1 g h r (ctx ++ [x])).bind fun rest ↦
              if rem'' + 2 ≤ (x :: rest).length then PMF.pure ((x :: rest).take (rem'' + 2))
              else (algGenerate m p φ hφ0 hφ1 g h (rem'' + 2 - (x :: rest).length)
                (ctx ++ (x :: rest))).map ((x :: rest) ++ ·)) =
              ((algBlockAux p φ hφ0 hφ1 g h r (ctx ++ [x])).bind fun rest ↦
                if rem'' + 1 ≤ rest.length then PMF.pure (rest.take (rem'' + 1))
                else (algGenerate m p φ hφ0 hφ1 g h (rem'' + 1 - rest.length)
                  ((ctx ++ [x]) ++ rest)).map (rest ++ ·)).map (x :: ·) := by
            rw [PMF.map_bind]; refine congrArg (PMF.bind _) (funext fun rest ↦ ?_)
            simp only [List.length_cons, List.take_succ_cons, List.append_assoc, List.cons_append,
              List.nil_append, show rem'' + 2 ≤ rest.length + 1 ↔ rem'' + 1 ≤ rest.length by omega,
              show rem'' + 2 - (rest.length + 1) = rem'' + 1 - rest.length by omega]
            split_ifs
            · simp [PMF.pure_map]
            · simp [PMF.map_comp, Function.comp_def]
          change (algBlockAux p φ hφ0 hφ1 g h r (ctx ++ [x])).bind (fun rest ↦
              if rem'' + 2 ≤ (x :: rest).length then PMF.pure ((x :: rest).take (rem'' + 2))
              else (algGenerate m p φ hφ0 hφ1 g h (rem'' + 2 - (x :: rest).length)
                (ctx ++ (x :: rest))).map ((x :: rest) ++ ·)) = cont x
          rw [hstep, hr_eq]
      have hreject : ((g ctx).map fun y ↦ [y]).bind (fun block ↦
          if rem' + 1 ≤ block.length then PMF.pure (block.take (rem' + 1))
          else (algGenerate m p φ hφ0 hφ1 g h (rem' + 1 - block.length) (ctx ++ block)).map
            (block ++ ·)) = (g ctx).bind cont := by
        rw [PMF.bind_map]; refine congrArg (PMF.bind (g ctx)) (funext fun y ↦ ?_)
        cases rem' with
        | zero => simp [cont, PMF.pure_map]
        | succ rem'' => simp [cont, ih (rem'' + 1) (by omega) (ctx ++ [y])]
      calc
        ((algBlockAux p φ hφ0 hφ1 g h (r + 1) ctx).bind fun block ↦
          if rem' + 1 ≤ block.length then PMF.pure (block.take (rem' + 1))
          else (algGenerate m p φ hφ0 hφ1 g h (rem' + 1 - block.length) (ctx ++ block)).map
            (block ++ ·))
            = (p ctx).bind fun x ↦
                (bernoulliPMF (φ ctx x) (hφ0 ctx x) (hφ1 ctx x)).bind fun acc ↦
                  if acc then cont x else (g ctx).bind cont := by
              rw [algBlockAux_succ, PMF.bind_bind]
              refine congrArg (PMF.bind (p ctx)) (funext fun x ↦ ?_)
              rw [PMF.bind_bind]; refine congrArg (PMF.bind _) (funext fun acc ↦ ?_)
              cases acc <;> [simpa using hreject; simpa using haccept x]
        _ = (specOneStep (p ctx) (φ ctx) (hφ0 ctx) (hφ1 ctx) (g ctx)).bind cont := by
              rw [specOneStep_def, PMF.bind_bind]
              refine congrArg (PMF.bind (p ctx)) (funext fun x ↦ ?_)
              rw [PMF.bind_bind]; refine congrArg (PMF.bind _) (funext fun acc ↦ ?_)
              cases acc <;> simp
        _ = (h ctx).bind cont := by rw [hmatch ctx]
        _ = autoregressiveLaw h (rem' + 1) ctx := rfl

/-- Exact autoregressive equivalence for any one-step target-matching choice of `(φ, g)`:
the repaired multi-token algorithm reproduces `autoregressiveLaw h K pfx` identically. -/
theorem repairedAlgGenerate_eq_autoregressiveLaw_of_specOneStep [Fintype V] (m K : ℕ)
    (p : List V → PMF V) (φ : List V → V → ℝ)
    (hφ0 : ∀ ctx x, 0 ≤ φ ctx x) (hφ1 : ∀ ctx x, φ ctx x ≤ 1)
    (g h : List V → PMF V)
    (hmatch : ∀ ctx, specOneStep (p ctx) (φ ctx) (hφ0 ctx) (hφ1 ctx) (g ctx) = h ctx)
    (pfx : List V) :
    repairedAlgGenerate m K p φ hφ0 hφ1 g h pfx = autoregressiveLaw h K pfx := by
  induction K using Nat.strong_induction_on generalizing pfx with
  | ind K ih =>
    cases K with
    | zero => simp
    | succ k =>
      rw [repairedAlgGenerate_succ, repairedAlgBlock_def]
      exact repairedAlgBlock_cont_eq m k p φ hφ0 hφ1 g h hmatch ih m (k + 1) (Nat.succ_pos k)
        le_rfl pfx

/-- Exact autoregressive equivalence for the repaired speculative sampling algorithm using
`specAcceptRate` and `specRecoverDist`. -/
theorem repairedAlgGenerate_eq_autoregressiveLaw [Fintype V] (m K : ℕ)
    (p h : List V → PMF V) (pfx : List V) :
    repairedAlgGenerate m K p (fun ctx ↦ specAcceptRate (p ctx) (h ctx))
      (fun ctx x ↦ specAcceptRate_nonneg (p ctx) (h ctx) x)
      (fun ctx x ↦ specAcceptRate_le_one (p ctx) (h ctx) x)
      (fun ctx ↦ specRecoverDist (p ctx) (h ctx)) h pfx =
      autoregressiveLaw h K pfx :=
  repairedAlgGenerate_eq_autoregressiveLaw_of_specOneStep m K p
    (fun ctx ↦ specAcceptRate (p ctx) (h ctx))
    (fun ctx x ↦ specAcceptRate_nonneg (p ctx) (h ctx) x)
    (fun ctx x ↦ specAcceptRate_le_one (p ctx) (h ctx) x)
    (fun ctx ↦ specRecoverDist (p ctx) (h ctx)) h
    (fun ctx ↦ specOneStep_eq_target (p ctx) (h ctx)) pfx

end MultiToken

section Counterexample

/-- Draft distribution `(1/2, 1/2)` on `Fin 2` for the multi-token counterexample. -/
noncomputable def cexDraftPMF : PMF (Fin 2) :=
  (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF

/-- Target distribution `(9/10, 1/10)` on `Fin 2` for the multi-token counterexample. -/
noncomputable def cexTargetPMF : PMF (Fin 2) :=
  (ProbabilityTheory.isProbDist_binaryPrior (p := 9 / 10) (by norm_num) (by norm_num)).toPMF

@[simp] private lemma cexDraftPMF_zero : cexDraftPMF 0 = ENNReal.ofReal (1 / 2) := by
  simp [cexDraftPMF]
@[simp] private lemma cexDraftPMF_one : cexDraftPMF 1 = ENNReal.ofReal (1 / 2) := by
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [cexDraftPMF, ProbabilityTheory.IsProbDist.toPMF_apply, ProbabilityTheory.binaryPrior_one,
    hhalf]
@[simp] private lemma cexDraftPMF_toReal (x : Fin 2) : (cexDraftPMF x).toReal = 1 / 2 := by
  fin_cases x <;> norm_num
private lemma cexTargetPMF_zero : cexTargetPMF 0 = ENNReal.ofReal (9 / 10) := by
  simp only [cexTargetPMF, ProbabilityTheory.IsProbDist.toPMF_apply,
    ProbabilityTheory.binaryPrior_zero]
private lemma cexTargetPMF_one : cexTargetPMF 1 = ENNReal.ofReal (1 / 10) := by
  simp only [cexTargetPMF, ProbabilityTheory.IsProbDist.toPMF_apply,
    ProbabilityTheory.binaryPrior_one]; norm_num
@[simp] private lemma cexTargetPMF_toReal_zero : (cexTargetPMF 0).toReal = 9 / 10 := by
  rw [cexTargetPMF_zero, ENNReal.toReal_ofReal (by norm_num)]
@[simp] private lemma cexTargetPMF_toReal_one : (cexTargetPMF 1).toReal = 1 / 10 := by
  rw [cexTargetPMF_one, ENNReal.toReal_ofReal (by norm_num)]
private lemma cexDraftPMF_ne_cexTargetPMF : cexDraftPMF ≠ cexTargetPMF := by
  intro heq; have h0 := congrArg (fun q : PMF (Fin 2) ↦ (q 0).toReal) heq; norm_num at h0
@[simp] private lemma specAcceptRate_cex_zero : specAcceptRate cexDraftPMF cexTargetPMF 0 = 1 := by
  rw [specAcceptRate_apply_of_pos cexDraftPMF cexTargetPMF (by simp), cexDraftPMF_toReal,
    cexTargetPMF_toReal_zero]; norm_num
@[simp] private lemma specAcceptRate_cex_one :
    specAcceptRate cexDraftPMF cexTargetPMF 1 = 1 / 5 := by
  rw [specAcceptRate_apply_of_pos cexDraftPMF cexTargetPMF (by simp), cexDraftPMF_toReal,
    cexTargetPMF_toReal_one]; norm_num
@[simp] private lemma specRecoverDist_cex :
    specRecoverDist cexDraftPMF cexTargetPMF = PMF.pure 0 := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ x) ((PMF.pure 0).apply_ne_top x)).mp
  rw [specRecoverDist_apply_of_ne cexDraftPMF_ne_cexTargetPMF x, expectedRejectRate_def,
    Fin.sum_univ_two]
  fin_cases x <;> norm_num

private lemma literalAlgBlock_cex_one_bind {α : Type*} (pfx : List (Fin 2))
    (k : List (Fin 2) → PMF α) :
    (literalAlgBlock 1 (fun _ ↦ cexDraftPMF)
      (fun _ x ↦ specAcceptRate cexDraftPMF cexTargetPMF x)
      (fun _ x ↦ specAcceptRate_nonneg cexDraftPMF cexTargetPMF x)
      (fun _ x ↦ specAcceptRate_le_one cexDraftPMF cexTargetPMF x)
      (fun _ ↦ specRecoverDist cexDraftPMF cexTargetPMF) pfx).bind k =
      cexDraftPMF.bind fun x ↦
        (bernoulliPMF (specAcceptRate cexDraftPMF cexTargetPMF x)
          (specAcceptRate_nonneg cexDraftPMF cexTargetPMF x)
          (specAcceptRate_le_one cexDraftPMF cexTargetPMF x)).bind fun acc ↦
          if acc then k [x, 0] else k [0] := by
  rw [literalAlgBlock_def, algBlockAux_succ, PMF.bind_bind]
  refine congrArg (PMF.bind cexDraftPMF) (funext fun x ↦ ?_)
  rw [PMF.bind_bind]; refine congrArg (PMF.bind _) (funext fun acc ↦ ?_)
  cases acc <;> simp [algBlockAux_zero, specRecoverDist_cex, PMF.pure_map]

private lemma literalAlgGenerate_cex_one (pfx : List (Fin 2)) :
    ((literalAlgGenerate 1 1 (fun _ ↦ cexDraftPMF)
      (fun _ x ↦ specAcceptRate cexDraftPMF cexTargetPMF x)
      (fun _ x ↦ specAcceptRate_nonneg cexDraftPMF cexTargetPMF x)
      (fun _ x ↦ specAcceptRate_le_one cexDraftPMF cexTargetPMF x)
      (fun _ ↦ specRecoverDist cexDraftPMF cexTargetPMF) pfx).map
        (fun xs ↦ xs[0]?)) (some 0) = (9 / 10 : ℝ≥0∞) := by
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by finiteness)).mp
  rw [literalAlgGenerate_succ, PMF.map_bind, literalAlgBlock_cex_one_bind]
  have hbr : ∀ (l : List (Fin 2)) (q : PMF (List (Fin 2))), 1 ≤ l.length →
      ((if 1 ≤ l.length then PMF.pure (l.take 1) else q).map (fun xs ↦ xs[0]?)) =
        PMF.pure l[0]? := fun l q hl ↦ by
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl h), PMF.pure_map]
    cases l with
    | nil => simp at hl
    | cons a t => simp
  simp only [hbr [_, 0] _ (by simp), hbr [0] _ (by simp), List.getElem?_cons_zero,
    PMF.bind_apply, tsum_fintype, Fin.sum_univ_two, Fintype.sum_bool, specAcceptRate_cex_zero,
    PMF.pure_apply, Bool.false_eq_true, ↓reduceIte, specAcceptRate_cex_one, bernoulliPMF_true,
    bernoulliPMF_false, cexDraftPMF_zero, cexDraftPMF_one, Fin.isValue, Option.some.injEq,
    zero_ne_one]
  norm_num
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Marginal evaluation at index `1` for `literalAlgGenerate` vs `autoregressiveLaw` on the
`Fin 2` counterexample with `m = 1`, `K = 2`. -/
theorem literalAlgGenerate_counterexample_marginal :
    ((literalAlgGenerate 1 2 (fun _ ↦ cexDraftPMF)
      (fun _ x ↦ specAcceptRate cexDraftPMF cexTargetPMF x)
      (fun _ x ↦ specAcceptRate_nonneg cexDraftPMF cexTargetPMF x)
      (fun _ x ↦ specAcceptRate_le_one cexDraftPMF cexTargetPMF x)
      (fun _ ↦ specRecoverDist cexDraftPMF cexTargetPMF) []).map
        (fun xs ↦ xs[1]?)) (some 0) = (24 / 25 : ℝ≥0∞) ∧
    ((autoregressiveLaw (fun _ ↦ cexTargetPMF) 2 []).map
      (fun xs ↦ xs[1]?)) (some 0) = (9 / 10 : ℝ≥0∞) := by
  have h910 : ((9 / 10 : ℝ≥0∞)).toReal = 9 / 10 := by rw [ENNReal.toReal_div]; norm_num
  have h2425 : ((24 / 25 : ℝ≥0∞)).toReal = 24 / 25 := by rw [ENNReal.toReal_div]; norm_num
  constructor
  · apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by finiteness)).mp
    rw [literalAlgGenerate_succ, PMF.map_bind, literalAlgBlock_cex_one_bind]
    rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    simp only [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, specAcceptRate_cex_zero,
      bernoulliPMF_one, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero,
      specAcceptRate_cex_one, bernoulliPMF_true, bernoulliPMF_false, cexDraftPMF_zero,
      cexDraftPMF_one, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.le_refl,
      Nat.not_ofNat_le_one, Nat.add_one_sub_one, List.nil_append, List.cons_append,
      List.take_succ_cons, List.take_zero, PMF.pure_map, List.getElem?_cons_succ,
      List.getElem?_cons_zero, mul_one, PMF.map_comp, Function.comp_def, literalAlgGenerate_cex_one]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), h910, h2425]
    norm_num
  · apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by finiteness)).mp
    rw [autoregressiveLaw_succ, PMF.map_bind, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    simp only [autoregressiveLaw_succ, autoregressiveLaw_zero, PMF.map_bind, PMF.pure_map,
      PMF.bind_apply, tsum_fintype, Fin.sum_univ_two, List.getElem?_cons_succ,
      List.getElem?_cons_zero, PMF.pure_apply, cexTargetPMF_zero, cexTargetPMF_one,
      Fin.isValue, Option.some.injEq, zero_ne_one, ↓reduceIte, mul_zero, add_zero, mul_one]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), h910]
    norm_num

/-- Disproof of exact target matching for `literalAlgGenerate`: on `Fin 2` with `m = 1`, `K = 2`,
`literalAlgGenerate` differs from `autoregressiveLaw`. -/
theorem literalAlgGenerate_counterexample :
    literalAlgGenerate 1 2 (fun _ ↦ cexDraftPMF)
      (fun _ x ↦ specAcceptRate cexDraftPMF cexTargetPMF x)
      (fun _ x ↦ specAcceptRate_nonneg cexDraftPMF cexTargetPMF x)
      (fun _ x ↦ specAcceptRate_le_one cexDraftPMF cexTargetPMF x)
      (fun _ ↦ specRecoverDist cexDraftPMF cexTargetPMF) [] ≠
      autoregressiveLaw (fun _ ↦ cexTargetPMF) 2 [] := by
  intro heq
  obtain ⟨hlit, hauto⟩ := literalAlgGenerate_counterexample_marginal
  have hpt := congrArg (fun q : PMF (List (Fin 2)) ↦ (q.map fun xs ↦ xs[1]?) (some 0)) heq
  rw [hlit, hauto] at hpt
  have hptR := congrArg ENNReal.toReal hpt
  rw [ENNReal.toReal_div, ENNReal.toReal_div] at hptR
  norm_num at hptR

end Counterexample

end Papers.arxiv_2604_04987
