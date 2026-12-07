module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Haozhi Huang, Wei
   Liu, "Quantized Adam with Error Feedback", arXiv:2004.14180 (v2),
   https://arxiv.org/abs/2004.14180. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Absolute
public import PaperLib.Statistics.Estimation.AdamSchedule.Basic

/-!
# Quantization Operators, Adam Parameter Schedules, and Convergence Constants

Core definitions for "Quantized Adam with Error Feedback" (`arXiv:2004.14180v2`):
finite-dictionary scaling quantizers, contractive gradient quantizers (Assumption 2), additive
weight quantizers (Assumption 3), the coordinatewise ternary quantizer, the hyperparameter
schedule (Assumption 4), unified decaying/constant step schedules, and all convergence constants
(`C_1`, `C_2`, `C_3`, `C`, `C'`, `C_5`, `C_6`, `C_7`, `C_8`, `C_9`, `C_{10}`, and constant-step
variants `C_5'`, `C_7'`, `C_8'`, `C_{10}'`).

Paper-independent quantization operators, absolute compression operators, ternary quantization,
and Adam hyperparameter/step schedule foundations are imported from
`PaperLib.Optimization.Compression.Absolute` and `PaperLib.Statistics.Estimation.AdamSchedule.Basic`
and re-exported transparently in `namespace Papers.arxiv_2004_14180` below; all paper-specific
convergence constants are defined here.

## Main declarations

- `Papers.arxiv_2004_14180.IsQuantizer`: finite-dictionary scaling quantizer `Q(x) = α(x) • β(x)`
  (alias for `Statistics.IsQuantizer`).
- `Papers.arxiv_2004_14180.IsContractiveQuantizer`: linear contraction
  `‖x - Q x‖ ≤ (1 - δ) * ‖x‖` with `0 < δ` (Assumption 2), bridged to
  `Optimization.IsDetContractiveCompressor` (alias for `Statistics.IsContractiveQuantizer`).
- `Papers.arxiv_2004_14180.IsAdditiveQuantizer`: additive weight quantization `0 ≤ δ` and
  `‖x - Q x‖ ≤ δ` (Assumption 3), aliasing `Optimization.IsDetAbsoluteCompressor`.
- `Papers.arxiv_2004_14180.ternaryQuantizer`: ternary `{-1, 0, 1}` coordinatewise quantizer,
  proved measurable, `IsQuantizer`, and `IsContractiveQuantizer`
  (alias for `Statistics.ternaryQuantizer`).
- `Papers.arxiv_2004_14180.AdamSchedule`: hyperparameter configuration with `γ = β ^ 2 / θ'`,
  cutoff `N`, and `C_1` (alias for `Statistics.AdamSchedule`).
- `Papers.arxiv_2004_14180.StepSchedule`: unified interface instantiated by both the decaying
  schedule `(α / √t, 1 - θ / t)` and the constant-horizon schedule `(α / √T, 1 - θ / T)`
  (alias for `Statistics.StepSchedule`).
- `Papers.arxiv_2004_14180.constC2`, `constC3`, `constC`, `constCPrime`, `constC5`, `constC6`,
  `constC7`, `constC8`, `constC9`, `constC10`, `constC5Prime`, `constC7Prime`, `constC8Prime`,
  `constC10Prime`: exact convergence-rate constants from `sample-acmsmall.tex`.

## Source correspondence

- `sample-acmsmall.tex` (arXiv:2004.14180v2) Assumptions 2–4 (`L291-299`, `L350-355`),
  Theorems 3.1–3.3 (`L363-373`, `L398-409`, `L485-497`), Corollaries 3.1.1, 3.2.1, and 3.3.1
  (`L377-388`, `L413-428`, `L501-517`, `L935-957`, `L1077-1096`, `L1268-1286`), and Lemmas 4.6,
  4.8, and 4.12 (`L660-673`, `L985-997`, `L1166-1173`).

## Formalization notes

- Assumption 4 (`sample-acmsmall.tex:354`) prints `γ = β / θ'` alongside `β^2 < θ' < 1`;
  `AdamSchedule.gamma` uses `γ = β^2 / θ'` matching the proof of Lemma 4.2
  (`sample-acmsmall.tex:586`).
- Theorem 3.3 (`sample-acmsmall.tex:496`) states `C_{10}` with factor `4` whereas its proof
  (`sample-acmsmall.tex:1261`) derives `8`; `constC10` uses the sharper main-text factor `4`
  (`constC10Prime` also uses `4`, matching Corollary 3.3.1 at `sample-acmsmall.tex:516, 1283`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2004_14180

/-! ### Quantization Operators (Assumptions 2–3) -/

/-- Finite-dictionary scaling quantizer: there exist a finite dictionary `M : Set E`, scaling
function `α : E → ℝ`, and selector `β : E → E` with `Set.range β ⊆ M` such that
`Q x = α x • β x` for all `x`. -/
abbrev IsQuantizer {E : Type*} [SMul ℝ E] (Q : E → E) : Prop :=
  Statistics.IsQuantizer Q

theorem isQuantizer_def {E : Type*} [SMul ℝ E] (Q : E → E) :
    IsQuantizer Q =
      (∃ (M : Set E) (α : E → ℝ) (β : E → E),
        M.Finite ∧ Set.range β ⊆ M ∧ ∀ x, Q x = α x • β x) :=
  Statistics.isQuantizer_def Q

/-- The constant zero map `fun _ : E ↦ 0` on any real normed space is a quantizer. -/
theorem isQuantizer_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsQuantizer (fun _ : E ↦ (0 : E)) :=
  Statistics.isQuantizer_zero

/-- Linearly contractive gradient quantizer (Assumption 2, `sample-acmsmall.tex:291-295`):
`0 < δ` and `‖x - Q x‖ ≤ (1 - δ) * ‖x‖` for all `x`. -/
abbrev IsContractiveQuantizer {E : Type*} [SeminormedAddCommGroup E] (Q : E → E) (δ : ℝ) : Prop :=
  Statistics.IsContractiveQuantizer Q δ

theorem isContractiveQuantizer_def {E : Type*} [SeminormedAddCommGroup E] (Q : E → E) (δ : ℝ) :
    IsContractiveQuantizer Q δ = (0 < δ ∧ ∀ x, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖) :=
  Statistics.isContractiveQuantizer_def Q δ

theorem isContractiveQuantizer_iff {E : Type*} [SeminormedAddCommGroup E] {Q : E → E} {δ : ℝ} :
    IsContractiveQuantizer Q δ ↔ 0 < δ ∧ ∀ x, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖ :=
  Statistics.isContractiveQuantizer_iff

namespace IsContractiveQuantizer

/-- Strict positivity of contraction parameter `δ`. -/
theorem pos {E : Type*} [SeminormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) : 0 < δ :=
  Statistics.IsContractiveQuantizer.pos h

/-- Pointwise contraction bound `‖x - Q x‖ ≤ (1 - δ) * ‖x‖`. -/
theorem apply {E : Type*} [SeminormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) (x : E) : ‖x - Q x‖ ≤ (1 - δ) * ‖x‖ :=
  Statistics.IsContractiveQuantizer.apply h x

/-- On any nontrivial space with a nonzero vector, `δ ≤ 1`. -/
theorem le_one {E : Type*} [NormedAddCommGroup E] [Nontrivial E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) : δ ≤ 1 :=
  Statistics.IsContractiveQuantizer.le_one h

/-- Bound on the quantized output norm: `‖Q x‖ ≤ (2 - δ) * ‖x‖` when `δ ≤ 1`. -/
theorem norm_apply_le {E : Type*} [SeminormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) (x : E) : ‖Q x‖ ≤ (2 - δ) * ‖x‖ :=
  Statistics.IsContractiveQuantizer.norm_apply_le h x

/-- Bridge from linear contractive quantizers to `Optimization.IsDetContractiveCompressor`. -/
theorem to_isDetContractiveCompressor {E : Type*} [NormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsContractiveQuantizer Q δ) :
    Optimization.IsDetContractiveCompressor Q (1 - (1 - δ) ^ 2) :=
  Statistics.IsContractiveQuantizer.to_isDetContractiveCompressor h

end IsContractiveQuantizer

/-- The identity map is a `1`-contractive quantizer. -/
theorem isContractiveQuantizer_id {E : Type*} [SeminormedAddCommGroup E] :
    IsContractiveQuantizer (id : E → E) 1 :=
  Statistics.isContractiveQuantizer_id

/-- Additive weight quantizer (Assumption 3, `sample-acmsmall.tex:296-299`): `0 ≤ δ` and
`‖Q x - x‖ ^ 2 ≤ δ ^ 2` (equivalently `‖x - Q x‖ ≤ δ`) for all `x`, directly aliasing
`Optimization.IsDetAbsoluteCompressor`. -/
abbrev IsAdditiveQuantizer {E : Type*} [NormedAddCommGroup E] (Q : E → E) (δ : ℝ) : Prop :=
  Optimization.IsDetAbsoluteCompressor Q δ

theorem isAdditiveQuantizer_def {E : Type*} [NormedAddCommGroup E] (Q : E → E) (δ : ℝ) :
    IsAdditiveQuantizer Q δ = (0 ≤ δ ∧ ∀ x, ‖Q x - x‖ ^ 2 ≤ δ ^ 2) :=
  Optimization.isDetAbsoluteCompressor_def Q δ

/-- Equivalence between `IsAdditiveQuantizer` (i.e. `Optimization.IsDetAbsoluteCompressor`) and
the linear additive error bound `0 ≤ δ ∧ ∀ x, ‖x - Q x‖ ≤ δ` of Assumption 3. -/
theorem isAdditiveQuantizer_iff {E : Type*} [NormedAddCommGroup E] {Q : E → E} {δ : ℝ} :
    IsAdditiveQuantizer Q δ ↔ 0 ≤ δ ∧ ∀ x, ‖x - Q x‖ ≤ δ := by
  constructor
  · intro h
    refine ⟨h.nonneg, fun x ↦ ?_⟩
    have hsq : ‖x - Q x‖ ^ 2 ≤ δ ^ 2 := by
      rw [norm_sub_rev]
      exact h.apply x
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq h.nonneg] at hsqrt
  · rintro ⟨hδ, happly⟩
    refine ⟨hδ, fun x ↦ ?_⟩
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) (happly x) 2

namespace IsAdditiveQuantizer

/-- Nonnegativity of the additive error bound `δ`. -/
theorem nonneg {E : Type*} [NormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsAdditiveQuantizer Q δ) : 0 ≤ δ :=
  Optimization.IsDetAbsoluteCompressor.nonneg h

/-- Pointwise additive error bound `‖x - Q x‖ ≤ δ`. -/
theorem norm_sub_le {E : Type*} [NormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsAdditiveQuantizer Q δ) (x : E) : ‖x - Q x‖ ≤ δ :=
  (isAdditiveQuantizer_iff.mp h).2 x

/-- Output norm bound `‖Q x‖ ≤ ‖x‖ + δ`. -/
theorem norm_apply_le {E : Type*} [NormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (h : IsAdditiveQuantizer Q δ) (x : E) : ‖Q x‖ ≤ ‖x‖ + δ := by
  have htri : ‖Q x‖ ≤ ‖x‖ + ‖x - Q x‖ := by
    calc ‖Q x‖ = ‖x - (x - Q x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖x - Q x‖ := _root_.norm_sub_le _ _
  linarith [h.norm_sub_le x]

end IsAdditiveQuantizer

/-- Construct `IsAdditiveQuantizer` from `0 ≤ δ` and `∀ x, ‖x - Q x‖ ≤ δ`. -/
theorem isAdditiveQuantizer_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] {Q : E → E} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ x, ‖x - Q x‖ ≤ δ) : IsAdditiveQuantizer Q δ :=
  isAdditiveQuantizer_iff.mpr ⟨hδ, h⟩

/-- The identity map is a `0`-additive weight quantizer. -/
theorem isAdditiveQuantizer_id {E : Type*} [NormedAddCommGroup E] :
    IsAdditiveQuantizer (id : E → E) 0 :=
  Optimization.isDetAbsoluteCompressor_id

/-! ### Coordinatewise Ternary Gradient Quantizer -/

/-- Coordinate `ℓ^∞` norm on `EuclideanSpace ℝ (Fin d)`. -/
abbrev coordInfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Statistics.coordInfNorm x

theorem coordInfNorm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    coordInfNorm x = Finset.univ.fold max 0 (fun i : Fin d ↦ |x i|) :=
  Statistics.coordInfNorm_def x

theorem coordInfNorm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ coordInfNorm x :=
  Statistics.coordInfNorm_nonneg x

theorem abs_apply_le_coordInfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ coordInfNorm x :=
  Statistics.abs_apply_le_coordInfNorm x i

theorem exists_abs_eq_coordInfNorm {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin d, |x i| = coordInfNorm x :=
  Statistics.exists_abs_eq_coordInfNorm x

theorem coordInfNorm_sq_ge_norm_sq_div {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 / (d : ℝ) ≤ (coordInfNorm x) ^ 2 :=
  Statistics.coordInfNorm_sq_ge_norm_sq_div x

theorem measurable_coordInfNorm {d : ℕ} :
    Measurable (coordInfNorm (d := d)) :=
  Statistics.measurable_coordInfNorm

/-- Coordinatewise ternary sign selector `β(x) ∈ {-1, 0, 1}^d` with middle interval
`-‖x‖_∞ / 2 ≤ x_i ≤ ‖x‖_∞ / 2`. -/
abbrev ternarySign {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Statistics.ternarySign x

theorem ternarySign_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ternarySign x i =
      if coordInfNorm x / 2 < x i then 1
      else if x i < -(coordInfNorm x / 2) then -1
      else 0 :=
  Statistics.ternarySign_apply x i

/-- Coordinatewise ternary quantization operator `Q(x) = ‖x‖_∞ • β(x)`. -/
abbrev ternaryQuantizer {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Statistics.ternaryQuantizer x

theorem ternaryQuantizer_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ternaryQuantizer x = coordInfNorm x • ternarySign x :=
  Statistics.ternaryQuantizer_def x

theorem ternaryQuantizer_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ternaryQuantizer x i =
      if coordInfNorm x / 2 < x i then coordInfNorm x
      else if x i < -(coordInfNorm x / 2) then -coordInfNorm x
      else 0 :=
  Statistics.ternaryQuantizer_apply x i

theorem isQuantizer_ternaryQuantizer {d : ℕ} :
    IsQuantizer (ternaryQuantizer (d := d)) :=
  Statistics.isQuantizer_ternaryQuantizer

theorem measurable_ternaryQuantizer {d : ℕ} :
    Measurable (ternaryQuantizer (d := d)) :=
  Statistics.measurable_ternaryQuantizer

/-- On `EuclideanSpace ℝ (Fin d)` with `d ≥ 1`, `ternaryQuantizer` satisfies Assumption 2
with contraction constant `δ = 1 - √(1 - 1 / d) > 0`. -/
theorem isContractiveQuantizer_ternaryQuantizer {d : ℕ} [NeZero d] :
    IsContractiveQuantizer (ternaryQuantizer (d := d)) (1 - Real.sqrt (1 - (1 : ℝ) / d)) :=
  Statistics.isContractiveQuantizer_ternaryQuantizer

/-! ### Hyperparameter Schedule (Assumption 4) & Unified Step Schedule (Corollaries 3.1.1–3.3.1) -/

/-- Hyperparameter bundle for Quantized Adam (Assumption 4, `sample-acmsmall.tex:350-355`),
with `γ = β ^ 2 / θ'` matching the proof of Lemma 4.2 (`sample-acmsmall.tex:586`) and
`0 < θ < 1` so `θ_1 = 1 - θ > 0`. -/
abbrev AdamSchedule : Type :=
  Statistics.AdamSchedule

/-- Unified schedule abstraction capturing both decaying step sizes `(α/√t, 1 - θ/t)`
(Assumption 4) and constant-horizon step sizes `(α/√T, 1 - θ/T)` (Corollaries 3.1.1, 3.2.1,
and 3.3.1). -/
abbrev StepSchedule (cfg : AdamSchedule) : Type :=
  Statistics.StepSchedule cfg

namespace AdamSchedule

/-- Decaying learning rate `α_t = α / √t`. -/
abbrev alphaAt (cfg : AdamSchedule) (t : ℕ) : ℝ :=
  Statistics.AdamSchedule.alphaAt cfg t

theorem alphaAt_def (cfg : AdamSchedule) (t : ℕ) :
    cfg.alphaAt t = cfg.α / Real.sqrt t :=
  Statistics.AdamSchedule.alphaAt_def cfg t

theorem one_sub_thetaAt (cfg : AdamSchedule) (t : ℕ) :
    1 - cfg.thetaAt t = cfg.θ / t :=
  Statistics.AdamSchedule.one_sub_thetaAt cfg t

/-- Ratio `γ = β ^ 2 / θ' ∈ [0, 1)`. -/
abbrev gamma (cfg : AdamSchedule) : ℝ :=
  Statistics.AdamSchedule.gamma cfg

theorem gamma_def (cfg : AdamSchedule) : cfg.gamma = cfg.β ^ 2 / cfg.θ' :=
  Statistics.AdamSchedule.gamma_def cfg

theorem gamma_lt_one (cfg : AdamSchedule) : cfg.gamma < 1 :=
  Statistics.AdamSchedule.gamma_lt_one cfg

/-- Standard decaying schedule (Assumption 4) for `α_t = α / √t`, `θ_t = 1 - θ / t`,
`β_t ∈ [0, β]`. -/
abbrev decaySchedule (cfg : AdamSchedule) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) : StepSchedule cfg :=
  Statistics.AdamSchedule.decaySchedule cfg β_seq hβ0 hβ1

/-- Constant-horizon schedule (Corollaries 3.1.1, 3.2.1, and 3.3.1) with `α_t = α / √T` and
`θ_t = 1 - θ / T`, assuming `T ≥ 1` and `θ' ≤ 1 - θ / T`. -/
abbrev constSchedule (cfg : AdamSchedule) (T : ℕ) (hT1 : 1 ≤ T) (hTθ : cfg.θ' ≤ 1 - cfg.θ / T)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β) :
    StepSchedule cfg :=
  Statistics.AdamSchedule.constSchedule cfg T hT1 hTθ β_seq hβ0 hβ1

end AdamSchedule

/-! ### Convergence Constants (Theorems 3.1–3.3, Lemmas 4.6, 4.8, 4.12, Corollaries 3.1.1–3.3.1) -/

/-- Auxiliary constant `C_2` from Lemma 4.6 and Lemma 4.8 (`sample-acmsmall.tex:669, 846, 994`). -/
def constC2 (cfg : AdamSchedule) (d : ℕ) (G : ℝ) : ℝ :=
  (5 * cfg.α * G ^ 3 * (1 - cfg.β)) / (2 * cfg.ε * Real.sqrt cfg.θ) *
      (cfg.β / ((1 - cfg.β) * Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) + 1) ^ 2 +
    (5 * cfg.α * G ^ 3) / (2 * cfg.ε * Real.sqrt cfg.θ) +
    (5 * cfg.β ^ 2 * cfg.α * (d : ℝ) * Real.sqrt cfg.ε) /
      (2 * Real.sqrt cfg.θ * (1 - cfg.β) * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma)) +
    (5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * G ^ 2 * cfg.β ^ 2) /
      (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * cfg.ε) +
    (5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2 * (d : ℝ)) /
      (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))

theorem constC2_def (cfg : AdamSchedule) (d : ℕ) (G : ℝ) :
    constC2 cfg d G =
      (5 * cfg.α * G ^ 3 * (1 - cfg.β)) / (2 * cfg.ε * Real.sqrt cfg.θ) *
          (cfg.β /
            ((1 - cfg.β) * Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) + 1) ^ 2 +
        (5 * cfg.α * G ^ 3) / (2 * cfg.ε * Real.sqrt cfg.θ) +
        (5 * cfg.β ^ 2 * cfg.α * (d : ℝ) * Real.sqrt cfg.ε) /
          (2 * Real.sqrt cfg.θ * (1 - cfg.β) * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma)) +
        (5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * G ^ 2 * cfg.β ^ 2) /
          (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 *
            (1 - cfg.gamma) * cfg.ε) +
        (5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2 * (d : ℝ)) /
          (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 *
            (1 - cfg.gamma)) := rfl

theorem constC2_nonneg (cfg : AdamSchedule) (d : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    0 ≤ constC2 cfg d G := by
  rw [constC2_def]
  have hα : 0 < cfg.α := cfg.α_pos
  have hβ : 0 ≤ cfg.β := cfg.β_nonneg
  have hε : 0 < cfg.ε := cfg.ε_pos
  have hθ : 0 < cfg.θ := cfg.θ_pos
  have h1mb : 0 < 1 - cfg.β := sub_pos.mpr cfg.β_lt_one
  have h1mg : 0 < 1 - cfg.gamma := cfg.one_sub_gamma_pos
  have hθ1 : 0 < cfg.thetaOne := cfg.thetaOne_pos
  have hc1 : 0 < cfg.constC1 := cfg.constC1_pos
  have hsqrtθ : 0 < Real.sqrt cfg.θ := Real.sqrt_pos.mpr cfg.θ_pos
  positivity

/-- Constant `C_3` in Theorem 3.1 (`sample-acmsmall.tex:372`). -/
def constC3 (cfg : AdamSchedule) (d : ℕ) (L G δg : ℝ) : ℝ :=
  1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
    (L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ)

theorem constC3_def (cfg : AdamSchedule) (d : ℕ) (L G δg : ℝ) :
    constC3 cfg d L G δg =
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        (L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ) := rfl

/-- Constant `C` in Theorem 3.1 (`sample-acmsmall.tex:371`). -/
def constC (cfg : AdamSchedule) (d : ℕ) (G fInit fStar : ℝ) : ℝ :=
  2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α) * (fInit - fStar)

theorem constC_def (cfg : AdamSchedule) (d : ℕ) (G fInit fStar : ℝ) :
    constC cfg d G fInit fStar =
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α) * (fInit - fStar) := rfl

/-- Constant `C'` in Theorem 3.1 (`sample-acmsmall.tex:372`). -/
def constCPrime (cfg : AdamSchedule) (d : ℕ) (L G δg : ℝ) : ℝ :=
  2 * Real.sqrt (G ^ 2 + cfg.ε * d) * constC3 cfg d L G δg / ((1 - cfg.β) * cfg.α)

theorem constCPrime_def (cfg : AdamSchedule) (d : ℕ) (L G δg : ℝ) :
    constCPrime cfg d L G δg =
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) * constC3 cfg d L G δg / ((1 - cfg.β) * cfg.α) := rfl

/-- Constant `C_5` in Theorem 3.2 (`sample-acmsmall.tex:406`). -/
def constC5 (cfg : AdamSchedule) (d : ℕ) (G fInit fStar : ℝ) : ℝ :=
  constC cfg d G fInit fStar

theorem constC5_def (cfg : AdamSchedule) (d : ℕ) (G fInit fStar : ℝ) :
    constC5 cfg d G fInit fStar =
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α) * (fInit - fStar) := rfl

/-- Constant `C_6` in Theorem 3.2 (`sample-acmsmall.tex:407`). -/
def constC6 (cfg : AdamSchedule) (d : ℕ) (L G : ℝ) : ℝ :=
  2 * Real.sqrt (G ^ 2 + cfg.ε * d) /
      ((1 - cfg.β) * cfg.α * Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
    (L * G ^ 2 * cfg.α ^ 2 / cfg.ε + constC2 cfg d G * cfg.θ)

theorem constC6_def (cfg : AdamSchedule) (d : ℕ) (L G : ℝ) :
    constC6 cfg d L G =
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) /
          ((1 - cfg.β) * cfg.α * Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        (L * G ^ 2 * cfg.α ^ 2 / cfg.ε + constC2 cfg d G * cfg.θ) := rfl

/-- Constant `C_7` in Theorem 3.2 (`sample-acmsmall.tex:408, 1069`). -/
def constC7 (cfg : AdamSchedule) (d : ℕ) (L G δx : ℝ) : ℝ :=
  8 * δx * Real.sqrt (G ^ 2 + cfg.ε * d) * L * G /
    ((1 - cfg.β) * Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma))

theorem constC7_def (cfg : AdamSchedule) (d : ℕ) (L G δx : ℝ) :
    constC7 cfg d L G δx =
      8 * δx * Real.sqrt (G ^ 2 + cfg.ε * d) * L * G /
        ((1 - cfg.β) * Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma)) := rfl

/-- Constant `C_5'` in Corollary 3.2.1 (`sample-acmsmall.tex:1093`). -/
def constC5Prime (cfg : AdamSchedule) (d : ℕ) (L G fInit fStar : ℝ) : ℝ :=
  2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α) *
    (fInit - fStar +
      L * G ^ 2 * cfg.α ^ 2 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * cfg.ε) +
      constC2 cfg d G * cfg.θ / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)))

theorem constC5Prime_def (cfg : AdamSchedule) (d : ℕ) (L G fInit fStar : ℝ) :
    constC5Prime cfg d L G fInit fStar =
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α) *
        (fInit - fStar +
          L * G ^ 2 * cfg.α ^ 2 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * cfg.ε) +
          constC2 cfg d G * cfg.θ / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma))) := rfl

/-- Constant `C_7'` in Corollary 3.2.1 (`sample-acmsmall.tex:427, 1093`). -/
def constC7Prime (cfg : AdamSchedule) (d : ℕ) (L G δx : ℝ) : ℝ :=
  4 * δx * Real.sqrt (G ^ 2 + cfg.ε * d) * L * G /
    ((1 - cfg.β) * Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma))

theorem constC7Prime_def (cfg : AdamSchedule) (d : ℕ) (L G δx : ℝ) :
    constC7Prime cfg d L G δx =
      4 * δx * Real.sqrt (G ^ 2 + cfg.ε * d) * L * G /
        ((1 - cfg.β) * Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma)) := rfl

/-- Constant `C_8` in Theorem 3.3 (`sample-acmsmall.tex:494`). -/
def constC8 (cfg : AdamSchedule) (d : ℕ) (G fInit fStar : ℝ) : ℝ :=
  constC cfg d G fInit fStar

theorem constC8_def (cfg : AdamSchedule) (d : ℕ) (G fInit fStar : ℝ) :
    constC8 cfg d G fInit fStar =
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α) * (fInit - fStar) := rfl

/-- Constant `C_9` in Theorem 3.3 (`sample-acmsmall.tex:495`). -/
def constC9 (cfg : AdamSchedule) (d : ℕ) (L G δg : ℝ) : ℝ :=
  constCPrime cfg d L G δg

theorem constC9_def (cfg : AdamSchedule) (d : ℕ) (L G δg : ℝ) :
    constC9 cfg d L G δg =
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) * constC3 cfg d L G δg / ((1 - cfg.β) * cfg.α) := rfl

/-- Constant `C_{10}` in Theorem 3.3 (`sample-acmsmall.tex:496`, factor `4`). -/
def constC10 (cfg : AdamSchedule) (d : ℕ) (L G δx : ℝ) : ℝ :=
  4 * Real.sqrt (G ^ 2 + cfg.ε * d) * δx * L * G /
    (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * Real.sqrt cfg.ε * (1 - cfg.β))

theorem constC10_def (cfg : AdamSchedule) (d : ℕ) (L G δx : ℝ) :
    constC10 cfg d L G δx =
      4 * Real.sqrt (G ^ 2 + cfg.ε * d) * δx * L * G /
        (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * Real.sqrt cfg.ε *
          (1 - cfg.β)) := rfl

/-- Constant `C_8'` in Corollary 3.3.1 (`sample-acmsmall.tex:1282`). -/
def constC8Prime (cfg : AdamSchedule) (d : ℕ) (L G δg fInit fStar : ℝ) : ℝ :=
  2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α) *
    (fInit - fStar + constC3 cfg d L G δg)

theorem constC8Prime_def (cfg : AdamSchedule) (d : ℕ) (L G δg fInit fStar : ℝ) :
    constC8Prime cfg d L G δg fInit fStar =
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α) *
        (fInit - fStar + constC3 cfg d L G δg) := rfl

/-- Constant `C_{10}'` in Corollary 3.3.1 (`sample-acmsmall.tex:516, 1283`). -/
def constC10Prime (cfg : AdamSchedule) (d : ℕ) (L G δx : ℝ) : ℝ :=
  4 * Real.sqrt (G ^ 2 + cfg.ε * d) * δx * L * G /
    (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * Real.sqrt cfg.ε * (1 - cfg.β))

theorem constC10Prime_def (cfg : AdamSchedule) (d : ℕ) (L G δx : ℝ) :
    constC10Prime cfg d L G δx =
      4 * Real.sqrt (G ^ 2 + cfg.ε * d) * δx * L * G /
        (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * Real.sqrt cfg.ε *
          (1 - cfg.β)) := rfl

end Papers.arxiv_2004_14180
