module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Sudhakara, Ashutosh Nayyar, "Optimal
   Symmetric Strategies in Multi-Agent Systems with Decentralized Information",
   arXiv:2307.07150 (v1), https://arxiv.org/abs/2307.07150. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07150.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Conditional Independence and Strategy Separation

This module formalizes under standard Lean axioms the conditional independence and single-agent
strategy-separation properties of private information given common information in decentralized
two-agent stochastic teams under one-step delayed sharing (`infoP1a`), full local state histories
(`infoP1b`), and current local states (`infoP1c`).

## Main declarations

- `Papers.arxiv_2307_07150.commPMF`, `Papers.arxiv_2307_07150.condJointPrivPMF`,
  `Papers.arxiv_2307_07150.condPriv1PMF`, `Papers.arxiv_2307_07150.condPriv2PMF`:
  common-information marginal distribution and normalized conditional joint and marginal
  private-information distributions given $C_t = c_t$.
- `Papers.arxiv_2307_07150.condJointPrivPMF_infoP1a_zero_apply`,
  `Papers.arxiv_2307_07150.condJointPrivPMF_infoP1a_succ_apply`,
  `Papers.arxiv_2307_07150.condJointPrivPMF_infoP1a_apply`: conditional independence of current
  local states given common information under `infoP1a` at $t = 0$, $t + 1$, and all $t \le T$.
- `Papers.arxiv_2307_07150.sharedWeight`, `Papers.arxiv_2307_07150.weightP1b₁`,
  `Papers.arxiv_2307_07150.weightP1b₂`, `Papers.arxiv_2307_07150.weightP1c₁`,
  `Papers.arxiv_2307_07150.weightP1c₂`, `Papers.arxiv_2307_07150.agent1BeliefP1b`,
  `Papers.arxiv_2307_07150.agent2BeliefP1b`, `Papers.arxiv_2307_07150.agent1BeliefP1c`,
  `Papers.arxiv_2307_07150.agent2BeliefP1c`: unnormalized shared and single-agent path weights
  and single-agent private beliefs depending solely on each agent's own strategy.
- `Papers.arxiv_2307_07150.rollout_infoP1b_eq_mul`,
  `Papers.arxiv_2307_07150.rollout_infoP1c_eq_mul`,
  `Papers.arxiv_2307_07150.condJointPrivPMF_infoP1b_apply`,
  `Papers.arxiv_2307_07150.condJointPrivPMF_infoP1c_apply`,
  `Papers.arxiv_2307_07150.condPriv1PMF_infoP1b_eq`,
  `Papers.arxiv_2307_07150.condPriv2PMF_infoP1b_eq`,
  `Papers.arxiv_2307_07150.condPriv1PMF_infoP1c_eq`,
  `Papers.arxiv_2307_07150.condPriv2PMF_infoP1c_eq`: exact rollout factorizations, conditional
  independence of private information given common information, and single-agent strategy
  separation for both `infoP1b` and `infoP1c` on general discrete spaces.

## Source correspondence

Source file: `Appendix_lemma4.tex` (`arXiv:2307.07150v1`):

- Appendix I (`Appendix_lemma4.tex:1-8`): one-step delayed sharing conditional independence for
  Problem P1a (`rollout_infoP1a_zero_eq`, `rollout_infoP1a_succ_eq`,
  `condJointPrivPMF_infoP1a_zero_apply`, `condJointPrivPMF_infoP1a_succ_apply`,
  `condJointPrivPMF_infoP1a_apply`).
- Appendix I, Lemma 7 (`\label{LEM:INDEPEN}`, `\eqref{eq:indepen}`, `Appendix_lemma4.tex:11-21`):
  conditional independence and strategy separation for Problems P1b and P1c
  (`rollout_infoP1b_eq_mul`, `rollout_infoP1c_eq_mul`, `condJointPrivPMF_infoP1b_apply`,
  `condJointPrivPMF_infoP1c_apply`, `condPriv1PMF_infoP1b_eq`, `condPriv2PMF_infoP1b_eq`,
  `condPriv1PMF_infoP1c_eq`, `condPriv2PMF_infoP1c_eq`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u v

/-! ### Private Summation and Normalization Helpers -/

private lemma pmf_map_equiv_apply {κ β δ : Type*} (μ : PMF δ) (e : κ × β ≃ δ)
    (g : δ → κ) (hg : ∀ kb : κ × β, g (e kb) = kb.1) (k₀ : κ) :
    (μ.map g) k₀ = ∑' b : β, μ (e (k₀, b)) := by
  classical
  rw [PMF.map_apply, ← Equiv.tsum_eq e]
  simp_rw [hg]
  rw [tsum_prod' (f := fun c : κ × β ↦ if k₀ = c.1 then μ (e c) else 0), tsum_eq_single k₀]
  · simp
  · intro k hk
    simp [hk.symm]

private lemma normalize_prod_eq_mul {α β : Type*} {F : α × β → ℝ≥0∞}
    {κ : ℝ≥0∞} {w₁ : α → ℝ≥0∞} {w₂ : β → ℝ≥0∞}
    (hF : ∀ a b, F (a, b) = κ * w₁ a * w₂ b)
    (hF0 : (∑' p, F p) ≠ 0) (hFtop : (∑' p, F p) ≠ ∞)
    (hκtop : κ ≠ ∞) (hw₁top : (∑' a, w₁ a) ≠ ∞) (hw₂top : (∑' b, w₂ b) ≠ ∞) :
    ∃ (hw₁0 : (∑' a, w₁ a) ≠ 0) (hw₂0 : (∑' b, w₂ b) ≠ 0),
      (PMF.normalize F hF0 hFtop).map Prod.fst = PMF.normalize w₁ hw₁0 hw₁top ∧
      (PMF.normalize F hF0 hFtop).map Prod.snd = PMF.normalize w₂ hw₂0 hw₂top ∧
      ∀ a b, PMF.normalize F hF0 hFtop (a, b) =
        ((PMF.normalize F hF0 hFtop).map Prod.fst) a *
          ((PMF.normalize F hF0 hFtop).map Prod.snd) b := by
  have htsum : (∑' p : α × β, F p) = κ * (∑' a, w₁ a) * (∑' b, w₂ b) := by
    rw [tsum_prod']
    simp_rw [hF, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, mul_assoc]
    simp_rw [ENNReal.tsum_mul_left, mul_assoc]
  have hκw₁0 : κ * (∑' a, w₁ a) ≠ 0 := left_ne_zero_of_mul (htsum ▸ hF0)
  have hw₂0 : (∑' b, w₂ b) ≠ 0 := right_ne_zero_of_mul (htsum ▸ hF0)
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul hκw₁0
  have hw₁0 : (∑' a, w₁ a) ≠ 0 := right_ne_zero_of_mul hκw₁0
  have hκw₁top : κ * (∑' a, w₁ a) ≠ ∞ := ENNReal.mul_ne_top hκtop hw₁top
  have hpoint : ∀ a b, PMF.normalize F hF0 hFtop (a, b) =
      PMF.normalize w₁ hw₁0 hw₁top a * PMF.normalize w₂ hw₂0 hw₂top b := by
    intro a b
    rw [PMF.normalize_apply, PMF.normalize_apply, PMF.normalize_apply, hF, htsum,
      ENNReal.mul_inv (Or.inl hκw₁0) (Or.inl hκw₁top),
      ENNReal.mul_inv (Or.inl hκ0) (Or.inl hκtop)]
    calc
      (κ * w₁ a * w₂ b) * ((κ⁻¹ * (∑' x, w₁ x)⁻¹) * (∑' y, w₂ y)⁻¹)
          = (κ * κ⁻¹) * ((w₁ a * (∑' x, w₁ x)⁻¹) * (w₂ b * (∑' y, w₂ y)⁻¹)) := by ac_rfl
      _ = (w₁ a * (∑' x, w₁ x)⁻¹) * (w₂ b * (∑' y, w₂ y)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hκ0 hκtop, one_mul]
  have hfst : (PMF.normalize F hF0 hFtop).map Prod.fst = PMF.normalize w₁ hw₁0 hw₁top := by
    ext a
    rw [PMF.map_fst_apply]
    simp_rw [hpoint a, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hsnd : (PMF.normalize F hF0 hFtop).map Prod.snd = PMF.normalize w₂ hw₂0 hw₂top := by
    ext b
    rw [PMF.map_snd_apply]
    simp_rw [fun a ↦ hpoint a b, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact ⟨hw₁0, hw₂0, hfst, hsnd, fun a b ↦ by rw [hfst, hsnd, hpoint]⟩

private lemma distPMF_tsum_ite_prod3 {X₀ X U W₀ W : Type*}
    (M : DecentralizedTeam X₀ X U W₀ W) (f₀ : W₀ → X₀) (f₁ f₂ : W → X)
    (x₀' : X₀) (x₁' x₂' : X) {P : W₀ × W × W → Prop} [∀ w, Decidable (P w)]
    (hP : ∀ w, P w ↔ x₀' = f₀ w.1 ∧ x₁' = f₁ w.2.1 ∧ x₂' = f₂ w.2.2) :
    (∑' w : W₀ × W × W, if P w then M.distPMF w else 0) =
      (M.distShared.map f₀) x₀' * (M.distLocal.map f₁) x₁' * (M.distLocal.map f₂) x₂' := by
  classical
  have hcongr :
      (∑' w : W₀ × W × W, if P w then M.distPMF w else 0) =
        ∑' w : W₀ × W × W,
          (if x₀' = f₀ w.1 then M.distShared w.1 else 0) *
            ((if x₁' = f₁ w.2.1 then M.distLocal w.2.1 else 0) *
              (if x₂' = f₂ w.2.2 then M.distLocal w.2.2 else 0)) := by
    refine tsum_congr fun ⟨w₀, w₁, w₂⟩ ↦ ?_
    rw [DecentralizedTeam.distPMF_apply, mul_assoc]
    by_cases hw : P (w₀, w₁, w₂)
    · obtain ⟨h0, h1, h2⟩ := (hP (w₀, w₁, w₂)).mp hw
      simp [hw, h0, h1, h2]
    · have hnw : ¬ (x₀' = f₀ w₀ ∧ x₁' = f₁ w₁ ∧ x₂' = f₂ w₂) := by
        intro h; exact hw ((hP (w₀, w₁, w₂)).mpr h)
      simp only [hw, ↓reduceIte]
      by_cases h0 : x₀' = f₀ w₀
      · by_cases h1 : x₁' = f₁ w₁
        · have h2 : x₂' ≠ f₂ w₂ := fun h2 ↦ hnw ⟨h0, h1, h2⟩
          simp [h2]
        · simp [h1]
      · simp [h0]
  rw [hcongr, tsum_prod']
  simp_rw [tsum_prod', ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ← mul_assoc]
  simp_rw [PMF.map_apply]

/-! ### Common-Information Marginals and Conditional Private Distributions -/

section ConditionalPrivatePMF

variable {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
  (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)

/-- Marginal distribution of the common information history $C_t$ at discrete step $t \le T$ under
behavioral strategy pair $(g_1, g_2)$. -/
noncomputable def commPMF {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) : PMF (HistoryPrefix InitComm Incr t) :=
  (rollout M I g₁ g₂ t ht).map fun q ↦ q.2.2

lemma commPMF_def {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T) :
    commPMF M I g₁ g₂ t ht = (rollout M I g₁ g₂ t ht).map fun q ↦ q.2.2 := rfl

lemma commPMF_apply {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) :
    commPMF M I g₁ g₂ t ht c =
      ∑' p : Priv t × Priv t, ∑' x : X₀ × X × X, rollout M I g₁ g₂ t ht (x, p, c) := by
  have h1 : commPMF M I g₁ g₂ t ht c =
      ∑' px : (Priv t × Priv t) × (X₀ × X × X), rollout M I g₁ g₂ t ht (px.2, px.1, c) :=
    pmf_map_equiv_apply (rollout M I g₁ g₂ t ht)
      { toFun := fun q ↦ (q.2.2, q.2.1, q.1)
        invFun := fun q ↦ (q.2.2, q.2.1, q.1)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      (fun q ↦ q.2.2) (fun ⟨_, _, _⟩ ↦ rfl) c
  rw [h1, tsum_prod']

private lemma tsum_jointPrivMass_eq_commPMF {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T)
    (c : HistoryPrefix InitComm Incr t) :
    (∑' p : Priv t × Priv t, ∑' x : X₀ × X × X, rollout M I g₁ g₂ t ht (x, p, c)) =
      commPMF M I g₁ g₂ t ht c :=
  (commPMF_apply M I g₁ g₂ t ht c).symm

lemma tsum_jointPrivMass_ne_top {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T)
    (c : HistoryPrefix InitComm Incr t) :
    (∑' p : Priv t × Priv t, ∑' x : X₀ × X × X, rollout M I g₁ g₂ t ht (x, p, c)) ≠ ∞ := by
  rw [tsum_jointPrivMass_eq_commPMF]
  exact (commPMF M I g₁ g₂ t ht).apply_ne_top c

/-- Conditional joint distribution of private information $(P^1_t, P^2_t)$ given common history
$C_t = c$ at step $t \le T$ under strategy pair $(g_1, g_2)$, obtained via `PMF.normalize` whenever
`commPMF M I g₁ g₂ t ht c ≠ 0` (with fallback to the unconditional private marginal when zero). -/
noncomputable def condJointPrivPMF {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) : PMF (Priv t × Priv t) :=
  @dite (PMF (Priv t × Priv t))
    ((∑' p : Priv t × Priv t, ∑' x : X₀ × X × X, rollout M I g₁ g₂ t ht (x, p, c)) ≠ 0)
    (Classical.propDecidable _)
    (fun hc ↦
      PMF.normalize (fun p ↦ ∑' x : X₀ × X × X, rollout M I g₁ g₂ t ht (x, p, c))
        hc (tsum_jointPrivMass_ne_top M I g₁ g₂ t ht c))
    (fun _ ↦ (rollout M I g₁ g₂ t ht).map fun q ↦ q.2.1)

/-- Conditional distribution of agent $1$'s private information $P^1_t$ given $C_t = c$, defined as
the first marginal of `condJointPrivPMF`. -/
noncomputable def condPriv1PMF {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) : PMF (Priv t) :=
  (condJointPrivPMF M I g₁ g₂ t ht c).map Prod.fst

/-- Conditional distribution of agent $2$'s private information $P^2_t$ given $C_t = c$, defined as
the second marginal of `condJointPrivPMF`. -/
noncomputable def condPriv2PMF {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) : PMF (Priv t) :=
  (condJointPrivPMF M I g₁ g₂ t ht c).map Prod.snd

lemma condPriv1PMF_def {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) :
    condPriv1PMF M I g₁ g₂ t ht c = (condJointPrivPMF M I g₁ g₂ t ht c).map Prod.fst := rfl

lemma condPriv2PMF_def {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) :
    condPriv2PMF M I g₁ g₂ t ht c = (condJointPrivPMF M I g₁ g₂ t ht c).map Prod.snd := rfl

lemma condJointPrivPMF_eq_normalize {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t)
    (hc : commPMF M I g₁ g₂ t ht c ≠ 0) :
    condJointPrivPMF M I g₁ g₂ t ht c =
      PMF.normalize (fun p ↦ ∑' x : X₀ × X × X, rollout M I g₁ g₂ t ht (x, p, c))
        (by rwa [tsum_jointPrivMass_eq_commPMF])
        (tsum_jointPrivMass_ne_top M I g₁ g₂ t ht c) := by
  have hc' : (∑' p : Priv t × Priv t,
      ∑' x : X₀ × X × X, rollout M I g₁ g₂ t ht (x, p, c)) ≠ 0 := by
    rwa [tsum_jointPrivMass_eq_commPMF]
  rw [condJointPrivPMF, dite_eq_left (hc := hc')]

lemma condJointPrivPMF_apply_of_ne_zero {T : ℕ} (g₁ g₂ : AgentStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t)
    (hc : commPMF M I g₁ g₂ t ht c ≠ 0) (p : Priv t × Priv t) :
    condJointPrivPMF M I g₁ g₂ t ht c p =
      (∑' x : X₀ × X × X, rollout M I g₁ g₂ t ht (x, p, c)) *
        (commPMF M I g₁ g₂ t ht c)⁻¹ := by
  rw [condJointPrivPMF_eq_normalize M I g₁ g₂ t ht c hc, PMF.normalize_apply,
    tsum_jointPrivMass_eq_commPMF]

end ConditionalPrivatePMF

/-! ### One-Step Delayed Sharing Conditional Independence (`infoP1a`) -/

section InfoP1a

variable {X₀ X U : Type u} {W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- At $t = 0$ under `infoP1a`, the rollout mass factors into the shared initial distribution and
two independent copies of the local initial distribution. -/
lemma rollout_infoP1a_zero_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (h0 : 0 ≤ T) (x : X₀ × X × X) (x₁ x₂ : X) (c₀ : X₀) :
    rollout M (infoP1a M) g₁ g₂ 0 h0 (x, (x₁, x₂), c₀) =
      (@ite ℝ≥0∞ (x = (c₀, x₁, x₂)) (Classical.propDecidable _) 1 0) *
        M.initShared c₀ * M.initLocal x₁ * M.initLocal x₂ := by
  classical
  rw [rollout_zero, PMF.map_apply]
  by_cases hx : x = (c₀, x₁, x₂)
  · subst hx
    rw [tsum_eq_single (c₀, x₁, x₂)]
    · simp [mul_assoc]
    · intro y hy
      simp only [infoP1a_initPriv₁, infoP1a_initPriv₂, infoP1a_initComm, ite_eq_right_iff]
      intro h; cases h; exact absurd rfl hy
  · rw [ite_eq_right (hnc := hx), zero_mul, zero_mul, zero_mul]
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    simp only [infoP1a_initPriv₁, infoP1a_initPriv₂, infoP1a_initComm, ite_eq_right_iff]
    rintro ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
    exact absurd rfl hx

/-- At $t = 0$ under `infoP1a`, the common-information marginal equals `M.initShared`. -/
@[simp, grind =]
lemma commPMF_infoP1a_zero {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (h0 : 0 ≤ T) :
    commPMF M (infoP1a M) g₁ g₂ 0 h0 = M.initShared := by
  classical
  ext c₀
  rw [commPMF_apply]
  have hinner : ∀ p : X × X,
      (∑' x : X₀ × X × X, rollout M (infoP1a M) g₁ g₂ 0 h0 (x, p, c₀)) =
        M.initShared c₀ * M.initLocal p.1 * M.initLocal p.2 := by
    rintro ⟨x₁, x₂⟩
    simp_rw [rollout_infoP1a_zero_eq M g₁ g₂]
    rw [tsum_eq_single (c₀, x₁, x₂)]
    · rw [ite_eq_left (hc := rfl), one_mul]
    · intro x hx
      rw [ite_eq_right (hnc := hx), zero_mul, zero_mul, zero_mul]
  simp_rw [hinner]
  rw [tsum_prod' (f := fun p : X × X ↦ M.initShared c₀ * M.initLocal p.1 * M.initLocal p.2)]
  simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- At $t = 0$ under `infoP1a`, conditioning on any $c_0 \in \mathrm{support}(\alpha^0)$ yields
independent local states distributed as `M.initLocal × M.initLocal`. -/
theorem condJointPrivPMF_infoP1a_zero_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (h0 : 0 ≤ T) (c₀ : X₀) (hc₀ : c₀ ∈ M.initShared.support) (x₁ x₂ : X) :
    condJointPrivPMF M (infoP1a M) g₁ g₂ 0 h0 c₀ (x₁, x₂) =
      M.initLocal x₁ * M.initLocal x₂ := by
  classical
  have hc₀' : commPMF M (infoP1a M) g₁ g₂ 0 h0 c₀ ≠ 0 := by
    simpa [PMF.mem_support_iff] using hc₀
  rw [condJointPrivPMF_apply_of_ne_zero M (infoP1a M) g₁ g₂ 0 h0 c₀ hc₀', commPMF_infoP1a_zero]
  simp_rw [rollout_infoP1a_zero_eq M g₁ g₂]
  rw [tsum_eq_single (c₀, x₁, x₂)]
  · rw [ite_eq_left (hc := rfl), one_mul]
    have hne0 : M.initShared c₀ ≠ 0 := (PMF.mem_support_iff _ _).mp hc₀
    have hnetop : M.initShared c₀ ≠ ∞ := M.initShared.apply_ne_top c₀
    calc
      (M.initShared c₀ * M.initLocal x₁ * M.initLocal x₂) * (M.initShared c₀)⁻¹
          = (M.initShared c₀ * (M.initShared c₀)⁻¹) * (M.initLocal x₁ * M.initLocal x₂) := by
          ac_rfl
      _ = M.initLocal x₁ * M.initLocal x₂ := by
          rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
  · intro x hx
    rw [ite_eq_right (hnc := hx), zero_mul, zero_mul, zero_mul]

/-- At $t = 0$ under `infoP1a`, the first conditional marginal given $c_0 \in
\mathrm{support}(\alpha^0)$ equals `M.initLocal`. -/
theorem condPriv1PMF_infoP1a_zero_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (h0 : 0 ≤ T) (c₀ : X₀) (hc₀ : c₀ ∈ M.initShared.support) :
    condPriv1PMF M (infoP1a M) g₁ g₂ 0 h0 c₀ = M.initLocal := by
  ext x₁
  rw [condPriv1PMF_def, PMF.map_fst_apply]
  simp_rw [condJointPrivPMF_infoP1a_zero_apply M g₁ g₂ h0 c₀ hc₀ x₁, ENNReal.tsum_mul_left,
    PMF.tsum_coe, mul_one]

/-- At $t = 0$ under `infoP1a`, the second conditional marginal given $c_0 \in
\mathrm{support}(\alpha^0)$ equals `M.initLocal`. -/
theorem condPriv2PMF_infoP1a_zero_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (h0 : 0 ≤ T) (c₀ : X₀) (hc₀ : c₀ ∈ M.initShared.support) :
    condPriv2PMF M (infoP1a M) g₁ g₂ 0 h0 c₀ = M.initLocal := by
  ext x₂
  rw [condPriv2PMF_def, PMF.map_snd_apply]
  simp_rw [fun x₁ ↦ condJointPrivPMF_infoP1a_zero_apply M g₁ g₂ h0 c₀ hc₀ x₁ x₂,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- At step $t + 1$ under `infoP1a`, the rollout mass at any common history
$c_{t+1} = (c_t, (x^0_{t+1}, u_t, (x^1_t, x^2_t)))$ factors into the stage-$t$ realization mass,
the shared transition kernel, and the two independent local transition kernels. -/
theorem rollout_infoP1a_succ_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (t : ℕ) (ht : t + 1 ≤ T) (x' : X₀ × X × X) (p₁' p₂' : X)
    (c_t : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t)
    (x₀' : X₀) (u_t : U × U) (x₁_t x₂_t : X) :
    rollout M (infoP1a M) g₁ g₂ (t + 1) ht (x', (p₁', p₂'), (c_t, (x₀', u_t, (x₁_t, x₂_t)))) =
      (@ite ℝ≥0∞ (x' = (x₀', p₁', p₂')) (Classical.propDecidable _) 1 0) *
        (stageFullPMF M (infoP1a M) g₁ g₂ ⟨t, ht⟩
          ((currentShared c_t, x₁_t, x₂_t), (x₁_t, x₂_t), c_t, u_t) *
          (M.distShared.map (M.stepShared t (currentShared c_t) u_t)) x₀') *
        (M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t)) p₁' *
        (M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t)) p₂' := by
  classical
  rw [rollout_succ_eq_stageFullPMF_bind, PMF.bind_apply]
  let z₀ : (X₀ × X × X) × (X × X) ×
      HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t × (U × U) :=
    ((currentShared c_t, x₁_t, x₂_t), (x₁_t, x₂_t), c_t, u_t)
  rw [tsum_eq_single z₀]
  · simp only [z₀, PMF.map_apply, DecentralizedTeam.nextJointState_def, infoP1a_stepPriv₁,
      infoP1a_stepPriv₂, infoP1a_stepIncr]
    by_cases hx' : x' = (x₀', p₁', p₂')
    · subst hx'
      have hmain := distPMF_tsum_ite_prod3 M
        (M.stepShared t (currentShared c_t) u_t)
        (M.stepLocal t x₁_t (currentShared c_t) u_t)
        (M.stepLocal t x₂_t (currentShared c_t) u_t) x₀' p₁' p₂'
        (P := fun w ↦
          ((x₀', p₁', p₂'), (p₁', p₂'), (c_t, (x₀', u_t, (x₁_t, x₂_t)))) =
            ((M.stepShared t (currentShared c_t) u_t w.1,
              M.stepLocal t x₁_t (currentShared c_t) u_t w.2.1,
              M.stepLocal t x₂_t (currentShared c_t) u_t w.2.2),
             (M.stepLocal t x₁_t (currentShared c_t) u_t w.2.1,
              M.stepLocal t x₂_t (currentShared c_t) u_t w.2.2),
             (c_t, (M.stepShared t (currentShared c_t) u_t w.1, u_t, (x₁_t, x₂_t)))))
        (fun w ↦ by
          constructor
          · intro h
            exact ⟨congrArg (·.1.1) h, congrArg (·.1.2.1) h, congrArg (·.1.2.2) h⟩
          · rintro ⟨h0, h1, h2⟩
            simp [h0, h1, h2])
      rw [ite_eq_left (hc := rfl), one_mul]
      trans stageFullPMF M (infoP1a M) g₁ g₂ ⟨t, ht⟩
          ((currentShared c_t, x₁_t, x₂_t), (x₁_t, x₂_t), c_t, u_t) *
          ((M.distShared.map (M.stepShared t (currentShared c_t) u_t)) x₀' *
            (M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t)) p₁' *
            (M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t)) p₂')
      · congr 1
        convert hmain
      · simp_rw [PMF.map_apply]
        ac_rfl
    · have hzero : ∀ w : W₀ × W × W,
          (if (x', (p₁', p₂'), (c_t, (x₀', u_t, (x₁_t, x₂_t)))) =
            ((M.stepShared t (currentShared c_t) u_t w.1,
              M.stepLocal t x₁_t (currentShared c_t) u_t w.2.1,
              M.stepLocal t x₂_t (currentShared c_t) u_t w.2.2),
             (M.stepLocal t x₁_t (currentShared c_t) u_t w.2.1,
              M.stepLocal t x₂_t (currentShared c_t) u_t w.2.2),
             (c_t, (M.stepShared t (currentShared c_t) u_t w.1, u_t, (x₁_t, x₂_t)))) then
            M.distPMF w else 0) = 0 := by
        intro w
        rw [ite_eq_right_iff]
        rintro ⟨rfl, ⟨rfl, rfl⟩, ⟨_, ⟨rfl, _, _⟩⟩⟩
        exact absurd rfl hx'
      rw [ite_eq_right (hnc := hx'), zero_mul, zero_mul, zero_mul]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun w ↦ ?_)
      convert hzero w
  · rintro ⟨⟨x₀, x₁, x₂⟩, ⟨p₁, p₂⟩, c, u⟩ hz
    by_cases hsupp :
        ((x₀, x₁, x₂), (p₁, p₂), c, u) ∈ (stageFullPMF M (infoP1a M) g₁ g₂ ⟨t, ht⟩).support
    · have hroll := ((mem_support_stageFullPMF M (infoP1a M) g₁ g₂ ⟨t, ht⟩ _).mp hsupp).1
      obtain ⟨hp₁, hp₂, hx₀⟩ := mem_support_rollout_infoP1a_eq M g₁ g₂ (Nat.le_of_succ_le ht) hroll
      simp only at hp₁ hp₂ hx₀
      have hmap :
          (M.distPMF.map fun w ↦
            (M.nextJointState t (x₀, x₁, x₂) u w,
             ((infoP1a M).stepPriv₁ t (x₀, x₁, x₂) (p₁, p₂) u w,
              (infoP1a M).stepPriv₂ t (x₀, x₁, x₂) (p₁, p₂) u w),
             (c, (infoP1a M).stepIncr t (x₀, x₁, x₂) (p₁, p₂) u w)))
            (x', (p₁', p₂'), (c_t, (x₀', u_t, (x₁_t, x₂_t)))) = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun w ↦ ?_
        simp only [infoP1a_stepIncr, ite_eq_right_iff]
        rintro ⟨_, _, ⟨rfl, _, rfl, rfl, rfl⟩⟩
        have hz0 : ((x₀, x₁_t, x₂_t), (p₁, p₂), c_t, u_t) = z₀ := by
          simp [z₀, hx₀, hp₁, hp₂]
        exact absurd hz0 hz
      rw [hmap, mul_zero]
    · have hzero : stageFullPMF M (infoP1a M) g₁ g₂ ⟨t, ht⟩ ((x₀, x₁, x₂), (p₁, p₂), c, u) = 0 := by
        simpa [PMF.mem_support_iff] using hsupp
      rw [hzero, zero_mul]

/-- At step $t + 1$ under `infoP1a`, the common-information probability at
$c_{t+1} = (c_t, (x^0_{t+1}, u_t, (x^1_t, x^2_t)))$ equals the stage-$t$ realization mass times the
shared transition probability. -/
lemma commPMF_infoP1a_succ_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (t : ℕ) (ht : t + 1 ≤ T)
    (c_t : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t)
    (x₀' : X₀) (u_t : U × U) (x₁_t x₂_t : X) :
    commPMF M (infoP1a M) g₁ g₂ (t + 1) ht (c_t, (x₀', u_t, (x₁_t, x₂_t))) =
      stageFullPMF M (infoP1a M) g₁ g₂ ⟨t, ht⟩
        ((currentShared c_t, x₁_t, x₂_t), (x₁_t, x₂_t), c_t, u_t) *
        (M.distShared.map (M.stepShared t (currentShared c_t) u_t)) x₀' := by
  classical
  rw [commPMF_apply]
  have hinner : ∀ p : X × X,
      (∑' x' : X₀ × X × X,
        rollout M (infoP1a M) g₁ g₂ (t + 1) ht (x', p, (c_t, (x₀', u_t, (x₁_t, x₂_t))))) =
        (stageFullPMF M (infoP1a M) g₁ g₂ ⟨t, ht⟩
          ((currentShared c_t, x₁_t, x₂_t), (x₁_t, x₂_t), c_t, u_t) *
          (M.distShared.map (M.stepShared t (currentShared c_t) u_t)) x₀') *
        (M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t)) p.1 *
        (M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t)) p.2 := by
    rintro ⟨p₁', p₂'⟩
    simp_rw [rollout_infoP1a_succ_eq M g₁ g₂ t ht]
    rw [tsum_eq_single (x₀', p₁', p₂')]
    · rw [ite_eq_left (hc := rfl), one_mul]
    · intro x' hx'
      rw [ite_eq_right (hnc := hx'), zero_mul, zero_mul, zero_mul]
  simp_rw [hinner]
  rw [tsum_prod' (f := fun p : X × X ↦
    stageFullPMF M (infoP1a M) g₁ g₂ ⟨t, ht⟩
      ((currentShared c_t, x₁_t, x₂_t), (x₁_t, x₂_t), c_t, u_t) *
      (M.distShared.map (M.stepShared t (currentShared c_t) u_t)) x₀' *
      (M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t)) p.1 *
      (M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t)) p.2)]
  simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- One-step conditional independence under `infoP1a`: at step $t + 1$, for any strategy pair
$(g_1, g_2)$ and any reachable common history $c_{t+1} = (c_t, (x^0_{t+1}, u_t, (x^1_t, x^2_t)))$,
the conditional distribution of $(X^1_{t+1}, X^2_{t+1})$ given $C_{t+1} = c_{t+1}$ equals the
product of the two agents' local transition distributions. -/
theorem condJointPrivPMF_infoP1a_succ_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (t : ℕ) (ht : t + 1 ≤ T)
    (c_t : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t)
    (x₀' : X₀) (u_t : U × U) (x₁_t x₂_t : X)
    (hc : commPMF M (infoP1a M) g₁ g₂ (t + 1) ht (c_t, (x₀', u_t, (x₁_t, x₂_t))) ≠ 0)
    (x₁' x₂' : X) :
    condJointPrivPMF M (infoP1a M) g₁ g₂ (t + 1) ht (c_t, (x₀', u_t, (x₁_t, x₂_t))) (x₁', x₂') =
      (M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t)) x₁' *
        (M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t)) x₂' := by
  classical
  let c' := (c_t, (x₀', u_t, (x₁_t, x₂_t)))
  have hctop : commPMF M (infoP1a M) g₁ g₂ (t + 1) ht c' ≠ ∞ :=
    (commPMF M (infoP1a M) g₁ g₂ (t + 1) ht).apply_ne_top c'
  rw [condJointPrivPMF_apply_of_ne_zero M (infoP1a M) g₁ g₂ (t + 1) ht c' hc]
  simp_rw [c', rollout_infoP1a_succ_eq M g₁ g₂ t ht]
  rw [tsum_eq_single (x₀', x₁', x₂')]
  · rw [ite_eq_left (hc := rfl), one_mul, ← commPMF_infoP1a_succ_apply M g₁ g₂ t ht]
    change
      (commPMF M (infoP1a M) g₁ g₂ (t + 1) ht c' *
        (M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t)) x₁' *
        (M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t)) x₂') *
        (commPMF M (infoP1a M) g₁ g₂ (t + 1) ht c')⁻¹ = _
    calc
      (commPMF M (infoP1a M) g₁ g₂ (t + 1) ht c' *
          (M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t)) x₁' *
          (M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t)) x₂') *
          (commPMF M (infoP1a M) g₁ g₂ (t + 1) ht c')⁻¹
          = (commPMF M (infoP1a M) g₁ g₂ (t + 1) ht c' *
              (commPMF M (infoP1a M) g₁ g₂ (t + 1) ht c')⁻¹) *
            ((M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t)) x₁' *
              (M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t)) x₂') := by ac_rfl
      _ = (M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t)) x₁' *
            (M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t)) x₂' := by
          rw [ENNReal.mul_inv_cancel hc hctop, one_mul]
  · intro x' hx'
    rw [ite_eq_right (hnc := hx'), zero_mul, zero_mul, zero_mul]

/-- At step $t + 1$ under `infoP1a`, agent $1$'s conditional private distribution given reachable
common history $(c_t, (x^0_{t+1}, u_t, (x^1_t, x^2_t)))$ equals its one-step local transition
distribution. -/
theorem condPriv1PMF_infoP1a_succ_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (t : ℕ) (ht : t + 1 ≤ T)
    (c_t : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t)
    (x₀' : X₀) (u_t : U × U) (x₁_t x₂_t : X)
    (hc : commPMF M (infoP1a M) g₁ g₂ (t + 1) ht (c_t, (x₀', u_t, (x₁_t, x₂_t))) ≠ 0) :
    condPriv1PMF M (infoP1a M) g₁ g₂ (t + 1) ht (c_t, (x₀', u_t, (x₁_t, x₂_t))) =
      M.distLocal.map (M.stepLocal t x₁_t (currentShared c_t) u_t) := by
  ext x₁'
  rw [condPriv1PMF_def, PMF.map_fst_apply]
  simp_rw [condJointPrivPMF_infoP1a_succ_apply M g₁ g₂ t ht c_t x₀' u_t x₁_t x₂_t hc x₁',
    ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- At step $t + 1$ under `infoP1a`, agent $2$'s conditional private distribution given reachable
common history $(c_t, (x^0_{t+1}, u_t, (x^1_t, x^2_t)))$ equals its one-step local transition
distribution. -/
theorem condPriv2PMF_infoP1a_succ_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (t : ℕ) (ht : t + 1 ≤ T)
    (c_t : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t)
    (x₀' : X₀) (u_t : U × U) (x₁_t x₂_t : X)
    (hc : commPMF M (infoP1a M) g₁ g₂ (t + 1) ht (c_t, (x₀', u_t, (x₁_t, x₂_t))) ≠ 0) :
    condPriv2PMF M (infoP1a M) g₁ g₂ (t + 1) ht (c_t, (x₀', u_t, (x₁_t, x₂_t))) =
      M.distLocal.map (M.stepLocal t x₂_t (currentShared c_t) u_t) := by
  ext x₂'
  rw [condPriv2PMF_def, PMF.map_snd_apply]
  simp_rw [
    fun x₁' ↦ condJointPrivPMF_infoP1a_succ_apply M g₁ g₂ t ht c_t x₀' u_t x₁_t x₂_t hc x₁' x₂',
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Conditional independence of private states given common information under `infoP1a` at every
step $t \le T$ and for every strategy pair $(g_1, g_2)$. -/
theorem condJointPrivPMF_infoP1a_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (t : ℕ) (ht : t ≤ T)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t)
    (hc : commPMF M (infoP1a M) g₁ g₂ t ht c ≠ 0) (x₁ x₂ : X) :
    condJointPrivPMF M (infoP1a M) g₁ g₂ t ht c (x₁, x₂) =
      condPriv1PMF M (infoP1a M) g₁ g₂ t ht c x₁ *
        condPriv2PMF M (infoP1a M) g₁ g₂ t ht c x₂ := by
  cases t with
  | zero =>
      have hc₀ : c ∈ M.initShared.support := by
        simpa [PMF.mem_support_iff] using hc
      rw [condJointPrivPMF_infoP1a_zero_apply M g₁ g₂ ht c hc₀,
        condPriv1PMF_infoP1a_zero_eq M g₁ g₂ ht c hc₀,
        condPriv2PMF_infoP1a_zero_eq M g₁ g₂ ht c hc₀]
  | succ s =>
      rcases c with ⟨c_s, x₀', u_s, x₁_s, x₂_s⟩
      rw [condJointPrivPMF_infoP1a_succ_apply M g₁ g₂ s ht c_s x₀' u_s x₁_s x₂_s hc,
        condPriv1PMF_infoP1a_succ_eq M g₁ g₂ s ht c_s x₀' u_s x₁_s x₂_s hc,
        condPriv2PMF_infoP1a_succ_eq M g₁ g₂ s ht c_s x₀' u_s x₁_s x₂_s hc]

/-- Under `infoP1a`, projecting `(X¹_t, X²_t)` and `C_t` directly from the state component of
`rollout` agrees identically with projecting `(P¹_t, P²_t)` and `C_t`. -/
lemma rollout_infoP1a_map_localStates_comm_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    (t : ℕ) (ht : t ≤ T) :
    ((rollout M (infoP1a M) g₁ g₂ t ht).map fun q ↦ ((q.1.2.1, q.1.2.2), q.2.2)) =
      (rollout M (infoP1a M) g₁ g₂ t ht).map fun q ↦ (q.2.1, q.2.2) := by
  classical
  ext pc
  simp only [PMF.map_apply]
  refine tsum_congr fun q ↦ ?_
  by_cases hq : q ∈ (rollout M (infoP1a M) g₁ g₂ t ht).support
  · obtain ⟨hp₁, hp₂, -⟩ := mem_support_rollout_infoP1a_eq M g₁ g₂ ht hq
    rcases q with ⟨⟨x₀, x₁, x₂⟩, ⟨p₁, p₂⟩, c⟩
    simp only at hp₁ hp₂
    subst hp₁ hp₂
    rfl
  · have hzero : rollout M (infoP1a M) g₁ g₂ t ht q = 0 := by
      simpa [PMF.mem_support_iff] using hq
    simp [hzero]

end InfoP1a

/-! ### Conditional Independence and Strategy Separation in `infoP1b` and `infoP1c` -/

section InfoP1bP1c

variable {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Constant local history repeating a single local state `x` up to step `t`. -/
def constLocalHistory : (t : ℕ) → X → LocalHistory X t
  | 0, x => x
  | t + 1, x => (constLocalHistory t x, x)

@[simp, grind =]
lemma constLocalHistory_zero (x : X) : constLocalHistory 0 x = x := rfl

@[simp, grind =]
lemma constLocalHistory_succ (t : ℕ) (x : X) :
    constLocalHistory (t + 1) x = (constLocalHistory t x, x) := rfl

@[simp, grind =]
lemma currentLocal_constLocalHistory (t : ℕ) (x : X) :
    currentLocal (constLocalHistory t x) = x := by
  cases t <;> rfl

/-- Unnormalized shared-state trajectory weight along a common history
$c_t = (x^0_{1:t}, u_{1:t-1})$ in `infoP1b` and `infoP1c`. -/
noncomputable def sharedWeight :
    (t : ℕ) → HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t → ℝ≥0∞
  | 0, x₀ => M.initShared x₀
  | t + 1, (c, (x₀', u)) =>
      sharedWeight t c * (M.distShared.map (M.stepShared t (currentShared c) u)) x₀'

@[simp, grind =]
lemma sharedWeight_zero (x₀ : X₀) : sharedWeight M 0 x₀ = M.initShared x₀ := rfl

@[simp, grind =]
lemma sharedWeight_succ (t : ℕ) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (x₀' : X₀) (u : U × U) :
    sharedWeight M (t + 1) (c, (x₀', u)) =
      sharedWeight M t c * (M.distShared.map (M.stepShared t (currentShared c) u)) x₀' := rfl

lemma sharedWeight_le_one :
    ∀ (t : ℕ) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t), sharedWeight M t c ≤ 1
  | 0, x₀ => M.initShared.coe_le_one x₀
  | t + 1, (c, (x₀', u)) => by
      rw [sharedWeight_succ]
      exact mul_le_one' (sharedWeight_le_one t c) (PMF.coe_le_one _ x₀')

lemma sharedWeight_ne_top (t : ℕ) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    sharedWeight M t c ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (sharedWeight_le_one M t c) ENNReal.one_lt_top)

/-- Unnormalized path weight of agent $1$'s local state history
$p_t \in \mathrm{LocalHistory}\,X\,t$ along common history $c_t$ in `infoP1b`, depending solely on
agent $1$'s strategy $g_1$. -/
noncomputable def weightP1b₁ {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    (t : ℕ) → t ≤ T → LocalHistory X t → HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t → ℝ≥0∞
  | 0, _, x₁, _ => M.initLocal x₁
  | t + 1, ht, (p₁, x₁'), (c, (_, u)) =>
      weightP1b₁ g₁ t (Nat.le_of_succ_le ht) p₁ c *
        g₁ ⟨t, ht⟩ p₁ c u.1 *
        (M.distLocal.map (M.stepLocal t (currentLocal p₁) (currentShared c) u)) x₁'

/-- Unnormalized path weight of agent $2$'s local state history
$p_t \in \mathrm{LocalHistory}\,X\,t$ along common history $c_t$ in `infoP1b`, depending solely on
agent $2$'s strategy $g_2$. -/
noncomputable def weightP1b₂ {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    (t : ℕ) → t ≤ T → LocalHistory X t → HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t → ℝ≥0∞
  | 0, _, x₂, _ => M.initLocal x₂
  | t + 1, ht, (p₂, x₂'), (c, (_, u)) =>
      weightP1b₂ g₂ t (Nat.le_of_succ_le ht) p₂ c *
        g₂ ⟨t, ht⟩ p₂ c u.2 *
        (M.distLocal.map (M.stepLocal t (currentLocal p₂) (currentShared c) u)) x₂'

@[simp, grind =]
lemma weightP1b₁_zero {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (h0 : 0 ≤ T) (x₁ : X) (x₀ : X₀) :
    weightP1b₁ M g₁ 0 h0 x₁ x₀ = M.initLocal x₁ := rfl

@[simp, grind =]
lemma weightP1b₁_succ {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t + 1 ≤ T) (p₁ : LocalHistory X t) (x₁' : X)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) (x₀' : X₀) (u : U × U) :
    weightP1b₁ M g₁ (t + 1) ht (p₁, x₁') (c, (x₀', u)) =
      weightP1b₁ M g₁ t (Nat.le_of_succ_le ht) p₁ c *
        g₁ ⟨t, ht⟩ p₁ c u.1 *
        (M.distLocal.map (M.stepLocal t (currentLocal p₁) (currentShared c) u)) x₁' := rfl

@[simp, grind =]
lemma weightP1b₂_zero {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (h0 : 0 ≤ T) (x₂ : X) (x₀ : X₀) :
    weightP1b₂ M g₂ 0 h0 x₂ x₀ = M.initLocal x₂ := rfl

@[simp, grind =]
lemma weightP1b₂_succ {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t + 1 ≤ T) (p₂ : LocalHistory X t) (x₂' : X)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) (x₀' : X₀) (u : U × U) :
    weightP1b₂ M g₂ (t + 1) ht (p₂, x₂') (c, (x₀', u)) =
      weightP1b₂ M g₂ t (Nat.le_of_succ_le ht) p₂ c *
        g₂ ⟨t, ht⟩ p₂ c u.2 *
        (M.distLocal.map (M.stepLocal t (currentLocal p₂) (currentShared c) u)) x₂' := rfl

lemma tsum_weightP1b₁_le_one {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ∀ (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t),
      (∑' p₁ : LocalHistory X t, weightP1b₁ M g₁ t ht p₁ c) ≤ 1
  | 0, _, _ => by simp [weightP1b₁_zero]
  | t + 1, ht, (c, (x₀', u)) => by
      rw [tsum_prod' (f := fun p₁ : LocalHistory X t × X ↦
        weightP1b₁ M g₁ (t + 1) ht p₁ (c, (x₀', u)))]
      simp_rw [weightP1b₁_succ, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      calc
        (∑' p₁ : LocalHistory X t,
            weightP1b₁ M g₁ t (Nat.le_of_succ_le ht) p₁ c * g₁ ⟨t, ht⟩ p₁ c u.1)
            ≤ ∑' p₁ : LocalHistory X t, weightP1b₁ M g₁ t (Nat.le_of_succ_le ht) p₁ c * 1 :=
          tsum_le_tsum fun p₁ ↦ mul_le_mul_right (PMF.coe_le_one _ _) _
        _ = ∑' p₁ : LocalHistory X t, weightP1b₁ M g₁ t (Nat.le_of_succ_le ht) p₁ c := by simp
        _ ≤ 1 := tsum_weightP1b₁_le_one g₁ t (Nat.le_of_succ_le ht) c

lemma tsum_weightP1b₁_ne_top {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    (∑' p₁ : LocalHistory X t, weightP1b₁ M g₁ t ht p₁ c) ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (tsum_weightP1b₁_le_one M g₁ t ht c) ENNReal.one_lt_top)

lemma tsum_weightP1b₂_le_one {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ∀ (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t),
      (∑' p₂ : LocalHistory X t, weightP1b₂ M g₂ t ht p₂ c) ≤ 1
  | 0, _, _ => by simp [weightP1b₂_zero]
  | t + 1, ht, (c, (x₀', u)) => by
      rw [tsum_prod' (f := fun p₂ : LocalHistory X t × X ↦
        weightP1b₂ M g₂ (t + 1) ht p₂ (c, (x₀', u)))]
      simp_rw [weightP1b₂_succ, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      calc
        (∑' p₂ : LocalHistory X t,
            weightP1b₂ M g₂ t (Nat.le_of_succ_le ht) p₂ c * g₂ ⟨t, ht⟩ p₂ c u.2)
            ≤ ∑' p₂ : LocalHistory X t, weightP1b₂ M g₂ t (Nat.le_of_succ_le ht) p₂ c * 1 :=
          tsum_le_tsum fun p₂ ↦ mul_le_mul_right (PMF.coe_le_one _ _) _
        _ = ∑' p₂ : LocalHistory X t, weightP1b₂ M g₂ t (Nat.le_of_succ_le ht) p₂ c := by simp
        _ ≤ 1 := tsum_weightP1b₂_le_one g₂ t (Nat.le_of_succ_le ht) c

lemma tsum_weightP1b₂_ne_top {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    (∑' p₂ : LocalHistory X t, weightP1b₂ M g₂ t ht p₂ c) ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (tsum_weightP1b₂_le_one M g₂ t ht c) ENNReal.one_lt_top)

/-- Single-agent belief distribution of agent $1$ over `LocalHistory X t` given common history $c$
in `infoP1b`, constructed solely from agent $1$'s strategy $g_1$ via `PMF.normalize`. -/
noncomputable def agent1BeliefP1b {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    PMF (LocalHistory X t) :=
  @dite (PMF (LocalHistory X t))
    ((∑' p₁ : LocalHistory X t, weightP1b₁ M g₁ t ht p₁ c) ≠ 0)
    (Classical.propDecidable _)
    (fun hw ↦
      PMF.normalize (fun p₁ ↦ weightP1b₁ M g₁ t ht p₁ c) hw (tsum_weightP1b₁_ne_top M g₁ t ht c))
    (fun _ ↦ M.initLocal.map (constLocalHistory t))

/-- Single-agent belief distribution of agent $2$ over `LocalHistory X t` given common history $c$
in `infoP1b`, constructed solely from agent $2$'s strategy $g_2$ via `PMF.normalize`. -/
noncomputable def agent2BeliefP1b {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    PMF (LocalHistory X t) :=
  @dite (PMF (LocalHistory X t))
    ((∑' p₂ : LocalHistory X t, weightP1b₂ M g₂ t ht p₂ c) ≠ 0)
    (Classical.propDecidable _)
    (fun hw ↦
      PMF.normalize (fun p₂ ↦ weightP1b₂ M g₂ t ht p₂ c) hw (tsum_weightP1b₂_ne_top M g₂ t ht c))
    (fun _ ↦ M.initLocal.map (constLocalHistory t))

/-- Exact rollout factorization for `infoP1b`: for any strategy pair $(g_1, g_2)$ and step
$t \le T$, the joint rollout probability factors into a state-consistency indicator, the shared
trajectory weight, agent $1$'s path weight (depending only on $g_1$), and agent $2$'s path weight
(depending only on $g_2$). -/
theorem rollout_infoP1b_eq_mul {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (x : X₀ × X × X) (p₁ p₂ : LocalHistory X t)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    rollout M (infoP1b M) g₁ g₂ t ht (x, (p₁, p₂), c) =
      (@ite ℝ≥0∞ (x = (currentShared c, currentLocal p₁, currentLocal p₂))
        (Classical.propDecidable _) 1 0) *
        sharedWeight M t c * weightP1b₁ M g₁ t ht p₁ c * weightP1b₂ M g₂ t ht p₂ c := by
  classical
  induction t generalizing x with
  | zero =>
      rw [rollout_zero, PMF.map_apply]
      by_cases hx : x = (c, p₁, p₂)
      · subst hx
        rw [tsum_eq_single (c, p₁, p₂)]
        · simp [mul_assoc]
        · intro y hy
          simp only [infoP1b_initPriv₁, infoP1b_initPriv₂, infoP1b_initComm, ite_eq_right_iff]
          intro h; cases h; exact absurd rfl hy
      · have hx' : x ≠ (currentShared (t := 0) c, currentLocal (t := 0) p₁,
            currentLocal (t := 0) p₂) := hx
        rw [ite_eq_right (hnc := hx'), zero_mul, zero_mul, zero_mul]
        refine tsum_eq_zero_iff.mpr fun y ↦ ?_
        simp only [infoP1b_initPriv₁, infoP1b_initPriv₂, infoP1b_initComm, ite_eq_right_iff]
        rintro ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        exact absurd rfl hx
  | succ s ih =>
      rcases p₁ with ⟨q₁, x₁'⟩
      rcases p₂ with ⟨q₂, x₂'⟩
      rcases c with ⟨c_s, x₀', u⟩
      let ht' := Nat.le_of_succ_le ht
      rw [rollout_succ_eq_stageFullPMF_bind, PMF.bind_apply]
      let z₀ : (X₀ × X × X) × (LocalHistory X s × LocalHistory X s) ×
          HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) s × (U × U) :=
        ((currentShared c_s, currentLocal q₁, currentLocal q₂), (q₁, q₂), c_s, u)
      rw [tsum_eq_single z₀]
      · simp only [z₀, PMF.map_apply, DecentralizedTeam.nextJointState_def, infoP1b_stepPriv₁,
          infoP1b_stepPriv₂, infoP1b_stepIncr]
        rw [stageFullPMF_apply]
        dsimp only
        rw [ih ht', ite_eq_left (hc := rfl), one_mul]
        by_cases hx : x = (x₀', x₁', x₂')
        · subst hx
          have hmain := distPMF_tsum_ite_prod3 M
            (M.stepShared s (currentShared c_s) u)
            (M.stepLocal s (currentLocal q₁) (currentShared c_s) u)
            (M.stepLocal s (currentLocal q₂) (currentShared c_s) u) x₀' x₁' x₂'
            (P := fun w ↦
              ((x₀', x₁', x₂'), ((q₁, x₁'), (q₂, x₂')), (c_s, (x₀', u))) =
                ((M.stepShared s (currentShared c_s) u w.1,
                  M.stepLocal s (currentLocal q₁) (currentShared c_s) u w.2.1,
                  M.stepLocal s (currentLocal q₂) (currentShared c_s) u w.2.2),
                 ((q₁, M.stepLocal s (currentLocal q₁) (currentShared c_s) u w.2.1),
                  (q₂, M.stepLocal s (currentLocal q₂) (currentShared c_s) u w.2.2)),
                 (c_s, (M.stepShared s (currentShared c_s) u w.1, u))))
            (fun w ↦ by
              constructor
              · intro h
                exact ⟨congrArg (·.1.1) h, congrArg (·.1.2.1) h, congrArg (·.1.2.2) h⟩
              · rintro ⟨h0, h1, h2⟩
                simp [h0, h1, h2])
          have h2 : @ite ℝ≥0∞
              ((x₀', x₁', x₂') = (currentShared (t := s + 1) (c_s, (x₀', u)),
                currentLocal (t := s + 1) (q₁, x₁'), currentLocal (t := s + 1) (q₂, x₂')))
              (Classical.propDecidable _) 1 0 = 1 := ite_eq_left (hc := rfl)
          rw [h2, one_mul, sharedWeight_succ, weightP1b₁_succ, weightP1b₂_succ]
          trans (sharedWeight M s c_s * weightP1b₁ M g₁ s ht' q₁ c_s *
              weightP1b₂ M g₂ s ht' q₂ c_s * g₁ ⟨s, ht⟩ q₁ c_s u.1 *
              g₂ ⟨s, ht⟩ q₂ c_s u.2) *
              ((M.distShared.map (M.stepShared s (currentShared c_s) u)) x₀' *
                (M.distLocal.map (M.stepLocal s (currentLocal q₁) (currentShared c_s) u)) x₁' *
                (M.distLocal.map (M.stepLocal s (currentLocal q₂) (currentShared c_s) u)) x₂')
          · congr 1
            convert hmain
          · simp_rw [PMF.map_apply]
            ac_rfl
        · have hzero : ∀ w : W₀ × W × W,
              (if (x, ((q₁, x₁'), (q₂, x₂')), (c_s, (x₀', u))) =
                ((M.stepShared s (currentShared c_s) u w.1,
                  M.stepLocal s (currentLocal q₁) (currentShared c_s) u w.2.1,
                  M.stepLocal s (currentLocal q₂) (currentShared c_s) u w.2.2),
                 ((q₁, M.stepLocal s (currentLocal q₁) (currentShared c_s) u w.2.1),
                  (q₂, M.stepLocal s (currentLocal q₂) (currentShared c_s) u w.2.2)),
                 (c_s, (M.stepShared s (currentShared c_s) u w.1, u))) then
                M.distPMF w else 0) = 0 := by
            intro w
            rw [ite_eq_right_iff]
            rintro ⟨rfl, ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ⟨_, ⟨rfl, _⟩⟩⟩
            exact absurd rfl hx
          have h2 : @ite ℝ≥0∞
              (x = (currentShared (t := s + 1) (c_s, (x₀', u)),
                currentLocal (t := s + 1) (q₁, x₁'), currentLocal (t := s + 1) (q₂, x₂')))
              (Classical.propDecidable _) 1 0 = 0 := ite_eq_right (hnc := hx)
          rw [h2, zero_mul, zero_mul, zero_mul]
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun w ↦ ?_)
          convert hzero w
      · rintro ⟨x_s, ⟨r₁, r₂⟩, c', u'⟩ hz
        by_cases hx_s : x_s = (currentShared c', currentLocal r₁, currentLocal r₂)
        · subst hx_s
          have hmap :
              (M.distPMF.map fun w ↦
                (M.nextJointState s (currentShared c', currentLocal r₁, currentLocal r₂) u' w,
                 ((infoP1b M).stepPriv₁ s (currentShared c', currentLocal r₁, currentLocal r₂)
                    (r₁, r₂) u' w,
                  (infoP1b M).stepPriv₂ s (currentShared c', currentLocal r₁, currentLocal r₂)
                    (r₁, r₂) u' w),
                 (c', (infoP1b M).stepIncr s (currentShared c', currentLocal r₁, currentLocal r₂)
                    (r₁, r₂) u' w)))
                (x, ((q₁, x₁'), (q₂, x₂')), (c_s, (x₀', u))) = 0 := by
            rw [PMF.map_apply]
            refine tsum_eq_zero_iff.mpr fun w ↦ ?_
            simp only [infoP1b_stepPriv₁, infoP1b_stepPriv₂, infoP1b_stepIncr, ite_eq_right_iff]
            rintro ⟨_, ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩, ⟨rfl, ⟨_, rfl⟩⟩⟩
            exact absurd rfl hz
          rw [hmap, mul_zero]
        · rw [stageFullPMF_apply]
          dsimp only
          rw [ih ht', ite_eq_right (hnc := hx_s), zero_mul, zero_mul, zero_mul, zero_mul,
            zero_mul, zero_mul]

private lemma rollout_infoP1b_inner {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (p₁ p₂ : LocalHistory X t) :
    (∑' x : X₀ × X × X, rollout M (infoP1b M) g₁ g₂ t ht (x, (p₁, p₂), c)) =
      sharedWeight M t c * weightP1b₁ M g₁ t ht p₁ c * weightP1b₂ M g₂ t ht p₂ c := by
  classical
  simp_rw [rollout_infoP1b_eq_mul]
  rw [tsum_eq_single (currentShared c, currentLocal p₁, currentLocal p₂)]
  · rw [ite_eq_left (hc := rfl), one_mul]
  · intro x hx
    rw [ite_eq_right (hnc := hx), zero_mul, zero_mul, zero_mul]

lemma commPMF_infoP1b_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    commPMF M (infoP1b M) g₁ g₂ t ht c =
      sharedWeight M t c *
        (∑' p₁ : LocalHistory X t, weightP1b₁ M g₁ t ht p₁ c) *
        (∑' p₂ : LocalHistory X t, weightP1b₂ M g₂ t ht p₂ c) := by
  rw [commPMF_apply, tsum_prod' (f := fun p : LocalHistory X t × LocalHistory X t ↦
    ∑' x : X₀ × X × X, rollout M (infoP1b M) g₁ g₂ t ht (x, p, c))]
  simp_rw [rollout_infoP1b_inner, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  congr 1
  rw [ENNReal.tsum_mul_left]

private lemma tsum_jointPrivMass_infoP1b_ne_zero {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1b M) g₁ g₂ t ht c ≠ 0) :
    (∑' p : LocalHistory X t × LocalHistory X t,
      ∑' x : X₀ × X × X, rollout M (infoP1b M) g₁ g₂ t ht (x, p, c)) ≠ 0 := by
  rwa [tsum_jointPrivMass_eq_commPMF]

private lemma condPriv_infoP1b_spec {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1b M) g₁ g₂ t ht c ≠ 0) :
    condPriv1PMF M (infoP1b M) g₁ g₂ t ht c = agent1BeliefP1b M g₁ t ht c ∧
      condPriv2PMF M (infoP1b M) g₁ g₂ t ht c = agent2BeliefP1b M g₂ t ht c ∧
      ∀ p₁ p₂ : LocalHistory X t,
        condJointPrivPMF M (infoP1b M) g₁ g₂ t ht c (p₁, p₂) =
          condPriv1PMF M (infoP1b M) g₁ g₂ t ht c p₁ *
            condPriv2PMF M (infoP1b M) g₁ g₂ t ht c p₂ := by
  obtain ⟨hw₁, hw₂, hfst, hsnd, hprod⟩ := normalize_prod_eq_mul
    (rollout_infoP1b_inner M g₁ g₂ t ht c)
    (tsum_jointPrivMass_infoP1b_ne_zero M g₁ g₂ t ht c hc)
    (tsum_jointPrivMass_ne_top M (infoP1b M) g₁ g₂ t ht c)
    (sharedWeight_ne_top M t c)
    (tsum_weightP1b₁_ne_top M g₁ t ht c)
    (tsum_weightP1b₂_ne_top M g₂ t ht c)
  have hnorm := condJointPrivPMF_eq_normalize M (infoP1b M) g₁ g₂ t ht c hc
  refine ⟨?_, ?_, fun p₁ p₂ ↦ ?_⟩
  · rw [condPriv1PMF_def, hnorm, hfst, agent1BeliefP1b, dite_eq_left (hc := hw₁)]
  · rw [condPriv2PMF_def, hnorm, hsnd, agent2BeliefP1b, dite_eq_left (hc := hw₂)]
  · rw [condPriv1PMF_def, condPriv2PMF_def, hnorm]
    exact hprod p₁ p₂

/-- Conditional independence of private local histories given common information in `infoP1b` under
any (symmetric or asymmetric) strategy pair $(g_1, g_2)$. -/
theorem condJointPrivPMF_infoP1b_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1b M) g₁ g₂ t ht c ≠ 0)
    (p₁ p₂ : LocalHistory X t) :
    condJointPrivPMF M (infoP1b M) g₁ g₂ t ht c (p₁, p₂) =
      condPriv1PMF M (infoP1b M) g₁ g₂ t ht c p₁ *
        condPriv2PMF M (infoP1b M) g₁ g₂ t ht c p₂ :=
  (condPriv_infoP1b_spec M g₁ g₂ t ht c hc).2.2 p₁ p₂

/-- Strategy separation for agent $1$ in `infoP1b`: whenever $C_t = c$ has positive probability
under $(g_1, g_2)$, agent $1$'s conditional private distribution depends only on $g_1$ and equals
`agent1BeliefP1b M g₁ t ht c`. -/
theorem condPriv1PMF_infoP1b_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1b M) g₁ g₂ t ht c ≠ 0) :
    condPriv1PMF M (infoP1b M) g₁ g₂ t ht c = agent1BeliefP1b M g₁ t ht c :=
  (condPriv_infoP1b_spec M g₁ g₂ t ht c hc).1

/-- Strategy separation for agent $2$ in `infoP1b`: whenever $C_t = c$ has positive probability
under $(g_1, g_2)$, agent $2$'s conditional private distribution depends only on $g_2$ and equals
`agent2BeliefP1b M g₂ t ht c`. -/
theorem condPriv2PMF_infoP1b_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1b M) g₁ g₂ t ht c ≠ 0) :
    condPriv2PMF M (infoP1b M) g₁ g₂ t ht c = agent2BeliefP1b M g₂ t ht c :=
  (condPriv_infoP1b_spec M g₁ g₂ t ht c hc).2.1

/-- Unnormalized marginal local-state weight of agent $1$ at current local state $x_t \in X$ along
common history $c_t$ in `infoP1c`, depending solely on agent $1$'s strategy $g_1$. -/
noncomputable def weightP1c₁ {T : ℕ}
    (g₁ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    (t : ℕ) → t ≤ T → X → HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t → ℝ≥0∞
  | 0, _, x₁, _ => M.initLocal x₁
  | t + 1, ht, x₁', (c, (_, u)) =>
      ∑' x₁ : X,
        weightP1c₁ g₁ t (Nat.le_of_succ_le ht) x₁ c *
          g₁ ⟨t, ht⟩ x₁ c u.1 *
          (M.distLocal.map (M.stepLocal t x₁ (currentShared c) u)) x₁'

/-- Unnormalized marginal local-state weight of agent $2$ at current local state $x_t \in X$ along
common history $c_t$ in `infoP1c`, depending solely on agent $2$'s strategy $g_2$. -/
noncomputable def weightP1c₂ {T : ℕ}
    (g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    (t : ℕ) → t ≤ T → X → HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t → ℝ≥0∞
  | 0, _, x₂, _ => M.initLocal x₂
  | t + 1, ht, x₂', (c, (_, u)) =>
      ∑' x₂ : X,
        weightP1c₂ g₂ t (Nat.le_of_succ_le ht) x₂ c *
          g₂ ⟨t, ht⟩ x₂ c u.2 *
          (M.distLocal.map (M.stepLocal t x₂ (currentShared c) u)) x₂'

@[simp, grind =]
lemma weightP1c₁_zero {T : ℕ}
    (g₁ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (h0 : 0 ≤ T) (x₁ : X) (x₀ : X₀) :
    weightP1c₁ M g₁ 0 h0 x₁ x₀ = M.initLocal x₁ := rfl

@[simp, grind =]
lemma weightP1c₁_succ {T : ℕ}
    (g₁ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t + 1 ≤ T) (x₁' : X)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) (x₀' : X₀) (u : U × U) :
    weightP1c₁ M g₁ (t + 1) ht x₁' (c, (x₀', u)) =
      ∑' x₁ : X,
        weightP1c₁ M g₁ t (Nat.le_of_succ_le ht) x₁ c *
          g₁ ⟨t, ht⟩ x₁ c u.1 *
          (M.distLocal.map (M.stepLocal t x₁ (currentShared c) u)) x₁' := rfl

@[simp, grind =]
lemma weightP1c₂_zero {T : ℕ}
    (g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (h0 : 0 ≤ T) (x₂ : X) (x₀ : X₀) :
    weightP1c₂ M g₂ 0 h0 x₂ x₀ = M.initLocal x₂ := rfl

@[simp, grind =]
lemma weightP1c₂_succ {T : ℕ}
    (g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t + 1 ≤ T) (x₂' : X)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) (x₀' : X₀) (u : U × U) :
    weightP1c₂ M g₂ (t + 1) ht x₂' (c, (x₀', u)) =
      ∑' x₂ : X,
        weightP1c₂ M g₂ t (Nat.le_of_succ_le ht) x₂ c *
          g₂ ⟨t, ht⟩ x₂ c u.2 *
          (M.distLocal.map (M.stepLocal t x₂ (currentShared c) u)) x₂' := rfl

lemma tsum_weightP1c₁_le_one {T : ℕ}
    (g₁ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ∀ (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t),
      (∑' x₁ : X, weightP1c₁ M g₁ t ht x₁ c) ≤ 1
  | 0, _, _ => by simp [weightP1c₁_zero]
  | t + 1, ht, (c, (x₀', u)) => by
      simp_rw [weightP1c₁_succ]
      rw [tsum_comm]
      simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      calc
        (∑' x₁ : X, weightP1c₁ M g₁ t (Nat.le_of_succ_le ht) x₁ c * g₁ ⟨t, ht⟩ x₁ c u.1)
            ≤ ∑' x₁ : X, weightP1c₁ M g₁ t (Nat.le_of_succ_le ht) x₁ c * 1 :=
          tsum_le_tsum fun x₁ ↦ mul_le_mul_right (PMF.coe_le_one _ _) _
        _ = ∑' x₁ : X, weightP1c₁ M g₁ t (Nat.le_of_succ_le ht) x₁ c := by simp
        _ ≤ 1 := tsum_weightP1c₁_le_one g₁ t (Nat.le_of_succ_le ht) c

lemma tsum_weightP1c₁_ne_top {T : ℕ}
    (g₁ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    (∑' x₁ : X, weightP1c₁ M g₁ t ht x₁ c) ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (tsum_weightP1c₁_le_one M g₁ t ht c) ENNReal.one_lt_top)

lemma tsum_weightP1c₂_le_one {T : ℕ}
    (g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ∀ (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t),
      (∑' x₂ : X, weightP1c₂ M g₂ t ht x₂ c) ≤ 1
  | 0, _, _ => by simp [weightP1c₂_zero]
  | t + 1, ht, (c, (x₀', u)) => by
      simp_rw [weightP1c₂_succ]
      rw [tsum_comm]
      simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      calc
        (∑' x₂ : X, weightP1c₂ M g₂ t (Nat.le_of_succ_le ht) x₂ c * g₂ ⟨t, ht⟩ x₂ c u.2)
            ≤ ∑' x₂ : X, weightP1c₂ M g₂ t (Nat.le_of_succ_le ht) x₂ c * 1 :=
          tsum_le_tsum fun x₂ ↦ mul_le_mul_right (PMF.coe_le_one _ _) _
        _ = ∑' x₂ : X, weightP1c₂ M g₂ t (Nat.le_of_succ_le ht) x₂ c := by simp
        _ ≤ 1 := tsum_weightP1c₂_le_one g₂ t (Nat.le_of_succ_le ht) c

lemma tsum_weightP1c₂_ne_top {T : ℕ}
    (g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    (∑' x₂ : X, weightP1c₂ M g₂ t ht x₂ c) ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (tsum_weightP1c₂_le_one M g₂ t ht c) ENNReal.one_lt_top)

/-- Single-agent belief distribution of agent $1$ over `X` given common history $c$ in `infoP1c`,
constructed solely from agent $1$'s strategy $g_1$ via `PMF.normalize`. -/
noncomputable def agent1BeliefP1c {T : ℕ}
    (g₁ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) : PMF X :=
  @dite (PMF X)
    ((∑' x₁ : X, weightP1c₁ M g₁ t ht x₁ c) ≠ 0)
    (Classical.propDecidable _)
    (fun hw ↦
      PMF.normalize (fun x₁ ↦ weightP1c₁ M g₁ t ht x₁ c) hw (tsum_weightP1c₁_ne_top M g₁ t ht c))
    (fun _ ↦ M.initLocal)

/-- Single-agent belief distribution of agent $2$ over `X` given common history $c$ in `infoP1c`,
constructed solely from agent $2$'s strategy $g_2$ via `PMF.normalize`. -/
noncomputable def agent2BeliefP1c {T : ℕ}
    (g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) : PMF X :=
  @dite (PMF X)
    ((∑' x₂ : X, weightP1c₂ M g₂ t ht x₂ c) ≠ 0)
    (Classical.propDecidable _)
    (fun hw ↦
      PMF.normalize (fun x₂ ↦ weightP1c₂ M g₂ t ht x₂ c) hw (tsum_weightP1c₂_ne_top M g₂ t ht c))
    (fun _ ↦ M.initLocal)

/-- Exact rollout factorization for `infoP1c`: for any strategy pair $(g_1, g_2)$ and step
$t \le T$, the joint rollout probability factors into a state-consistency indicator, the shared
trajectory weight, agent $1$'s marginal weight (depending only on $g_1$), and agent $2$'s marginal
weight (depending only on $g_2$). -/
theorem rollout_infoP1c_eq_mul {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (x : X₀ × X × X) (x₁ x₂ : X)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    rollout M (infoP1c M) g₁ g₂ t ht (x, (x₁, x₂), c) =
      (@ite ℝ≥0∞ (x = (currentShared c, x₁, x₂)) (Classical.propDecidable _) 1 0) *
        sharedWeight M t c * weightP1c₁ M g₁ t ht x₁ c * weightP1c₂ M g₂ t ht x₂ c := by
  classical
  induction t generalizing x x₁ x₂ with
  | zero =>
      rw [rollout_zero, PMF.map_apply]
      by_cases hx : x = (c, x₁, x₂)
      · subst hx
        rw [tsum_eq_single (c, x₁, x₂)]
        · simp [mul_assoc]
        · intro y hy
          simp only [infoP1c_initPriv₁, infoP1c_initPriv₂, infoP1c_initComm, ite_eq_right_iff]
          intro h; cases h; exact absurd rfl hy
      · have hx' : x ≠ (currentShared (t := 0) c, x₁, x₂) := hx
        rw [ite_eq_right (hnc := hx'), zero_mul, zero_mul, zero_mul]
        refine tsum_eq_zero_iff.mpr fun y ↦ ?_
        simp only [infoP1c_initPriv₁, infoP1c_initPriv₂, infoP1c_initComm, ite_eq_right_iff]
        rintro ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        exact absurd rfl hx
  | succ s ih =>
      rcases c with ⟨c_s, x₀', u⟩
      let ht' := Nat.le_of_succ_le ht
      rw [rollout_succ_eq_stageFullPMF_bind, PMF.bind_apply]
      by_cases hx : x = (x₀', x₁, x₂)
      · subst hx
        let e : (X × X) ×
            ((X₀ × X × X) × HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) s × (U × U)) ≃
            (X₀ × X × X) × (X × X) × HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) s × (U × U) :=
          { toFun := fun ⟨p, y, c', u'⟩ ↦ (y, p, c', u')
            invFun := fun ⟨y, p, c', u'⟩ ↦ (p, y, c', u')
            left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
        rw [← Equiv.tsum_eq e, tsum_prod']
        have hslice : ∀ r : X × X,
            (∑' ycu : (X₀ × X × X) × HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) s × (U × U),
              stageFullPMF M (infoP1c M) g₁ g₂ ⟨s, ht⟩ (e (r, ycu)) *
                (M.distPMF.map fun w ↦
                  (M.nextJointState s (e (r, ycu)).1 (e (r, ycu)).2.2.2 w,
                   ((infoP1c M).stepPriv₁ s (e (r, ycu)).1 (e (r, ycu)).2.1 (e (r, ycu)).2.2.2 w,
                    (infoP1c M).stepPriv₂ s (e (r, ycu)).1 (e (r, ycu)).2.1 (e (r, ycu)).2.2.2 w),
                   ((e (r, ycu)).2.2.1,
                    (infoP1c M).stepIncr s (e (r, ycu)).1 (e (r, ycu)).2.1 (e (r, ycu)).2.2.2 w)))
                  ((x₀', x₁, x₂), (x₁, x₂), (c_s, (x₀', u)))) =
              (sharedWeight M s c_s *
                (M.distShared.map (M.stepShared s (currentShared c_s) u)) x₀') *
                ((weightP1c₁ M g₁ s ht' r.1 c_s * g₁ ⟨s, ht⟩ r.1 c_s u.1 *
                  (M.distLocal.map (M.stepLocal s r.1 (currentShared c_s) u)) x₁) *
                (weightP1c₂ M g₂ s ht' r.2 c_s * g₂ ⟨s, ht⟩ r.2 c_s u.2 *
                  (M.distLocal.map (M.stepLocal s r.2 (currentShared c_s) u)) x₂)) := by
          rintro ⟨r₁, r₂⟩
          rw [tsum_eq_single ((currentShared c_s, r₁, r₂), c_s, u)]
          · simp only [e, Equiv.coe_fn_mk, PMF.map_apply, DecentralizedTeam.nextJointState_def,
              infoP1c_stepPriv₁, infoP1c_stepPriv₂, infoP1c_stepIncr]
            rw [stageFullPMF_apply]
            dsimp only
            rw [ih ht', ite_eq_left (hc := rfl), one_mul]
            have hmain := distPMF_tsum_ite_prod3 M
              (M.stepShared s (currentShared c_s) u)
              (M.stepLocal s r₁ (currentShared c_s) u)
              (M.stepLocal s r₂ (currentShared c_s) u) x₀' x₁ x₂
              (P := fun w ↦
                ((x₀', x₁, x₂), (x₁, x₂), (c_s, (x₀', u))) =
                  ((M.stepShared s (currentShared c_s) u w.1,
                    M.stepLocal s r₁ (currentShared c_s) u w.2.1,
                    M.stepLocal s r₂ (currentShared c_s) u w.2.2),
                   (M.stepLocal s r₁ (currentShared c_s) u w.2.1,
                    M.stepLocal s r₂ (currentShared c_s) u w.2.2),
                   (c_s, (M.stepShared s (currentShared c_s) u w.1, u))))
              (fun w ↦ by
                constructor
                · intro h
                  exact ⟨congrArg (·.1.1) h, congrArg (·.1.2.1) h, congrArg (·.1.2.2) h⟩
                · rintro ⟨h0, h1, h2⟩
                  simp [h0, h1, h2])
            trans (sharedWeight M s c_s * weightP1c₁ M g₁ s ht' r₁ c_s *
                weightP1c₂ M g₂ s ht' r₂ c_s * g₁ ⟨s, ht⟩ r₁ c_s u.1 *
                g₂ ⟨s, ht⟩ r₂ c_s u.2) *
                ((M.distShared.map (M.stepShared s (currentShared c_s) u)) x₀' *
                  (M.distLocal.map (M.stepLocal s r₁ (currentShared c_s) u)) x₁ *
                  (M.distLocal.map (M.stepLocal s r₂ (currentShared c_s) u)) x₂)
            · congr 1
            · simp_rw [PMF.map_apply]
              ac_rfl
          · rintro ⟨y, c', u'⟩ hycu
            by_cases hy : y = (currentShared c', r₁, r₂)
            · subst hy
              have hmap :
                  (M.distPMF.map fun w ↦
                    (M.nextJointState s (currentShared c', r₁, r₂) u' w,
                     ((infoP1c M).stepPriv₁ s (currentShared c', r₁, r₂) (r₁, r₂) u' w,
                      (infoP1c M).stepPriv₂ s (currentShared c', r₁, r₂) (r₁, r₂) u' w),
                     (c', (infoP1c M).stepIncr s (currentShared c', r₁, r₂) (r₁, r₂) u' w)))
                    ((x₀', x₁, x₂), (x₁, x₂), (c_s, (x₀', u))) = 0 := by
                rw [PMF.map_apply]
                refine tsum_eq_zero_iff.mpr fun w ↦ ?_
                simp only [infoP1c_stepIncr, ite_eq_right_iff]
                rintro ⟨_, _, ⟨rfl, ⟨_, rfl⟩⟩⟩
                exact absurd rfl hycu
              simp only [e, Equiv.coe_fn_mk]
              rw [hmap, mul_zero]
            · simp only [e, Equiv.coe_fn_mk]
              rw [stageFullPMF_apply]
              dsimp only
              rw [ih ht', ite_eq_right (hnc := hy), zero_mul, zero_mul, zero_mul, zero_mul,
                zero_mul, zero_mul]
        simp_rw [hslice]
        rw [tsum_prod' (f := fun r : X × X ↦
          (sharedWeight M s c_s * (M.distShared.map (M.stepShared s (currentShared c_s) u)) x₀') *
            ((weightP1c₁ M g₁ s ht' r.1 c_s * g₁ ⟨s, ht⟩ r.1 c_s u.1 *
              (M.distLocal.map (M.stepLocal s r.1 (currentShared c_s) u)) x₁) *
            (weightP1c₂ M g₂ s ht' r.2 c_s * g₂ ⟨s, ht⟩ r.2 c_s u.2 *
              (M.distLocal.map (M.stepLocal s r.2 (currentShared c_s) u)) x₂)))]
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right]
        have h1 : @ite ℝ≥0∞
            ((x₀', x₁, x₂) = (currentShared (t := s + 1) (c_s, (x₀', u)), x₁, x₂))
            (Classical.propDecidable _) 1 0 = 1 := ite_eq_left (hc := rfl)
        rw [h1, one_mul, sharedWeight_succ, weightP1c₁_succ, weightP1c₂_succ, ← mul_assoc]
      · have h0 : @ite ℝ≥0∞
            (x = (currentShared (t := s + 1) (c_s, (x₀', u)), x₁, x₂))
            (Classical.propDecidable _) 1 0 = 0 := ite_eq_right (hnc := hx)
        rw [h0, zero_mul, zero_mul, zero_mul]
        refine tsum_eq_zero_iff.mpr fun q ↦ ?_
        have hmap :
            (M.distPMF.map fun w ↦
              (M.nextJointState s q.1 q.2.2.2 w,
               ((infoP1c M).stepPriv₁ s q.1 q.2.1 q.2.2.2 w,
                (infoP1c M).stepPriv₂ s q.1 q.2.1 q.2.2.2 w),
               (q.2.2.1, (infoP1c M).stepIncr s q.1 q.2.1 q.2.2.2 w)))
              (x, (x₁, x₂), (c_s, (x₀', u))) = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun w ↦ ?_
          simp only [DecentralizedTeam.nextJointState_def, infoP1c_stepPriv₁, infoP1c_stepPriv₂,
            infoP1c_stepIncr, ite_eq_right_iff]
          rintro ⟨rfl, ⟨rfl, rfl⟩, ⟨_, ⟨rfl, _⟩⟩⟩
          exact absurd rfl hx
        rw [hmap, mul_zero]

private lemma rollout_infoP1c_inner {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (x₁ x₂ : X) :
    (∑' x : X₀ × X × X, rollout M (infoP1c M) g₁ g₂ t ht (x, (x₁, x₂), c)) =
      sharedWeight M t c * weightP1c₁ M g₁ t ht x₁ c * weightP1c₂ M g₂ t ht x₂ c := by
  classical
  simp_rw [rollout_infoP1c_eq_mul]
  rw [tsum_eq_single (currentShared c, x₁, x₂)]
  · simp
  · intro x hx
    rw [ite_eq_right (hnc := hx), zero_mul, zero_mul, zero_mul]

lemma commPMF_infoP1c_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t) :
    commPMF M (infoP1c M) g₁ g₂ t ht c =
      sharedWeight M t c *
        (∑' x₁ : X, weightP1c₁ M g₁ t ht x₁ c) *
        (∑' x₂ : X, weightP1c₂ M g₂ t ht x₂ c) := by
  rw [commPMF_apply, tsum_prod' (f := fun p : X × X ↦
    ∑' x : X₀ × X × X, rollout M (infoP1c M) g₁ g₂ t ht (x, p, c))]
  simp_rw [rollout_infoP1c_inner, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  congr 1
  rw [ENNReal.tsum_mul_left]

private lemma tsum_jointPrivMass_infoP1c_ne_zero {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1c M) g₁ g₂ t ht c ≠ 0) :
    (∑' p : X × X, ∑' x : X₀ × X × X, rollout M (infoP1c M) g₁ g₂ t ht (x, p, c)) ≠ 0 := by
  rw [← commPMF_apply M (infoP1c M) g₁ g₂ t ht c]
  exact hc

private lemma condPriv_infoP1c_spec {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1c M) g₁ g₂ t ht c ≠ 0) :
    condPriv1PMF M (infoP1c M) g₁ g₂ t ht c = agent1BeliefP1c M g₁ t ht c ∧
      condPriv2PMF M (infoP1c M) g₁ g₂ t ht c = agent2BeliefP1c M g₂ t ht c ∧
      ∀ x₁ x₂ : X,
        condJointPrivPMF M (infoP1c M) g₁ g₂ t ht c (x₁, x₂) =
          condPriv1PMF M (infoP1c M) g₁ g₂ t ht c x₁ *
            condPriv2PMF M (infoP1c M) g₁ g₂ t ht c x₂ := by
  obtain ⟨hw₁, hw₂, hfst, hsnd, hprod⟩ := normalize_prod_eq_mul
    (rollout_infoP1c_inner M g₁ g₂ t ht c)
    (tsum_jointPrivMass_infoP1c_ne_zero M g₁ g₂ t ht c hc)
    (tsum_jointPrivMass_ne_top M (infoP1c M) g₁ g₂ t ht c)
    (sharedWeight_ne_top M t c)
    (tsum_weightP1c₁_ne_top M g₁ t ht c)
    (tsum_weightP1c₂_ne_top M g₂ t ht c)
  have hnorm := condJointPrivPMF_eq_normalize M (infoP1c M) g₁ g₂ t ht c hc
  refine ⟨?_, ?_, fun x₁ x₂ ↦ ?_⟩
  · rw [condPriv1PMF_def, hnorm, hfst, agent1BeliefP1c, dite_eq_left (hc := hw₁)]
  · rw [condPriv2PMF_def, hnorm, hsnd, agent2BeliefP1c, dite_eq_left (hc := hw₂)]
  · rw [condPriv1PMF_def, condPriv2PMF_def, hnorm]
    exact hprod x₁ x₂

/-- Conditional independence of current local states given common information in `infoP1c` under any
(symmetric or asymmetric) strategy pair $(g_1, g_2)$. -/
theorem condJointPrivPMF_infoP1c_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1c M) g₁ g₂ t ht c ≠ 0) (x₁ x₂ : X) :
    condJointPrivPMF M (infoP1c M) g₁ g₂ t ht c (x₁, x₂) =
      condPriv1PMF M (infoP1c M) g₁ g₂ t ht c x₁ *
        condPriv2PMF M (infoP1c M) g₁ g₂ t ht c x₂ :=
  (condPriv_infoP1c_spec M g₁ g₂ t ht c hc).2.2 x₁ x₂

/-- Strategy separation for agent $1$ in `infoP1c`: whenever $C_t = c$ has positive probability
under $(g_1, g_2)$, agent $1$'s conditional private distribution depends only on $g_1$ and equals
`agent1BeliefP1c M g₁ t ht c`. -/
theorem condPriv1PMF_infoP1c_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1c M) g₁ g₂ t ht c ≠ 0) :
    condPriv1PMF M (infoP1c M) g₁ g₂ t ht c = agent1BeliefP1c M g₁ t ht c :=
  (condPriv_infoP1c_spec M g₁ g₂ t ht c hc).1

/-- Strategy separation for agent $2$ in `infoP1c`: whenever $C_t = c$ has positive probability
under $(g_1, g_2)$, agent $2$'s conditional private distribution depends only on $g_2$ and equals
`agent2BeliefP1c M g₂ t ht c`. -/
theorem condPriv2PMF_infoP1c_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t)
    (hc : commPMF M (infoP1c M) g₁ g₂ t ht c ≠ 0) :
    condPriv2PMF M (infoP1c M) g₁ g₂ t ht c = agent2BeliefP1c M g₂ t ht c :=
  (condPriv_infoP1c_spec M g₁ g₂ t ht c hc).2.1

end InfoP1bP1c

end Papers.arxiv_2307_07150
