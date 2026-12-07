module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03082.DomainOfAttraction

/-!
# Certified Safe and Robust Regions of Attraction via Neural Network Verification

This module formalizes Section VI.C of Serry, Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean
under standard Lean axioms: verification-based enlargement of an initial safe robust ROA,
neural-network sublevel ROA certification, genuine-carrier counterexamples and sharp repairs for
target-set containment, and candidate sublevel threshold optimization, reusing
`ProbabilityTheory.sublevelSet`, `verifSublevelSet`, `verifShellSet`, and
`IsInitialSublevelROA` from `DomainOfAttraction`.

## Main declarations

- `Papers.arxiv_2603_03082.EnlargeQuadCondition`, `verifSublevelSet_c2_subset_safe_inter_verif`,
  `mapsTo_verifSublevelSet_c2`, `exists_trajectory_mem_initialROA_of_mem_verifSublevelSet_c2`,
  `verifSublevelSet_c2_subset_safeRobustDOA`, `isSafeRobustROA_enlarge_quad`.
- `Papers.arxiv_2603_03082.NeuralInclusionCondition`, `NeuralDecreaseCondition`,
  `verifSublevelSet_omega1_subset_verifSublevelSet_c2`,
  `verifSublevelSet_omega2_subset_safe_inter_verif`, `mapsTo_verifSublevelSet_omega2`,
  `exists_trajectory_mem_omega1_of_mem_verifSublevelSet_omega2`,
  `verifSublevelSet_omega2_subset_safeRobustDOA`, `isSafeRobustROA_enlarge_neural`,
  `isSafeRobustROA_enlarge_neural_singleton`, `isSafeRobustROA_union_enlarge_neural`.
- `Papers.arxiv_2603_03082.counterexample_lemma26_nonsingleton_ris`,
  `counterexample_lemma26_singleton_empty`.
- `Papers.arxiv_2603_03082.c2ViolationSet`, `candidateC2Bar`, `c1_le_candidateC2Bar`,
  `enlargeQuadCondition_of_lt_candidateC2Bar`, `exists_c2_mem_Ioo_enlargeQuadCondition`,
  `omega1UpperViolationSet`, `candidateOmega1Upper`, `nu_le_c2_of_lt_candidateOmega1Upper`,
  `omega1LowerViolationSet`, `candidateOmega1Lower`,
  `nonneg_of_nonempty_omega1LowerViolationSet`, `candidateOmega1Lower_le_bar`,
  `decrease_on_level_of_mem_Ioo_candidateOmega1`, `exists_omega1_mem_Ioo_decrease_on_level`,
  `omega2ViolationSet`, `candidateOmega2Bar`, `omega1_le_candidateOmega2Bar`,
  `neuralDecreaseCondition_of_lt_candidateOmega2Bar`,
  `exists_omega2_mem_Ioo_neuralDecreaseCondition`.

## Source correspondence

- `\label{sec:NNVerification}`, `\label{assumption:InitialROA}`:
  `ProbabilityTheory.sublevelSet`, `verifSublevelSet`, `verifShellSet`, `IsInitialSublevelROA`
  (`DomainOfAttraction`).
- `\label{sec:EnlargingEllipse}`, `\label{lemma:enlarge_quad}`:
  `EnlargeQuadCondition`, `verifSublevelSet_c2_subset_safe_inter_verif`,
  `mapsTo_verifSublevelSet_c2`, `exists_trajectory_mem_initialROA_of_mem_verifSublevelSet_c2`,
  `verifSublevelSet_c2_subset_safeRobustDOA`, `isSafeRobustROA_enlarge_quad`.
- `\label{sec:enlarge_neural}`, `\label{eq:dW}`:
  `NeuralInclusionCondition`, `NeuralDecreaseCondition`,
  `verifSublevelSet_omega1_subset_verifSublevelSet_c2`,
  `verifSublevelSet_omega2_subset_safe_inter_verif`, `mapsTo_verifSublevelSet_omega2`,
  `exists_trajectory_mem_omega1_of_mem_verifSublevelSet_omega2`,
  `verifSublevelSet_omega2_subset_safeRobustDOA`, `isSafeRobustROA_enlarge_neural`,
  `isSafeRobustROA_enlarge_neural_singleton`, `isSafeRobustROA_union_enlarge_neural`,
  `counterexample_lemma26_nonsingleton_ris`, `counterexample_lemma26_singleton_empty`.
- `\label{sec:CandidateParameters}`: `c2ViolationSet`, `candidateC2Bar`, `c1_le_candidateC2Bar`,
  `enlargeQuadCondition_of_lt_candidateC2Bar`, `c2_sub_mem_Ioo_and_enlargeQuadCondition`,
  `exists_c2_mem_Ioo_enlargeQuadCondition`, `omega1UpperViolationSet`, `candidateOmega1Upper`,
  `nu_le_c2_of_lt_candidateOmega1Upper`, `omega1LowerViolationSet`, `candidateOmega1Lower`,
  `nonneg_of_nonempty_omega1LowerViolationSet`, `candidateOmega1Lower_le_bar`,
  `decrease_on_level_of_mem_Ioo_candidateOmega1`, `omega1_add_mem_Ioo_and_decrease_on_level`,
  `exists_omega1_mem_Ioo_decrease_on_level`, `omega2ViolationSet`, `candidateOmega2Bar`,
  `omega1_le_candidateOmega2Bar`, `neuralDecreaseCondition_of_lt_candidateOmega2Bar`,
  `omega2_sub_mem_Ioo_and_neuralDecreaseCondition`,
  `exists_omega2_mem_Ioo_neuralDecreaseCondition`.

## Formalization Notes

- In `\label{sec:enlarge_neural}` (`ArxiV.tex:1599-1612`), the unlabelled lemma claims that
  $\mathbb{W}_{\omega_2} = \{x \in \mathbb{X}_v : \omega_{\mathrm{nn}}(x) \le \omega_2\}$ is a safe
  robust ROA (requiring $\mathcal{A} \subseteq \mathbb{W}_{\omega_2}$) solely from
  `\eqref{eq:c2w2_inclusion}`, `\eqref{eq:dW}`, and `\label{lemma:enlarge_quad}`. Those hypotheses
  imply safety, forward invariance, and $\mathbb{W}_{\omega_2} \subseteq
  \mathcal{D}_{\mathcal{A}}^{\mathcal{X}}$ (`verifSublevelSet_omega2_subset_safeRobustDOA`), but do
  not force $\mathcal{A} \subseteq \mathbb{W}_{\omega_2}$: for a nonsingleton compact RIS, a
  continuous $\omega_{\mathrm{nn}}$ vanishing at $0 \in \mathcal{A}$ with nonempty sublevel sets can
  certify a strict subset of $\mathcal{A}$ (`counterexample_lemma26_nonsingleton_ris`), and for
  $\mathcal{A} = \{0\}$, $\omega_{\mathrm{nn}} > \omega_2$ gives $\mathbb{W}_{\omega_2} = \emptyset$
  vacuously (`counterexample_lemma26_singleton_empty`). Adding $\mathcal{A} \subseteq
  \mathbb{W}_{\omega_2}$ (`isSafeRobustROA_enlarge_neural`), specializing to a singleton equilibrium
  with continuous $\omega_{\mathrm{nn}}$ on $\mathbb{X}_v$ and nonempty $\mathbb{W}_{\omega_2}$
  (`isSafeRobustROA_enlarge_neural_singleton`), or taking $\mathbb{E}_{c_2} \cup
  \mathbb{W}_{\omega_2}$ (`isSafeRobustROA_union_enlarge_neural`) yields a valid safe robust ROA;
  see `README.md#formalization-notes`.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2603_03082

/-! ### Finite-Time Sublevel Entry and Trajectory Shift Helpers -/

section VerificationHelpers

private theorem mem_safeRobustDOA_of_exists_trajectory_mem {E F : Type*} [PseudoMetricSpace E]
    {f : E × F → E} {W : Set F} {Xcal A : Set E} {x : E}
    (hsafe : ∀ π : ℕ → F, IsAdmissibleDisturbance W π → ∀ k : ℕ, trajectory f x π k ∈ Xcal)
    (henter : ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
      ∃ k₀ : ℕ, trajectory f x π k₀ ∈ safeRobustDOA f W Xcal A) :
    x ∈ safeRobustDOA f W Xcal A := by
  rw [mem_safeRobustDOA]; intro π hπ; refine ⟨hsafe π hπ, ?_⟩
  obtain ⟨k₀, hk₀⟩ := henter π hπ
  have htend' := (mem_safeRobustDOA.mp hk₀ _ (isAdmissibleDisturbance_shift hπ k₀)).2
  have hshift : (fun j : ℕ ↦ Metric.infDist (trajectory f x π (j + k₀)) A) =
      fun j : ℕ ↦ Metric.infDist (trajectory f (trajectory f x π k₀) (fun i ↦ π (k₀ + i)) j) A := by
    ext j; rw [Nat.add_comm j k₀, trajectory_add]
  rwa [← Filter.tendsto_add_atTop_iff_nat k₀, hshift]

private theorem exists_trajectory_mem_verifSublevelSet_of_step_decrease {E F : Type*}
    {f : E × F → E} {W : Set F} {Xv : Set E} {φ : E → ℝ} {a b ε : ℝ} (hε : 0 < ε)
    (hinv : ∀ x ∈ verifSublevelSet Xv φ b, ∀ w ∈ W, f (x, w) ∈ verifSublevelSet Xv φ b)
    (hdec : ∀ x ∈ Xv, ∀ w ∈ W, a ≤ φ x ∧ φ x ≤ b → φ (f (x, w)) - φ x ≤ -ε)
    {x : E} (hx : x ∈ verifSublevelSet Xv φ b) {π : ℕ → F} (hπ : IsAdmissibleDisturbance W π) :
    ∃ k : ℕ, trajectory f x π k ∈ verifSublevelSet Xv φ a := by
  have hπ_mem : ∀ k : ℕ, π k ∈ W := (isAdmissibleDisturbance_def W π).mp hπ
  have htraj_b : ∀ k : ℕ, trajectory f x π k ∈ verifSublevelSet Xv φ b := by
    intro k; induction k with
    | zero => simpa only [trajectory_zero] using hx
    | succ k ih => rw [trajectory_succ]; exact hinv _ ih _ (hπ_mem k)
  by_contra! hnot
  have hgt : ∀ k : ℕ, a < φ (trajectory f x π k) := fun k ↦ by
    have hnotin := hnot k; rw [mem_verifSublevelSet, not_and] at hnotin
    exact lt_of_not_ge (hnotin (mem_verifSublevelSet.mp (htraj_b k)).1)
  have hbound : ∀ k : ℕ, φ (trajectory f x π k) ≤ φ x - (k : ℝ) * ε := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hk_Xv, hk_b⟩ := mem_verifSublevelSet.mp (htraj_b k)
      have hstep := hdec (trajectory f x π k) hk_Xv (π k) (hπ_mem k) ⟨(hgt k).le, hk_b⟩
      rw [trajectory_succ, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((φ x - a) / ε)
  linarith [hbound k, hgt k, (div_lt_iff₀ hε).mp hk]

end VerificationHelpers

/-! ### Enlarging the Initial ROA Through Verification -/

section EnlargingInitialROA

/-- Verification condition on `{x ∈ Xv | c₁ ≤ ν x ∧ ν x ≤ c₂}` ensuring strict decrease
`ν (f (x, w)) - ν x ≤ -ε`, safety `g x < 1`, and domain retention `f (x, w) ∈ Xv`. -/
def EnlargeQuadCondition {E F : Type*} (f : E × F → E) (W : Set F) (Xv : Set E) (g ν : E → ℝ)
    (c₁ c₂ ε : ℝ) : Prop :=
  ∀ x ∈ Xv, ∀ w ∈ W, c₁ ≤ ν x ∧ ν x ≤ c₂ → ν (f (x, w)) - ν x ≤ -ε ∧ g x < 1 ∧ f (x, w) ∈ Xv

theorem enlargeQuadCondition_def {E F : Type*} (f : E × F → E) (W : Set F) (Xv : Set E)
    (g ν : E → ℝ) (c₁ c₂ ε : ℝ) :
    EnlargeQuadCondition f W Xv g ν c₁ c₂ ε ↔
      ∀ x ∈ Xv, ∀ w ∈ W, c₁ ≤ ν x ∧ ν x ≤ c₂ →
        ν (f (x, w)) - ν x ≤ -ε ∧ g x < 1 ∧ f (x, w) ∈ Xv := by exact Iff.rfl

variable {E F : Type*} [PseudoMetricSpace E] {f : E × F → E} {W : Set F} {Xcal Xv A : Set E}
  {g ν : E → ℝ} {c₁ c₂ ε : ℝ}

/-- Under `IsInitialSublevelROA` and `EnlargeQuadCondition`, `verifSublevelSet Xv ν c₂ ⊆ Xcal ∩ Xv`
whenever `W` is nonempty. -/
theorem verifSublevelSet_c2_subset_safe_inter_verif
    (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁) (hg : {x : E | g x < 1} ⊆ Xcal)
    (hW : W.Nonempty) (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε) :
    verifSublevelSet Xv ν c₂ ⊆ Xcal ∩ Xv := by
  intro x hx; obtain ⟨hxXv, hxc₂⟩ := mem_verifSublevelSet.mp hx
  rcases le_or_gt (ν x) c₁ with hxc₁ | hxc₁
  · exact hinit.subset_safe_inter_verif (ProbabilityTheory.mem_sublevelSet_iff.mpr hxc₁)
  · obtain ⟨w, hw⟩ := hW
    exact ⟨hg (((enlargeQuadCondition_def f W Xv g ν c₁ c₂ ε).mp hcond
      x hxXv w hw ⟨hxc₁.le, hxc₂⟩).2.1), hxXv⟩

/-- Forward invariance of `verifSublevelSet Xv ν c₂` under one step of `f(·, W)`. -/
theorem mapsTo_verifSublevelSet_c2 (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁)
    (hc : c₁ < c₂) (hε : 0 < ε) (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε) :
    ∀ x ∈ verifSublevelSet Xv ν c₂, ∀ w ∈ W, f (x, w) ∈ verifSublevelSet Xv ν c₂ := by
  intro x hx w hw; obtain ⟨hxXv, hxc₂⟩ := mem_verifSublevelSet.mp hx
  rcases le_or_gt (ν x) c₁ with hxc₁ | hxc₁
  · have hfw : f (x, w) ∈ ProbabilityTheory.sublevelSet ν c₁ :=
      hinit.mapsTo (ProbabilityTheory.mem_sublevelSet_iff.mpr hxc₁) hw
    rw [hinit.sublevelSet_eq_verifSublevelSet] at hfw
    exact verifSublevelSet_mono Xv ν hc.le hfw
  · obtain ⟨hdec, _, hfwXv⟩ := (enlargeQuadCondition_def f W Xv g ν c₁ c₂ ε).mp hcond
      x hxXv w hw ⟨hxc₁.le, hxc₂⟩
    exact mem_verifSublevelSet.mpr ⟨hfwXv, by linarith [hε]⟩

/-- Every trajectory starting in `verifSublevelSet Xv ν c₂` enters
`ProbabilityTheory.sublevelSet ν c₁` in finite time under any admissible disturbance
sequence. -/
theorem exists_trajectory_mem_initialROA_of_mem_verifSublevelSet_c2
    (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁) (hc : c₁ < c₂) (hε : 0 < ε)
    (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε) :
    ∀ x ∈ verifSublevelSet Xv ν c₂, ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
      ∃ k : ℕ, trajectory f x π k ∈ ProbabilityTheory.sublevelSet ν c₁ := by
  intro x hx π hπ; rw [hinit.sublevelSet_eq_verifSublevelSet]
  exact exists_trajectory_mem_verifSublevelSet_of_step_decrease hε
    (mapsTo_verifSublevelSet_c2 hinit hc hε hcond)
    (fun y hy w hw hr ↦ ((enlargeQuadCondition_def f W Xv g ν c₁ c₂ ε).mp hcond y hy w hw hr).1)
    hx hπ

/-- `verifSublevelSet Xv ν c₂` is contained in `safeRobustDOA f W Xcal A`. -/
theorem verifSublevelSet_c2_subset_safeRobustDOA
    (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁) (hg : {x : E | g x < 1} ⊆ Xcal)
    (hc : c₁ < c₂) (hε : 0 < ε) (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε) :
    verifSublevelSet Xv ν c₂ ⊆ safeRobustDOA f W Xcal A := by
  intro x hx
  have hinv := mapsTo_verifSublevelSet_c2 hinit hc hε hcond
  refine mem_safeRobustDOA_of_exists_trajectory_mem (fun π hπ k ↦ ?_) (fun π hπ ↦ ?_)
  · have hπ_mem : ∀ j : ℕ, π j ∈ W := (isAdmissibleDisturbance_def W π).mp hπ
    have htraj : trajectory f x π k ∈ verifSublevelSet Xv ν c₂ := by
      induction k with
      | zero => simpa only [trajectory_zero] using hx
      | succ k ih => rw [trajectory_succ]; exact hinv _ ih _ (hπ_mem k)
    exact (verifSublevelSet_c2_subset_safe_inter_verif hinit hg ⟨π 0, hπ_mem 0⟩ hcond htraj).1
  · obtain ⟨k₀, hk₀⟩ :=
      exists_trajectory_mem_initialROA_of_mem_verifSublevelSet_c2 hinit hc hε hcond x hx π hπ
    exact ⟨k₀, hinit.subset_safeRobustDOA hk₀⟩

/-- Under `IsInitialSublevelROA` and `EnlargeQuadCondition`, `verifSublevelSet Xv ν c₂` is a safe
robust ROA to `A` within `Xcal`. -/
theorem isSafeRobustROA_enlarge_quad (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁)
    (hg : {x : E | g x < 1} ⊆ Xcal) (hc : c₁ < c₂) (hε : 0 < ε)
    (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε) :
    IsSafeRobustROA f W Xcal A (verifSublevelSet Xv ν c₂) := by
  rw [isSafeRobustROA_def]
  refine ⟨verifSublevelSet_c2_subset_safeRobustDOA hinit hg hc hε hcond, ?_,
    mapsTo_verifSublevelSet_c2 hinit hc hε hcond⟩
  have hA : A ⊆ verifSublevelSet Xv ν c₁ := by
    rw [← hinit.sublevelSet_eq_verifSublevelSet]; exact hinit.target_subset
  exact hA.trans (verifSublevelSet_mono Xv ν hc.le)

end EnlargingInitialROA

/-! ### Neural Network ROAs via Verification -/

section EnlargingNeuralROA

/-- Sublevel inclusion and one-step bound condition on `verifSublevelSet Xv ωnn ω₁`: for every
`(x, w) ∈ Xv × W` with `ωnn x ≤ ω₁`, both `ν x ≤ c₂` and `ωnn (f (x, w)) ≤ ω₂` hold. -/
def NeuralInclusionCondition {E F : Type*} (f : E × F → E) (W : Set F) (Xv : Set E)
    (ν ωnn : E → ℝ) (c₂ ω₁ ω₂ : ℝ) : Prop :=
  ∀ x ∈ Xv, ∀ w ∈ W, ωnn x ≤ ω₁ → ν x ≤ c₂ ∧ ωnn (f (x, w)) ≤ ω₂

theorem neuralInclusionCondition_def {E F : Type*} (f : E × F → E) (W : Set F) (Xv : Set E)
    (ν ωnn : E → ℝ) (c₂ ω₁ ω₂ : ℝ) :
    NeuralInclusionCondition f W Xv ν ωnn c₂ ω₁ ω₂ ↔
      ∀ x ∈ Xv, ∀ w ∈ W, ωnn x ≤ ω₁ → ν x ≤ c₂ ∧ ωnn (f (x, w)) ≤ ω₂ := by exact Iff.rfl

/-- Neural Lyapunov decrease, safety, and verification-domain retention condition on the closed
shell `{x ∈ Xv | ω₁ ≤ ωnn x ∧ ωnn x ≤ ω₂}`. -/
def NeuralDecreaseCondition {E F : Type*} (f : E × F → E) (W : Set F) (Xv : Set E)
    (g ωnn : E → ℝ) (ω₁ ω₂ ε : ℝ) : Prop :=
  ∀ x ∈ Xv, ∀ w ∈ W, ω₁ ≤ ωnn x ∧ ωnn x ≤ ω₂ →
    ωnn (f (x, w)) - ωnn x ≤ -ε ∧ g x < 1 ∧ f (x, w) ∈ Xv

theorem neuralDecreaseCondition_def {E F : Type*} (f : E × F → E) (W : Set F) (Xv : Set E)
    (g ωnn : E → ℝ) (ω₁ ω₂ ε : ℝ) :
    NeuralDecreaseCondition f W Xv g ωnn ω₁ ω₂ ε ↔
      ∀ x ∈ Xv, ∀ w ∈ W, ω₁ ≤ ωnn x ∧ ωnn x ≤ ω₂ →
        ωnn (f (x, w)) - ωnn x ≤ -ε ∧ g x < 1 ∧ f (x, w) ∈ Xv := by exact Iff.rfl

/-- Under `NeuralInclusionCondition` and nonempty `W`, `verifSublevelSet Xv ωnn ω₁ ⊆
verifSublevelSet Xv ν c₂`. -/
theorem verifSublevelSet_omega1_subset_verifSublevelSet_c2 {E F : Type*} {f : E × F → E}
    {W : Set F} {Xv : Set E} {ν ωnn : E → ℝ} {c₂ ω₁ ω₂ : ℝ} (hW : W.Nonempty)
    (hinc : NeuralInclusionCondition f W Xv ν ωnn c₂ ω₁ ω₂) :
    verifSublevelSet Xv ωnn ω₁ ⊆ verifSublevelSet Xv ν c₂ := by
  intro x hx; obtain ⟨hxXv, hxω₁⟩ := mem_verifSublevelSet.mp hx; obtain ⟨w, hw⟩ := hW
  exact mem_verifSublevelSet.mpr
    ⟨hxXv, ((neuralInclusionCondition_def f W Xv ν ωnn c₂ ω₁ ω₂).mp hinc x hxXv w hw hxω₁).1⟩

variable {E F : Type*} [PseudoMetricSpace E] {f : E × F → E} {W : Set F} {Xcal Xv A : Set E}
  {g ν ωnn : E → ℝ} {c₁ c₂ ω₁ ω₂ ε ε' : ℝ}

/-- Under the two-stage verification conditions and nonempty `W`,
`verifSublevelSet Xv ωnn ω₂ ⊆ Xcal ∩ Xv`. -/
theorem verifSublevelSet_omega2_subset_safe_inter_verif
    (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁) (hg : {x : E | g x < 1} ⊆ Xcal)
    (hW : W.Nonempty) (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε)
    (hinc : NeuralInclusionCondition f W Xv ν ωnn c₂ ω₁ ω₂)
    (hdec : NeuralDecreaseCondition f W Xv g ωnn ω₁ ω₂ ε') :
    verifSublevelSet Xv ωnn ω₂ ⊆ Xcal ∩ Xv := by
  intro x hx; obtain ⟨hxXv, hxω₂⟩ := mem_verifSublevelSet.mp hx
  rcases le_or_gt (ωnn x) ω₁ with hxω₁ | hxω₁
  · exact verifSublevelSet_c2_subset_safe_inter_verif hinit hg hW hcond
      (verifSublevelSet_omega1_subset_verifSublevelSet_c2 hW hinc
        (mem_verifSublevelSet.mpr ⟨hxXv, hxω₁⟩))
  · obtain ⟨w, hw⟩ := hW
    exact ⟨hg (((neuralDecreaseCondition_def f W Xv g ωnn ω₁ ω₂ ε').mp hdec
      x hxXv w hw ⟨hxω₁.le, hxω₂⟩).2.1), hxXv⟩

/-- Forward invariance of `verifSublevelSet Xv ωnn ω₂` under one step of `f(·, W)`. -/
theorem mapsTo_verifSublevelSet_omega2 (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁)
    (hc : c₁ < c₂) (hε : 0 < ε) (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε)
    (hε' : 0 < ε') (hinc : NeuralInclusionCondition f W Xv ν ωnn c₂ ω₁ ω₂)
    (hdec : NeuralDecreaseCondition f W Xv g ωnn ω₁ ω₂ ε') :
    ∀ x ∈ verifSublevelSet Xv ωnn ω₂, ∀ w ∈ W, f (x, w) ∈ verifSublevelSet Xv ωnn ω₂ := by
  intro x hx w hw; obtain ⟨hxXv, hxω₂⟩ := mem_verifSublevelSet.mp hx
  rcases le_or_gt (ωnn x) ω₁ with hxω₁ | hxω₁
  · obtain ⟨hxc₂, hfw_ω₂⟩ :=
      (neuralInclusionCondition_def f W Xv ν ωnn c₂ ω₁ ω₂).mp hinc x hxXv w hw hxω₁
    have hfw_c2 := mapsTo_verifSublevelSet_c2 hinit hc hε hcond x
      (mem_verifSublevelSet.mpr ⟨hxXv, hxc₂⟩) w hw
    exact mem_verifSublevelSet.mpr ⟨(mem_verifSublevelSet.mp hfw_c2).1, hfw_ω₂⟩
  · obtain ⟨hstep, _, hfwXv⟩ :=
      (neuralDecreaseCondition_def f W Xv g ωnn ω₁ ω₂ ε').mp hdec x hxXv w hw ⟨hxω₁.le, hxω₂⟩
    exact mem_verifSublevelSet.mpr ⟨hfwXv, by linarith [hε']⟩

/-- Every trajectory starting in `verifSublevelSet Xv ωnn ω₂` enters `verifSublevelSet Xv ωnn ω₁`
in finite time under any admissible disturbance sequence. -/
theorem exists_trajectory_mem_omega1_of_mem_verifSublevelSet_omega2
    (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁) (hc : c₁ < c₂) (hε : 0 < ε)
    (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε) (hε' : 0 < ε')
    (hinc : NeuralInclusionCondition f W Xv ν ωnn c₂ ω₁ ω₂)
    (hdec : NeuralDecreaseCondition f W Xv g ωnn ω₁ ω₂ ε') :
    ∀ x ∈ verifSublevelSet Xv ωnn ω₂, ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
      ∃ k : ℕ, trajectory f x π k ∈ verifSublevelSet Xv ωnn ω₁ := by
  intro x hx π hπ
  exact exists_trajectory_mem_verifSublevelSet_of_step_decrease hε'
    (mapsTo_verifSublevelSet_omega2 hinit hc hε hcond hε' hinc hdec)
    (fun y hy w hw hr ↦
      ((neuralDecreaseCondition_def f W Xv g ωnn ω₁ ω₂ ε').mp hdec y hy w hw hr).1)
    hx hπ

/-- `verifSublevelSet Xv ωnn ω₂` is contained in `safeRobustDOA f W Xcal A`. -/
theorem verifSublevelSet_omega2_subset_safeRobustDOA
    (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁) (hg : {x : E | g x < 1} ⊆ Xcal)
    (hc : c₁ < c₂) (hε : 0 < ε) (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε)
    (hε' : 0 < ε') (hinc : NeuralInclusionCondition f W Xv ν ωnn c₂ ω₁ ω₂)
    (hdec : NeuralDecreaseCondition f W Xv g ωnn ω₁ ω₂ ε') :
    verifSublevelSet Xv ωnn ω₂ ⊆ safeRobustDOA f W Xcal A := by
  intro x hx
  have hinv := mapsTo_verifSublevelSet_omega2 hinit hc hε hcond hε' hinc hdec
  refine mem_safeRobustDOA_of_exists_trajectory_mem (fun π hπ k ↦ ?_) (fun π hπ ↦ ?_)
  · have hπ_mem : ∀ j : ℕ, π j ∈ W := (isAdmissibleDisturbance_def W π).mp hπ
    have htraj : trajectory f x π k ∈ verifSublevelSet Xv ωnn ω₂ := by
      induction k with
      | zero => simpa only [trajectory_zero] using hx
      | succ k ih => rw [trajectory_succ]; exact hinv _ ih _ (hπ_mem k)
    exact (verifSublevelSet_omega2_subset_safe_inter_verif
      hinit hg ⟨π 0, hπ_mem 0⟩ hcond hinc hdec htraj).1
  · have hπ_mem : ∀ j : ℕ, π j ∈ W := (isAdmissibleDisturbance_def W π).mp hπ
    obtain ⟨k₀, hk₀⟩ := exists_trajectory_mem_omega1_of_mem_verifSublevelSet_omega2
      hinit hc hε hcond hε' hinc hdec x hx π hπ
    exact ⟨k₀, verifSublevelSet_c2_subset_safeRobustDOA hinit hg hc hε hcond
      (verifSublevelSet_omega1_subset_verifSublevelSet_c2 ⟨π 0, hπ_mem 0⟩ hinc hk₀)⟩

/-- Certified neural-network safe robust ROA theorem: when `A ⊆ verifSublevelSet Xv ωnn ω₂`,
`verifSublevelSet Xv ωnn ω₂` is a safe robust ROA to `A` within `Xcal`. -/
theorem isSafeRobustROA_enlarge_neural (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁)
    (hg : {x : E | g x < 1} ⊆ Xcal) (hc : c₁ < c₂) (hε : 0 < ε)
    (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε) (hε' : 0 < ε')
    (hinc : NeuralInclusionCondition f W Xv ν ωnn c₂ ω₁ ω₂)
    (hdec : NeuralDecreaseCondition f W Xv g ωnn ω₁ ω₂ ε')
    (hA : A ⊆ verifSublevelSet Xv ωnn ω₂) :
    IsSafeRobustROA f W Xcal A (verifSublevelSet Xv ωnn ω₂) := by
  rw [isSafeRobustROA_def]
  exact ⟨verifSublevelSet_omega2_subset_safeRobustDOA hinit hg hc hε hcond hε' hinc hdec, hA,
    mapsTo_verifSublevelSet_omega2 hinit hc hε hcond hε' hinc hdec⟩

/-- Singleton-equilibrium neural safe robust ROA theorem: for target `{x_eq}`, if `ωnn` is
continuous on `Xv` and `verifSublevelSet Xv ωnn ω₂` and `W` are nonempty, trajectory attraction
forces `{x_eq} ⊆ verifSublevelSet Xv ωnn ω₂` and certifies `IsSafeRobustROA`. -/
theorem isSafeRobustROA_enlarge_neural_singleton {x_eq : E}
    (hinit : IsInitialSublevelROA f W Xcal Xv {x_eq} ν c₁)
    (hg : {x : E | g x < 1} ⊆ Xcal) (hW : W.Nonempty) (hc : c₁ < c₂) (hε : 0 < ε)
    (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε) (hε' : 0 < ε')
    (hinc : NeuralInclusionCondition f W Xv ν ωnn c₂ ω₁ ω₂)
    (hdec : NeuralDecreaseCondition f W Xv g ωnn ω₁ ω₂ ε')
    (hcont : ContinuousOn ωnn Xv) (hne : (verifSublevelSet Xv ωnn ω₂).Nonempty) :
    IsSafeRobustROA f W Xcal {x_eq} (verifSublevelSet Xv ωnn ω₂) := by
  have hx_eq_Xv : x_eq ∈ Xv := hinit.subset_verif (hinit.target_subset (Set.mem_singleton x_eq))
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨w₀, hw₀⟩ := hW
  let π : ℕ → F := fun _ ↦ w₀
  have hπ : IsAdmissibleDisturbance W π := (isAdmissibleDisturbance_def W π).mpr fun _ ↦ hw₀
  have hinv := mapsTo_verifSublevelSet_omega2 hinit hc hε hcond hε' hinc hdec
  have htraj : ∀ k : ℕ, trajectory f x₀ π k ∈ verifSublevelSet Xv ωnn ω₂ := by
    intro k; induction k with
    | zero => simpa only [trajectory_zero] using hx₀
    | succ k ih => rw [trajectory_succ]; exact hinv _ ih _ hw₀
  have hx₀_doa :=
    verifSublevelSet_omega2_subset_safeRobustDOA hinit hg hc hε hcond hε' hinc hdec hx₀
  have htend_dist :
      Filter.Tendsto (fun k : ℕ ↦ dist (trajectory f x₀ π k) x_eq) Filter.atTop (𝓝 0) := by
    simpa only [Metric.infDist_singleton] using (mem_safeRobustDOA.mp hx₀_doa π hπ).2
  have htend_within :
      Filter.Tendsto (fun k : ℕ ↦ trajectory f x₀ π k) Filter.atTop (𝓝[Xv] x_eq) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_iff_dist_tendsto_zero.mpr htend_dist)
      (Filter.Eventually.of_forall fun k ↦ (mem_verifSublevelSet.mp (htraj k)).1)
  have hle_ω₂ : ωnn x_eq ≤ ω₂ :=
    le_of_tendsto' ((hcont x_eq hx_eq_Xv).tendsto.comp htend_within)
      fun k ↦ (mem_verifSublevelSet.mp (htraj k)).2
  exact isSafeRobustROA_enlarge_neural hinit hg hc hε hcond hε' hinc hdec
    (Set.singleton_subset_iff.mpr (mem_verifSublevelSet.mpr ⟨hx_eq_Xv, hle_ω₂⟩))

/-- Unconditional union safe robust ROA theorem: `verifSublevelSet Xv ν c₂ ∪
verifSublevelSet Xv ωnn ω₂` is always a safe robust ROA to `A` within `Xcal`. -/
theorem isSafeRobustROA_union_enlarge_neural (hinit : IsInitialSublevelROA f W Xcal Xv A ν c₁)
    (hg : {x : E | g x < 1} ⊆ Xcal) (hc : c₁ < c₂) (hε : 0 < ε)
    (hcond : EnlargeQuadCondition f W Xv g ν c₁ c₂ ε) (hε' : 0 < ε')
    (hinc : NeuralInclusionCondition f W Xv ν ωnn c₂ ω₁ ω₂)
    (hdec : NeuralDecreaseCondition f W Xv g ωnn ω₁ ω₂ ε') :
    IsSafeRobustROA f W Xcal A (verifSublevelSet Xv ν c₂ ∪ verifSublevelSet Xv ωnn ω₂) := by
  have hroa_c2 := (isSafeRobustROA_def f W Xcal A (verifSublevelSet Xv ν c₂)).mp
    (isSafeRobustROA_enlarge_quad hinit hg hc hε hcond)
  rw [isSafeRobustROA_def]
  refine ⟨Set.union_subset hroa_c2.1
    (verifSublevelSet_omega2_subset_safeRobustDOA hinit hg hc hε hcond hε' hinc hdec),
    hroa_c2.2.1.trans Set.subset_union_left, ?_⟩
  rintro x (hxc2 | hxω2) w hw
  · exact Or.inl (hroa_c2.2.2 x hxc2 w hw)
  · exact Or.inr (mapsTo_verifSublevelSet_omega2 hinit hc hε hcond hε' hinc hdec x hxω2 w hw)

end EnlargingNeuralROA

/-! ### Genuine-Carrier Counterexamples for Unrepaired Neural Sublevel Verification -/

section NeuralROACounterexamples

private def halfStep (p : ℝ × ℝ) : ℝ := p.1 / 2

private lemma trajectory_halfStep (x : ℝ) (π : ℕ → ℝ) (k : ℕ) :
    trajectory halfStep x π k = (1 / 2 : ℝ) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih => rw [trajectory_succ, ih, halfStep]; ring

private lemma infDist_trajectory_halfStep_Icc_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (x : ℝ) (π : ℕ → ℝ)
    (k : ℕ) :
    Metric.infDist (trajectory halfStep x π k) (Set.Icc (-r₀) r₀) ≤
      expDecayRate (1 / 2) (Metric.infDist x (Set.Icc (-r₀) r₀)) k := by
  obtain ⟨a, ha, hxa⟩ :=
    (isCompact_Icc (a := -r₀) (b := r₀)).exists_infDist_eq_dist ⟨0, by linarith, hr₀⟩ x
  have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hpow1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha' : (1 / 2 : ℝ) ^ k * a ∈ Set.Icc (-r₀) r₀ := ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
  rw [trajectory_halfStep, expDecayRate_def, hxa]
  refine (Metric.infDist_le_dist_of_mem ha').trans_eq ?_
  rw [Real.dist_eq, Real.dist_eq, show (1 / 2 : ℝ) ^ k * x - (1 / 2 : ℝ) ^ k * a =
    (1 / 2 : ℝ) ^ k * (x - a) by ring, abs_mul, abs_of_nonneg hpow0, mul_comm]

private lemma sublevelSet_sq_one_sixteenth :
    ProbabilityTheory.sublevelSet (fun x : ℝ ↦ x ^ 2) (1 / 16 : ℝ) =
      Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
  ext x; rw [ProbabilityTheory.mem_sublevelSet_iff, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

private lemma safeSet_half_sq_lt_one : {x : ℝ | (x / 2) ^ 2 < 1} = Set.Ioo (-2 : ℝ) 2 := by
  ext x; change (x / 2) ^ 2 < 1 ↔ x ∈ Set.Ioo (-2 : ℝ) 2; rw [Set.mem_Ioo]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

private lemma enlargeQuadCondition_halfStep :
    EnlargeQuadCondition halfStep ({0} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
      (fun x : ℝ ↦ (x / 2) ^ 2) (fun x : ℝ ↦ x ^ 2) (1 / 16) (1 / 4) (1 / 32) := by
  rw [enlargeQuadCondition_def]; rintro x ⟨hx1, hx2⟩ _ _ ⟨hc1, hc2⟩
  exact ⟨by dsimp only [halfStep]; nlinarith, by nlinarith,
    by dsimp only [halfStep]; exact ⟨by linarith, by linarith⟩⟩

/-- Genuine-carrier 1D counterexample with a nonsingleton compact robust invariant set `A` on `ℝ`
satisfying all standing regularity, uniform local exponential $\ell_p$ stability, initial quadratic
ROA, quadratic enlargement, neural inclusion, and neural decrease conditions with continuous `ωnn`
vanishing at `0 ∈ A` and nonempty sublevel sets, yet failing `A ⊆ verifSublevelSet Xv ωnn ω₂` and
`IsSafeRobustROA f W Xcal A (verifSublevelSet Xv ωnn ω₂)`. -/
theorem counterexample_lemma26_nonsingleton_ris :
    ∃ (f : ℝ × ℝ → ℝ) (W : TopologicalSpace.NonemptyCompacts ℝ) (Xcal Xv : Set ℝ)
      (A : TopologicalSpace.NonemptyCompacts ℝ) (g ν ωnn : ℝ → ℝ) (c₁ c₂ ε ω₁ ω₂ ε' : ℝ),
      Continuous f ∧ IsOpen Xcal ∧ {x : ℝ | g x < 1} = Xcal ∧ IsCompact Xv ∧
      (Xcal ∩ Xv).Nonempty ∧ (A : Set ℝ) ⊆ Xv ∧ (¬ ∃ x₀ : ℝ, (A : Set ℝ) = {x₀}) ∧
      IsRobustInvariantSet f (W : Set ℝ) Xcal A ∧
      (∀ p : ℝ, 0 < p → IsUniformlyLocallyLpStable f (W : Set ℝ) Xcal (A : Set ℝ) p) ∧
      IsInitialSublevelROA f (W : Set ℝ) Xcal Xv (A : Set ℝ) ν c₁ ∧ c₁ < c₂ ∧ 0 < ε ∧
      EnlargeQuadCondition f (W : Set ℝ) Xv g ν c₁ c₂ ε ∧ Continuous ωnn ∧
      (∃ a ∈ (A : Set ℝ), ωnn a = 0) ∧ ω₁ < ω₂ ∧ 0 < ε' ∧
      (verifSublevelSet Xv ωnn ω₁).Nonempty ∧ (verifSublevelSet Xv ωnn ω₂).Nonempty ∧
      NeuralInclusionCondition f (W : Set ℝ) Xv ν ωnn c₂ ω₁ ω₂ ∧
      NeuralDecreaseCondition f (W : Set ℝ) Xv g ωnn ω₁ ω₂ ε' ∧
      ¬ ((A : Set ℝ) ⊆ verifSublevelSet Xv ωnn ω₂) ∧
      ¬ IsSafeRobustROA f (W : Set ℝ) Xcal (A : Set ℝ) (verifSublevelSet Xv ωnn ω₂) := by
  let W : TopologicalSpace.NonemptyCompacts ℝ := singletonCompact (0 : ℝ)
  let Xcal : Set ℝ := Set.Ioo (-2 : ℝ) 2
  let Xv : Set ℝ := Set.Icc (-1 : ℝ) 1
  let A : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨Set.Icc (-1 / 4 : ℝ) (1 / 4), isCompact_Icc⟩, Set.nonempty_Icc.mpr (by norm_num)⟩
  have hA_coe : (A : Set ℝ) = Set.Icc (-1 / 4 : ℝ) (1 / 4) := rfl
  have hW_coe : (W : Set ℝ) = {0} := coe_singletonCompact 0
  have hA_ris : IsRobustInvariantSet halfStep (W : Set ℝ) Xcal A := by
    rw [isRobustInvariantSet_def, hA_coe, hW_coe]
    exact ⟨fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun x ⟨hx1, hx2⟩ _ _ ↦ by dsimp only [halfStep]; exact ⟨by linarith, by linarith⟩⟩
  refine ⟨halfStep, W, Xcal, Xv, A, (fun x ↦ (x / 2) ^ 2), (fun x ↦ x ^ 2), (fun x ↦ |x|),
    1 / 16, 1 / 4, 1 / 32, 1 / 16, 1 / 8, 1 / 32, continuous_fst.div_const 2, isOpen_Ioo,
    safeSet_half_sq_lt_one, isCompact_Icc,
    ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, ?_, hA_ris, ?_, ?_,
    by norm_num, by norm_num, hW_coe ▸ enlargeQuadCondition_halfStep, continuous_abs,
    ⟨0, ⟨by norm_num, by norm_num⟩, abs_zero⟩, by norm_num, by norm_num,
    ⟨0, mem_verifSublevelSet.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩,
    ⟨0, mem_verifSublevelSet.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [hA_coe]; exact fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩
  · rintro ⟨x₀, hx₀⟩; rw [hA_coe] at hx₀
    have h1 : (-1 / 4 : ℝ) = x₀ := Set.mem_singleton_iff.mp (hx₀ ▸ ⟨by norm_num, by norm_num⟩)
    have h2 : (1 / 4 : ℝ) = x₀ := Set.mem_singleton_iff.mp (hx₀ ▸ ⟨by norm_num, by norm_num⟩)
    linarith
  · intro p hp
    refine isUniformlyLocallyLpStable_of_expDecay (r := 1) (M := 1) (b := 1 / 2)
      zero_lt_one le_rfl hp (by norm_num) (by norm_num) fun x _ _ π _ k ↦ ?_
    rw [one_mul, hA_coe, show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num]
    exact infDist_trajectory_halfStep_Icc_le (by norm_num) x π k
  · rw [isInitialSublevelROA_def, sublevelSet_sq_one_sixteenth, ← hA_coe]
    refine ⟨fun x hx ↦ ⟨hA_ris.subset_safeSet hx, ?_⟩, ?_⟩
    · rw [hA_coe] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [isSafeRobustROA_def]
      exact ⟨subset_safeRobustDOA_of_isRobustInvariantSet hA_ris, Subset.rfl,
        fun x hx w hw ↦ hA_ris.mapsTo hx hw⟩
  · rw [neuralInclusionCondition_def, hW_coe]; rintro x _ _ _ hxω₁
    obtain ⟨h1, h2⟩ := abs_le.mp hxω₁; refine ⟨by nlinarith, ?_⟩
    dsimp only [halfStep]; rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · rw [neuralDecreaseCondition_def, hW_coe]; rintro x ⟨hx1, hx2⟩ _ _ ⟨_, hω2⟩
    obtain ⟨ha1, ha2⟩ := abs_le.mp hω2
    refine ⟨?_, by nlinarith, by dsimp only [halfStep]; exact ⟨by linarith, by linarith⟩⟩
    dsimp only [halfStep]; rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · intro hsub
    have hle := (mem_verifSublevelSet.mp (hsub (by rw [hA_coe]; exact ⟨by norm_num, le_rfl⟩))).2
    norm_num at hle
  · intro hroa
    have hsub := (isSafeRobustROA_def halfStep (W : Set ℝ) Xcal (A : Set ℝ) _).mp hroa |>.2.1
    have hle := (mem_verifSublevelSet.mp (hsub (by rw [hA_coe]; exact ⟨by norm_num, le_rfl⟩))).2
    norm_num at hle

/-- Companion genuine-carrier 1D counterexample for singleton `A = {0}` showing that when
`verifSublevelSet Xv ωnn ω₂` is empty (`ωnn x = x ^ 2 + 1`, `ω₁ = 0`, `ω₂ = 1 / 2`), all standing,
quadratic-enlargement, neural-inclusion, and neural-decrease hypotheses hold with smooth `ωnn`, yet
`verifSublevelSet Xv ωnn ω₂ = ∅` omits `0` and fails `IsSafeRobustROA`. -/
theorem counterexample_lemma26_singleton_empty :
    ∃ (f : ℝ × ℝ → ℝ) (W : TopologicalSpace.NonemptyCompacts ℝ) (Xcal Xv : Set ℝ)
      (A : TopologicalSpace.NonemptyCompacts ℝ) (g ν ωnn : ℝ → ℝ) (c₁ c₂ ε ω₁ ω₂ ε' : ℝ),
      Continuous f ∧ IsOpen Xcal ∧ {x : ℝ | g x < 1} = Xcal ∧ IsCompact Xv ∧
      (Xcal ∩ Xv).Nonempty ∧ (A : Set ℝ) = {0} ∧ (A : Set ℝ) ⊆ Xv ∧
      IsRobustInvariantSet f (W : Set ℝ) Xcal A ∧
      (∀ p : ℝ, 0 < p → IsUniformlyLocallyLpStable f (W : Set ℝ) Xcal (A : Set ℝ) p) ∧
      IsInitialSublevelROA f (W : Set ℝ) Xcal Xv (A : Set ℝ) ν c₁ ∧ c₁ < c₂ ∧ 0 < ε ∧
      EnlargeQuadCondition f (W : Set ℝ) Xv g ν c₁ c₂ ε ∧ Continuous ωnn ∧
      ω₁ < ω₂ ∧ 0 < ε' ∧ NeuralInclusionCondition f (W : Set ℝ) Xv ν ωnn c₂ ω₁ ω₂ ∧
      NeuralDecreaseCondition f (W : Set ℝ) Xv g ωnn ω₁ ω₂ ε' ∧
      verifSublevelSet Xv ωnn ω₂ = ∅ ∧
      ¬ IsSafeRobustROA f (W : Set ℝ) Xcal (A : Set ℝ) (verifSublevelSet Xv ωnn ω₂) := by
  let Z : TopologicalSpace.NonemptyCompacts ℝ := singletonCompact (0 : ℝ)
  let Xcal : Set ℝ := Set.Ioo (-2 : ℝ) 2
  let Xv : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hZ_coe : (Z : Set ℝ) = {0} := coe_singletonCompact 0
  refine ⟨halfStep, Z, Xcal, Xv, Z, (fun x ↦ (x / 2) ^ 2), (fun x ↦ x ^ 2),
    (fun x ↦ x ^ 2 + 1), 1 / 16, 1 / 4, 1 / 32, 0, 1 / 2, 1 / 32,
    continuous_fst.div_const 2, isOpen_Ioo, safeSet_half_sq_lt_one, isCompact_Icc,
    ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, hZ_coe, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, hZ_coe ▸ enlargeQuadCondition_halfStep,
    (continuous_pow 2).add continuous_const, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hZ_coe]; exact Set.singleton_subset_iff.mpr ⟨by norm_num, by norm_num⟩
  · rw [isRobustInvariantSet_def, hZ_coe]
    refine ⟨Set.singleton_subset_iff.mpr ⟨by norm_num, by norm_num⟩, fun x hx _ _ ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hx, halfStep]; norm_num
  · intro p hp
    refine isUniformlyLocallyLpStable_of_expDecay (r := 1) (M := 1) (b := 1 / 2)
      zero_lt_one le_rfl hp (by norm_num) (by norm_num) fun x _ _ π _ k ↦ ?_
    rw [one_mul, hZ_coe, show ({0} : Set ℝ) = Set.Icc (-(0 : ℝ)) 0 by simp]
    exact infDist_trajectory_halfStep_Icc_le le_rfl x π k
  · rw [isInitialSublevelROA_def, sublevelSet_sq_one_sixteenth, hZ_coe]
    refine ⟨fun x ⟨hx1, hx2⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rw [isSafeRobustROA_def]
    refine ⟨?_, Set.singleton_subset_iff.mpr ⟨by norm_num, by norm_num⟩,
      fun x ⟨hx1, hx2⟩ _ _ ↦ by dsimp only [halfStep]; exact ⟨by linarith, by linarith⟩⟩
    intro x ⟨hx1, hx2⟩; rw [mem_safeRobustDOA]; intro π _
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [trajectory_halfStep]
      have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      have hpow1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact ⟨by nlinarith, by nlinarith⟩
    · have htend0 : Filter.Tendsto (fun k : ℕ ↦ |x| * (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul |x|
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
        (fun _ ↦ Metric.infDist_nonneg) fun k ↦ ?_
      rw [Metric.infDist_singleton, trajectory_halfStep, Real.dist_eq, sub_zero, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k), mul_comm]
  · rw [neuralInclusionCondition_def]; intro x _ _ _ hx; linarith [sq_nonneg x]
  · rw [neuralDecreaseCondition_def]; intro x _ _ _ ⟨_, hx⟩; linarith [sq_nonneg x]
  · ext x; simp only [mem_verifSublevelSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hx; linarith [sq_nonneg x]
  · intro hroa
    have hsub := (isSafeRobustROA_def halfStep (Z : Set ℝ) Xcal (Z : Set ℝ) _).mp hroa |>.2.1
    rw [hZ_coe] at hsub
    have hle := (mem_verifSublevelSet.mp (hsub (Set.mem_singleton 0))).2
    norm_num at hle

end NeuralROACounterexamples

/-! ### Candidate Parameter Thresholds for $c_2$, $\omega_1$, and $\omega_2$ -/

section CandidateParameters

variable {E F : Type*}

/-- Set of level thresholds `c ≥ c₁` at which some `(x, w) ∈ Xv × W` with `ν x = c` violates the
quadratic enlargement condition. -/
def c2ViolationSet (f : E × F → E) (W : Set F) (Xv : Set E) (g ν : E → ℝ) (c₁ ε : ℝ) : Set ℝ :=
  {c : ℝ | c₁ ≤ c ∧ ∃ x ∈ Xv, ∃ w ∈ W,
    ν x = c ∧ (ν (f (x, w)) - ν x > -ε ∨ f (x, w) ∉ Xv ∨ g x ≥ 1)}

theorem c2ViolationSet_def (f : E × F → E) (W : Set F) (Xv : Set E) (g ν : E → ℝ) (c₁ ε : ℝ) :
    c2ViolationSet f W Xv g ν c₁ ε =
      {c : ℝ | c₁ ≤ c ∧ ∃ x ∈ Xv, ∃ w ∈ W,
        ν x = c ∧ (ν (f (x, w)) - ν x > -ε ∨ f (x, w) ∉ Xv ∨ g x ≥ 1)} := by exact rfl

theorem bddBelow_c2ViolationSet (f : E × F → E) (W : Set F) (Xv : Set E) (g ν : E → ℝ)
    (c₁ ε : ℝ) : BddBelow (c2ViolationSet f W Xv g ν c₁ ε) := by
  exact ⟨c₁, fun c hc ↦ ((c2ViolationSet_def f W Xv g ν c₁ ε).symm ▸ hc).1⟩

/-- Critical upper threshold `candidateC2Bar` defined as `sInf (c2ViolationSet ...)`. -/
def candidateC2Bar (f : E × F → E) (W : Set F) (Xv : Set E) (g ν : E → ℝ) (c₁ ε : ℝ) : ℝ :=
  sInf (c2ViolationSet f W Xv g ν c₁ ε)

theorem candidateC2Bar_def (f : E × F → E) (W : Set F) (Xv : Set E) (g ν : E → ℝ) (c₁ ε : ℝ) :
    candidateC2Bar f W Xv g ν c₁ ε = sInf (c2ViolationSet f W Xv g ν c₁ ε) := by exact rfl

/-- When `c2ViolationSet` is nonempty, `c₁ ≤ candidateC2Bar f W Xv g ν c₁ ε`. -/
theorem c1_le_candidateC2Bar {f : E × F → E} {W : Set F} {Xv : Set E} {g ν : E → ℝ} {c₁ ε : ℝ}
    (hne : (c2ViolationSet f W Xv g ν c₁ ε).Nonempty) :
    c₁ ≤ candidateC2Bar f W Xv g ν c₁ ε := by
  rw [candidateC2Bar_def]
  exact le_csInf hne fun c hc ↦ ((c2ViolationSet_def f W Xv g ν c₁ ε).symm ▸ hc).1

/-- Any `c₂ < candidateC2Bar f W Xv g ν c₁ ε` satisfies `EnlargeQuadCondition`. -/
theorem enlargeQuadCondition_of_lt_candidateC2Bar {f : E × F → E} {W : Set F} {Xv : Set E}
    {g ν : E → ℝ} {c₁ c₂ ε : ℝ} (hc₂ : c₂ < candidateC2Bar f W Xv g ν c₁ ε) :
    EnlargeQuadCondition f W Xv g ν c₁ c₂ ε := by
  rw [enlargeQuadCondition_def]; intro x hxXv w hw ⟨hxc₁, hxc₂⟩; by_contra hnot
  have hviol : ν (f (x, w)) - ν x > -ε ∨ f (x, w) ∉ Xv ∨ g x ≥ 1 := by
    rcases not_and_or.mp hnot with h1 | h23
    · exact Or.inl (not_le.mp h1)
    · exact (not_and_or.mp h23).elim (fun h2 ↦ Or.inr (Or.inr (not_lt.mp h2))) (Or.inr ∘ Or.inl)
  have hmem : ν x ∈ c2ViolationSet f W Xv g ν c₁ ε := by
    rw [c2ViolationSet_def]; exact ⟨hxc₁, x, hxXv, w, hw, rfl, hviol⟩
  have hle : candidateC2Bar f W Xv g ν c₁ ε ≤ ν x := by
    rw [candidateC2Bar_def]; exact csInf_le (bddBelow_c2ViolationSet f W Xv g ν c₁ ε) hmem
  linarith [hle, hxc₂, hc₂]

/-- For `δ ∈ (0, candidateC2Bar ... - c₁)`, `c₂ = candidateC2Bar ... - δ` lies in
`(c₁, candidateC2Bar ...)` and satisfies `EnlargeQuadCondition`. -/
theorem c2_sub_mem_Ioo_and_enlargeQuadCondition {f : E × F → E} {W : Set F} {Xv : Set E}
    {g ν : E → ℝ} {c₁ ε δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (candidateC2Bar f W Xv g ν c₁ ε - c₁)) :
    candidateC2Bar f W Xv g ν c₁ ε - δ ∈ Set.Ioo c₁ (candidateC2Bar f W Xv g ν c₁ ε) ∧
      EnlargeQuadCondition f W Xv g ν c₁ (candidateC2Bar f W Xv g ν c₁ ε - δ) ε := by
  have hmem : candidateC2Bar f W Xv g ν c₁ ε - δ ∈ Set.Ioo c₁ (candidateC2Bar f W Xv g ν c₁ ε) :=
    ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  exact ⟨hmem, enlargeQuadCondition_of_lt_candidateC2Bar hmem.2⟩

/-- Whenever `c₁ < candidateC2Bar ...`, there exists `δ > 0` such that `candidateC2Bar ... - δ`
lies in `(c₁, candidateC2Bar ...)` and satisfies `EnlargeQuadCondition`. -/
theorem exists_c2_mem_Ioo_enlargeQuadCondition {f : E × F → E} {W : Set F} {Xv : Set E}
    {g ν : E → ℝ} {c₁ ε : ℝ} (hc : c₁ < candidateC2Bar f W Xv g ν c₁ ε) :
    ∃ δ > 0, candidateC2Bar f W Xv g ν c₁ ε - δ ∈ Set.Ioo c₁ (candidateC2Bar f W Xv g ν c₁ ε) ∧
      EnlargeQuadCondition f W Xv g ν c₁ (candidateC2Bar f W Xv g ν c₁ ε - δ) ε := by
  exact ⟨(candidateC2Bar f W Xv g ν c₁ ε - c₁) / 2, by linarith,
    c2_sub_mem_Ioo_and_enlargeQuadCondition ⟨by linarith, by linarith⟩⟩

/-- Set of neural level values `ω ∈ ℝ` realized by some `x ∈ Xv` with `ν x > c₂`. -/
def omega1UpperViolationSet (Xv : Set E) (ν ωnn : E → ℝ) (c₂ : ℝ) : Set ℝ :=
  {ω : ℝ | ∃ x ∈ Xv, ωnn x = ω ∧ ν x > c₂}

theorem omega1UpperViolationSet_def (Xv : Set E) (ν ωnn : E → ℝ) (c₂ : ℝ) :
    omega1UpperViolationSet Xv ν ωnn c₂ = {ω : ℝ | ∃ x ∈ Xv, ωnn x = ω ∧ ν x > c₂} := by
  exact rfl

theorem bddBelow_omega1UpperViolationSet_of_isCompact [TopologicalSpace E] {Xv : Set E}
    {ν ωnn : E → ℝ} {c₂ : ℝ} (hXv : IsCompact Xv) (hcont : ContinuousOn ωnn Xv) :
    BddBelow (omega1UpperViolationSet Xv ν ωnn c₂) := by
  refine (hXv.image_of_continuousOn hcont).bddBelow.mono fun ω hω ↦ ?_
  rw [omega1UpperViolationSet_def] at hω; obtain ⟨x, hx, rfl, _⟩ := hω
  exact Set.mem_image_of_mem ωnn hx

/-- Critical upper bound `candidateOmega1Upper` defined as `sInf (omega1UpperViolationSet ...)`. -/
def candidateOmega1Upper (Xv : Set E) (ν ωnn : E → ℝ) (c₂ : ℝ) : ℝ :=
  sInf (omega1UpperViolationSet Xv ν ωnn c₂)

theorem candidateOmega1Upper_def (Xv : Set E) (ν ωnn : E → ℝ) (c₂ : ℝ) :
    candidateOmega1Upper Xv ν ωnn c₂ = sInf (omega1UpperViolationSet Xv ν ωnn c₂) := by exact rfl

/-- For `ω₁ < candidateOmega1Upper Xv ν ωnn c₂` under `BddBelow`, `ωnn x ≤ ω₁ → ν x ≤ c₂` on
`Xv`. -/
theorem nu_le_c2_of_lt_candidateOmega1Upper {Xv : Set E} {ν ωnn : E → ℝ} {c₂ ω₁ : ℝ}
    (hbdd : BddBelow (omega1UpperViolationSet Xv ν ωnn c₂))
    (hω₁ : ω₁ < candidateOmega1Upper Xv ν ωnn c₂) :
    ∀ x ∈ Xv, ωnn x ≤ ω₁ → ν x ≤ c₂ := by
  intro x hxXv hxω₁; by_contra hnot
  have hmem : ωnn x ∈ omega1UpperViolationSet Xv ν ωnn c₂ := by
    rw [omega1UpperViolationSet_def]; exact ⟨x, hxXv, rfl, not_le.mp hnot⟩
  have hle : candidateOmega1Upper Xv ν ωnn c₂ ≤ ωnn x := by
    rw [candidateOmega1Upper_def]; exact csInf_le hbdd hmem
  linarith

/-- Set of neural levels `ω ∈ [0, ω₁Bar]` at which some `(x, w) ∈ Xv × W` with `ωnn x = ω`
violates `ωnn (f (x, w)) - ωnn x ≤ -ε`. -/
def omega1LowerViolationSet (f : E × F → E) (W : Set F) (Xv : Set E) (ωnn : E → ℝ)
    (ω₁Bar ε : ℝ) : Set ℝ :=
  {ω : ℝ | 0 ≤ ω ∧ ω ≤ ω₁Bar ∧ ∃ x ∈ Xv, ∃ w ∈ W, ωnn x = ω ∧ ωnn (f (x, w)) - ωnn x > -ε}

theorem omega1LowerViolationSet_def (f : E × F → E) (W : Set F) (Xv : Set E) (ωnn : E → ℝ)
    (ω₁Bar ε : ℝ) :
    omega1LowerViolationSet f W Xv ωnn ω₁Bar ε =
      {ω : ℝ | 0 ≤ ω ∧ ω ≤ ω₁Bar ∧ ∃ x ∈ Xv, ∃ w ∈ W,
        ωnn x = ω ∧ ωnn (f (x, w)) - ωnn x > -ε} := by exact rfl

theorem bddAbove_omega1LowerViolationSet (f : E × F → E) (W : Set F) (Xv : Set E) (ωnn : E → ℝ)
    (ω₁Bar ε : ℝ) : BddAbove (omega1LowerViolationSet f W Xv ωnn ω₁Bar ε) := by
  exact ⟨ω₁Bar, fun ω hω ↦ ((omega1LowerViolationSet_def f W Xv ωnn ω₁Bar ε).symm ▸ hω).2.1⟩

/-- Critical lower bound `candidateOmega1Lower` defined as `sSup (omega1LowerViolationSet ...)`. -/
def candidateOmega1Lower (f : E × F → E) (W : Set F) (Xv : Set E) (ωnn : E → ℝ)
    (ω₁Bar ε : ℝ) : ℝ :=
  sSup (omega1LowerViolationSet f W Xv ωnn ω₁Bar ε)

theorem candidateOmega1Lower_def (f : E × F → E) (W : Set F) (Xv : Set E) (ωnn : E → ℝ)
    (ω₁Bar ε : ℝ) :
    candidateOmega1Lower f W Xv ωnn ω₁Bar ε =
      sSup (omega1LowerViolationSet f W Xv ωnn ω₁Bar ε) := by exact rfl

/-- When `omega1LowerViolationSet` is nonempty, `0 ≤ candidateOmega1Lower f W Xv ωnn ω₁Bar ε`. -/
theorem nonneg_of_nonempty_omega1LowerViolationSet {f : E × F → E} {W : Set F} {Xv : Set E}
    {ωnn : E → ℝ} {ω₁Bar ε : ℝ}
    (hne : (omega1LowerViolationSet f W Xv ωnn ω₁Bar ε).Nonempty) :
    0 ≤ candidateOmega1Lower f W Xv ωnn ω₁Bar ε := by
  obtain ⟨ω, hω⟩ := hne
  have hω0 : 0 ≤ ω := ((omega1LowerViolationSet_def f W Xv ωnn ω₁Bar ε).symm ▸ hω).1
  rw [candidateOmega1Lower_def]
  exact hω0.trans (le_csSup (bddAbove_omega1LowerViolationSet f W Xv ωnn ω₁Bar ε) hω)

/-- When `omega1LowerViolationSet` is nonempty, `candidateOmega1Lower ... ≤ ω₁Bar`. -/
theorem candidateOmega1Lower_le_bar {f : E × F → E} {W : Set F} {Xv : Set E} {ωnn : E → ℝ}
    {ω₁Bar ε : ℝ} (hne : (omega1LowerViolationSet f W Xv ωnn ω₁Bar ε).Nonempty) :
    candidateOmega1Lower f W Xv ωnn ω₁Bar ε ≤ ω₁Bar := by
  rw [candidateOmega1Lower_def]
  exact csSup_le hne fun ω hω ↦ ((omega1LowerViolationSet_def f W Xv ωnn ω₁Bar ε).symm ▸ hω).2.1

/-- For `0 ≤ ω₁` and `candidateOmega1Lower ... < ω₁ ≤ ω₁Bar`, `ωnn (f (x, w)) - ωnn x ≤ -ε` holds
on the level set `ωnn x = ω₁` within `Xv`. -/
theorem decrease_on_level_of_mem_Ioo_candidateOmega1 {f : E × F → E} {W : Set F} {Xv : Set E}
    {ωnn : E → ℝ} {ω₁Bar ω₁ ε : ℝ} (hω₀ : 0 ≤ ω₁)
    (hlow : candidateOmega1Lower f W Xv ωnn ω₁Bar ε < ω₁) (hhigh : ω₁ ≤ ω₁Bar) :
    ∀ x ∈ Xv, ∀ w ∈ W, ωnn x = ω₁ → ωnn (f (x, w)) - ωnn x ≤ -ε := by
  intro x hxXv w hw hxω₁; by_contra hnot
  have hmem : ω₁ ∈ omega1LowerViolationSet f W Xv ωnn ω₁Bar ε := by
    rw [omega1LowerViolationSet_def]; exact ⟨hω₀, hhigh, x, hxXv, w, hw, hxω₁, not_le.mp hnot⟩
  have hle : ω₁ ≤ candidateOmega1Lower f W Xv ωnn ω₁Bar ε := by
    rw [candidateOmega1Lower_def]
    exact le_csSup (bddAbove_omega1LowerViolationSet f W Xv ωnn ω₁Bar ε) hmem
  linarith

/-- For nonempty `omega1LowerViolationSet` and `δ ∈ (0, ω₁Bar - candidateOmega1Lower ...)`,
`ω₁ = candidateOmega1Lower ... + δ` lies in `(candidateOmega1Lower ..., ω₁Bar)` and satisfies
boundary-level decrease. -/
theorem omega1_add_mem_Ioo_and_decrease_on_level {f : E × F → E} {W : Set F} {Xv : Set E}
    {ωnn : E → ℝ} {ω₁Bar ε δ : ℝ}
    (hne : (omega1LowerViolationSet f W Xv ωnn ω₁Bar ε).Nonempty)
    (hδ : δ ∈ Set.Ioo 0 (ω₁Bar - candidateOmega1Lower f W Xv ωnn ω₁Bar ε)) :
    candidateOmega1Lower f W Xv ωnn ω₁Bar ε + δ ∈
        Set.Ioo (candidateOmega1Lower f W Xv ωnn ω₁Bar ε) ω₁Bar ∧
      ∀ x ∈ Xv, ∀ w ∈ W,
        ωnn x = candidateOmega1Lower f W Xv ωnn ω₁Bar ε + δ → ωnn (f (x, w)) - ωnn x ≤ -ε := by
  have hnonneg := nonneg_of_nonempty_omega1LowerViolationSet hne
  have hmem : candidateOmega1Lower f W Xv ωnn ω₁Bar ε + δ ∈
      Set.Ioo (candidateOmega1Lower f W Xv ωnn ω₁Bar ε) ω₁Bar :=
    ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  exact ⟨hmem, decrease_on_level_of_mem_Ioo_candidateOmega1
    (by linarith [hnonneg, hδ.1]) hmem.1 hmem.2.le⟩

/-- When `omega1LowerViolationSet` is nonempty and `candidateOmega1Lower ... < ω₁Bar`, there
exists `δ > 0` such that `candidateOmega1Lower ... + δ ∈ (candidateOmega1Lower ..., ω₁Bar)`
satisfies boundary-level decrease. -/
theorem exists_omega1_mem_Ioo_decrease_on_level {f : E × F → E} {W : Set F} {Xv : Set E}
    {ωnn : E → ℝ} {ω₁Bar ε : ℝ}
    (hne : (omega1LowerViolationSet f W Xv ωnn ω₁Bar ε).Nonempty)
    (hlt : candidateOmega1Lower f W Xv ωnn ω₁Bar ε < ω₁Bar) :
    ∃ δ > 0,
      candidateOmega1Lower f W Xv ωnn ω₁Bar ε + δ ∈
          Set.Ioo (candidateOmega1Lower f W Xv ωnn ω₁Bar ε) ω₁Bar ∧
        ∀ x ∈ Xv, ∀ w ∈ W,
          ωnn x = candidateOmega1Lower f W Xv ωnn ω₁Bar ε + δ → ωnn (f (x, w)) - ωnn x ≤ -ε := by
  exact ⟨(ω₁Bar - candidateOmega1Lower f W Xv ωnn ω₁Bar ε) / 2, by linarith,
    omega1_add_mem_Ioo_and_decrease_on_level hne ⟨by linarith, by linarith⟩⟩

/-- Set of neural level thresholds `ω ≥ ω₁` at which some `(x, w) ∈ Xv × W` with `ωnn x = ω`
violates the neural decrease, safety, or verification-domain retention conditions. -/
def omega2ViolationSet (f : E × F → E) (W : Set F) (Xv : Set E) (g ωnn : E → ℝ) (ω₁ ε : ℝ) :
    Set ℝ :=
  {ω : ℝ | ω₁ ≤ ω ∧ ∃ x ∈ Xv, ∃ w ∈ W,
    ωnn x = ω ∧ (ωnn (f (x, w)) - ωnn x > -ε ∨ f (x, w) ∉ Xv ∨ g x ≥ 1)}

theorem omega2ViolationSet_def (f : E × F → E) (W : Set F) (Xv : Set E) (g ωnn : E → ℝ)
    (ω₁ ε : ℝ) :
    omega2ViolationSet f W Xv g ωnn ω₁ ε =
      {ω : ℝ | ω₁ ≤ ω ∧ ∃ x ∈ Xv, ∃ w ∈ W,
        ωnn x = ω ∧ (ωnn (f (x, w)) - ωnn x > -ε ∨ f (x, w) ∉ Xv ∨ g x ≥ 1)} := by exact rfl

theorem bddBelow_omega2ViolationSet (f : E × F → E) (W : Set F) (Xv : Set E) (g ωnn : E → ℝ)
    (ω₁ ε : ℝ) : BddBelow (omega2ViolationSet f W Xv g ωnn ω₁ ε) := by
  exact ⟨ω₁, fun ω hω ↦ ((omega2ViolationSet_def f W Xv g ωnn ω₁ ε).symm ▸ hω).1⟩

/-- Critical upper threshold `candidateOmega2Bar` defined as `sInf (omega2ViolationSet ...)`. -/
def candidateOmega2Bar (f : E × F → E) (W : Set F) (Xv : Set E) (g ωnn : E → ℝ) (ω₁ ε : ℝ) : ℝ :=
  sInf (omega2ViolationSet f W Xv g ωnn ω₁ ε)

theorem candidateOmega2Bar_def (f : E × F → E) (W : Set F) (Xv : Set E) (g ωnn : E → ℝ)
    (ω₁ ε : ℝ) :
    candidateOmega2Bar f W Xv g ωnn ω₁ ε = sInf (omega2ViolationSet f W Xv g ωnn ω₁ ε) := by
  exact rfl

/-- When `omega2ViolationSet` is nonempty, `ω₁ ≤ candidateOmega2Bar f W Xv g ωnn ω₁ ε`. -/
theorem omega1_le_candidateOmega2Bar {f : E × F → E} {W : Set F} {Xv : Set E} {g ωnn : E → ℝ}
    {ω₁ ε : ℝ} (hne : (omega2ViolationSet f W Xv g ωnn ω₁ ε).Nonempty) :
    ω₁ ≤ candidateOmega2Bar f W Xv g ωnn ω₁ ε := by
  rw [candidateOmega2Bar_def]
  exact le_csInf hne fun ω hω ↦ ((omega2ViolationSet_def f W Xv g ωnn ω₁ ε).symm ▸ hω).1

/-- Any `ω₂ < candidateOmega2Bar f W Xv g ωnn ω₁ ε` satisfies `NeuralDecreaseCondition`. -/
theorem neuralDecreaseCondition_of_lt_candidateOmega2Bar {f : E × F → E} {W : Set F} {Xv : Set E}
    {g ωnn : E → ℝ} {ω₁ ω₂ ε : ℝ} (hω₂ : ω₂ < candidateOmega2Bar f W Xv g ωnn ω₁ ε) :
    NeuralDecreaseCondition f W Xv g ωnn ω₁ ω₂ ε := by
  rw [neuralDecreaseCondition_def]; intro x hxXv w hw ⟨hxω₁, hxω₂⟩; by_contra hnot
  have hviol : ωnn (f (x, w)) - ωnn x > -ε ∨ f (x, w) ∉ Xv ∨ g x ≥ 1 := by
    rcases not_and_or.mp hnot with h1 | h23
    · exact Or.inl (not_le.mp h1)
    · exact (not_and_or.mp h23).elim (fun h2 ↦ Or.inr (Or.inr (not_lt.mp h2))) (Or.inr ∘ Or.inl)
  have hmem : ωnn x ∈ omega2ViolationSet f W Xv g ωnn ω₁ ε := by
    rw [omega2ViolationSet_def]; exact ⟨hxω₁, x, hxXv, w, hw, rfl, hviol⟩
  have hle : candidateOmega2Bar f W Xv g ωnn ω₁ ε ≤ ωnn x := by
    rw [candidateOmega2Bar_def]
    exact csInf_le (bddBelow_omega2ViolationSet f W Xv g ωnn ω₁ ε) hmem
  linarith [hle, hxω₂, hω₂]

/-- For `δ ∈ (0, candidateOmega2Bar ... - ω₁)`, `ω₂ = candidateOmega2Bar ... - δ` lies in
`(ω₁, candidateOmega2Bar ...)` and satisfies `NeuralDecreaseCondition`. -/
theorem omega2_sub_mem_Ioo_and_neuralDecreaseCondition {f : E × F → E} {W : Set F} {Xv : Set E}
    {g ωnn : E → ℝ} {ω₁ ε δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 (candidateOmega2Bar f W Xv g ωnn ω₁ ε - ω₁)) :
    candidateOmega2Bar f W Xv g ωnn ω₁ ε - δ ∈
        Set.Ioo ω₁ (candidateOmega2Bar f W Xv g ωnn ω₁ ε) ∧
      NeuralDecreaseCondition f W Xv g ωnn ω₁ (candidateOmega2Bar f W Xv g ωnn ω₁ ε - δ) ε := by
  have hmem : candidateOmega2Bar f W Xv g ωnn ω₁ ε - δ ∈
      Set.Ioo ω₁ (candidateOmega2Bar f W Xv g ωnn ω₁ ε) :=
    ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  exact ⟨hmem, neuralDecreaseCondition_of_lt_candidateOmega2Bar hmem.2⟩

/-- Whenever `ω₁ < candidateOmega2Bar ...`, there exists `δ > 0` such that
`candidateOmega2Bar ... - δ ∈ (ω₁, candidateOmega2Bar ...)` satisfies `NeuralDecreaseCondition`. -/
theorem exists_omega2_mem_Ioo_neuralDecreaseCondition {f : E × F → E} {W : Set F} {Xv : Set E}
    {g ωnn : E → ℝ} {ω₁ ε : ℝ} (hω : ω₁ < candidateOmega2Bar f W Xv g ωnn ω₁ ε) :
    ∃ δ > 0,
      candidateOmega2Bar f W Xv g ωnn ω₁ ε - δ ∈
          Set.Ioo ω₁ (candidateOmega2Bar f W Xv g ωnn ω₁ ε) ∧
        NeuralDecreaseCondition f W Xv g ωnn ω₁ (candidateOmega2Bar f W Xv g ωnn ω₁ ε - δ) ε := by
  exact ⟨(candidateOmega2Bar f W Xv g ωnn ω₁ ε - ω₁) / 2, by linarith,
    omega2_sub_mem_Ioo_and_neuralDecreaseCondition ⟨by linarith, by linarith⟩⟩

end CandidateParameters

end Papers.arxiv_2603_03082

end
