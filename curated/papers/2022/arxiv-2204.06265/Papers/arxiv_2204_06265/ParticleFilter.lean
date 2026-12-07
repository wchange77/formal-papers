module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, and Benoit Macq, "Optimal Intermittent
Particle Filter", arXiv:2204.06265 (v1), https://arxiv.org/abs/2204.06265, DOI
https://doi.org/10.1109/TSP.2022.3179877. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Filtering.EnsembleFilter

/-!
# Log-Domain Intermittent SIR Particle Filter (`arXiv:2204.06265`)

Formalization of Section 2.3.1 of Aspeel, Gouverneur,
Jungers, and Macq (`arXiv:2204.06265v1`): log-sum-exp stabilized weight normalization
`logDomainWeights`, skipped correction outside the measurement schedule `ts`
(`intermittentLogWeightUpdate`), weighted target estimation `particleWeightedEstimate`, SIR
resampling `resampleStep`, and ESS-triggered intermittent particle filtering
`intermittentParticleFilter`, together with a concrete `Fin 2` witness contrasting observed and
unobserved time steps.

## Main declarations

- **Log-domain weights and updates**: `Papers.arxiv_2204_06265.logDomainWeights`,
  `logDomainWeights_def`, `logDomainWeights_eq_normalizeWeights_exp`, `logDomainWeights_apply`,
  `logDomainWeights_add_const`, `logDomainWeights_pos`, `isProbDist_logDomainWeights`,
  `logDomainWeights_zero`, `isProbDist_uniform_fin`, `intermittentLogWeightUpdate`,
  `intermittentLogWeightUpdate_def`, `intermittentLogWeightUpdate_of_mem`,
  `intermittentLogWeightUpdate_of_not_mem`,
  `logDomainWeights_intermittentLogWeightUpdate_of_not_mem`,
  `effectiveSampleSize_intermittentLogWeightUpdate_of_not_mem`.
- **Weighted estimate, resampling, and filter recursion**: `particleWeightedEstimate`,
  `particleWeightedEstimate_def`, `particleWeightedEstimate_apply`,
  `particleWeightedEstimate_const`,
  `resampleStep`, `resampleStep_def`, `resampleStep_fst`, `resampleStep_snd`,
  `logDomainWeights_resampleStep_snd`, `isProbDist_logDomainWeights_resampleStep_snd`,
  `intermittentParticleFilterStep`, `intermittentParticleFilterStep_def`,
  `intermittentParticleFilterState`, `intermittentParticleFilter`,
  `intermittentParticleFilter_apply`, `isProbDist_intermittentParticleFilterState`,
  `intermittentParticleFilter_of_forall_not_mem`, `fin2Filter_observed_vs_unobserved`.

## Source correspondence

- `main.tex` (`arXiv:2204.06265v1`), Section 2.3.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06265

open ProbabilityTheory

/-! ### Log-domain intermittent SIR particle filter -/

section ParticleFilter

/-- Log-sum-exp stabilized normalized particle weights from log-weights `logW`. -/
noncomputable def logDomainWeights {P : ℕ} [NeZero P] (logW : Fin P → ℝ) : Fin P → ℝ :=
  normalizeWeights (fun i ↦ Real.exp (logW i - Finset.univ.sup' Finset.univ_nonempty logW))

/-- Definitional unfolding of `logDomainWeights`. -/
lemma logDomainWeights_def {P : ℕ} [NeZero P] (logW : Fin P → ℝ) :
    logDomainWeights logW =
      normalizeWeights
        (fun i ↦ Real.exp (logW i - Finset.univ.sup' Finset.univ_nonempty logW)) := rfl

private lemma normalizeWeights_exp_add_const {P : ℕ} (logW : Fin P → ℝ) (c : ℝ) :
    normalizeWeights (fun i ↦ Real.exp (logW i + c)) =
      normalizeWeights (fun i ↦ Real.exp (logW i)) := by
  ext i; rw [normalizeWeights_apply, normalizeWeights_apply]
  have hc : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  simp_rw [Real.exp_add, ← Finset.sum_mul]; exact mul_div_mul_right _ _ hc

/-- Shifting log-weights by `max logW` leaves normalized exponential weights unchanged. -/
theorem logDomainWeights_eq_normalizeWeights_exp {P : ℕ} [NeZero P] (logW : Fin P → ℝ) :
    logDomainWeights logW = normalizeWeights (fun i ↦ Real.exp (logW i)) := by
  rw [logDomainWeights_def]; simp_rw [sub_eq_add_neg]; exact normalizeWeights_exp_add_const logW _

/-- Pointwise evaluation of `logDomainWeights` as normalized exponentials. -/
@[simp, grind =] lemma logDomainWeights_apply {P : ℕ} [NeZero P] (logW : Fin P → ℝ) (i : Fin P) :
    logDomainWeights logW i = Real.exp (logW i) / ∑ l : Fin P, Real.exp (logW l) := by
  rw [logDomainWeights_eq_normalizeWeights_exp, normalizeWeights_apply]

/-- Shift invariance of `logDomainWeights` under adding a constant `c` to all log-weights. -/
theorem logDomainWeights_add_const {P : ℕ} [NeZero P] (logW : Fin P → ℝ) (c : ℝ) :
    logDomainWeights (fun i ↦ logW i + c) = logDomainWeights logW := by
  rw [logDomainWeights_eq_normalizeWeights_exp, logDomainWeights_eq_normalizeWeights_exp,
    normalizeWeights_exp_add_const]

/-- Every normalized log-domain weight is strictly positive. -/
theorem logDomainWeights_pos {P : ℕ} [NeZero P] (logW : Fin P → ℝ) (i : Fin P) :
    0 < logDomainWeights logW i := by
  rw [logDomainWeights_def]; exact normalizeWeights_pos (fun _ ↦ Real.exp_pos _) i

/-- Normalized log-domain weights form a finite probability distribution. -/
theorem isProbDist_logDomainWeights {P : ℕ} [NeZero P] (logW : Fin P → ℝ) :
    IsProbDist (logDomainWeights logW) := by
  rw [logDomainWeights_def]
  exact isProbDist_normalizeWeights (fun _ ↦ (Real.exp_pos _).le) ⟨0, Real.exp_pos _⟩

/-- Zero log-weights induce the uniform distribution `(P : ℝ)⁻¹` on `Fin P`. -/
theorem logDomainWeights_zero {P : ℕ} [NeZero P] :
    logDomainWeights (fun _ : Fin P ↦ (0 : ℝ)) = fun _ ↦ (P : ℝ)⁻¹ := by
  ext i; simp [Real.exp_zero, one_div]

/-- The uniform weight vector `fun _ : Fin P ↦ (P : ℝ)⁻¹` is a finite probability distribution. -/
theorem isProbDist_uniform_fin {P : ℕ} [NeZero P] : IsProbDist (fun _ : Fin P ↦ (P : ℝ)⁻¹) := by
  rw [← logDomainWeights_zero]; exact isProbDist_logDomainWeights _

private lemma effectiveSampleSize_uniform_fin {P : ℕ} [NeZero P] :
    effectiveSampleSize (fun _ : Fin P ↦ (P : ℝ)⁻¹) = (P : ℝ) := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [effectiveSampleSize_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow]
  field_simp

/-- Intermittent log-weight update: adds `logLik (particles i)` when `t ∈ ts`, skips otherwise. -/
def intermittentLogWeightUpdate {X : Type*} {P : ℕ} (logLik : X → ℝ) (ts : List ℕ) (t : ℕ)
    (particles : Fin P → X) (logW : Fin P → ℝ) : Fin P → ℝ :=
  if t ∈ ts then fun i ↦ logW i + logLik (particles i) else logW

/-- Definitional unfolding of `intermittentLogWeightUpdate`. -/
lemma intermittentLogWeightUpdate_def {X : Type*} {P : ℕ} (logLik : X → ℝ) (ts : List ℕ)
    (t : ℕ) (particles : Fin P → X) (logW : Fin P → ℝ) :
    intermittentLogWeightUpdate logLik ts t particles logW =
      if t ∈ ts then fun i ↦ logW i + logLik (particles i) else logW := rfl

/-- When `t ∈ ts`, `intermittentLogWeightUpdate` adds `logLik (particles i)` to `logW i`. -/
@[simp, grind =] lemma intermittentLogWeightUpdate_of_mem {X : Type*} {P : ℕ} (logLik : X → ℝ)
    {ts : List ℕ} {t : ℕ} (ht : t ∈ ts) (particles : Fin P → X) (logW : Fin P → ℝ) :
    intermittentLogWeightUpdate logLik ts t particles logW =
      fun i ↦ logW i + logLik (particles i) := ite_eq_left_of_eq_true _ _ (eq_true ht)

/-- When `t ∉ ts`, `intermittentLogWeightUpdate` leaves `logW` unchanged. -/
@[simp, grind =] theorem intermittentLogWeightUpdate_of_not_mem {X : Type*} {P : ℕ}
    (logLik : X → ℝ) {ts : List ℕ} {t : ℕ} (ht : t ∉ ts) (particles : Fin P → X)
    (logW : Fin P → ℝ) : intermittentLogWeightUpdate logLik ts t particles logW = logW :=
  ite_eq_right_of_eq_false _ _ (eq_false ht)

/-- Skipping the correction step at `t ∉ ts` preserves `logDomainWeights`. -/
theorem logDomainWeights_intermittentLogWeightUpdate_of_not_mem {X : Type*} {P : ℕ} [NeZero P]
    (logLik : X → ℝ) {ts : List ℕ} {t : ℕ} (ht : t ∉ ts) (particles : Fin P → X)
    (logW : Fin P → ℝ) :
    logDomainWeights (intermittentLogWeightUpdate logLik ts t particles logW) =
      logDomainWeights logW := by rw [intermittentLogWeightUpdate_of_not_mem logLik ht]

/-- Skipping the correction step at `t ∉ ts` preserves `effectiveSampleSize`. -/
theorem effectiveSampleSize_intermittentLogWeightUpdate_of_not_mem {X : Type*} {P : ℕ} [NeZero P]
    (logLik : X → ℝ) {ts : List ℕ} {t : ℕ} (ht : t ∉ ts) (particles : Fin P → X)
    (logW : Fin P → ℝ) :
    effectiveSampleSize
        (logDomainWeights (intermittentLogWeightUpdate logLik ts t particles logW)) =
      effectiveSampleSize (logDomainWeights logW) := by
  rw [logDomainWeights_intermittentLogWeightUpdate_of_not_mem logLik ht]

/-- Weighted particle approximation $\sum_{i=1}^P w_i h(x_t^i)$ of $\mathbb{E}[h(x_t) \mid y]$. -/
def particleWeightedEstimate {X Z : Type*} {P : ℕ} [AddCommMonoid Z] [Module ℝ Z]
    (h : X → Z) (particles : Fin P → X) (w : Fin P → ℝ) : Z :=
  ∑ i : Fin P, w i • h (particles i)

/-- Definitional unfolding of `particleWeightedEstimate`. -/
lemma particleWeightedEstimate_def {X Z : Type*} {P : ℕ} [AddCommMonoid Z] [Module ℝ Z]
    (h : X → Z) (particles : Fin P → X) (w : Fin P → ℝ) :
    particleWeightedEstimate h particles w = ∑ i : Fin P, w i • h (particles i) := rfl

/-- Pointwise formula for `particleWeightedEstimate`. -/
@[simp, grind =] lemma particleWeightedEstimate_apply {X Z : Type*} {P : ℕ} [AddCommMonoid Z]
    [Module ℝ Z] (h : X → Z) (particles : Fin P → X) (w : Fin P → ℝ) :
    particleWeightedEstimate h particles w = ∑ i : Fin P, w i • h (particles i) := rfl

/-- Weighted average of a constant target under a probability distribution equals that constant. -/
theorem particleWeightedEstimate_const {X Z : Type*} {P : ℕ} [AddCommMonoid Z] [Module ℝ Z]
    (c : Z) (particles : Fin P → X) {w : Fin P → ℝ} (hw : IsProbDist w) :
    particleWeightedEstimate (fun _ ↦ c) particles w = c := by
  rw [particleWeightedEstimate_apply, ← Finset.sum_smul, hw.sum_eq_one, one_smul]

/-- Resampling step: draws `particles ∘ ancestor` and resets log-weights to zero. -/
def resampleStep {X : Type*} {P : ℕ} (particles : Fin P → X) (ancestor : Fin P → Fin P) :
    (Fin P → X) × (Fin P → ℝ) := (particles ∘ ancestor, fun _ ↦ 0)

/-- Definitional unfolding of `resampleStep`. -/
lemma resampleStep_def {X : Type*} {P : ℕ} (particles : Fin P → X) (ancestor : Fin P → Fin P) :
    resampleStep particles ancestor = (particles ∘ ancestor, fun _ ↦ 0) := rfl

/-- Resampled particle positions are `particles ∘ ancestor`. -/
@[simp, grind =] lemma resampleStep_fst {X : Type*} {P : ℕ} (particles : Fin P → X)
    (ancestor : Fin P → Fin P) : (resampleStep particles ancestor).1 = particles ∘ ancestor := rfl

/-- Resampled log-weights are reset identically to zero. -/
@[simp, grind =] lemma resampleStep_snd {X : Type*} {P : ℕ} (particles : Fin P → X)
    (ancestor : Fin P → Fin P) : (resampleStep particles ancestor).2 = fun _ ↦ 0 := rfl

/-- After resampling, normalized weights are uniform `(P : ℝ)⁻¹`. -/
theorem logDomainWeights_resampleStep_snd {X : Type*} {P : ℕ} [NeZero P]
    (particles : Fin P → X) (ancestor : Fin P → Fin P) :
    logDomainWeights (resampleStep particles ancestor).2 = fun _ ↦ (P : ℝ)⁻¹ := by
  rw [resampleStep_snd, logDomainWeights_zero]

/-- After resampling, normalized weights form a finite probability distribution. -/
theorem isProbDist_logDomainWeights_resampleStep_snd {X : Type*} {P : ℕ} [NeZero P]
    (particles : Fin P → X) (ancestor : Fin P → Fin P) :
    IsProbDist (logDomainWeights (resampleStep particles ancestor).2) := by
  rw [resampleStep_snd]; exact isProbDist_logDomainWeights _

/-- Single step of the log-domain intermittent SIR particle filter at time `t`. -/
noncomputable def intermittentParticleFilterStep {X Z : Type*} {P : ℕ} [NeZero P]
    [AddCommMonoid Z] [Module ℝ Z] (mutate : (Fin P → X) → (Fin P → X)) (logLik : X → ℝ)
    (ts : List ℕ) (t : ℕ) (h : X → Z) (essThreshold : ℝ)
    (ancestor : (Fin P → ℝ) → Fin P → Fin P) (state : (Fin P → X) × (Fin P → ℝ)) :
    ((Fin P → X) × (Fin P → ℝ)) × Z :=
  let particles' := mutate state.1
  let logW' := intermittentLogWeightUpdate logLik ts t particles' state.2
  let w := logDomainWeights logW'
  (if effectiveSampleSize w < essThreshold * (P : ℝ) then resampleStep particles' (ancestor w)
    else (particles', logW'), particleWeightedEstimate h particles' w)

/-- Definitional unfolding of `intermittentParticleFilterStep`. -/
lemma intermittentParticleFilterStep_def {X Z : Type*} {P : ℕ} [NeZero P]
    [AddCommMonoid Z] [Module ℝ Z] (mutate : (Fin P → X) → (Fin P → X)) (logLik : X → ℝ)
    (ts : List ℕ) (t : ℕ) (h : X → Z) (essThreshold : ℝ)
    (ancestor : (Fin P → ℝ) → Fin P → Fin P) (state : (Fin P → X) × (Fin P → ℝ)) :
    intermittentParticleFilterStep mutate logLik ts t h essThreshold ancestor state =
      let particles' := mutate state.1
      let logW' := intermittentLogWeightUpdate logLik ts t particles' state.2
      let w := logDomainWeights logW'
      (if effectiveSampleSize w < essThreshold * (P : ℝ) then resampleStep particles' (ancestor w)
        else (particles', logW'), particleWeightedEstimate h particles' w) := rfl

/-- Recursive state-and-estimate trace of the log-domain intermittent SIR particle filter. -/
noncomputable def intermittentParticleFilterState {X Z : Type*} {P : ℕ} [NeZero P]
    [AddCommMonoid Z] [Module ℝ Z] (initParticles : Fin P → X)
    (mutate : ℕ → (Fin P → X) → (Fin P → X)) (logLik : ℕ → X → ℝ) (ts : List ℕ) (h : ℕ → X → Z)
    (essThreshold : ℝ) (ancestor : ℕ → (Fin P → ℝ) → Fin P → Fin P) :
    ℕ → ((Fin P → X) × (Fin P → ℝ)) × Z
  | 0 => intermittentParticleFilterStep (mutate 0) (logLik 0) ts 0 (h 0) essThreshold
      (ancestor 0) (initParticles, fun _ ↦ 0)
  | t + 1 => intermittentParticleFilterStep (mutate (t + 1)) (logLik (t + 1)) ts (t + 1)
      (h (t + 1)) essThreshold (ancestor (t + 1))
      (intermittentParticleFilterState initParticles mutate logLik ts h essThreshold ancestor t).1

/-- Base step `t = 0` of `intermittentParticleFilterState`. -/
@[simp, grind =] lemma intermittentParticleFilterState_zero {X Z : Type*} {P : ℕ} [NeZero P]
    [AddCommMonoid Z] [Module ℝ Z] (initParticles : Fin P → X)
    (mutate : ℕ → (Fin P → X) → (Fin P → X)) (logLik : ℕ → X → ℝ) (ts : List ℕ) (h : ℕ → X → Z)
    (essThreshold : ℝ) (ancestor : ℕ → (Fin P → ℝ) → Fin P → Fin P) :
    intermittentParticleFilterState initParticles mutate logLik ts h essThreshold ancestor 0 =
      intermittentParticleFilterStep (mutate 0) (logLik 0) ts 0 (h 0) essThreshold
        (ancestor 0) (initParticles, fun _ ↦ 0) := rfl

/-- Recursive step `t + 1` of `intermittentParticleFilterState`. -/
@[simp, grind =] lemma intermittentParticleFilterState_succ {X Z : Type*} {P : ℕ} [NeZero P]
    [AddCommMonoid Z] [Module ℝ Z] (initParticles : Fin P → X)
    (mutate : ℕ → (Fin P → X) → (Fin P → X)) (logLik : ℕ → X → ℝ) (ts : List ℕ) (h : ℕ → X → Z)
    (essThreshold : ℝ) (ancestor : ℕ → (Fin P → ℝ) → Fin P → Fin P) (t : ℕ) :
    intermittentParticleFilterState initParticles mutate logLik ts h essThreshold ancestor
        (t + 1) =
      intermittentParticleFilterStep (mutate (t + 1)) (logLik (t + 1)) ts (t + 1) (h (t + 1))
        essThreshold (ancestor (t + 1))
        (intermittentParticleFilterState initParticles mutate logLik ts h essThreshold
          ancestor t).1 := rfl

/-- Log-domain intermittent SIR particle filter estimates over `t = 0, ..., T`. -/
noncomputable def intermittentParticleFilter {X Z : Type*} {P : ℕ} [NeZero P]
    [AddCommMonoid Z] [Module ℝ Z] (T : ℕ) (initParticles : Fin P → X)
    (mutate : ℕ → (Fin P → X) → (Fin P → X)) (logLik : ℕ → X → ℝ) (ts : List ℕ) (h : ℕ → X → Z)
    (essThreshold : ℝ) (ancestor : ℕ → (Fin P → ℝ) → Fin P → Fin P) : Fin (T + 1) → Z :=
  fun t ↦
    (intermittentParticleFilterState initParticles mutate logLik ts h essThreshold ancestor t.1).2

/-- Pointwise evaluation of `intermittentParticleFilter`. -/
@[simp, grind =] lemma intermittentParticleFilter_apply {X Z : Type*} {P : ℕ} [NeZero P]
    [AddCommMonoid Z] [Module ℝ Z] (T : ℕ) (initParticles : Fin P → X)
    (mutate : ℕ → (Fin P → X) → (Fin P → X)) (logLik : ℕ → X → ℝ) (ts : List ℕ) (h : ℕ → X → Z)
    (essThreshold : ℝ) (ancestor : ℕ → (Fin P → ℝ) → Fin P → Fin P) (t : Fin (T + 1)) :
    intermittentParticleFilter T initParticles mutate logLik ts h essThreshold ancestor t =
      (intermittentParticleFilterState initParticles mutate logLik ts h
        essThreshold ancestor t.1).2 := rfl

/-- Post-step log-weights of `intermittentParticleFilterState` induce a valid `IsProbDist`. -/
theorem isProbDist_intermittentParticleFilterState {X Z : Type*} {P : ℕ} [NeZero P]
    [AddCommMonoid Z] [Module ℝ Z] (initParticles : Fin P → X)
    (mutate : ℕ → (Fin P → X) → (Fin P → X)) (logLik : ℕ → X → ℝ) (ts : List ℕ) (h : ℕ → X → Z)
    (essThreshold : ℝ) (ancestor : ℕ → (Fin P → ℝ) → Fin P → Fin P) (t : ℕ) :
    IsProbDist (logDomainWeights (intermittentParticleFilterState initParticles mutate logLik ts h
      essThreshold ancestor t).1.2) := isProbDist_logDomainWeights _

private def particleMutationSeq {X : Type*} {P : ℕ} (initParticles : Fin P → X)
    (mutate : ℕ → (Fin P → X) → (Fin P → X)) : ℕ → Fin P → X
  | 0 => mutate 0 initParticles
  | t + 1 => mutate (t + 1) (particleMutationSeq initParticles mutate t)

private lemma intermittentParticleFilterState_of_forall_not_mem_aux {X Z : Type*} {P : ℕ}
    [NeZero P] [AddCommMonoid Z] [Module ℝ Z] (initParticles : Fin P → X)
    (mutate : ℕ → (Fin P → X) → (Fin P → X)) (logLik : ℕ → X → ℝ) {ts : List ℕ} (h : ℕ → X → Z)
    {essThreshold : ℝ} (hθ : essThreshold ≤ 1) (ancestor : ℕ → (Fin P → ℝ) → Fin P → Fin P) :
    ∀ t : ℕ, (∀ s ≤ t, s ∉ ts) →
      (intermittentParticleFilterState initParticles mutate logLik ts h
          essThreshold ancestor t).1 = (particleMutationSeq initParticles mutate t, fun _ ↦ 0) ∧
        (intermittentParticleFilterState initParticles mutate logLik ts h
            essThreshold ancestor t).2 =
          (P : ℝ)⁻¹ • ∑ i : Fin P, h t (particleMutationSeq initParticles mutate t i) := by
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hnotTrig : ¬ effectiveSampleSize (fun _ : Fin P ↦ (P : ℝ)⁻¹) <
      essThreshold * (P : ℝ) := by rw [effectiveSampleSize_uniform_fin]; nlinarith
  intro t hno; induction t with
  | zero =>
    simp only [intermittentParticleFilterState, intermittentParticleFilterStep_def,
      intermittentLogWeightUpdate_of_not_mem _ (hno 0 le_rfl), logDomainWeights_zero,
      ite_eq_right_of_eq_false _ _ (eq_false hnotTrig), particleWeightedEstimate_apply,
      particleMutationSeq]
    refine ⟨trivial, ?_⟩; simp [Finset.smul_sum]
  | succ t ih =>
    have iht := ih (fun s hs ↦ hno s (hs.trans (Nat.le_succ t)))
    simp only [intermittentParticleFilterState, intermittentParticleFilterStep_def, iht.1,
      intermittentLogWeightUpdate_of_not_mem _ (hno (t + 1) le_rfl), logDomainWeights_zero,
      ite_eq_right_of_eq_false _ _ (eq_false hnotTrig), particleWeightedEstimate_apply,
      particleMutationSeq]
    refine ⟨trivial, ?_⟩; simp [Finset.smul_sum]

/-- When no measurement arrives at or before `t` and `essThreshold ≤ 1`, the intermittent particle
filter skips all weight updates and resampling, returning the unweighted ensemble mean. -/
theorem intermittentParticleFilter_of_forall_not_mem {X Z : Type*} {P : ℕ} [NeZero P]
    [AddCommMonoid Z] [Module ℝ Z] {T : ℕ} (initParticles : Fin P → X)
    (mutate : ℕ → (Fin P → X) → (Fin P → X)) (logLik : ℕ → X → ℝ) {ts : List ℕ} (h : ℕ → X → Z)
    {essThreshold : ℝ} (hθ : essThreshold ≤ 1) (ancestor : ℕ → (Fin P → ℝ) → Fin P → Fin P)
    {t : Fin (T + 1)} (hno : ∀ s ≤ t.1, s ∉ ts) :
    intermittentParticleFilter T initParticles mutate logLik ts h essThreshold ancestor t =
      (P : ℝ)⁻¹ • ∑ i : Fin P, h t.1 (Nat.rec (mutate 0 initParticles)
        (fun k p ↦ mutate (k + 1) p) t.1 i) := by
  have heq : ∀ k : ℕ, particleMutationSeq initParticles mutate k =
      Nat.rec (mutate 0 initParticles) (fun m p ↦ mutate (m + 1) p) k := by
    intro k; induction k with | zero => rfl | succ k ih => simp [particleMutationSeq, ih]
  rw [intermittentParticleFilter_apply,
    (intermittentParticleFilterState_of_forall_not_mem_aux initParticles mutate logLik h hθ
      ancestor t.1 hno).2, heq t.1]

/-- Concrete `Fin 2` witness contrasting `0 ∈ [0]` against `0 ∉ []`. -/
theorem fin2Filter_observed_vs_unobserved :
    let init : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    let mutateFn : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ p ↦ p
    let logLik : ℕ → ℝ → ℝ := fun _ x ↦ -x
    let h : ℕ → ℝ → ℝ := fun _ x ↦ x
    let anc : ℕ → (Fin 2 → ℝ) → Fin 2 → Fin 2 := fun _ _ _ ↦ 0
    intermittentParticleFilter 1 init mutateFn logLik [] h (9 / 10) anc 0 = 1 ∧
      intermittentParticleFilter 1 init mutateFn logLik [0] h (9 / 10) anc 0 < 1 ∧
      ¬ IsESSTriggered (9 / 10)
          (logDomainWeights (intermittentLogWeightUpdate (logLik 0) [] 0 init (fun _ ↦ 0))) ∧
      IsESSTriggered (9 / 10)
          (logDomainWeights (intermittentLogWeightUpdate (logLik 0) [0] 0 init (fun _ ↦ 0))) ∧
      (intermittentParticleFilterState init mutateFn logLik [0] h (9 / 10) anc 0).1 =
        (fun _ ↦ 0, fun _ ↦ 0) := by
  intro init mutateFn logLik h anc
  have hexp_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 : ℝ) < 1 / 4 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero]
    have h2 : (4 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [Real.exp_neg]
    exact (inv_lt_comm₀ (by positivity) (by positivity)).mpr (by norm_num; linarith)
  have hden_pos : 0 < 1 + Real.exp (-2 : ℝ) := by positivity
  have hlogW_obs : intermittentLogWeightUpdate (logLik 0) [0] 0 init (fun _ ↦ 0) =
      fun i : Fin 2 ↦ if i = 0 then 0 else -2 := by
    ext i; fin_cases i <;> simp [intermittentLogWeightUpdate_of_mem, logLik, init]
  have hw0 : logDomainWeights (intermittentLogWeightUpdate (logLik 0) [0] 0 init (fun _ ↦ 0)) 0 =
      1 / (1 + Real.exp (-2 : ℝ)) := by
    rw [hlogW_obs, logDomainWeights_apply, Fin.sum_univ_two]; simp [Real.exp_zero]
  have hw1 : logDomainWeights (intermittentLogWeightUpdate (logLik 0) [0] 0 init (fun _ ↦ 0)) 1 =
      Real.exp (-2 : ℝ) / (1 + Real.exp (-2 : ℝ)) := by
    rw [hlogW_obs, logDomainWeights_apply, Fin.sum_univ_two]; simp [Real.exp_zero]
  have hess_obs : IsESSTriggered (9 / 10)
      (logDomainWeights (intermittentLogWeightUpdate (logLik 0) [0] 0 init (fun _ ↦ 0))) := by
    rw [isESSTriggered_iff, effectiveSampleSize_apply, Fintype.card_fin, Fin.sum_univ_two, hw0, hw1]
    have hsum_sq : ((1 / (1 + Real.exp (-2 : ℝ))) ^ 2 +
        (Real.exp (-2 : ℝ) / (1 + Real.exp (-2 : ℝ))) ^ 2)⁻¹ =
        (1 + Real.exp (-2 : ℝ)) ^ 2 / (1 + (Real.exp (-2 : ℝ)) ^ 2) := by
      field_simp
    rw [hsum_sq]; norm_num
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hobs_est : intermittentParticleFilter 1 init mutateFn logLik [0] h (9 / 10) anc 0 < 1 := by
    rw [intermittentParticleFilter_apply, Fin.val_zero, intermittentParticleFilterState_zero,
      intermittentParticleFilterStep_def]
    simp only [mutateFn, particleWeightedEstimate_apply, Fin.sum_univ_two]
    change logDomainWeights (intermittentLogWeightUpdate (logLik 0) [0] 0 init (fun _ ↦ 0)) 0 *
          init 0 +
        logDomainWeights (intermittentLogWeightUpdate (logLik 0) [0] 0 init (fun _ ↦ 0)) 1 *
          init 1 < 1
    rw [hw0, hw1]; simp only [init, ↓reduceIte, Fin.isValue, one_ne_zero, mul_zero, zero_add]
    rw [div_mul_eq_mul_div, div_lt_one hden_pos]; linarith
  have hunobs_est :
      intermittentParticleFilter 1 init mutateFn logLik [] h (9 / 10) anc 0 = 1 := by
    rw [intermittentParticleFilter_of_forall_not_mem init mutateFn logLik h (by norm_num) anc
      (by simp)]
    simp [mutateFn, h, init, Fin.sum_univ_two]
  have hnot_ess : ¬ IsESSTriggered (9 / 10)
      (logDomainWeights (intermittentLogWeightUpdate (logLik 0) [] 0 init (fun _ ↦ 0))) := by
    rw [isESSTriggered_iff, logDomainWeights_intermittentLogWeightUpdate_of_not_mem _ (by simp),
      logDomainWeights_zero, effectiveSampleSize_uniform_fin, Fintype.card_fin]; norm_num
  have hobs_state : (intermittentParticleFilterState init mutateFn logLik [0] h (9 / 10) anc 0).1 =
      (fun _ ↦ 0, fun _ ↦ 0) := by
    rw [intermittentParticleFilterState_zero, intermittentParticleFilterStep_def]
    have htrig : effectiveSampleSize
        (logDomainWeights (intermittentLogWeightUpdate (logLik 0) [0] 0 init (fun _ ↦ 0))) <
        (9 / 10 : ℝ) * (2 : ℕ) := by simpa [isESSTriggered_iff, Fintype.card_fin] using hess_obs
    dsimp only [mutateFn]; rw [ite_eq_left_of_eq_true _ _ (eq_true htrig), resampleStep_def]
    ext i <;> simp [anc, init]
  exact ⟨hunobs_est, hobs_est, hnot_ess, hess_obs, hobs_state⟩

end ParticleFilter

end Papers.arxiv_2204_06265
