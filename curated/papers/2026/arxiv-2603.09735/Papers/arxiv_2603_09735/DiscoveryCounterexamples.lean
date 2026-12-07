module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Didier, Toon van Waterschoot, Simon
   Doclo, Jörg Bitzer, Pourya Behmandpoor, Henri Gode, Marc Moonen, "Distributed Multichannel
   Wiener Filtering for Wireless Acoustic Sensor Networks", arXiv:2603.09735 (v2),
   https://arxiv.org/abs/2603.09735v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_09735.Defs
public import Papers.arxiv_2603_09735.CentralizedMWF
public import Papers.arxiv_2603_09735.DiscoveryAndInvariance
public import Papers.arxiv_2603_09735.Optimality
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counterexamples to Unconditional Discovery Column-Space and Optimality Claims

Formal counterexamples under all Section II.A and III.A standing signal-model assumptions of Didier
et al., *Distributed Multichannel Wiener Filtering for Wireless Acoustic Sensor Networks*
(`arXiv:2603.09735v2`), demonstrating that `WASNModel.DiscoveryNonDegen` and `hIdeal` cannot be
omitted:

* `Papers.arxiv_2603_09735.erratumDiscoveryCancelModel`: a 3-node FODS `WASNModel` with
  $M_q = 2 > Q_q = \bar{Q}_q = 1$, $Q^{(\mathrm{s})} = 1$, $Q^{(\mathrm{n})} = 0$, $D = 1$, unit
  source power, $\mathbf{R}_{\mathbf{v}_k\mathbf{v}_k} = \mathbf{I}_2$, and everywhere-nonzero
  full-column-rank steering $\mathbf{a}_0 = [1, 1]^{\mathrm{T}}$,
  $\mathbf{a}_1 = [1, 1]^{\mathrm{T}}$, $\mathbf{a}_2 = [-1, 1]^{\mathrm{T}}$ (satisfying `hIdeal`
  at every node), on which:
  - unweighted discovery summation cancels at $q = 0$, refuting `WASNModel.DiscoveryNonDegen`,
    Appendix A line 1038 (`IsUnit (M_fusion 0)`), and Section III.C (`pd_dmwf2025.tex:570-577`,
    `columnSpace_ryqRho_eq` without `DiscoveryNonDegen`);
  - at node $k = 1$, no estimation filter $\tilde{\mathbf{W}}$ can reconstruct
    `centralizedMWF 1`, every estimation filter incurs trace-LMMSE at least $1/5 > 1/7$, and on a
    concrete finite probability space `(ErratumSampleSpace, erratumProbMeasure)` no estimation
    filter matches the centralized desired-signal estimate (`erratumTheorem1_*`).
* `Papers.arxiv_2603_09735.erratumSelectorTwoNodeModel`: a 2-node FODS `WASNModel` with
  $M_0 = M_1 = 2 > Q_q = \bar{Q}_q = 1$ and full-column-rank local steering
  $\mathbf{a}_0 = [1, 0]^{\mathrm{T}}$, $\mathbf{a}_1 = [0, 1]^{\mathrm{T}}$ failing
  `DiscoveryNonDegen` at $q = 0$ and failing Section III.C (`pd_dmwf2025.tex:573`) at $q = 1$.
* `Papers.arxiv_2603_09735.erratumIdealSelThreeNodeModel`: a 3-node FODS `WASNModel` satisfying
  `WASNModel.DiscoveryNonDegen` globally across all nodes while still refuting Section III.C
  (`pd_dmwf2025.tex:573`) without `hIdeal` at $q = 2$.

## Source correspondence & formalization notes

* `pd_dmwf2025.tex` Section III.C lines 570–577, Section III.D
  line 645 (Theorem 1), and Appendix A line 1038 ($\underline{\mathbf{M}}_{qq}$ invertibility);
  see `Papers/arxiv_2603_09735/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_09735

open scoped Matrix ComplexOrder

private lemma R_ss_lat_def {K : ℕ} {cfg : WASNConfig K} (mod : WASNModel cfg) :
    mod.R_ss_lat = Matrix.diagonal fun s ↦ (mod.speechPower s : ℂ) := rfl

private lemma R_nn_lat_def {K : ℕ} {cfg : WASNConfig K} (mod : WASNModel cfg) :
    mod.R_nn_lat = Matrix.diagonal fun n ↦ (mod.noisePower n : ℂ) := rfl

private lemma R_xx_lat_def {K : ℕ} {cfg : WASNConfig K} (mod : WASNModel cfg) :
    mod.R_xx_lat = Matrix.fromBlocks mod.R_ss_lat 0 0 mod.R_nn_lat := rfl

private lemma R_vv_def {K : ℕ} {cfg : WASNConfig K} (mod : WASNModel cfg) :
    mod.R_vv = Matrix.blockDiagonal' mod.selfNoiseCov := rfl

private lemma R_ss_def {K : ℕ} {cfg : WASNConfig K} (mod : WASNModel cfg) :
    mod.R_ss = centralizedSpeechSteering cfg mod.A * mod.R_ss_lat *
      (centralizedSpeechSteering cfg mod.A)ᴴ := rfl

private lemma R_nn_def {K : ℕ} {cfg : WASNConfig K} (mod : WASNModel cfg) :
    mod.R_nn = centralizedNoiseSteering cfg mod.B * mod.R_nn_lat *
      (centralizedNoiseSteering cfg mod.B)ᴴ := rfl

private lemma R_yy_def {K : ℕ} {cfg : WASNConfig K} (mod : WASNModel cfg) :
    mod.R_yy = mod.R_ss + mod.R_nn + mod.R_vv := rfl

private lemma R_yd_def {K : ℕ} {cfg : WASNConfig K} (mod : WASNModel cfg) (k : Fin K) :
    mod.R_yd k = mod.R_ss * centralDesiredSel cfg k := rfl

private lemma localSignal_def {K : ℕ} {cfg : WASNConfig K} {mod : WASNModel cfg}
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
    (sig : SignalRealization mod Ω μ) (k : Fin K) (ω : Ω) :
    sig.localSignal k ω = mod.A k *ᵥ sig.s_lat ω + mod.B k *ᵥ sig.n_lat ω + sig.v ω k := rfl

private lemma centralSignal_def {K : ℕ} {cfg : WASNConfig K} {mod : WASNModel cfg}
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
    (sig : SignalRealization mod Ω μ) (ω : Ω) :
    sig.centralSignal ω = fun ⟨k, m⟩ ↦ sig.localSignal k ω m := rfl

private lemma applyCentralFilter_def {K : ℕ} {cfg : WASNConfig K} {mod : WASNModel cfg}
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {μ : MeasureTheory.Measure Ω}
    (sig : SignalRealization mod Ω μ) (W : Matrix (SensorIdx cfg) (Fin cfg.D) ℂ) (ω : Ω) :
    sig.applyCentralFilter W ω = Wᴴ *ᵥ sig.centralSignal ω := rfl

/-! ### Section 1: 3-Node FODS Discovery Cancellation Counterexample (Theorem 1 & Appendix A) -/

/-- 3-node FODS configuration with $M = (2, 2, 2)$, $Q^{(\mathrm{s})} = 1$,
$Q^{(\mathrm{n})} = 0$, $D = 1$, and $\mathcal{O}_k = \{s_0\}$ for all $k \in \{0, 1, 2\}$. -/
@[expose] def erratumDiscoveryCancelConfig : WASNConfig 3 where
  M := ![2, 2, 2]
  Q_s := 1
  Q_n := 0
  D := 1
  hD := fun k ↦ by fin_cases k <;> decide
  obs := fun _ ↦ {Sum.inl 0}

private lemma cancel_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | _, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private abbrev cS0 : Fin erratumDiscoveryCancelConfig.Q_s := ⟨0, by decide⟩
private abbrev cD0 : Fin erratumDiscoveryCancelConfig.D := ⟨0, by decide⟩

private lemma cancel_Qs_eq (s : Fin erratumDiscoveryCancelConfig.Q_s) : s = cS0 := by
  rcases s with ⟨_ | _, hs⟩
  · rfl
  · have : erratumDiscoveryCancelConfig.Q_s = 1 := rfl; omega

private lemma cancel_D_eq (d : Fin erratumDiscoveryCancelConfig.D) : d = cD0 := by
  rcases d with ⟨_ | _, hd⟩
  · rfl
  · have : erratumDiscoveryCancelConfig.D = 1 := rfl; omega

private lemma cancel_Mk_eq (k : Fin 3) : erratumDiscoveryCancelConfig.M k = 2 := by
  rcases cancel_fin3_cases k with rfl | rfl | rfl <;> rfl

private lemma cancel_M_cases {k : Fin 3} (m : Fin (erratumDiscoveryCancelConfig.M k)) :
    m = ⟨0, by rw [cancel_Mk_eq]; decide⟩ ∨ m = ⟨1, by rw [cancel_Mk_eq]; decide⟩ := by
  rcases m with ⟨_ | _ | _, hm⟩
  · left; rfl
  · right; rfl
  · have := cancel_Mk_eq k; omega

private lemma cancel_sum_sensor (f : SensorIdx erratumDiscoveryCancelConfig → ℂ) :
    (∑ x, f x) =
      f ⟨0, ⟨0, by decide⟩⟩ + f ⟨0, ⟨1, by decide⟩⟩ +
      f ⟨1, ⟨0, by decide⟩⟩ + f ⟨1, ⟨1, by decide⟩⟩ +
      f ⟨2, ⟨0, by decide⟩⟩ + f ⟨2, ⟨1, by decide⟩⟩ := by
  rw [Fintype.sum_sigma]
  have hK : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hM0 : (Finset.univ : Finset (Fin (erratumDiscoveryCancelConfig.M 0))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hM1 : (Finset.univ : Finset (Fin (erratumDiscoveryCancelConfig.M 1))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hM2 : (Finset.univ : Finset (Fin (erratumDiscoveryCancelConfig.M 2))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [hK, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hM0, hM1, hM2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  ring

private lemma cancel_sum_s (f : Fin erratumDiscoveryCancelConfig.Q_s → ℂ) :
    (∑ s, f s) = f cS0 := by
  rw [Finset.sum_eq_single cS0]
  · intro s _ hs; exact absurd (cancel_Qs_eq s) hs
  · intro hmem; exact absurd (Finset.mem_univ cS0) hmem

/-- `erratumDiscoveryCancelConfig` satisfies `IsFODS` (and hence `IsPODS`). -/
theorem erratumDiscoveryCancelConfig_isFODS : IsFODS erratumDiscoveryCancelConfig := by
  intro k q
  rfl

/-- Strict sensor-excess condition $M_q > \bar{Q}_q$ and $M_q > Q_q$ (`pd_dmwf2025.tex` line 354
and Footnote 1) at every node $q$ of `erratumDiscoveryCancelConfig`. -/
theorem erratumDiscoveryCancelConfig_numShared_lt_M (q : Fin 3) :
    numShared erratumDiscoveryCancelConfig q = 1 ∧
    numObs erratumDiscoveryCancelConfig q = 1 ∧
    numShared erratumDiscoveryCancelConfig q < erratumDiscoveryCancelConfig.M q ∧
    numObs erratumDiscoveryCancelConfig q < erratumDiscoveryCancelConfig.M q := by
  fin_cases q <;> decide

private lemma cancel_sharedObs (q : Fin 3) :
    sharedObs erratumDiscoveryCancelConfig q =
      ({Sum.inl cS0} : Finset (SourceIdx erratumDiscoveryCancelConfig)) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    fin_cases q <;> decide
  · have h1 : (sharedObs erratumDiscoveryCancelConfig q).card = 1 :=
      (erratumDiscoveryCancelConfig_numShared_lt_M q).1
    rw [h1, Finset.card_singleton]

private lemma cancel_sharedOrderEmb (q : Fin 3)
    (r : Fin (numShared erratumDiscoveryCancelConfig q)) :
    sharedOrderEmb erratumDiscoveryCancelConfig q r =
      (Sum.inl cS0 : SourceIdx erratumDiscoveryCancelConfig) := by
  have hmem : sharedOrderEmb erratumDiscoveryCancelConfig q r ∈
      ({Sum.inl cS0} : Finset (SourceIdx erratumDiscoveryCancelConfig)) := by
    rw [← cancel_sharedObs q]
    exact sharedOrderEmb_mem erratumDiscoveryCancelConfig q r
  exact Finset.mem_singleton.mp hmem

private lemma cancel_obsOrderEmb (q : Fin 3)
    (r : Fin (numObs erratumDiscoveryCancelConfig q)) :
    obsOrderEmb erratumDiscoveryCancelConfig q r =
      (Sum.inl cS0 : SourceIdx erratumDiscoveryCancelConfig) := by
  have hmem := obsOrderEmb_mem erratumDiscoveryCancelConfig q r
  fin_cases q <;> exact Finset.mem_singleton.mp hmem

/-- Everywhere-nonzero speech steering matrices $\mathbf{a}_0 = [1, 1]^{\mathrm{T}}$,
$\mathbf{a}_1 = [1, 1]^{\mathrm{T}}$, $\mathbf{a}_2 = [-1, 1]^{\mathrm{T}}$. -/
@[expose] def erratumCancelA :
    ∀ k : Fin 3,
      Matrix (Fin (erratumDiscoveryCancelConfig.M k)) (Fin erratumDiscoveryCancelConfig.Q_s) ℂ :=
  fun k ↦ Matrix.of fun m _ ↦ if k = 2 ∧ m.val = 0 then -1 else 1

/-- Empty noise steering matrices ($Q^{(\mathrm{n})} = 0$). -/
@[expose] def erratumCancelB :
    ∀ k : Fin 3,
      Matrix (Fin (erratumDiscoveryCancelConfig.M k)) (Fin erratumDiscoveryCancelConfig.Q_n) ℂ :=
  fun _ ↦ 0

private lemma cancel_hObsZero :
    ∀ (k : Fin 3) (j : SourceIdx erratumDiscoveryCancelConfig),
      j ∉ erratumDiscoveryCancelConfig.obs k →
        ∀ m : Fin (erratumDiscoveryCancelConfig.M k),
          localSteering erratumCancelA erratumCancelB k m j = 0 := by
  intro k j hj _
  rcases j with s | n
  · rw [cancel_Qs_eq s] at hj
    fin_cases k <;> exact absurd (Finset.mem_singleton_self _) hj
  · exact Fin.elim0 n

private lemma cancel_hFullColRank :
    ∀ q : Fin 3,
      Function.Injective
        (reducedSharedSteering erratumDiscoveryCancelConfig
          erratumCancelA erratumCancelB q).mulVec := by
  intro q v₁ v₂ h
  ext r
  have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M q).1
  have huniq : ∀ r' : Fin (numShared erratumDiscoveryCancelConfig q), r' = r := fun r' ↦
    Fin.ext (by have := r'.isLt; have := r.isLt; omega)
  let m1 : Fin (erratumDiscoveryCancelConfig.M q) := ⟨1, by rw [cancel_Mk_eq]; decide⟩
  have hm1 := congr_fun h m1
  simp only [Matrix.mulVec, dotProduct] at hm1
  rw [Finset.sum_eq_single r, Finset.sum_eq_single r] at hm1
  · rw [reducedSharedSteering_apply, cancel_sharedOrderEmb, localSteering_apply_inl] at hm1
    have hone : erratumCancelA q m1 cS0 = 1 := by simp [erratumCancelA, m1]
    simpa [hone] using hm1
  · intro r' _ hr'; exact absurd (huniq r') hr'
  · intro hr'; exact absurd (Finset.mem_univ r) hr'
  · intro r' _ hr'; exact absurd (huniq r') hr'
  · intro hr'; exact absurd (Finset.mem_univ r) hr'

/-- Valid 3-node FODS `WASNModel` with everywhere-nonzero full-column-rank steering, unit source
power, and identity self-noise covariances. -/
noncomputable def erratumDiscoveryCancelModel : WASNModel erratumDiscoveryCancelConfig where
  A := erratumCancelA
  B := erratumCancelB
  speechPower := fun _ ↦ 1
  hSpeechPower := fun _ ↦ zero_lt_one
  noisePower := Fin.elim0
  hNoisePower := fun n ↦ Fin.elim0 n
  selfNoiseCov := fun _ ↦ 1
  hSelfNoisePosDef := fun _ ↦ Matrix.PosDef.one
  hObsZero := cancel_hObsZero
  hFullColRank := cancel_hFullColRank

/-- Full column rank of the observed compound steering matrix $\underline{\mathbf{C}}_q$
(`pd_dmwf2025.tex` Section II.A, lines 170–172) at every node $q$ of
`erratumDiscoveryCancelModel`. -/
theorem erratumDiscoveryCancelModel_obsFullColRank (q : Fin 3) :
    Function.Injective
      (reducedObsSteering erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.A
        erratumDiscoveryCancelModel.B q).mulVec := by
  intro v₁ v₂ h
  ext r
  have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M q).2.1
  have huniq : ∀ r' : Fin (numObs erratumDiscoveryCancelConfig q), r' = r := fun r' ↦
    Fin.ext (by have := r'.isLt; have := r.isLt; omega)
  let m1 : Fin (erratumDiscoveryCancelConfig.M q) := ⟨1, by rw [cancel_Mk_eq]; decide⟩
  have hm1 := congr_fun h m1
  simp only [Matrix.mulVec, dotProduct] at hm1
  rw [Finset.sum_eq_single r, Finset.sum_eq_single r] at hm1
  · rw [reducedObsSteering_apply, cancel_obsOrderEmb, localSteering_apply_inl] at hm1
    have hone : erratumDiscoveryCancelModel.A q m1 cS0 = 1 := by
      simp [erratumDiscoveryCancelModel, erratumCancelA, m1]
    simpa [hone] using hm1
  · intro r' _ hr'; exact absurd (huniq r') hr'
  · intro hr'; exact absurd (Finset.mem_univ r) hr'
  · intro r' _ hr'; exact absurd (huniq r') hr'
  · intro hr'; exact absurd (Finset.mem_univ r) hr'

/-- Every node $q \in \{0, 1, 2\}$ of `erratumDiscoveryCancelModel` satisfies the ideal
first-$\bar{Q}_q$ channel-selector invertibility hypothesis `hIdeal`. -/
theorem erratumDiscoveryCancelModel_idealSel_isUnit (q : Fin 3) :
    IsUnit
      ((reducedSharedSteering erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.A
        erratumDiscoveryCancelModel.B q)ᴴ *
        idealSharedSel erratumDiscoveryCancelConfig q) := by
  have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M q).1
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (finCongr hcard)]
  refine isUnit_iff_ne_zero.mpr ?_
  rw [Matrix.det_fin_one]
  have hc0 : (finCongr hcard).symm 0 = ⟨0, by omega⟩ := by ext; rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0, Matrix.mul_apply]
  let m0 : Fin (erratumDiscoveryCancelConfig.M q) := ⟨0, by rw [cancel_Mk_eq]; decide⟩
  rw [Finset.sum_eq_single m0]
  · rw [Matrix.conjTranspose_apply, reducedSharedSteering_apply, cancel_sharedOrderEmb,
      localSteering_apply_inl, idealSharedSel_apply]
    rcases cancel_fin3_cases q with rfl | rfl | rfl <;>
      simp [erratumDiscoveryCancelModel, erratumCancelA, m0]
  · intro m _ hm
    rcases cancel_M_cases m with rfl | rfl
    · exact absurd rfl hm
    · simp [idealSharedSel_apply]
  · intro hmem; exact absurd (Finset.mem_univ m0) hmem

private lemma cancel_discoverySum_zero_at_zero :
    (∑ k ∈ otherNodes 3 (0 : Fin 3),
      (reducedSharedSteeringAt erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.A
        erratumDiscoveryCancelModel.B k 0)ᴴ *
        discoverySel erratumDiscoveryCancelConfig k 0) = 0 := by
  ext r c
  have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M 0).1
  have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.isLt; omega)
  have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.isLt; omega)
  subst hr; subst hc
  have hother : otherNodes 3 (0 : Fin 3) = {1, 2} := by decide
  rw [hother, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Matrix.add_apply]
  let m10 : Fin (erratumDiscoveryCancelConfig.M 1) := ⟨0, by decide⟩
  let m20 : Fin (erratumDiscoveryCancelConfig.M 2) := ⟨0, by decide⟩
  have ht1 :
      ((reducedSharedSteeringAt erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.A
          erratumDiscoveryCancelModel.B 1 0)ᴴ *
        discoverySel erratumDiscoveryCancelConfig 1 0) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single m10]
    · simp [reducedSharedSteeringAt_apply, cancel_sharedOrderEmb, sharedLocalSteering_apply,
        cancel_sharedObs, erratumDiscoveryCancelModel, erratumCancelA, m10]
    · intro m _ hm
      rcases cancel_M_cases m with rfl | rfl
      · exact absurd rfl hm
      · simp [discoverySel_apply]
    · intro hmem; exact absurd (Finset.mem_univ m10) hmem
  have ht2 :
      ((reducedSharedSteeringAt erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.A
          erratumDiscoveryCancelModel.B 2 0)ᴴ *
        discoverySel erratumDiscoveryCancelConfig 2 0) ⟨0, by omega⟩ ⟨0, by omega⟩ = -1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single m20]
    · simp [reducedSharedSteeringAt_apply, cancel_sharedOrderEmb, sharedLocalSteering_apply,
        cancel_sharedObs, erratumDiscoveryCancelModel, erratumCancelA, m20]
    · intro m _ hm
      rcases cancel_M_cases m with rfl | rfl
      · exact absurd rfl hm
      · simp [discoverySel_apply]
    · intro hmem; exact absurd (Finset.mem_univ m20) hmem
  rw [ht1, ht2]
  norm_num

/-- `erratumDiscoveryCancelModel` refutes unconditional `WASNModel.DiscoveryNonDegen` under the
Section II.A and III.A signal model. -/
theorem erratumDiscoveryCancelModel_not_discoveryNonDegen :
    ¬ erratumDiscoveryCancelModel.DiscoveryNonDegen := by
  intro hnd
  have h0 := hnd 0
  rw [cancel_discoverySum_zero_at_zero] at h0
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h0
  have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M 0).1
  rw [← Matrix.det_reindex_self (finCongr hcard)] at hdet
  have hzero :
      ((0 : Matrix (Fin (numShared erratumDiscoveryCancelConfig 0))
          (Fin (numShared erratumDiscoveryCancelConfig 0)) ℂ).reindex
        (finCongr hcard) (finCongr hcard)).det = 0 := by
    rw [Matrix.det_fin_one]
    simp
  rw [hzero] at hdet
  exact not_isUnit_zero hdet

/-- Counterexample to `pd_dmwf2025.tex` (`arXiv:2603.09735v2`, Appendix A, line 1038): on
`erratumDiscoveryCancelModel`, the local Woodbury fusion factor $\underline{\mathbf{M}}_{00}$ is
zero and therefore not invertible (`¬ IsUnit`), and the resulting fusion matrix
$\overline{\mathbf{P}}_0$ is zero and lacks full column rank. -/
theorem erratumAppendixA_M_fusion_not_isUnit :
    erratumDiscoveryCancelModel.M_fusion 0 = 0 ∧
    ¬ IsUnit (erratumDiscoveryCancelModel.M_fusion 0) ∧
    erratumDiscoveryCancelModel.fusionMatrix 0 = 0 ∧
    ¬ Function.Injective (erratumDiscoveryCancelModel.fusionMatrix 0).mulVec := by
  have hMf : erratumDiscoveryCancelModel.M_fusion 0 = 0 := by
    rw [WASNModel.M_fusion_def, cancel_discoverySum_zero_at_zero, Matrix.mul_zero]
  have hnotUnit : ¬ IsUnit (erratumDiscoveryCancelModel.M_fusion 0) := by
    rw [hMf]
    intro hu
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M 0).1
    rw [← Matrix.det_reindex_self (finCongr hcard), Matrix.det_fin_one] at hdet
    simp at hdet
  have hP0 : erratumDiscoveryCancelModel.fusionMatrix 0 = 0 := by
    rw [erratumDiscoveryCancelModel.fusionMatrix_eq_woodbury 0, hMf, Matrix.mul_zero]
  have hnotInj : ¬ Function.Injective (erratumDiscoveryCancelModel.fusionMatrix 0).mulVec := by
    rw [hP0]
    intro hinj
    have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M 0).1
    let v1 : Fin (numShared erratumDiscoveryCancelConfig 0) → ℂ := fun _ ↦ 1
    have heq : v1 = 0 := hinj (by simp [v1])
    have h10 := congr_fun heq ⟨0, by omega⟩
    norm_num [v1] at h10
  exact ⟨hMf, hnotUnit, hP0, hnotInj⟩

/-- Counterexample to `pd_dmwf2025.tex` (`arXiv:2603.09735v2`, Section III.C, lines 570–577):
even though `hIdeal` holds at every node of `erratumDiscoveryCancelModel`,
$\mathbf{R}_{\mathbf{y}_0\boldsymbol{\rho}_0} = \mathbf{0}$ whereas
$\mathbf{R}_{\mathbf{y}_0\mathring{\mathbf{y}}_0}\mathring{\mathbf{E}}_0 \neq \mathbf{0}$, so their
column spaces are distinct and no invertible $\mathbf{X}$ satisfies line 573. -/
theorem erratumEq35_counterexample_without_discoveryNonDegen :
    erratumDiscoveryCancelModel.R_yq_rho 0 = 0 ∧
    erratumDiscoveryCancelModel.R_yq_ycirc 0 * idealSharedSel erratumDiscoveryCancelConfig 0 ≠ 0 ∧
    Set.range (erratumDiscoveryCancelModel.R_yq_rho 0).mulVec ≠
      Set.range
        (erratumDiscoveryCancelModel.R_yq_ycirc 0 *
          idealSharedSel erratumDiscoveryCancelConfig 0).mulVec ∧
    ¬ ∃ X : Matrix (Fin (numShared erratumDiscoveryCancelConfig 0))
          (Fin (numShared erratumDiscoveryCancelConfig 0)) ℂ,
        IsUnit X ∧
        erratumDiscoveryCancelModel.R_yq_rho 0 =
          (erratumDiscoveryCancelModel.R_yq_ycirc 0 *
            idealSharedSel erratumDiscoveryCancelConfig 0) * X := by
  have hrho : erratumDiscoveryCancelModel.R_yq_rho 0 = 0 := by
    rw [erratumDiscoveryCancelModel.R_yq_rho_eq_reduced 0, cancel_discoverySum_zero_at_zero,
      Matrix.mul_zero]
  have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M 0).1
  let m0 : Fin (erratumDiscoveryCancelConfig.M 0) := ⟨0, by decide⟩
  let r0 : Fin (numShared erratumDiscoveryCancelConfig 0) := ⟨0, by omega⟩
  have hycirc_entry :
      (erratumDiscoveryCancelModel.R_yq_ycirc 0 *
        idealSharedSel erratumDiscoveryCancelConfig 0) m0 r0 = 1 := by
    rw [erratumDiscoveryCancelModel.R_yq_ycirc_sel_eq_reduced 0]
    have hA :
        ((reducedSharedSteering erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.A
            erratumDiscoveryCancelModel.B 0)ᴴ *
          idealSharedSel erratumDiscoveryCancelConfig 0) r0 r0 = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single m0]
      · simp [reducedSharedSteering_apply, cancel_sharedOrderEmb, erratumDiscoveryCancelModel,
          erratumCancelA, m0, r0]
      · intro m _ hm
        rcases cancel_M_cases m with rfl | rfl
        · exact absurd rfl hm
        · simp [idealSharedSel_apply, r0]
      · intro hmem; exact absurd (Finset.mem_univ m0) hmem
    rw [Matrix.mul_apply, Finset.sum_eq_single r0]
    · rw [hA, mul_one, Matrix.mul_apply, Finset.sum_eq_single r0]
      · simp [reducedSharedSteering_apply, WASNModel.reducedLatCov_apply, cancel_sharedOrderEmb,
          erratumDiscoveryCancelModel, erratumCancelA, R_xx_lat_def, R_ss_lat_def,
          m0, r0]
      · intro r _ hr
        exact absurd (Fin.ext (by have := r.isLt; omega)) hr
      · intro hmem; exact absurd (Finset.mem_univ r0) hmem
    · intro r _ hr
      exact absurd (Fin.ext (by have := r.isLt; omega)) hr
    · intro hmem; exact absurd (Finset.mem_univ r0) hmem
  have hycirc_ne :
      erratumDiscoveryCancelModel.R_yq_ycirc 0 *
        idealSharedSel erratumDiscoveryCancelConfig 0 ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 m0) r0
    rw [hycirc_entry] at this
    exact one_ne_zero this
  have hrange :
      Set.range (erratumDiscoveryCancelModel.R_yq_rho 0).mulVec ≠
        Set.range
          (erratumDiscoveryCancelModel.R_yq_ycirc 0 *
            idealSharedSel erratumDiscoveryCancelConfig 0).mulVec := by
    intro heq
    let u : Fin (numShared erratumDiscoveryCancelConfig 0) → ℂ := fun _ ↦ 1
    have hmem :
        (erratumDiscoveryCancelModel.R_yq_ycirc 0 *
          idealSharedSel erratumDiscoveryCancelConfig 0).mulVec u ∈
          Set.range (erratumDiscoveryCancelModel.R_yq_rho 0).mulVec := by
      rw [heq]
      exact ⟨u, rfl⟩
    rw [hrho] at hmem
    rcases hmem with ⟨w, hw⟩
    have hm0 := congr_fun hw.symm m0
    simp only [Matrix.mulVec, dotProduct, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero] at hm0
    rw [Finset.sum_eq_single r0] at hm0
    · simp [u, hycirc_entry] at hm0
    · intro r _ hr
      exact absurd (Fin.ext (by have := r.isLt; omega)) hr
    · intro hmem'; exact absurd (Finset.mem_univ r0) hmem'
  have hnoX :
      ¬ ∃ X : Matrix (Fin (numShared erratumDiscoveryCancelConfig 0))
            (Fin (numShared erratumDiscoveryCancelConfig 0)) ℂ,
          IsUnit X ∧
          erratumDiscoveryCancelModel.R_yq_rho 0 =
            (erratumDiscoveryCancelModel.R_yq_ycirc 0 *
              idealSharedSel erratumDiscoveryCancelConfig 0) * X := by
    rintro ⟨X, hX, hEq⟩
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hX
    have hEq' := congrArg (· * X⁻¹) hEq
    rw [hrho, Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.mul_one] at hEq'
    exact hycirc_ne hEq'.symm
  exact ⟨hrho, hycirc_ne, hrange, hnoX⟩

private lemma cancel_centralizedMWF_one :
    erratumDiscoveryCancelModel.centralizedMWF 1 =
      Matrix.of fun ⟨k, m⟩ _ ↦
        if k = 2 ∧ m.val = 0 then -(1 / 7 : ℂ) else (1 / 7 : ℂ) := by
  let Wopt :
      Matrix (SensorIdx erratumDiscoveryCancelConfig) (Fin erratumDiscoveryCancelConfig.D) ℂ :=
    Matrix.of fun ⟨k, m⟩ _ ↦
      if k = 2 ∧ m.val = 0 then -(1 / 7 : ℂ) else (1 / 7 : ℂ)
  have hmul : erratumDiscoveryCancelModel.R_yy * Wopt = erratumDiscoveryCancelModel.R_yd 1 := by
    ext ⟨k, m⟩ d
    rw [cancel_D_eq d]
    rcases cancel_fin3_cases k with rfl | rfl | rfl <;>
      rcases cancel_M_cases m with rfl | rfl <;>
      simp [erratumDiscoveryCancelModel, erratumCancelA, erratumCancelB, R_yy_def,
        R_ss_def, R_nn_def, R_vv_def, R_yd_def, R_ss_lat_def, Wopt, Matrix.mul_apply,
        Matrix.blockDiagonal'_apply, Matrix.one_apply, cancel_sum_sensor, cancel_sum_s] <;>
      norm_num
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp erratumDiscoveryCancelModel.isUnit_R_yy
  change erratumDiscoveryCancelModel.R_yy⁻¹ * erratumDiscoveryCancelModel.R_yd 1 = Wopt
  rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma cancel_liftMatrix_zero_on_node_zero
    (Wtilde : Matrix (ObsIdx erratumDiscoveryCancelConfig 1)
      (Fin erratumDiscoveryCancelConfig.D) ℂ)
    (m : Fin (erratumDiscoveryCancelConfig.M 0))
    (d : Fin erratumDiscoveryCancelConfig.D) :
    (liftMatrix erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.fusionMatrix 1 *
      Wtilde) ⟨0, m⟩ d = 0 := by
  have hP0 := erratumAppendixA_M_fusion_not_isUnit.2.2.1
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hleft :
      (∑ m' : Fin (erratumDiscoveryCancelConfig.M 1),
        liftMatrix erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.fusionMatrix 1
          ⟨0, m⟩ (Sum.inl m') * Wtilde (Sum.inl m') d) = 0 := by
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    simp [liftMatrix_apply_inl]
  have hright :
      (∑ qr : (q : {q : Fin 3 // q ≠ 1}) × Fin (numShared erratumDiscoveryCancelConfig q.1),
        liftMatrix erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.fusionMatrix 1
          ⟨0, m⟩ (Sum.inr qr) * Wtilde (Sum.inr qr) d) = 0 := by
    refine Finset.sum_eq_zero fun ⟨⟨q, hq⟩, r⟩ _ ↦ ?_
    rcases cancel_fin3_cases q with rfl | rfl | rfl
    · simp [liftMatrix_apply_inr, hP0]
    · exact absurd rfl hq
    · simp [liftMatrix_apply_inr]
  rw [hleft, hright, add_zero]

/-- Counterexample to unconditional **Theorem 1** (`pd_dmwf2025.tex`, Section III.D, line 645) in
network-wide filter and LMMSE objective forms: on `erratumDiscoveryCancelModel` at node $k = 1$,
no estimation filter $\tilde{\mathbf{W}}$ can reconstruct `centralizedMWF 1` (in particular
`networkWideFilter fusionMatrix 1 ≠ centralizedMWF 1`), and with desired-signal covariance
$\mathbf{R}_{\mathbf{d}_1\mathbf{d}_1} = \mathbf{E}_1^{\mathrm{H}}\mathbf{R}_{\mathbf{ss}}
\mathbf{E}_1 = \mathbf{I}_1$, the centralized MWF attains LMMSE $1/7$ whereas every estimation
filter $\tilde{\mathbf{W}}$ incurs LMMSE at least $1/5 > 1/7$. -/
theorem erratumTheorem1_filter_and_lmmse_counterexample :
    (centralDesiredSel erratumDiscoveryCancelConfig 1)ᴴ * erratumDiscoveryCancelModel.R_ss *
      centralDesiredSel erratumDiscoveryCancelConfig 1 = 1 ∧
    (∀ Wtilde : Matrix (ObsIdx erratumDiscoveryCancelConfig 1)
        (Fin erratumDiscoveryCancelConfig.D) ℂ,
      liftMatrix erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.fusionMatrix 1 *
        Wtilde ≠ erratumDiscoveryCancelModel.centralizedMWF 1) ∧
    erratumDiscoveryCancelModel.networkWideFilter erratumDiscoveryCancelModel.fusionMatrix 1 ≠
      erratumDiscoveryCancelModel.centralizedMWF 1 ∧
    (lmmseObj erratumDiscoveryCancelModel.R_yy (erratumDiscoveryCancelModel.R_yd 1) 1
      (erratumDiscoveryCancelModel.centralizedMWF 1)).re = 1 / 7 ∧
    (∀ Wtilde : Matrix (ObsIdx erratumDiscoveryCancelConfig 1)
        (Fin erratumDiscoveryCancelConfig.D) ℂ,
      (1 / 5 : ℝ) ≤
        (lmmseObj (erratumDiscoveryCancelModel.R_ytilde_ytilde
            erratumDiscoveryCancelModel.fusionMatrix 1)
          (erratumDiscoveryCancelModel.R_ytilde_d erratumDiscoveryCancelModel.fusionMatrix 1) 1
          Wtilde).re) := by
  have hsum_D : ∀ f : Fin erratumDiscoveryCancelConfig.D → ℂ, (∑ d, f d) = f cD0 := by
    intro f
    rw [Finset.sum_eq_single cD0]
    · intro d _ hd; exact absurd (cancel_D_eq d) hd
    · intro hmem; exact absurd (Finset.mem_univ cD0) hmem
  have hRdd :
      (centralDesiredSel erratumDiscoveryCancelConfig 1)ᴴ * erratumDiscoveryCancelModel.R_ss *
        centralDesiredSel erratumDiscoveryCancelConfig 1 = 1 := by
    ext d₁ d₂
    rw [cancel_D_eq d₁, cancel_D_eq d₂]
    simp [erratumDiscoveryCancelModel, erratumCancelA, R_ss_def, R_ss_lat_def,
      Matrix.mul_apply, cancel_sum_sensor, cancel_sum_s]
  have hno_rec :
      ∀ Wtilde : Matrix (ObsIdx erratumDiscoveryCancelConfig 1)
          (Fin erratumDiscoveryCancelConfig.D) ℂ,
        liftMatrix erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.fusionMatrix 1 *
          Wtilde ≠ erratumDiscoveryCancelModel.centralizedMWF 1 := by
    intro Wtilde heq
    let m00 : Fin (erratumDiscoveryCancelConfig.M 0) := ⟨0, by decide⟩
    have hval := congr_fun (congr_fun heq ⟨0, m00⟩) cD0
    rw [cancel_liftMatrix_zero_on_node_zero Wtilde m00 cD0, cancel_centralizedMWF_one] at hval
    simp [m00] at hval
  have hnw_ne :
      erratumDiscoveryCancelModel.networkWideFilter erratumDiscoveryCancelModel.fusionMatrix 1 ≠
        erratumDiscoveryCancelModel.centralizedMWF 1 :=
    hno_rec _
  have hcent_mse :
      (lmmseObj erratumDiscoveryCancelModel.R_yy (erratumDiscoveryCancelModel.R_yd 1) 1
        (erratumDiscoveryCancelModel.centralizedMWF 1)).re = 1 / 7 := by
    have hmul :
        erratumDiscoveryCancelModel.R_yy * erratumDiscoveryCancelModel.centralizedMWF 1 =
          erratumDiscoveryCancelModel.R_yd 1 := by
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp erratumDiscoveryCancelModel.isUnit_R_yy
      change erratumDiscoveryCancelModel.R_yy *
        (erratumDiscoveryCancelModel.R_yy⁻¹ * erratumDiscoveryCancelModel.R_yd 1) = _
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [lmmseObj_apply, Matrix.mul_assoc, hmul, cancel_centralizedMWF_one]
    simp [Matrix.trace, Matrix.diag, hsum_D, Matrix.mul_apply, cancel_sum_sensor,
      erratumDiscoveryCancelModel, erratumCancelA, R_yd_def, R_ss_def, R_ss_lat_def,
      cancel_sum_s]
    norm_num
  have hdmwf_mse :
      ∀ Wtilde : Matrix (ObsIdx erratumDiscoveryCancelConfig 1)
          (Fin erratumDiscoveryCancelConfig.D) ℂ,
        (1 / 5 : ℝ) ≤
          (lmmseObj (erratumDiscoveryCancelModel.R_ytilde_ytilde
              erratumDiscoveryCancelModel.fusionMatrix 1)
            (erratumDiscoveryCancelModel.R_ytilde_d erratumDiscoveryCancelModel.fusionMatrix 1) 1
            Wtilde).re := by
    intro Wtilde
    rw [erratumDiscoveryCancelModel.lmmseObj_liftMatrix_eq]
    set W := liftMatrix erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.fusionMatrix 1 *
      Wtilde
    have hw00 : W ⟨0, ⟨0, by decide⟩⟩ cD0 = 0 :=
      cancel_liftMatrix_zero_on_node_zero Wtilde ⟨0, by decide⟩ cD0
    have hw01 : W ⟨0, ⟨1, by decide⟩⟩ cD0 = 0 :=
      cancel_liftMatrix_zero_on_node_zero Wtilde ⟨1, by decide⟩ cD0
    set w1 : ℂ := W ⟨1, ⟨0, by decide⟩⟩ cD0
    set w2 : ℂ := W ⟨1, ⟨1, by decide⟩⟩ cD0
    set w3 : ℂ := W ⟨2, ⟨0, by decide⟩⟩ cD0
    set w4 : ℂ := W ⟨2, ⟨1, by decide⟩⟩ cD0
    have hRyd_val : ∀ x : SensorIdx erratumDiscoveryCancelConfig,
        erratumDiscoveryCancelModel.R_yd 1 x cD0 =
          if x.1 = 2 ∧ x.2.val = 0 then -1 else 1 := by
      rintro ⟨k, m⟩
      rcases cancel_fin3_cases k with rfl | rfl | rfl <;>
        rcases cancel_M_cases m with rfl | rfl <;>
        simp [erratumDiscoveryCancelModel, erratumCancelA, R_yd_def, R_ss_def,
          R_ss_lat_def, Matrix.mul_apply, cancel_sum_sensor, cancel_sum_s]
    have hW_Ryd : (Wᴴ * erratumDiscoveryCancelModel.R_yd 1) cD0 cD0 =
        star w1 + star w2 - star w3 + star w4 := by
      rw [Matrix.mul_apply, cancel_sum_sensor]
      simp only [Matrix.conjTranspose_apply, hRyd_val, hw00, hw01, w1, w2, w3, w4]
      norm_num
      ring
    have hRyd_W : ((erratumDiscoveryCancelModel.R_yd 1)ᴴ * W) cD0 cD0 =
        w1 + w2 - w3 + w4 := by
      rw [Matrix.mul_apply, cancel_sum_sensor]
      simp only [Matrix.conjTranspose_apply, hRyd_val, hw00, hw01, w1, w2, w3, w4]
      norm_num
      ring
    have hW_Rss_W : (Wᴴ * erratumDiscoveryCancelModel.R_ss * W) cD0 cD0 =
        (star w1 + star w2 - star w3 + star w4) * (w1 + w2 - w3 + w4) := by
      have hWA : (Wᴴ * centralizedSpeechSteering erratumDiscoveryCancelConfig
          erratumDiscoveryCancelModel.A) cD0 cS0 =
          star w1 + star w2 - star w3 + star w4 := by
        rw [Matrix.mul_apply, cancel_sum_sensor]
        simp only [Matrix.conjTranspose_apply, centralizedSpeechSteering_apply,
          erratumDiscoveryCancelModel, erratumCancelA, Matrix.of_apply, hw00, hw01,
          w1, w2, w3, w4]
        norm_num
        ring
      have hAW : ((centralizedSpeechSteering erratumDiscoveryCancelConfig
          erratumDiscoveryCancelModel.A)ᴴ * W) cS0 cD0 =
          w1 + w2 - w3 + w4 := by
        rw [Matrix.mul_apply, cancel_sum_sensor]
        simp only [Matrix.conjTranspose_apply, centralizedSpeechSteering_apply,
          erratumDiscoveryCancelModel, erratumCancelA, Matrix.of_apply, hw00, hw01,
          w1, w2, w3, w4]
        norm_num
        ring
      have hfac : Wᴴ * erratumDiscoveryCancelModel.R_ss * W =
          (Wᴴ * centralizedSpeechSteering erratumDiscoveryCancelConfig
            erratumDiscoveryCancelModel.A) *
            erratumDiscoveryCancelModel.R_ss_lat *
            ((centralizedSpeechSteering erratumDiscoveryCancelConfig
              erratumDiscoveryCancelModel.A)ᴴ * W) := by
        simp only [R_ss_def, Matrix.mul_assoc]
      rw [hfac, Matrix.mul_apply, cancel_sum_s, Matrix.mul_apply, cancel_sum_s, hWA, hAW]
      simp [erratumDiscoveryCancelModel, R_ss_lat_def]
    have hW_Rnn : Wᴴ * erratumDiscoveryCancelModel.R_nn * W = 0 := by
      have hRnn0 : erratumDiscoveryCancelModel.R_nn = 0 := by
        ext i j
        simp only [R_nn_def, Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun n _ ↦ Fin.elim0 n
      rw [hRnn0, Matrix.mul_zero, Matrix.zero_mul]
    have hW_Rvv_W : (Wᴴ * erratumDiscoveryCancelModel.R_vv * W) cD0 cD0 =
        star w1 * w1 + star w2 * w2 + star w3 * w3 + star w4 * w4 := by
      have hRvv_one : erratumDiscoveryCancelModel.R_vv = 1 := by
        ext ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
        by_cases hk : k₁ = k₂
        · subst hk
          simp [R_vv_def, Matrix.blockDiagonal'_apply, erratumDiscoveryCancelModel,
            Matrix.one_apply]
        · have hne : (⟨k₁, m₁⟩ : SensorIdx erratumDiscoveryCancelConfig) ≠ ⟨k₂, m₂⟩ :=
            fun h ↦ hk (congrArg Sigma.fst h)
          simp [R_vv_def, Matrix.blockDiagonal'_apply, hk, hne]
      rw [hRvv_one, Matrix.mul_one, Matrix.mul_apply, cancel_sum_sensor]
      simp only [Matrix.conjTranspose_apply, hw00, hw01, w1, w2, w3, w4, star_zero, zero_mul]
      ring
    have hquad : Wᴴ * erratumDiscoveryCancelModel.R_yy * W =
        Wᴴ * erratumDiscoveryCancelModel.R_ss * W +
          Wᴴ * erratumDiscoveryCancelModel.R_nn * W +
          Wᴴ * erratumDiscoveryCancelModel.R_vv * W := by
      simp only [R_yy_def, Matrix.mul_add, Matrix.add_mul]
    have htr :
        lmmseObj erratumDiscoveryCancelModel.R_yy (erratumDiscoveryCancelModel.R_yd 1) 1 W =
          1 - (star w1 + star w2 - star w3 + star w4) - (w1 + w2 - w3 + w4) +
            ((star w1 + star w2 - star w3 + star w4) * (w1 + w2 - w3 + w4) +
              (star w1 * w1 + star w2 * w2 + star w3 * w3 + star w4 * w4)) := by
      rw [lmmseObj_apply, hquad, hW_Rnn, add_zero]
      simp only [Matrix.trace, Matrix.diag, hsum_D, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply_eq, hW_Ryd, hRyd_W, hW_Rss_W, hW_Rvv_W]
    rw [htr]
    have hre :
        (1 - (star w1 + star w2 - star w3 + star w4) - (w1 + w2 - w3 + w4) +
          ((star w1 + star w2 - star w3 + star w4) * (w1 + w2 - w3 + w4) +
            (star w1 * w1 + star w2 * w2 + star w3 * w3 + star w4 * w4))).re - 1 / 5 =
          (w1.re + w2.re - w3.re + w4.re - 4 / 5) ^ 2 +
            (w1.re - 1 / 5) ^ 2 + (w2.re - 1 / 5) ^ 2 +
            (w3.re + 1 / 5) ^ 2 + (w4.re - 1 / 5) ^ 2 +
            (w1.im + w2.im - w3.im + w4.im) ^ 2 +
            w1.im ^ 2 + w2.im ^ 2 + w3.im ^ 2 + w4.im ^ 2 := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.sub_im]
      ring
    have hnonneg :
        0 ≤ (w1.re + w2.re - w3.re + w4.re - 4 / 5) ^ 2 +
          (w1.re - 1 / 5) ^ 2 + (w2.re - 1 / 5) ^ 2 +
          (w3.re + 1 / 5) ^ 2 + (w4.re - 1 / 5) ^ 2 +
          (w1.im + w2.im - w3.im + w4.im) ^ 2 +
          w1.im ^ 2 + w2.im ^ 2 + w3.im ^ 2 + w4.im ^ 2 := by positivity
    linarith
  exact ⟨hRdd, hno_rec, hnw_ne, hcent_mse, hdmwf_mse⟩

/-! #### Probability-Space Realization Refuting Theorem 1 Signal-Estimate Equality -/

/-- Discrete 16-point sample space carrying uniform probability measure `erratumProbMeasure`
and independent Walsh–Rademacher random variables realizing `erratumDiscoveryCancelModel`. -/
@[expose] def ErratumSampleSpace : Type := Fin 16

instance : Fintype ErratumSampleSpace := inferInstanceAs (Fintype (Fin 16))
instance : DecidableEq ErratumSampleSpace := inferInstanceAs (DecidableEq (Fin 16))
instance : MeasurableSpace ErratumSampleSpace := ⊤
instance : DiscreteMeasurableSpace ErratumSampleSpace := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure $\mu = \frac{1}{16}\sum_{\omega=0}^{15} \delta_\omega$ on
`ErratumSampleSpace`. -/
noncomputable def erratumProbMeasure : MeasureTheory.Measure ErratumSampleSpace :=
  (16 : ENNReal)⁻¹ • MeasureTheory.Measure.count

noncomputable instance : MeasureTheory.MeasureSpace ErratumSampleSpace :=
  ⟨erratumProbMeasure⟩

/-- `erratumProbMeasure` is a genuine probability measure ($\mu(\Omega) = 1$). -/
theorem isProbabilityMeasure_erratumProbMeasure :
    MeasureTheory.IsProbabilityMeasure erratumProbMeasure := by
  refine ⟨?_⟩
  change ((16 : ENNReal)⁻¹ • MeasureTheory.Measure.count) Set.univ = 1
  rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.count_univ]
  have hcard : ENat.card ErratumSampleSpace = 16 := by
    change ENat.card (Fin 16) = 16
    simp
  rw [hcard]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private instance : MeasureTheory.IsProbabilityMeasure erratumProbMeasure :=
  isProbabilityMeasure_erratumProbMeasure

private def evenPop4 (x : ℕ) : Bool :=
  ((x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)) % 2 == 0

private def walshBool (mask : ℕ) (ω : ErratumSampleSpace) : Bool :=
  evenPop4 (mask &&& (ω : Fin 16).val)

private def walshVal (mask : ℕ) (ω : ErratumSampleSpace) : ℂ :=
  if walshBool mask ω then 1 else -1

private def sensorMask : Fin 3 → Fin 2 → ℕ
  | 0, 0 => 8
  | 0, 1 => 2
  | 1, 0 => 3
  | 1, 1 => 4
  | 2, 0 => 5
  | 2, 1 => 6

private lemma integral_erratumProbMeasure (f : ErratumSampleSpace → ℂ) :
    ∫ ω, f ω ∂erratumProbMeasure = (1 / 16 : ℂ) * ∑ ω : ErratumSampleSpace, f ω := by
  have hf : MeasureTheory.Integrable f erratumProbMeasure := MeasureTheory.Integrable.of_finite
  rw [MeasureTheory.integral_fintype hf]
  have hreal : ∀ ω : ErratumSampleSpace, erratumProbMeasure.real {ω} = (1 / 16 : ℝ) := by
    intro ω
    rw [MeasureTheory.measureReal_def]
    change (((16 : ENNReal)⁻¹ • MeasureTheory.Measure.count) {ω}).toReal = 1 / 16
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.count_singleton,
      mul_one, ENNReal.toReal_inv]
    norm_num
  simp_rw [hreal, Complex.real_smul]
  rw [← Finset.mul_sum]
  push_cast
  rfl

private lemma walshVal_mul_star (m₁ m₂ : ℕ) (ω : ErratumSampleSpace) :
    walshVal m₁ ω * star (walshVal m₂ ω) =
      if (walshBool m₁ ω == walshBool m₂ ω) then 1 else -1 := by
  unfold walshVal
  cases walshBool m₁ ω <;> cases walshBool m₂ ω <;> simp

private lemma integral_walshVal_self (m : ℕ) :
    ∫ ω, walshVal m ω * star (walshVal m ω) ∂erratumProbMeasure = 1 := by
  rw [integral_erratumProbMeasure]
  simp only [walshVal_mul_star, beq_self_eq_true, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ : Finset ErratumSampleSpace).card = 16 :=
    Fintype.card_fin 16
  rw [hcard]
  norm_num

private lemma integral_walshVal_orthog {m₁ m₂ : ℕ}
    (hsum0 :
      (∑ ω : Fin 16,
        if evenPop4 (m₁ &&& ω.val) == evenPop4 (m₂ &&& ω.val) then (1 : ℤ) else -1) = 0) :
    ∫ ω, walshVal m₁ ω * star (walshVal m₂ ω) ∂erratumProbMeasure = 0 := by
  rw [integral_erratumProbMeasure]
  simp_rw [walshVal_mul_star]
  have hcast := congrArg (Int.cast : ℤ → ℂ) hsum0
  push_cast at hcast
  change (1 / 16 : ℂ) *
    (∑ ω : Fin 16,
      if (evenPop4 (m₁ &&& ω.val) == evenPop4 (m₂ &&& ω.val)) = true then (1 : ℂ) else -1) = 0
  rw [hcast, mul_zero]

/-- Concrete `SignalRealization` of `erratumDiscoveryCancelModel` on the probability space
`(ErratumSampleSpace, erratumProbMeasure)`. -/
noncomputable def erratumCancelSignalRealization :
    SignalRealization erratumDiscoveryCancelModel ErratumSampleSpace erratumProbMeasure where
  s_lat := fun ω _ ↦ walshVal 1 ω
  n_lat := fun _ n ↦ Fin.elim0 n
  v := fun ω k m ↦ walshVal (sensorMask k ⟨m.val, by rw [← cancel_Mk_eq k]; exact m.isLt⟩) ω
  int_ss := fun _ _ ↦ MeasureTheory.Integrable.of_finite
  int_nn := fun n _ ↦ Fin.elim0 n
  int_vv := fun _ _ _ _ ↦ MeasureTheory.Integrable.of_finite
  int_sn := fun _ n ↦ Fin.elim0 n
  int_sv := fun _ _ _ ↦ MeasureTheory.Integrable.of_finite
  int_nv := fun n _ _ ↦ Fin.elim0 n
  cov_ss := by
    intro s₁ s₂
    rw [cancel_Qs_eq s₁, cancel_Qs_eq s₂, integral_walshVal_self]
    simp [erratumDiscoveryCancelModel, R_ss_lat_def]
  cov_nn := fun n _ ↦ Fin.elim0 n
  cov_vv := by
    intro k₁ m₁ k₂ m₂
    by_cases h : k₁ = k₂
    · subst h
      by_cases hm : m₁ = m₂
      · subst hm
        rw [integral_walshVal_self]
        simp [erratumDiscoveryCancelModel]
      · simp only [↓reduceDIte, erratumDiscoveryCancelModel, Matrix.one_apply, hm, ↓reduceIte]
        rcases cancel_fin3_cases k₁ with rfl | rfl | rfl <;>
          rcases cancel_M_cases m₁ with rfl | rfl <;>
          rcases cancel_M_cases m₂ with rfl | rfl
        all_goals try exact absurd rfl hm
        all_goals exact integral_walshVal_orthog (by decide)
    · simp only [h, ↓reduceDIte]
      rcases cancel_fin3_cases k₁ with rfl | rfl | rfl <;>
        rcases cancel_fin3_cases k₂ with rfl | rfl | rfl <;>
        rcases cancel_M_cases m₁ with rfl | rfl <;>
        rcases cancel_M_cases m₂ with rfl | rfl
      all_goals try exact absurd rfl h
      all_goals exact integral_walshVal_orthog (by decide)
  cov_sn := fun _ n ↦ Fin.elim0 n
  cov_sv := by
    intro s k m
    rcases cancel_fin3_cases k with rfl | rfl | rfl <;>
      rcases cancel_M_cases m with rfl | rfl <;>
      exact integral_walshVal_orthog (by decide)
  cov_nv := fun n _ _ ↦ Fin.elim0 n

/-- Realization-level counterexample to **Theorem 1** (`pd_dmwf2025.tex`, line 645,
$\tilde{\mathbf{W}}_k^{\mathrm{H}}\tilde{\mathbf{y}}_k = \hat{\mathbf{W}}_k^{\mathrm{H}}
\mathbf{y}$): on `(ErratumSampleSpace, erratumProbMeasure)` with `IsProbabilityMeasure`, for every
estimation filter $\tilde{\mathbf{W}}$ at node $k = 1$, there exists a positive-probability sample
$\omega$ where $\tilde{\mathbf{W}}^{\mathrm{H}}\tilde{\mathbf{y}}_1(\omega) \neq
\hat{\mathbf{W}}_1^{\mathrm{H}}\mathbf{y}(\omega)$ (hence they disagree even up to
$\mu$-a.e. equality). -/
theorem erratumTheorem1_signalRealization_counterexample
    (Wtilde : Matrix (ObsIdx erratumDiscoveryCancelConfig 1)
      (Fin erratumDiscoveryCancelConfig.D) ℂ) :
    (∃ ω : ErratumSampleSpace,
      erratumCancelSignalRealization.applyEstFilter erratumDiscoveryCancelModel.fusionMatrix
          Wtilde ω ≠
        erratumCancelSignalRealization.applyCentralFilter
          (erratumDiscoveryCancelModel.centralizedMWF 1) ω) ∧
    ¬ (erratumCancelSignalRealization.applyEstFilter erratumDiscoveryCancelModel.fusionMatrix
          Wtilde =ᵐ[erratumProbMeasure]
        erratumCancelSignalRealization.applyCentralFilter
          (erratumDiscoveryCancelModel.centralizedMWF 1)) := by
  let ω₀ : ErratumSampleSpace := (0 : Fin 16)
  let ω₈ : ErratumSampleSpace := (8 : Fin 16)
  have hsum_n : ∀ f : Fin erratumDiscoveryCancelConfig.Q_n → ℂ, (∑ n, f n) = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun n _ ↦ Fin.elim0 n
  have hs_eq :
      erratumCancelSignalRealization.s_lat ω₀ = erratumCancelSignalRealization.s_lat ω₈ := by
    ext s
    have hb : walshBool 1 ω₀ = walshBool 1 ω₈ := by decide
    simp [erratumCancelSignalRealization, walshVal, hb]
  have hn_eq :
      erratumCancelSignalRealization.n_lat ω₀ = erratumCancelSignalRealization.n_lat ω₈ := by
    ext n
    exact Fin.elim0 n
  have hcs_diff :
      erratumCancelSignalRealization.centralSignal ω₀ ⟨0, ⟨0, by decide⟩⟩ = 2 ∧
      erratumCancelSignalRealization.centralSignal ω₈ ⟨0, ⟨0, by decide⟩⟩ = 0 ∧
      ∀ x : SensorIdx erratumDiscoveryCancelConfig,
        x ≠ ⟨0, ⟨0, by decide⟩⟩ →
          erratumCancelSignalRealization.centralSignal ω₀ x =
            erratumCancelSignalRealization.centralSignal ω₈ x := by
    refine ⟨?_, ?_, ?_⟩
    · have hb1 : walshBool 1 ω₀ = true := by decide
      have hb8 : walshBool 8 ω₀ = true := by decide
      simp only [centralSignal_def, localSignal_def, Pi.add_apply,
        erratumCancelSignalRealization, erratumDiscoveryCancelModel, erratumCancelA,
        Matrix.mulVec, dotProduct, cancel_sum_s, hsum_n, Matrix.of_apply, sensorMask, walshVal,
        hb1, hb8]
      norm_num
    · have hb1 : walshBool 1 ω₈ = true := by decide
      have hb8 : walshBool 8 ω₈ = false := by decide
      simp only [centralSignal_def, localSignal_def, Pi.add_apply,
        erratumCancelSignalRealization, erratumDiscoveryCancelModel, erratumCancelA,
        Matrix.mulVec, dotProduct, cancel_sum_s, hsum_n, Matrix.of_apply, sensorMask, walshVal,
        hb1, hb8]
      norm_num
    · rintro ⟨k, m⟩ hx
      have hb2 : walshBool 2 ω₀ = walshBool 2 ω₈ := by decide
      have hb3 : walshBool 3 ω₀ = walshBool 3 ω₈ := by decide
      have hb4 : walshBool 4 ω₀ = walshBool 4 ω₈ := by decide
      have hb5 : walshBool 5 ω₀ = walshBool 5 ω₈ := by decide
      have hb6 : walshBool 6 ω₀ = walshBool 6 ω₈ := by decide
      have hv_eq :
          erratumCancelSignalRealization.v ω₀ k m =
            erratumCancelSignalRealization.v ω₈ k m := by
        rcases cancel_fin3_cases k with rfl | rfl | rfl <;>
          rcases cancel_M_cases m with rfl | rfl
        · exact absurd rfl hx
        · dsimp only [erratumCancelSignalRealization, walshVal, sensorMask]; rw [hb2]
        · dsimp only [erratumCancelSignalRealization, walshVal, sensorMask]; rw [hb3]
        · dsimp only [erratumCancelSignalRealization, walshVal, sensorMask]; rw [hb4]
        · dsimp only [erratumCancelSignalRealization, walshVal, sensorMask]; rw [hb5]
        · dsimp only [erratumCancelSignalRealization, walshVal, sensorMask]; rw [hb6]
      simp only [centralSignal_def, localSignal_def, Pi.add_apply, hs_eq, hn_eq, hv_eq]
  have hest_eq :
      erratumCancelSignalRealization.applyEstFilter erratumDiscoveryCancelModel.fusionMatrix
        Wtilde ω₀ cD0 =
      erratumCancelSignalRealization.applyEstFilter erratumDiscoveryCancelModel.fusionMatrix
        Wtilde ω₈ cD0 := by
    rw [erratumCancelSignalRealization.applyEstFilter_eq_applyCentralFilter,
      erratumCancelSignalRealization.applyEstFilter_eq_applyCentralFilter]
    set W := liftMatrix erratumDiscoveryCancelConfig erratumDiscoveryCancelModel.fusionMatrix 1 *
      Wtilde
    have hw00 : W ⟨0, ⟨0, by decide⟩⟩ cD0 = 0 :=
      cancel_liftMatrix_zero_on_node_zero Wtilde ⟨0, by decide⟩ cD0
    simp only [applyCentralFilter_def, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = ⟨0, ⟨0, by decide⟩⟩
    · subst hx
      simp [Matrix.conjTranspose_apply, hw00]
    · rw [hcs_diff.2.2 x hx]
  have hcent_ne :
      erratumCancelSignalRealization.applyCentralFilter
        (erratumDiscoveryCancelModel.centralizedMWF 1) ω₀ cD0 ≠
      erratumCancelSignalRealization.applyCentralFilter
        (erratumDiscoveryCancelModel.centralizedMWF 1) ω₈ cD0 := by
    intro hcent_eq
    have hsub :
        erratumCancelSignalRealization.applyCentralFilter
          (erratumDiscoveryCancelModel.centralizedMWF 1) ω₀ cD0 -
        erratumCancelSignalRealization.applyCentralFilter
          (erratumDiscoveryCancelModel.centralizedMWF 1) ω₈ cD0 = 2 / 7 := by
      simp only [applyCentralFilter_def, Matrix.mulVec, dotProduct, cancel_sum_sensor]
      rw [hcs_diff.2.2 ⟨0, ⟨1, by decide⟩⟩ (by decide),
        hcs_diff.2.2 ⟨1, ⟨0, by decide⟩⟩ (by decide),
        hcs_diff.2.2 ⟨1, ⟨1, by decide⟩⟩ (by decide),
        hcs_diff.2.2 ⟨2, ⟨0, by decide⟩⟩ (by decide),
        hcs_diff.2.2 ⟨2, ⟨1, by decide⟩⟩ (by decide),
        hcs_diff.1, hcs_diff.2.1, cancel_centralizedMWF_one]
      simp [Matrix.conjTranspose_apply]
      norm_num
    rw [hcent_eq, sub_self] at hsub
    norm_num at hsub
  have hex :
      ∃ ω : ErratumSampleSpace,
        erratumCancelSignalRealization.applyEstFilter erratumDiscoveryCancelModel.fusionMatrix
            Wtilde ω ≠
          erratumCancelSignalRealization.applyCentralFilter
            (erratumDiscoveryCancelModel.centralizedMWF 1) ω := by
    by_cases h0 :
        erratumCancelSignalRealization.applyEstFilter erratumDiscoveryCancelModel.fusionMatrix
            Wtilde ω₀ =
          erratumCancelSignalRealization.applyCentralFilter
            (erratumDiscoveryCancelModel.centralizedMWF 1) ω₀
    · refine ⟨ω₈, fun h8 ↦ hcent_ne ?_⟩
      have h0d := congr_fun h0 cD0
      have h8d := congr_fun h8 cD0
      exact h0d.symm.trans (hest_eq.trans h8d)
    · exact ⟨ω₀, h0⟩
  refine ⟨hex, fun hae ↦ ?_⟩
  rcases hex with ⟨ωstar, hne_ω⟩
  have hmeas0 : erratumProbMeasure ({ωstar} : Set ErratumSampleSpace) = 0 := by
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) (MeasureTheory.ae_iff.mp hae)
    rw [Set.mem_singleton_iff.mp hx]
    exact hne_ω
  have hmeas_pos : erratumProbMeasure ({ωstar} : Set ErratumSampleSpace) = (16 : ENNReal)⁻¹ := by
    change ((16 : ENNReal)⁻¹ • MeasureTheory.Measure.count) {ωstar} = (16 : ENNReal)⁻¹
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.count_singleton, mul_one]
  rw [hmeas_pos] at hmeas0
  exact (ENNReal.inv_ne_zero.mpr (by norm_num)) hmeas0

/-! ### Section 2: 2-Node FODS Counterexample Failing Both Fixed First-$\bar{Q}_q$ Selectors -/

/-- 2-node FODS configuration with $M = (2, 2)$, $Q^{(\mathrm{s})} = 1$,
$Q^{(\mathrm{n})} = 0$, $D = 1$, and $\mathcal{O}_k = \{s_0\}$. -/
@[expose] def erratumSelectorTwoNodeConfig : WASNConfig 2 where
  M := ![2, 2]
  Q_s := 1
  Q_n := 0
  D := 1
  hD := fun k ↦ by fin_cases k <;> decide
  obs := fun _ ↦ {Sum.inl 0}

private lemma sel2_fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨_ | _ | _, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private abbrev s2S0 : Fin erratumSelectorTwoNodeConfig.Q_s := ⟨0, by decide⟩

private lemma sel2_Qs_eq (s : Fin erratumSelectorTwoNodeConfig.Q_s) : s = s2S0 := by
  rcases s with ⟨_ | _, hs⟩
  · rfl
  · have : erratumSelectorTwoNodeConfig.Q_s = 1 := rfl; omega

private lemma sel2_Mk_eq (k : Fin 2) : erratumSelectorTwoNodeConfig.M k = 2 := by
  rcases sel2_fin2_cases k with rfl | rfl <;> rfl

private lemma sel2_M_cases {k : Fin 2} (m : Fin (erratumSelectorTwoNodeConfig.M k)) :
    m = ⟨0, by rw [sel2_Mk_eq]; decide⟩ ∨ m = ⟨1, by rw [sel2_Mk_eq]; decide⟩ := by
  rcases m with ⟨_ | _ | _, hm⟩
  · left; rfl
  · right; rfl
  · have := sel2_Mk_eq k; omega

/-- Strict sensor-excess condition $M_q > \bar{Q}_q = Q_q = 1$ at both nodes of
`erratumSelectorTwoNodeConfig`. -/
theorem erratumSelectorTwoNodeConfig_numShared_lt_M (q : Fin 2) :
    numShared erratumSelectorTwoNodeConfig q = 1 ∧
    numObs erratumSelectorTwoNodeConfig q = 1 ∧
    numShared erratumSelectorTwoNodeConfig q < erratumSelectorTwoNodeConfig.M q := by
  fin_cases q <;> decide

private lemma sel2_sharedObs (q : Fin 2) :
    sharedObs erratumSelectorTwoNodeConfig q =
      ({Sum.inl s2S0} : Finset (SourceIdx erratumSelectorTwoNodeConfig)) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    fin_cases q <;> decide
  · have h1 : (sharedObs erratumSelectorTwoNodeConfig q).card = 1 :=
      (erratumSelectorTwoNodeConfig_numShared_lt_M q).1
    rw [h1, Finset.card_singleton]

private lemma sel2_sharedOrderEmb (q : Fin 2)
    (r : Fin (numShared erratumSelectorTwoNodeConfig q)) :
    sharedOrderEmb erratumSelectorTwoNodeConfig q r =
      (Sum.inl s2S0 : SourceIdx erratumSelectorTwoNodeConfig) := by
  have hmem : sharedOrderEmb erratumSelectorTwoNodeConfig q r ∈
      ({Sum.inl s2S0} : Finset (SourceIdx erratumSelectorTwoNodeConfig)) := by
    rw [← sel2_sharedObs q]
    exact sharedOrderEmb_mem erratumSelectorTwoNodeConfig q r
  exact Finset.mem_singleton.mp hmem

/-- Steering matrices $\mathbf{a}_0 = [1, 0]^{\mathrm{T}}$ and
$\mathbf{a}_1 = [0, 1]^{\mathrm{T}}$ for the 2-node selector counterexample. -/
@[expose] def erratumSel2A :
    ∀ k : Fin 2,
      Matrix (Fin (erratumSelectorTwoNodeConfig.M k)) (Fin erratumSelectorTwoNodeConfig.Q_s) ℂ :=
  fun k ↦ Matrix.of fun m _ ↦ if m.val = k.val then 1 else 0

/-- Empty noise steering matrices for `erratumSelectorTwoNodeConfig`. -/
@[expose] def erratumSel2B :
    ∀ k : Fin 2,
      Matrix (Fin (erratumSelectorTwoNodeConfig.M k)) (Fin erratumSelectorTwoNodeConfig.Q_n) ℂ :=
  fun _ ↦ 0

private lemma sel2_hObsZero :
    ∀ (k : Fin 2) (j : SourceIdx erratumSelectorTwoNodeConfig),
      j ∉ erratumSelectorTwoNodeConfig.obs k →
        ∀ m : Fin (erratumSelectorTwoNodeConfig.M k),
          localSteering erratumSel2A erratumSel2B k m j = 0 := by
  intro k j hj _
  rcases j with s | n
  · rw [sel2_Qs_eq s] at hj
    fin_cases k <;> exact absurd (Finset.mem_singleton_self _) hj
  · exact Fin.elim0 n

private lemma sel2_hFullColRank :
    ∀ q : Fin 2,
      Function.Injective
        (reducedSharedSteering erratumSelectorTwoNodeConfig
          erratumSel2A erratumSel2B q).mulVec := by
  intro q v₁ v₂ h
  ext r
  have hcard := (erratumSelectorTwoNodeConfig_numShared_lt_M q).1
  have huniq : ∀ r' : Fin (numShared erratumSelectorTwoNodeConfig q), r' = r := fun r' ↦
    Fin.ext (by have := r'.isLt; have := r.isLt; omega)
  let mq : Fin (erratumSelectorTwoNodeConfig.M q) := ⟨q.val, by rw [sel2_Mk_eq]; exact q.isLt⟩
  have hmq := congr_fun h mq
  simp only [Matrix.mulVec, dotProduct] at hmq
  rw [Finset.sum_eq_single r, Finset.sum_eq_single r] at hmq
  · rw [reducedSharedSteering_apply, sel2_sharedOrderEmb, localSteering_apply_inl] at hmq
    have hone : erratumSel2A q mq s2S0 = 1 := by simp [erratumSel2A, mq]
    simpa [hone] using hmq
  · intro r' _ hr'; exact absurd (huniq r') hr'
  · intro hr'; exact absurd (Finset.mem_univ r) hr'
  · intro r' _ hr'; exact absurd (huniq r') hr'
  · intro hr'; exact absurd (Finset.mem_univ r) hr'

/-- Valid 2-node FODS `WASNModel` with full-column-rank local steering
$\mathbf{a}_0 = [1, 0]^{\mathrm{T}}$ and $\mathbf{a}_1 = [0, 1]^{\mathrm{T}}$. -/
noncomputable def erratumSelectorTwoNodeModel : WASNModel erratumSelectorTwoNodeConfig where
  A := erratumSel2A
  B := erratumSel2B
  speechPower := fun _ ↦ 1
  hSpeechPower := fun _ ↦ zero_lt_one
  noisePower := Fin.elim0
  hNoisePower := fun n ↦ Fin.elim0 n
  selfNoiseCov := fun _ ↦ 1
  hSelfNoisePosDef := fun _ ↦ Matrix.PosDef.one
  hObsZero := sel2_hObsZero
  hFullColRank := sel2_hFullColRank

/-- `erratumSelectorTwoNodeModel` fails `WASNModel.DiscoveryNonDegen` (already for $K = 2$, at
node $q = 0$). -/
theorem erratumSelectorTwoNodeModel_not_discoveryNonDegen :
    ¬ erratumSelectorTwoNodeModel.DiscoveryNonDegen := by
  intro hnd
  have h0 := hnd 0
  have hsum0 :
      (∑ k ∈ otherNodes 2 (0 : Fin 2),
        (reducedSharedSteeringAt erratumSelectorTwoNodeConfig erratumSelectorTwoNodeModel.A
          erratumSelectorTwoNodeModel.B k 0)ᴴ *
          discoverySel erratumSelectorTwoNodeConfig k 0) = 0 := by
    ext r c
    have hcard := (erratumSelectorTwoNodeConfig_numShared_lt_M 0).1
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by have := r.isLt; omega)
    have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.isLt; omega)
    subst hr; subst hc
    have hother : otherNodes 2 (0 : Fin 2) = {1} := by decide
    rw [hother, Finset.sum_singleton, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases sel2_M_cases m with rfl | rfl
    · simp [reducedSharedSteeringAt_apply, sel2_sharedOrderEmb, sharedLocalSteering_apply,
        sel2_sharedObs, erratumSelectorTwoNodeModel, erratumSel2A]
    · simp [discoverySel_apply]
  rw [hsum0] at h0
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h0
  have hcard := (erratumSelectorTwoNodeConfig_numShared_lt_M 0).1
  rw [← Matrix.det_reindex_self (finCongr hcard), Matrix.det_fin_one] at hdet
  simp at hdet

/-- On `erratumSelectorTwoNodeModel` at node $q = 1$, the incoming discovery sum is invertible and
$\mathbf{R}_{\mathbf{y}_1\boldsymbol{\rho}_1} \neq \mathbf{0}$, whereas the ideal first-channel
product $\mathbf{R}_{\mathbf{y}_1\mathring{\mathbf{y}}_1}\mathring{\mathbf{E}}_1 = \mathbf{0}$, so
no matrix $\mathbf{X}$ (invertible or not) satisfies Section III.C Eq. (37). -/
theorem erratumEq35_twoNode_counterexample_without_hIdeal :
    IsUnit
      (∑ k ∈ otherNodes 2 (1 : Fin 2),
        (reducedSharedSteeringAt erratumSelectorTwoNodeConfig erratumSelectorTwoNodeModel.A
          erratumSelectorTwoNodeModel.B k 1)ᴴ *
          discoverySel erratumSelectorTwoNodeConfig k 1) ∧
    erratumSelectorTwoNodeModel.R_yq_ycirc 1 * idealSharedSel erratumSelectorTwoNodeConfig 1 = 0 ∧
    erratumSelectorTwoNodeModel.R_yq_rho 1 ≠ 0 ∧
    ∀ X : Matrix (Fin (numShared erratumSelectorTwoNodeConfig 1))
        (Fin (numShared erratumSelectorTwoNodeConfig 1)) ℂ,
      erratumSelectorTwoNodeModel.R_yq_rho 1 ≠
        (erratumSelectorTwoNodeModel.R_yq_ycirc 1 *
          idealSharedSel erratumSelectorTwoNodeConfig 1) * X := by
  have hcard := (erratumSelectorTwoNodeConfig_numShared_lt_M 1).1
  let r0 : Fin (numShared erratumSelectorTwoNodeConfig 1) := ⟨0, by omega⟩
  let m00 : Fin (erratumSelectorTwoNodeConfig.M 0) := ⟨0, by decide⟩
  let m11 : Fin (erratumSelectorTwoNodeConfig.M 1) := ⟨1, by decide⟩
  have hds_one :
      (∑ k ∈ otherNodes 2 (1 : Fin 2),
        (reducedSharedSteeringAt erratumSelectorTwoNodeConfig erratumSelectorTwoNodeModel.A
          erratumSelectorTwoNodeModel.B k 1)ᴴ *
          discoverySel erratumSelectorTwoNodeConfig k 1) r0 r0 = 1 := by
    have hother : otherNodes 2 (1 : Fin 2) = {0} := by decide
    rw [hother, Finset.sum_singleton, Matrix.mul_apply, Finset.sum_eq_single m00]
    · simp [reducedSharedSteeringAt_apply, sel2_sharedOrderEmb, sharedLocalSteering_apply,
        sel2_sharedObs, erratumSelectorTwoNodeModel, erratumSel2A, m00, r0]
    · intro m _ hm
      rcases sel2_M_cases m with rfl | rfl
      · exact absurd rfl hm
      · simp [discoverySel_apply, r0]
    · intro hmem; exact absurd (Finset.mem_univ m00) hmem
  have hds_unit :
      IsUnit
        (∑ k ∈ otherNodes 2 (1 : Fin 2),
          (reducedSharedSteeringAt erratumSelectorTwoNodeConfig erratumSelectorTwoNodeModel.A
            erratumSelectorTwoNodeModel.B k 1)ᴴ *
            discoverySel erratumSelectorTwoNodeConfig k 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (finCongr hcard)]
    refine isUnit_iff_ne_zero.mpr ?_
    rw [Matrix.det_fin_one]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hr0 : (finCongr hcard).symm 0 = r0 := by ext; rfl
    rw [hr0, hds_one]
    exact one_ne_zero
  have hycirc_zero :
      erratumSelectorTwoNodeModel.R_yq_ycirc 1 *
        idealSharedSel erratumSelectorTwoNodeConfig 1 = 0 := by
    rw [erratumSelectorTwoNodeModel.R_yq_ycirc_sel_eq_reduced 1]
    have hid0 :
        (reducedSharedSteering erratumSelectorTwoNodeConfig erratumSelectorTwoNodeModel.A
          erratumSelectorTwoNodeModel.B 1)ᴴ *
          idealSharedSel erratumSelectorTwoNodeConfig 1 = 0 := by
      ext r c
      have hr : r = r0 := Fin.ext (by have := r.isLt; omega)
      have hc : c = r0 := Fin.ext (by have := c.isLt; omega)
      subst hr; subst hc
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rcases sel2_M_cases m with rfl | rfl
      · simp [reducedSharedSteering_apply, sel2_sharedOrderEmb, erratumSelectorTwoNodeModel,
          erratumSel2A]
      · simp [idealSharedSel_apply, r0]
    rw [hid0, Matrix.mul_zero]
  have hrho_ne : erratumSelectorTwoNodeModel.R_yq_rho 1 ≠ 0 := by
    intro h0
    have hent := congr_fun (congr_fun h0 m11) r0
    rw [erratumSelectorTwoNodeModel.R_yq_rho_eq_reduced 1, Matrix.mul_apply,
      Finset.sum_eq_single r0] at hent
    · rw [hds_one, mul_one, Matrix.mul_apply, Finset.sum_eq_single r0] at hent
      · simp [reducedSharedSteering_apply, WASNModel.reducedLatCov_apply, sel2_sharedOrderEmb,
          erratumSelectorTwoNodeModel, erratumSel2A, R_xx_lat_def, R_ss_lat_def,
          m11, r0] at hent
      · intro r _ hr; exact absurd (Fin.ext (by have := r.isLt; omega)) hr
      · intro hmem; exact absurd (Finset.mem_univ r0) hmem
    · intro r _ hr; exact absurd (Fin.ext (by have := r.isLt; omega)) hr
    · intro hmem; exact absurd (Finset.mem_univ r0) hmem
  refine ⟨hds_unit, hycirc_zero, hrho_ne, fun X hEq ↦ hrho_ne ?_⟩
  rw [hEq, hycirc_zero, Matrix.zero_mul]

/-! ### Section 3: 3-Node Model Satisfying Global `DiscoveryNonDegen` Yet Refuting Eq. (37) -/

/-- Steering matrices $\mathbf{a}_0 = [1, 0]^{\mathrm{T}}$, $\mathbf{a}_1 = [1, 0]^{\mathrm{T}}$,
$\mathbf{a}_2 = [0, 1]^{\mathrm{T}}$ over `erratumDiscoveryCancelConfig`. -/
@[expose] def erratumIdealSelA :
    ∀ k : Fin 3,
      Matrix (Fin (erratumDiscoveryCancelConfig.M k)) (Fin erratumDiscoveryCancelConfig.Q_s) ℂ :=
  fun k ↦ Matrix.of fun m _ ↦ if (k = 2 ∧ m.val = 1) ∨ (k ≠ 2 ∧ m.val = 0) then 1 else 0

private lemma idealSel3_hFullColRank :
    ∀ q : Fin 3,
      Function.Injective
        (reducedSharedSteering erratumDiscoveryCancelConfig erratumIdealSelA
          erratumCancelB q).mulVec := by
  intro q v₁ v₂ h
  ext r
  have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M q).1
  have huniq : ∀ r' : Fin (numShared erratumDiscoveryCancelConfig q), r' = r := fun r' ↦
    Fin.ext (by have := r'.isLt; have := r.isLt; omega)
  let mq : Fin (erratumDiscoveryCancelConfig.M q) :=
    if hq2 : q = 2 then ⟨1, by rw [cancel_Mk_eq]; decide⟩
    else ⟨0, by rw [cancel_Mk_eq]; decide⟩
  have hmq := congr_fun h mq
  simp only [Matrix.mulVec, dotProduct] at hmq
  rw [Finset.sum_eq_single r, Finset.sum_eq_single r] at hmq
  · rw [reducedSharedSteering_apply, cancel_sharedOrderEmb, localSteering_apply_inl] at hmq
    have hone : erratumIdealSelA q mq cS0 = 1 := by
      rcases cancel_fin3_cases q with rfl | rfl | rfl <;> simp [erratumIdealSelA, mq]
    simpa [hone] using hmq
  · intro r' _ hr'; exact absurd (huniq r') hr'
  · intro hr'; exact absurd (Finset.mem_univ r) hr'
  · intro r' _ hr'; exact absurd (huniq r') hr'
  · intro hr'; exact absurd (Finset.mem_univ r) hr'

private lemma idealSel3_hObsZero :
    ∀ (k : Fin 3) (j : SourceIdx erratumDiscoveryCancelConfig),
      j ∉ erratumDiscoveryCancelConfig.obs k →
        ∀ m : Fin (erratumDiscoveryCancelConfig.M k),
          localSteering erratumIdealSelA erratumCancelB k m j = 0 := by
  intro k j hj _
  rcases j with s | n
  · rw [cancel_Qs_eq s] at hj
    fin_cases k <;> exact absurd (Finset.mem_singleton_self _) hj
  · exact Fin.elim0 n

/-- Valid 3-node FODS `WASNModel` ($\mathbf{a}_0 = [1, 0]^{\mathrm{T}}$,
$\mathbf{a}_1 = [1, 0]^{\mathrm{T}}$, $\mathbf{a}_2 = [0, 1]^{\mathrm{T}}$) satisfying
`WASNModel.DiscoveryNonDegen` at every node while violating `hIdeal` at node $q = 2$. -/
noncomputable def erratumIdealSelThreeNodeModel : WASNModel erratumDiscoveryCancelConfig where
  A := erratumIdealSelA
  B := erratumCancelB
  speechPower := fun _ ↦ 1
  hSpeechPower := fun _ ↦ zero_lt_one
  noisePower := Fin.elim0
  hNoisePower := fun n ↦ Fin.elim0 n
  selfNoiseCov := fun _ ↦ 1
  hSelfNoisePosDef := fun _ ↦ Matrix.PosDef.one
  hObsZero := idealSel3_hObsZero
  hFullColRank := idealSel3_hFullColRank

/-- `erratumIdealSelThreeNodeModel` satisfies `WASNModel.DiscoveryNonDegen` globally across all
three nodes (with discovery sums $1, 1, 2$ at $q = 0, 1, 2$). -/
theorem erratumIdealSelThreeNodeModel_discoveryNonDegen :
    erratumIdealSelThreeNodeModel.DiscoveryNonDegen := by
  intro q
  have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M q).1
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (finCongr hcard)]
  refine isUnit_iff_ne_zero.mpr ?_
  rw [Matrix.det_fin_one]
  have hc0 : (finCongr hcard).symm 0 = ⟨0, by omega⟩ := by ext; rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hc0]
  have hsum_M : ∀ (k : Fin 3) (f : Fin (erratumDiscoveryCancelConfig.M k) → ℂ),
      (∑ m, f m) = f ⟨0, by rw [cancel_Mk_eq]; decide⟩ + f ⟨1, by rw [cancel_Mk_eq]; decide⟩ := by
    intro k f
    rcases cancel_fin3_cases k with rfl | rfl | rfl
    · have hU : (Finset.univ : Finset (Fin (erratumDiscoveryCancelConfig.M 0))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      rw [hU, Finset.sum_pair (by decide)]
    · have hU : (Finset.univ : Finset (Fin (erratumDiscoveryCancelConfig.M 1))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      rw [hU, Finset.sum_pair (by decide)]
    · have hU : (Finset.univ : Finset (Fin (erratumDiscoveryCancelConfig.M 2))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      rw [hU, Finset.sum_pair (by decide)]
  rcases cancel_fin3_cases q with rfl | rfl | rfl
  · have hother : otherNodes 3 (0 : Fin 3) = {1, 2} := by decide
    rw [hother, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp [Matrix.add_apply, Matrix.mul_apply, hsum_M, reducedSharedSteeringAt_apply,
      cancel_sharedOrderEmb, sharedLocalSteering_apply, cancel_sharedObs,
      erratumIdealSelThreeNodeModel, erratumIdealSelA]
  · have hother : otherNodes 3 (1 : Fin 3) = {0, 2} := by decide
    rw [hother, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp [Matrix.add_apply, Matrix.mul_apply, hsum_M, reducedSharedSteeringAt_apply,
      cancel_sharedOrderEmb, sharedLocalSteering_apply, cancel_sharedObs,
      erratumIdealSelThreeNodeModel, erratumIdealSelA]
  · have hother : otherNodes 3 (2 : Fin 3) = {0, 1} := by decide
    rw [hother, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp [Matrix.add_apply, Matrix.mul_apply, hsum_M, reducedSharedSteeringAt_apply,
      cancel_sharedOrderEmb, sharedLocalSteering_apply, cancel_sharedObs,
      erratumIdealSelThreeNodeModel, erratumIdealSelA]

/-- Even though `erratumIdealSelThreeNodeModel` satisfies `WASNModel.DiscoveryNonDegen` globally
(so Theorem 1 holds!), Section III.C Eq. (37) fails at node $q = 2$ without `hIdeal`:
$\mathbf{R}_{\mathbf{y}_2\mathring{\mathbf{y}}_2}\mathring{\mathbf{E}}_2 = \mathbf{0}$ while
$\mathbf{R}_{\mathbf{y}_2\boldsymbol{\rho}_2} \neq \mathbf{0}$. -/
theorem erratumEq35_counterexample_under_global_discoveryNonDegen :
    erratumIdealSelThreeNodeModel.DiscoveryNonDegen ∧
    erratumIdealSelThreeNodeModel.R_yq_ycirc 2 * idealSharedSel erratumDiscoveryCancelConfig 2 = 0 ∧
    erratumIdealSelThreeNodeModel.R_yq_rho 2 ≠ 0 ∧
    ∀ X : Matrix (Fin (numShared erratumDiscoveryCancelConfig 2))
        (Fin (numShared erratumDiscoveryCancelConfig 2)) ℂ,
      erratumIdealSelThreeNodeModel.R_yq_rho 2 ≠
        (erratumIdealSelThreeNodeModel.R_yq_ycirc 2 *
          idealSharedSel erratumDiscoveryCancelConfig 2) * X := by
  have hnd := erratumIdealSelThreeNodeModel_discoveryNonDegen
  have hcard := (erratumDiscoveryCancelConfig_numShared_lt_M 2).1
  let r0 : Fin (numShared erratumDiscoveryCancelConfig 2) := ⟨0, by omega⟩
  have hycirc_zero :
      erratumIdealSelThreeNodeModel.R_yq_ycirc 2 *
        idealSharedSel erratumDiscoveryCancelConfig 2 = 0 := by
    rw [erratumIdealSelThreeNodeModel.R_yq_ycirc_sel_eq_reduced 2]
    have hid0 :
        (reducedSharedSteering erratumDiscoveryCancelConfig erratumIdealSelThreeNodeModel.A
          erratumIdealSelThreeNodeModel.B 2)ᴴ *
          idealSharedSel erratumDiscoveryCancelConfig 2 = 0 := by
      ext r c
      have hr : r = r0 := Fin.ext (by have := r.isLt; omega)
      have hc : c = r0 := Fin.ext (by have := c.isLt; omega)
      subst hr; subst hc
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rcases cancel_M_cases m with rfl | rfl
      · simp [reducedSharedSteering_apply, cancel_sharedOrderEmb, erratumIdealSelThreeNodeModel,
          erratumIdealSelA]
      · simp [idealSharedSel_apply, r0]
    rw [hid0, Matrix.mul_zero]
  have hrho_ne : erratumIdealSelThreeNodeModel.R_yq_rho 2 ≠ 0 := by
    intro h0
    have hinj := erratumIdealSelThreeNodeModel.fusionMatrix_mulVec_injective hnd 2
    have hP0 : erratumIdealSelThreeNodeModel.fusionMatrix 2 = 0 := by
      change (erratumIdealSelThreeNodeModel.R_yy_local 2)⁻¹ *
        erratumIdealSelThreeNodeModel.R_yq_rho 2 = 0
      rw [h0, Matrix.mul_zero]
    let v1 : Fin (numShared erratumDiscoveryCancelConfig 2) → ℂ := fun _ ↦ 1
    have hz :
        erratumIdealSelThreeNodeModel.fusionMatrix 2 *ᵥ v1 =
          erratumIdealSelThreeNodeModel.fusionMatrix 2 *ᵥ 0 := by
      rw [hP0]
      simp
    have hv := congr_fun (hinj hz) r0
    norm_num [v1] at hv
  refine ⟨hnd, hycirc_zero, hrho_ne, fun X hEq ↦ hrho_ne ?_⟩
  rw [hEq, hycirc_zero, Matrix.zero_mul]

end Papers.arxiv_2603_09735
