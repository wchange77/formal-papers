module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2305_19448.ISpSStability
public import Papers.arxiv_2305_19448.WitnessKKTBranch2
import Mathlib.Analysis.Convex.Hull
/-!
# Joint End-to-End Nonlinear ISpS Witness
Joint non-vacuity instantiation of Theorems 4 and 5 from Zawadi Mdoe, Dinesh Krishnamoorthy, and
Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage MPC*
(`arXiv:2305.19448v1`, `manuscript.tex`) on a concrete 2D
nonlinear discrete-time plant with two disturbance realizations, nontrivial horizon adaptation,
and verified regional ISpS closed-loop stability under standard Lean axioms. Errata: None.
-/
public section
open Filter Metric Set Dynamics Optimization ODE Matrix
open scoped Topology BigOperators Matrix InnerProductSpace
namespace Papers.arxiv_2305_19448
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

section JointNonVacuityWitness
private lemma norm_sq_euc2 (v : Euc 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp
private lemma norm_mk2_le (a b : ℝ) : ‖mk2 a b‖ ≤ |a| + |b| := by
  have hsq : ‖mk2 a b‖ ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [norm_sq_euc2]; change a ^ 2 + b ^ 2 ≤ _
    nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
  nlinarith [norm_nonneg (mk2 a b), abs_nonneg a, abs_nonneg b]
private lemma abs_sq_diff_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a ^ 2 - b ^ 2| ≤ 2 * M * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) le_rfl (abs_nonneg _)
    (by linarith [abs_nonneg a])
private lemma witG0_lip {x₁ x₂ d₁ d₂ : Euc 2} (hx₁ : ‖x₁‖ ≤ 1) (hx₂ : ‖x₂‖ ≤ 1)
    (hd₁ : ‖d₁‖ ≤ 1) : |witG0 x₁ d₁ - witG0 x₂ d₂| ≤ ‖x₁ - x₂‖ + ‖d₁ - d₂‖ := by
  have hx1 := (abs_coord_le_norm_euc2 x₁).1; have hx2 := (abs_coord_le_norm_euc2 x₂).1
  have hb1 : |(1 / 4 : ℝ) + (1 / 8) * (x₁ 0 + x₂ 0) + (1 / 16) * d₁ 0| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hx1, abs_le.mp hx2,
      abs_le.mp (abs_coord_le_norm_euc2 d₁).1]
  have hb2 : |(1 / 16 : ℝ) * x₂ 0| ≤ 1 := by
    rw [abs_mul]; linarith [show |(1 / 16 : ℝ)| = 1 / 16 by norm_num, abs_le.mp hx2]
  rw [show witG0 x₁ d₁ - witG0 x₂ d₂ = ((1 / 4 : ℝ) + (1 / 8) * (x₁ 0 + x₂ 0) + (1 / 16) * d₁ 0) *
    (x₁ 0 - x₂ 0) + (1 / 16) * x₂ 0 * (d₁ 0 - d₂ 0) by simp only [witG0_def]; ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_mul hb1 (abs_coord_le_norm_euc2 (x₁ - x₂)).1 (abs_nonneg _)
    (by norm_num)).trans (by linarith)) ((mul_le_mul hb2 (abs_coord_le_norm_euc2 (d₁ - d₂)).1
    (abs_nonneg _) (by norm_num)).trans (by linarith))
private lemma wit_chain_sum (N : ℕ) (z ν d_s : ℕ → Euc 2)
    (hdyn : ∀ i < N, z (i + 1) = witDyn (z i) (ν i) (d_s i)) :
    witTerm (z N) (d_s (N - 1)) + ∑ i ∈ Finset.range N, witStage (z i) (ν i) (d_s i) =
      2 * ‖z 0‖ ^ 2 + ∑ i ∈ Finset.range N, ((ν i 0) ^ 2 + (9 / 8 : ℝ) * (ν i 1 + z i 1) ^ 2) := by
  induction N with | zero => simp [witTerm_def] | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hl : witStage (z m) (ν m) (d_s m) + witTerm (z (m + 1)) (d_s m) =
        witTerm (z m) (d_s (m - 1)) + (ν m 0 ^ 2 + (9 / 8 : ℝ) * (ν m 1 + z m 1) ^ 2) := by
      rw [hdyn m (Nat.lt_succ_self m), wit_hjb_identity]; simp [witTerm_def]; ring
    have hp := ih fun i hi ↦ hdyn i (Nat.lt_succ_of_lt hi)
    simp only [Nat.add_sub_cancel]; linarith
private lemma wit_chain_opt {N : ℕ} {x : Euc 2} {z ν d_s : ℕ → Euc 2} (hz0 : z 0 = x)
    (hdyn : ∀ i < N, z (i + 1) = witDyn (z i) (ν i) (d_s i))
    (hle : witTerm (z N) (d_s (N - 1)) + ∑ i ∈ Finset.range N, witStage (z i) (ν i) (d_s i) ≤
      2 * ‖x‖ ^ 2) : ∀ i < N, ν i = witKf (z i) := fun i hi ↦ by
  rw [wit_chain_sum N z ν d_s hdyn, hz0] at hle
  have hnn : ∀ j ∈ Finset.range N, (0 : ℝ) ≤ (ν j 0) ^ 2 + (9 / 8 : ℝ) * (ν j 1 + z j 1) ^ 2 :=
    fun _ _ ↦ by positivity
  have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn)) i (Finset.mem_range.mpr hi)
  have h0sq : ν i 0 ^ 2 = 0 := by nlinarith [sq_nonneg (ν i 0), sq_nonneg (ν i 1 + z i 1)]
  have h1sq : (ν i 1 + z i 1) ^ 2 = 0 := by linarith
  ext a; fin_cases a <;> simp [witKf_def, sq_eq_zero_iff.mp h0sq,
    show ν i 1 = -z i 1 by linarith [sq_eq_zero_iff.mp h1sq]]
private lemma wit_lipschitz_bounds :
    let Ω_ch := convexHull ℝ (range witProb.tree.disturbanceParam)
    (∀ x₁ ∈ witPlant.stateSet, ∀ x₂ ∈ witPlant.stateSet, ∀ u₁ ∈ witPlant.inputSet,
      ∀ u₂ ∈ witPlant.inputSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        ‖witPlant.dynamics x₁ u₁ d₁ - witPlant.dynamics x₂ u₂ d₂‖ ≤
          2 * (‖x₁ - x₂‖ + ‖u₁ - u₂‖ + ‖d₁ - d₂‖)) ∧
    (∀ x₁ ∈ witPlant.stateSet, ∀ x₂ ∈ witPlant.stateSet, ∀ u₁ ∈ witPlant.inputSet,
      ∀ u₂ ∈ witPlant.inputSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        |witStage x₁ u₁ d₁ - witStage x₂ u₂ d₂| ≤ 16 * (‖x₁ - x₂‖ + ‖u₁ - u₂‖ + ‖d₁ - d₂‖)) ∧
    (∀ x₁ ∈ witPlant.stateSet, ∀ x₂ ∈ witPlant.stateSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        |witTerm x₁ d₁ - witTerm x₂ d₂| ≤ 4 * (‖x₁ - x₂‖ + ‖d₁ - d₂‖)) := by
  have hch : convexHull ℝ (range witProb.tree.disturbanceParam) ⊆ closedBall 0 1 := convexHull_min
    (fun _ ⟨r, hr⟩ ↦ by
      rw [← hr, mem_closedBall, dist_zero_right]
      simpa [witProb_def, witTree_def] using wit_dParam_norm r)
    (convex_closedBall 0 1)
  have hm1 : ∀ {z : Euc 2}, z ∈ witPlant.stateSet → ‖z‖ ≤ 1 := fun hz ↦ by
    simpa [witPlant_def, mem_closedBall, dist_zero_right] using hz
  have hm2 : ∀ {z : Euc 2}, z ∈ witPlant.inputSet → ‖z‖ ≤ 2 := fun hz ↦ by
    simpa [witPlant_def, mem_closedBall, dist_zero_right] using hz
  have hmd : ∀ {d : Euc 2}, d ∈ convexHull ℝ (range witProb.tree.disturbanceParam) → ‖d‖ ≤ 1 :=
    fun hd ↦ by simpa [mem_closedBall, dist_zero_right] using hch hd
  refine ⟨fun x₁ hx₁ x₂ hx₂ u₁ _ u₂ _ d₁ hd₁ d₂ hd₂ ↦ ?_,
    fun x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ d₁ hd₁ d₂ hd₂ ↦ ?_, fun x₁ hx₁ x₂ hx₂ d₁ _ d₂ _ ↦ ?_⟩
  · have hg := witG0_lip (d₂ := d₂) (hm1 hx₁) (hm1 hx₂) (hmd hd₁)
    have hdf : witDyn x₁ u₁ d₁ - witDyn x₂ u₂ d₂ = mk2 (witG0 x₁ d₁ - witG0 x₂ d₂)
        ((1 / 4 : ℝ) * (x₁ 1 - x₂ 1 + (u₁ 1 - u₂ 1))) := by
      ext i; fin_cases i <;> simp [witDyn_def]; ring
    have hc1 : |(1 / 4 : ℝ) * (x₁ 1 - x₂ 1 + (u₁ 1 - u₂ 1))| ≤
        (1 / 4 : ℝ) * (‖x₁ - x₂‖ + ‖u₁ - u₂‖) := by
      rw [abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
        (abs_coord_le_norm_euc2 (x₁ - x₂)).2 (abs_coord_le_norm_euc2 (u₁ - u₂)).2)) (by norm_num)
    change ‖witDyn x₁ u₁ d₁ - witDyn x₂ u₂ d₂‖ ≤ _; rw [hdf]
    exact (norm_mk2_le _ _).trans
      (by linarith [norm_nonneg (x₁ - x₂), norm_nonneg (u₁ - u₂), norm_nonneg (d₁ - d₂)])
  · have hx1 := hm1 hx₁; have hx2 := hm1 hx₂; have hu1 := hm2 hu₁; have hu2 := hm2 hu₂
    have hkx : ‖witKf x₁ - witKf x₂‖ ≤ ‖x₁ - x₂‖ := by
      have hsq : ‖witKf x₁ - witKf x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
        rw [norm_sq_euc2, norm_sq_euc2]; change (0 - 0) ^ 2 + (-x₁ 1 - -x₂ 1) ^ 2 ≤
          (x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2; nlinarith [sq_nonneg (x₁ 0 - x₂ 0)]
      nlinarith [norm_nonneg (witKf x₁ - witKf x₂), norm_nonneg (x₁ - x₂)]
    have hkf : ∀ z : Euc 2, ‖z‖ ≤ 1 → ‖witKf z‖ ≤ 1 := fun z hz ↦ by
      have hsq : ‖witKf z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [norm_sq_euc2, norm_sq_euc2]; change (0 : ℝ) ^ 2 + (-z 1) ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2
        nlinarith [sq_nonneg (z 0)]
      nlinarith [norm_nonneg (witKf z), norm_nonneg z]
    have hxx := (abs_sq_diff_le (M := 1) (by simpa using hx1) (by simpa using hx2)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x₁ x₂) (by norm_num))
    have hgg := (abs_sq_diff_le (M := 1 / 2) ((witG0_abs_le hx1 (hmd hd₁)).trans (by linarith))
      ((witG0_abs_le hx2 (hmd hd₂)).trans (by linarith))).trans
      (by simpa using witG0_lip (d₂ := d₂) hx1 hx2 (hmd hd₁))
    have huu : |‖u₁ - witKf x₁‖ ^ 2 - ‖u₂ - witKf x₂‖ ^ 2| ≤ 6 * (‖x₁ - x₂‖ + ‖u₁ - u₂‖) := by
      have hb1 : |‖u₁ - witKf x₁‖| ≤ 3 := by
        rw [abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith [hkf x₁ hx1])
      have hb2 : |‖u₂ - witKf x₂‖| ≤ 3 := by
        rw [abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith [hkf x₂ hx2])
      have hnd : |‖u₁ - witKf x₁‖ - ‖u₂ - witKf x₂‖| ≤ ‖u₁ - u₂‖ + ‖x₁ - x₂‖ := by
        have h1 := abs_norm_sub_norm_le (u₁ - witKf x₁) (u₂ - witKf x₂)
        rw [sub_sub_sub_comm] at h1; exact h1.trans ((norm_sub_le _ _).trans (by linarith))
      exact (abs_sq_diff_le (M := 3) hb1 hb2).trans (by linarith)
    simp only [witStage_def]
    rw [show (2 * ‖x₁‖ ^ 2 - 2 * witG0 x₁ d₁ ^ 2 + ‖u₁ - witKf x₁‖ ^ 2) -
      (2 * ‖x₂‖ ^ 2 - 2 * witG0 x₂ d₂ ^ 2 + ‖u₂ - witKf x₂‖ ^ 2) = 2 * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) -
      2 * (witG0 x₁ d₁ ^ 2 - witG0 x₂ d₂ ^ 2) + (‖u₁ - witKf x₁‖ ^ 2 - ‖u₂ - witKf x₂‖ ^ 2) by ring]
    have hab := (abs_add_le _ _).trans (add_le_add (abs_sub
      (2 * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)) (2 * (witG0 x₁ d₁ ^ 2 - witG0 x₂ d₂ ^ 2))) huu)
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hab
    linarith [norm_nonneg (x₁ - x₂), norm_nonneg (u₁ - u₂), norm_nonneg (d₁ - d₂)]
  · have hxx := (abs_sq_diff_le (M := 1) (by simpa using hm1 hx₁) (by simpa using hm1 hx₂)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x₁ x₂) (by norm_num))
    simp only [witTerm_def]
    rw [show 2 * ‖x₁‖ ^ 2 - 2 * ‖x₂‖ ^ 2 = 2 * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) by ring,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    linarith [norm_nonneg (x₁ - x₂), norm_nonneg (d₁ - d₂)]
private lemma nomFeas_unpack {nx nu nd N : ℕ} {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {Xf : Set (Euc nx)}
    {d₀ : Euc nd} {x : Euc nx} {z : ℕ → Euc nx} {ν : ℕ → Euc nu}
    (hf : IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N d₀) x z ν) :
    0 < N ∧ z 0 = x ∧ (∀ i < N, z (i + 1) = plant.dynamics (z i) (ν i) d₀) ∧
      (∀ i ≤ N, z i ∈ plant.stateSet) ∧ (∀ i < N, ν i ∈ plant.inputSet) ∧
      d₀ ∈ plant.disturbanceSet ∧ z N ∈ Xf := by
  simpa only [standardNominalProblem_plant, standardNominalProblem_terminalSet,
    standardNominalProblem_horizon, standardNominalProblem_nominalDisturbance] using
    (isNominalFeasible_iff _ _ _ _).mp hf
private lemma nomFeas_mk {nx nu nd N : ℕ} {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {Xf : Set (Euc nx)}
    {d₀ : Euc nd} {x : Euc nx} {z : ℕ → Euc nx} {ν : ℕ → Euc nu}
    (h : 0 < N ∧ z 0 = x ∧ (∀ i < N, z (i + 1) = plant.dynamics (z i) (ν i) d₀) ∧
      (∀ i ≤ N, z i ∈ plant.stateSet) ∧ (∀ i < N, ν i ∈ plant.inputSet) ∧
      d₀ ∈ plant.disturbanceSet ∧ z N ∈ Xf) :
    IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N d₀) x z ν :=
  (isNominalFeasible_iff _ _ _ _).mpr (by simpa only [standardNominalProblem_plant,
    standardNominalProblem_terminalSet, standardNominalProblem_horizon,
    standardNominalProblem_nominalDisturbance] using h)
private lemma nomObj_eq {nx nu nd N : ℕ} {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {Xf : Set (Euc nx)}
    {d₀ : Euc nd} {z : ℕ → Euc nx} {ν : ℕ → Euc nu} :
    nominalObjective (standardNominalProblem plant ℓ ψ Xf N d₀) z ν =
      ψ (z N) d₀ + ∑ i ∈ Finset.range N, ℓ (z i) (ν i) d₀ := by simp [nominalObjective_def]
private lemma wit_nom_opt_bound {x_k : Euc 2} (hx_k : x_k ∈ closedBall (0 : Euc 2) 1)
    {N_k : ℕ} {z₀ ν₀ : ℕ → Euc 2}
    (hopt : IsNominalOptimal
      (standardNominalProblem witPlant witStage witTerm (closedBall 0 (1 / 2)) N_k 0) x_k z₀ ν₀)
    {j : ℕ} (hj : j ≤ N_k) : ‖z₀ j‖ ≤ (1 / 2 : ℝ) ^ j * ‖x_k‖ := by
  obtain ⟨hf₀, hobj₀⟩ := (isNominalOptimal_iff _ _ _ _).mp hopt; have p := nomFeas_unpack hf₀
  let S := standardNominalProblem witPlant witStage witTerm (closedBall 0 (1 / 2)) N_k 0
  let zr : ℕ → Euc 2 := Nat.rec x_k fun _ s ↦ witDyn s (witKf s) 0
  have hz := fun k ↦ wit_kf_rollout_bounds
    (by simpa [mem_closedBall, dist_zero_right] using hx_k) (fun _ ↦ 0) (fun _ ↦ by simp) k
  have hfr : IsNominalFeasible S x_k zr (fun k ↦ witKf (zr k)) := nomFeas_mk ⟨p.1, rfl,
    fun _ _ ↦ rfl,
    fun k _ ↦ by simpa [witPlant_def, mem_closedBall, dist_zero_right] using (hz k).1,
    fun k _ ↦ by simpa [witPlant_def] using wit_kf_mem_U (hz k).1, by simp [witPlant_def],
    by simpa [mem_closedBall, dist_zero_right] using (hz N_k).2 p.1⟩
  have hvl : nominalObjective S z₀ ν₀ ≤ 2 * ‖x_k‖ ^ 2 := by
    rw [hobj₀]; refine (nominalValue_le hfr ⟨0, fun _ ⟨z, ν, hf, hv⟩ ↦ by
      subst hv; have q := nomFeas_unpack hf; rw [nomObj_eq]
      rw [wit_chain_sum N_k z ν (fun _ ↦ 0) q.2.2.1, q.2.1]; positivity⟩).trans_eq ?_
    rw [nomObj_eq, wit_chain_sum N_k zr (fun k ↦ witKf (zr k)) (fun _ ↦ 0) fun _ _ ↦ rfl,
      Finset.sum_eq_zero fun k _ ↦ by simp [witKf_def]]; simp [zr]
  rw [nomObj_eq] at hvl; have hν := wit_chain_opt p.2.1 p.2.2.1 hvl
  induction j with | zero => simp [p.2.1] | succ k ih =>
    have hlt : k < N_k := hj
    have hzk : ‖z₀ k‖ ≤ 1 := by
      simpa [witPlant_def, mem_closedBall, dist_zero_right] using p.2.2.2.1 k hlt.le
    rw [p.2.2.1 k hlt, hν k hlt]
    calc ‖witDyn (z₀ k) (witKf (z₀ k)) 0‖ ≤ (1 / 2 : ℝ) * ‖z₀ k‖ := wit_step_contract hzk (by simp)
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x_k‖) :=
        mul_le_mul_of_nonneg_left (ih hlt.le) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x_k‖ := by ring
/-- Joint end-to-end 2D nonlinear witness (`Fin 2` state/input/disturbance spaces, fully branched
scenario tree over `Fin 2 → Fin 2` with `disturbanceDiameter = 1 > 0`, nonlinear dynamics
$x_0^2$, nontrivial feedback $\kappa_f(x) = (0, -x_1)$, and horizon adaptation in `{1, 2}`)
simultaneously discharging **all** hypotheses of Theorems 4 and 5 and `IsRegionalISpS`. -/
theorem exists_joint_adaptive_horizon_isps_witness_fin_two :
    ∃ (P : MultiStageMPCProblem (Fin 2 → Fin 2) (Fin 2) 2 2 2) (plant : UncertainPlant 2 2 2)
      (ℓ : Euc 2 → Euc 2 → Euc 2 → ℝ) (ψ : Euc 2 → Euc 2 → ℝ) (Xf : Set (Euc 2)) (d₀ : Euc 2)
      (κ_f : Euc 2 → Euc 2) (H_state : Euc 2 → ℕ) (α_p α_qψ α_3 : ℝ → ℝ) (x₀ : Euc 2),
      0 < disturbanceDiameter P.tree.disturbanceParam ∧ x₀ ∈ plant.stateSet ∧ x₀ ≠ 0 ∧
      (∃ x u d, plant.dynamics (2 • x) (2 • u) d ≠ 2 • plant.dynamics x u d) ∧
      H_state x₀ = 2 ∧ H_state 0 = 1 ∧
      IsFullyBranchedTree P.tree 2 ∧ HasFullBranchingUpTo P.tree 2 ∧
      BasicStabilityAssumptions P plant ℓ ψ Xf d₀ 1 2 ∧
      StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_f α_p α_qψ id ∧
      TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ (fun _ ↦ Xf) Xf κ_f
        α_qψ α_qψ id ∧
      RecursiveFeasibilityAssumption P plant 1 2 (fun _ _ xn ↦ H_state xn) plant.stateSet ∧
      NominalNonlinearEffectsAssumption P plant ℓ ψ Xf d₀ 1 2 (fun _ _ xn ↦ H_state xn)
        plant.stateSet α_p α_qψ α_qψ α_3 ∧
      IsRegionalISpS (stateHorizonClosedLoop P H_state) plant.stateSet d₀
        (range P.tree.disturbanceParam) := by
  let X : Set (Euc 2) := closedBall 0 1; let Xf : Set (Euc 2) := closedBall 0 (1 / 2)
  let H_state : Euc 2 → ℕ := fun xn ↦ if ‖xn‖ ≤ 1 / 4 then 1 else 2
  let α_p : ℝ → ℝ := fun s ↦ (3 / 2 : ℝ) * s ^ 2
  let α_qψ : ℝ → ℝ := fun s ↦ 2 * s ^ 2; let α_3 : ℝ → ℝ := fun s ↦ s ^ 2
  have hΔd : 0 < disturbanceDiameter witProb.tree.disturbanceParam := by
    have hn : ‖mk2 1 0‖ = 1 := by
      have hsq : ‖mk2 1 0‖ ^ 2 = 1 := by rw [norm_sq_euc2]; simp
      nlinarith [norm_nonneg (mk2 1 0)]
    have h01 : ‖witDParam 1 - witDParam 0‖ = 1 := by simp [witDParam_def, hn]
    have hle := norm_sub_le_disturbanceDiameter witDParam 1 0
    simp only [witProb_def, MultiStageMPCProblem.ofPlant_tree, witTree_def,
      fullyBranchedScenarioTree_disturbanceParam]; linarith
  have hPc : ∀ N ∈ admissibleHorizons 1 2, ∀ x ∈ X,
      (∃ z ν, IsMultiStageOptimal (witProb.withHorizon N) x z ν) ∧
      adaptiveValue witProb N x = 2 * ‖x‖ ^ 2 ∧ adaptiveFeedback witProb N x = witKf x :=
    fun N hN x hx ↦ by
    have hNb := (mem_admissibleHorizons_iff 1 2 N).mp hN
    let res := wit_quad_opt_char witProb N (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rfl (by simp [witProb_def, witTree_def]) hNb.1 (fun c i hi ↦ by
        have hi2 : i < 2 := lt_of_lt_of_le hi hNb.2
        simp only [witProb_def, MultiStageMPCProblem.ofPlant_tree, witTree_def,
          fullyBranchedScenarioTree_scenarioDisturbance, hi2, ↓reduceDIte]
        exact ⟨⟨_, rfl⟩, by simpa [mem_closedBall, dist_zero_right] using wit_dParam_norm _⟩) hx
    exact ⟨res.1, res.2.1, res.2.2.1⟩
  have hNc : ∀ N ∈ admissibleHorizons 1 2, ∀ x ∈ X,
      (∃ z ν, IsMultiStageOptimal ((witProb.nominalEquivalent 0).withHorizon N) x z ν) ∧
      adaptiveValue (witProb.nominalEquivalent 0) N x = 2 * ‖x‖ ^ 2 ∧
      adaptiveFeedback (witProb.nominalEquivalent 0) N x = witKf x := fun N hN x hx ↦
    let res := wit_quad_opt_char (witProb.nominalEquivalent 0) N (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (by simp [witProb_def, witTree_def])
      ((mem_admissibleHorizons_iff 1 2 N).mp hN).1
      (fun _ _ _ ↦ ⟨⟨0, by simp [witDParam_def]⟩, by simp⟩) hx
    ⟨res.1, res.2.1, res.2.2.1⟩
  have hlp := wit_lipschitz_bounds
  have hb : BasicStabilityAssumptions witProb witPlant witStage witTerm Xf 0 1 2 :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, zero_lt_one, by norm_num,
      ⟨2, 16, 4, by norm_num, by norm_num, by norm_num, hlp.1, hlp.2.1, hlp.2.2⟩,
      isCompact_closedBall 0 1, interior_maximal ball_subset_closedBall isOpen_ball
        (mem_ball_self zero_lt_one), isCompact_closedBall 0 2, interior_maximal
        ball_subset_closedBall isOpen_ball (mem_ball_self (by norm_num : (0 : ℝ) < 2)),
      fun c ↦ by simp [witProb_def, witTree_def], by simpa [witProb_def] using wit_tree_sum,
      ⟨⟨0, by simp [witProb_def, witTree_def, witDParam_def]⟩, by simp [witPlant_def]⟩,
      fun N hN ↦ by
        rcases (by have := (mem_admissibleHorizons_iff 1 2 N).mp hN; omega : N = 1 ∨ N = 2)
          with rfl | rfl
        · exact ⟨witHorizonNLPBranch1⟩
        · exact ⟨witHorizonNLPBranch2⟩⟩
  have hs : StageCostProperty witPlant witStage witProb.tree.disturbanceParam 0 witKf α_p α_qψ id :=
    ⟨(ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
      (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), ODE.isClassK_id,
      fun x hx ↦
        wit_kf_mem_U (by simpa [witPlant_def, mem_closedBall, dist_zero_right] using hx),
      fun x hx u _ r ↦ by
        have hx1 : ‖x‖ ≤ 1 := by simpa [witPlant_def, mem_closedBall, dist_zero_right] using hx
        have hg := witG0_abs_le hx1 (wit_dParam_norm r)
        have hg2 : witG0 x (witDParam r) ^ 2 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
          nlinarith [sq_abs (witG0 x (witDParam r)), abs_nonneg (witG0 x (witDParam r)),
            norm_nonneg x]
        simp only [witStage_def, α_p]; have hnn := sq_nonneg ‖u - witKf x‖
        simpa [witProb_def, witTree_def] using (show (3 / 2 : ℝ) * ‖x‖ ^ 2 ≤
          2 * ‖x‖ ^ 2 - 2 * witG0 x (witDParam r) ^ 2 + ‖u - witKf x‖ ^ 2 by linarith),
      fun x _ r ↦ by
        simp only [witStage_def, α_qψ, id_eq]
        simpa [witProb_def, witTree_def] using (show 2 * ‖x‖ ^ 2 -
            2 * witG0 x (witDParam r) ^ 2 + ‖witKf x - witKf x‖ ^ 2 ≤
            2 * ‖x‖ ^ 2 + ‖witDParam r - 0‖ by
          rw [sub_self, norm_zero]
          linarith [sq_nonneg (witG0 x (witDParam r)), norm_nonneg (witDParam r - 0)])⟩
  have ht : TerminalConditionsAssumption witPlant witStage witTerm witProb.tree.disturbanceParam 0
      (fun _ ↦ Xf) Xf witKf α_qψ α_qψ id :=
    ⟨(iInter_const Xf).symm, fun x hx ↦ wit_kf_mem_U
        ((by simpa [Xf, mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ 1 / 2).trans
          (by norm_num)),
      fun x hx r ↦ by
        have h2 : ‖x‖ ≤ 1 / 2 := by simpa [Xf, mem_closedBall, dist_zero_right] using hx
        simpa [witProb_def, witTree_def, witPlant_def, Xf, mem_closedBall, dist_zero_right] using
          (wit_step_contract (h2.trans (by norm_num)) (wit_dParam_norm r)).trans (by linarith),
      fun x hx ↦ by
        simpa [witPlant_def, Xf, mem_closedBall, dist_zero_right] using
          (by simpa [Xf, mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ 1 / 2).trans
            (by norm_num : (1 / 2 : ℝ) ≤ 1),
      isCompact_closedBall 0 (1 / 2), interior_maximal ball_subset_closedBall isOpen_ball
        (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)),
      (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
      (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), ODE.isClassK_id,
      fun x _ _ ↦ by simp only [witTerm_def, α_qψ]; linarith,
      fun x _ r ↦ by
        simp only [witTerm_def, α_qψ, id_eq]
        linarith [norm_nonneg (witProb.tree.disturbanceParam r - 0)],
      fun x _ r ↦ by
        have h := wit_hjb_identity x (witKf x) (witDParam r)
        have h0 : (witKf x).ofLp 0 = 0 := rfl
        have h1 : (witKf x).ofLp 1 + x.ofLp 1 = 0 := by change -x.ofLp 1 + x.ofLp 1 = 0; ring
        rw [show witProb.tree.disturbanceParam r = witDParam r by simp [witProb_def, witTree_def]]
        simp only [witPlant_def, witTerm_def] at h ⊢
        rw [h0, h1] at h; norm_num at h; linarith⟩
  have hbr : HasFullBranchingUpTo witProb.tree 2 :=
    hasFullBranchingUpTo_fullyBranchedScenarioTree _ _ 2 0 (by norm_num)
  have hfa : ∀ N ∈ admissibleHorizons 1 2, ∀ x ∈ X, N ∈ feasibleHorizons witProb 1 2 x :=
    fun N hN x hx ↦ (mem_feasibleHorizons_iff witProb 1 2 x N).mpr ⟨hN,
      let ⟨z, ν, hopt⟩ := (hPc N hN x hx).1
      ⟨z, ν, ((isMultiStageOptimal_iff _ _ _ _).mp hopt).1⟩⟩
  have hsX : ∀ x ∈ X, ∀ N ∈ feasibleHorizons witProb 1 2 x, ∀ r,
      witPlant.dynamics x (adaptiveFeedback witProb N x) (witProb.tree.disturbanceParam r) ∈ X :=
    fun x hx N hN r ↦ by
      rw [(hPc N ((mem_feasibleHorizons_iff witProb 1 2 x N).mp hN).1 x hx).2.2,
        show witProb.tree.disturbanceParam r = witDParam r by simp [witProb_def, witTree_def]]
      have hx1 : ‖x‖ ≤ 1 := by simpa [X, mem_closedBall, dist_zero_right] using hx
      simpa [witPlant_def, X, mem_closedBall, dist_zero_right] using
        (wit_step_contract hx1 (wit_dParam_norm r)).trans (by linarith)
  have hHa : ∀ x, H_state x ∈ admissibleHorizons 1 2 := fun x ↦
    (mem_admissibleHorizons_iff 1 2 _).mpr
      (by dsimp [H_state]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩)
  have hrf : RecursiveFeasibilityAssumption witProb witPlant 1 2 (fun _ _ xn ↦ H_state xn) X :=
    ⟨Subset.rfl, by simp [X], fun x₀ hx₀ ↦
      hfa 2 ((mem_admissibleHorizons_iff 1 2 2).mpr ⟨by norm_num, le_rfl⟩) x₀ hx₀,
      hsX, fun x_k hx_k N_k hNk r ↦ hfa _ (hHa _) _ (hsX x_k hx_k N_k hNk r)⟩
  have hnl : NominalNonlinearEffectsAssumption witProb witPlant witStage witTerm Xf 0 1 2
      (fun _ _ xn ↦ H_state xn) X α_p α_qψ α_qψ α_3 :=
    ⟨ODE.isClassKInf_pow two_ne_zero, fun x_k hx_k N_k hNk z₀ ν₀ hopt r _ ↦ by
      have hNkb := (mem_admissibleHorizons_iff 1 2 N_k).mp
        ((mem_feasibleHorizons_iff witProb 1 2 x_k N_k).mp hNk).1
      have hpow : (1 / 2 : ℝ) ^ N_k ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      have hbd := (wit_nom_opt_bound hx_k hopt le_rfl).trans
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
      have hsq : ‖z₀ N_k‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖x_k‖ ^ 2 := by
        nlinarith [norm_nonneg (z₀ N_k), norm_nonneg x_k]
      dsimp only [α_qψ, α_p, α_3]; linarith,
    fun x_k hx_k N_k hNk z₀ ν₀ hopt r hlt ↦ by
      have hNkb := (mem_admissibleHorizons_iff 1 2 N_k).mp
        ((mem_feasibleHorizons_iff witProb 1 2 x_k N_k).mp hNk).1
      set xn := witPlant.dynamics x_k (adaptiveFeedback witProb N_k x_k)
        (witProb.tree.disturbanceParam r)
      have hHg : 1 ≤ H_state xn := by dsimp [H_state]; split_ifs <;> norm_num
      have hN2 : N_k = 2 := by omega
      have hH1 : H_state xn = 1 := by omega
      have hbd2 : ‖z₀ 2‖ ≤ (1 / 4 : ℝ) * ‖x_k‖ := by
        have h1 := wit_nom_opt_bound hx_k hopt (by omega : 2 ≤ N_k); norm_num at h1; exact h1
      have hx1 : ‖x_k‖ ≤ 1 := by simpa [X, mem_closedBall, dist_zero_right] using hx_k
      have hsq : ‖z₀ (H_state xn + 1)‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖x_k‖ ^ 2 := by
        rw [hH1]; nlinarith [norm_nonneg (z₀ 2), norm_nonneg x_k, sq_nonneg ‖x_k‖]
      refine ⟨?_, by dsimp only [α_qψ, α_p, α_3]; linarith⟩
      rw [hH1]; simpa [Xf, mem_closedBall, dist_zero_right] using
        hbd2.trans (by linarith : (1 / 4 : ℝ) * ‖x_k‖ ≤ 1 / 2)⟩
  have hr0 : (0 : Euc 2) = witProb.tree.disturbanceParam 0 := by
    simp [witProb_def, witTree_def, witDParam_def]
  have hcn : ∃ c_nom, ∀ i < 2, witProb.tree.scenarioDisturbance c_nom i = 0 := by
    simpa [witProb_def, witTree_def, witDParam_def] using
      exists_nominalScenario_of_hasFullBranchingUpTo hbr 0
  have hm := isISpSLyapunovFun_and_isRegionalISpS_of_stateHorizonPolicy hb hr0 hcn hs ht
    ht.isClassKInf_qψ ht.isClassKInf_qψ
    (fun x hx N hN ↦ (effect_of_linearization_on_costs_with_terminalBound hb.plant_eq
      hb.stageCost_eq hb.terminalCost_eq hb.terminalSet_eq hb.weight_nonneg hb.weight_sum_eq_one
      hr0 hb.nominal_mem.2 hs ht hx ((mem_admissibleHorizons_iff 1 2 N).mp hN).1).2.2.2.1)
    (fun x hx N hN ↦ (effect_of_linearization_on_costs_with_terminalBound hb.plant_eq
      hb.stageCost_eq hb.terminalCost_eq hb.terminalSet_eq hb.weight_nonneg hb.weight_sum_eq_one
      hr0 hb.nominal_mem.2 hs ht hx ((mem_admissibleHorizons_iff 1 2 N).mp hN).1).2.2.2.2)
    hrf hnl (fun _ hx ↦ ht.terminal_subset_stateSet hx)
    fun x hx ↦ hfa (H_state x) (hHa x) x hx
  have hx0 : ‖mk2 (1 / 2) (1 / 2)‖ ^ 2 = 1 / 2 := by rw [norm_sq_euc2]; simp; norm_num
  refine ⟨witProb, witPlant, witStage, witTerm, Xf, 0, witKf, H_state, α_p, α_qψ, α_3,
    mk2 (1 / 2) (1 / 2), hΔd,
    by simpa [witPlant_def, X, mem_closedBall, dist_zero_right] using
      (by nlinarith [norm_nonneg (mk2 (1 / 2) (1 / 2))] : ‖mk2 (1 / 2) (1 / 2)‖ ≤ 1),
    fun h0 ↦ by have := congrFun (congrArg WithLp.ofLp h0) 0; simp [mk2_def] at this,
    ⟨mk2 1 0, 0, 0, fun h ↦ by
      have := congrFun (congrArg WithLp.ofLp h) 0
      simp [witPlant_def, witDyn_def, witG0_def, mk2_def] at this; norm_num at this⟩,
    by have hg : 1 / 4 < ‖mk2 (1 / 2) (1 / 2)‖ := by nlinarith [norm_nonneg (mk2 (1 / 2) (1 / 2))]
       dsimp [H_state]; rw [ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hg),
    by simp [H_state], isFullyBranchedTree_fullyBranchedScenarioTree _ _ 2 0,
    hbr, hb, hs, ht, hrf, hnl, hm.2⟩
end JointNonVacuityWitness
end Papers.arxiv_2305_19448
