module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03811.Existence

/-!
# Extension to Joint-Deployment Decision-Dependent Distributions (`arXiv:2209.03811v1`, Appendix G)

Joint-profile sensitivity (`Assumption A8`, `main.tex:1541`), consensus embedding
`{\bf 1}_n \otimes \theta`, the repeated risk minimization map `\mathcal{M}` for consensus-
constrained joint deployment (Eq. (53) at `main.tex:1536`, Eq. (55) at `main.tex:1552`),
`Corollary 1` (`main.tex:1550`) giving the tight threshold `\sqrt{n}\,\epsilon_{\mathrm{avg}} <
\mu / L`, and the repaired Cauchy--Schwarz comparison against competitive multiplayer equilibria of
Qiang Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment
and Consensus Seeking Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* `Papers.arxiv_2209_03811.consensusProfile`,
  `Papers.arxiv_2209_03811.norm_consensusProfile_sub`.
* `Papers.arxiv_2209_03811.IsJointProfileSensitive`,
  `Papers.arxiv_2209_03811.isAgentSensitive_of_isJointProfileSensitive`,
  `Papers.arxiv_2209_03811.jointMultiAgentMap`.
* `Papers.arxiv_2209_03811.contractingWith_jointMultiAgentMap`,
  `Papers.arxiv_2209_03811.existsUnique_isFixedPt_jointMultiAgentMap`,
  `Papers.arxiv_2209_03811.exists_joint_gaussian_instance_diverge`,
  `Papers.arxiv_2209_03811.inv_sqrt_mul_sum_le_sqrt_sum_sq`.

## Source correspondence

* Appendix G: `Assumption A8` (`main.tex:1541`), `Corollary 1` (`main.tex:1550`), Eq. (55)
  (`main.tex:1552`), Eq. (53) (`main.tex:1536`), and the sensitivity comparison on `main.tex:1561`.
-/

public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2209_03811

section JointDeployment

variable {d n : ℕ} {Z : Type*}

/-- Consensus embedding `{\bf 1}_n \otimes \theta` (`L1548`) mapping `\theta \in \mathbb{R}^d` to
the consensus joint profile `(\theta, \dots, \theta) \in \mathrm{PiLp}\;2\;(\mathrm{Fin}\;n \to
\mathbb{R}^d)`. -/
@[nolint defsWithUnderscore]
def consensusProfile (n : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ θ)

@[simp, grind =] theorem consensusProfile_apply (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    consensusProfile n θ i = θ := by rfl

/-- Exact Euclidean norm scaling `‖{\bf 1}_n \otimes \theta - {\bf 1}_n \otimes \theta'‖ =
\sqrt{n} ‖\theta - \theta'‖` (`L1548`). -/
theorem norm_consensusProfile_sub (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ‖consensusProfile n θ - consensusProfile n θ'‖ = Real.sqrt n * ‖θ - θ'‖ := by
  have hsq : ‖consensusProfile n θ - consensusProfile n θ'‖ ^ 2 =
      (Real.sqrt n * ‖θ - θ'‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, consensusProfile_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Assumption A8** (`main.tex:1541`, Appendix G): each local distribution map
`D_i : \mathrm{PiLp}\;2\;(\mathrm{Fin}\;n \to \mathbb{R}^d) \to \mathrm{Measure}\;Z` depends on the
concatenated joint decision profile `\vartheta = (\theta_1, \dots, \theta_n)` and is
`\epsilon_i`-sensitive (`\epsilon_i > 0`) in `1`-Wasserstein distance with respect to the joint
Euclidean norm. -/
@[expose, nolint defsWithUnderscore]
def IsJointProfileSensitive [MeasurableSpace Z] [PseudoMetricSpace Z]
    (D : Fin n → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) → Measure Z)
    (ε : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < ε i ∧ Performative.IsEpsilonSensitive (D i) (ε i)

@[simp, grind =] theorem isJointProfileSensitive_iff [MeasurableSpace Z] [PseudoMetricSpace Z]
    {D : Fin n → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) → Measure Z}
    {ε : Fin n → ℝ} :
    IsJointProfileSensitive D ε ↔
      ∀ i : Fin n, 0 < ε i ∧ Performative.IsEpsilonSensitive (D i) (ε i) := Iff.rfl

/-- Restricting a joint-profile distribution family `D` satisfying `A8` to consensus profiles
`{\bf 1}_n \otimes \theta` yields a consensus-deployed family satisfying `A3` with scaled
sensitivities `\epsilon'_i = \sqrt{n} \epsilon_i` (`L1548-1549`). -/
theorem isAgentSensitive_of_isJointProfileSensitive [NeZero n]
    [MeasurableSpace Z] [PseudoMetricSpace Z]
    {D : Fin n → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) → Measure Z}
    {ε : Fin n → ℝ} (hjoint : IsJointProfileSensitive D ε) :
    IsAgentSensitive (fun i θ ↦ D i (consensusProfile n θ))
      (fun i ↦ Real.sqrt n * ε i) := by
  have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  intro i
  refine ⟨mul_pos hn_pos (hjoint i).1, mul_nonneg hn_pos.le (hjoint i).1.le, fun θ θ' ↦ ?_⟩
  have hW := (hjoint i).2.2 (consensusProfile n θ) (consensusProfile n θ')
  rw [dist_eq_norm, norm_consensusProfile_sub, ← dist_eq_norm] at hW
  exact hW.trans_eq (by ring_nf)

/-- Repeated risk minimization map `\mathcal{M}(\theta)` (Eq. (55) at `main.tex:1552`) for
consensus-constrained joint-deployment performative prediction (Eq. (53) at `main.tex:1536`). -/
@[nolint defsWithUnderscore]
noncomputable def jointMultiAgentMap [MeasurableSpace Z]
    {D : Fin n → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ : ℝ}
    (hsc : IsExpectedStronglyConvex (fun i θ ↦ D i (consensusProfile n θ)) ℓ μ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  multiAgentMap hsc θ

/-- **Corollary 1, Part 1 (Contraction under Joint Sensitivity, `main.tex:1550`)**: under
`A1`, `A2`, `A8`, and `\sqrt{n} \epsilon_{\mathrm{avg}} < \mu / L`, `jointMultiAgentMap` is a
contraction with modulus `Real.toNNReal (Real.sqrt n * avgSensitivity ε * L / μ) < 1`. -/
theorem contractingWith_jointMultiAgentMap [NeZero n]
    [MeasurableSpace Z] [PseudoMetricSpace Z]
    {D : Fin n → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {μ L : ℝ} {ε : Fin n → ℝ}
    (hgrad : HasExpectedGradient (fun i θ ↦ D i (consensusProfile n θ)) ℓ g)
    (hsc : IsExpectedStronglyConvex (fun i θ ↦ D i (consensusProfile n θ)) ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hjoint : IsJointProfileSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hε_lt : Real.sqrt n * avgSensitivity ε < μ / L) :
    ContractingWith (Real.toNNReal (Real.sqrt n * avgSensitivity ε * L / μ))
      (jointMultiAgentMap hsc) := by
  have havg_eq : avgSensitivity (fun i ↦ Real.sqrt n * ε i) = Real.sqrt n * avgSensitivity ε := by
    rw [avgSensitivity_def, avgSensitivity_def, ← Finset.mul_sum]
    ring
  rw [← havg_eq] at hε_lt ⊢
  exact contractingWith_multiAgentMap hgrad hsc hsmooth
    (isAgentSensitive_of_isJointProfileSensitive hjoint) hd hε_lt

/-- **Corollary 1, Part 1 (Unique Fixed Point under Joint Sensitivity, `main.tex:1550`)**:
under `A1`, `A2`, `A8`, and `\sqrt{n} \epsilon_{\mathrm{avg}} < \mu / L`, `jointMultiAgentMap`
admits a unique fixed point to which all iterates converge. -/
theorem existsUnique_isFixedPt_jointMultiAgentMap [NeZero n]
    [MeasurableSpace Z] [PseudoMetricSpace Z]
    {D : Fin n → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {μ L : ℝ} {ε : Fin n → ℝ}
    (hgrad : HasExpectedGradient (fun i θ ↦ D i (consensusProfile n θ)) ℓ g)
    (hsc : IsExpectedStronglyConvex (fun i θ ↦ D i (consensusProfile n θ)) ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hjoint : IsJointProfileSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hε_lt : Real.sqrt n * avgSensitivity ε < μ / L) :
    ∃! θps : EuclideanSpace ℝ (Fin d),
      IsFixedPt (jointMultiAgentMap hsc) θps ∧
        ∀ θ₀ : EuclideanSpace ℝ (Fin d),
          Tendsto (fun T : ℕ ↦ (jointMultiAgentMap hsc)^[T] θ₀) atTop (𝓝 θps) := by
  have havg_eq : avgSensitivity (fun i ↦ Real.sqrt n * ε i) = Real.sqrt n * avgSensitivity ε := by
    rw [avgSensitivity_def, avgSensitivity_def, ← Finset.mul_sum]
    ring
  rw [← havg_eq] at hε_lt
  exact existsUnique_isFixedPt_multiAgentMap hgrad hsc hsmooth
    (isAgentSensitive_of_isJointProfileSensitive hjoint) hd hε_lt

/-- **Corollary 1, Part 2 (Divergence When `\sqrt{n} \epsilon_{\mathrm{avg}} \ge \mu / L`,
`main.tex:1550`)**: whenever `\sqrt{n} \epsilon_{\mathrm{avg}} \ge \mu / L` (`0 < μ ≤ L`),
there exists a joint-profile Gaussian location-shift instance satisfying `A1`, `A2`, and `A8`
whose repeated risk minimization iterates diverge in norm. -/
theorem exists_joint_gaussian_instance_diverge {d n : ℕ} [NeZero d] [NeZero n]
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i)
    (hε_ge : μ / L ≤ Real.sqrt n * avgSensitivity ε) :
    ∃ (D : Fin n → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) → Measure ℝ)
      (ℓ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (hsc : IsExpectedStronglyConvex (fun i θ ↦ D i (consensusProfile n θ)) ℓ μ)
      (θ₀ : EuclideanSpace ℝ (Fin d)),
      HasExpectedGradient (fun i θ ↦ D i (consensusProfile n θ)) ℓ g ∧
        IsJointlySmoothLoss L ℓ g ∧
        IsJointProfileSensitive D ε ∧
        Tendsto (fun T : ℕ ↦ ‖(jointMultiAgentMap hsc)^[T] θ₀‖) atTop atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have havg_eq : avgSensitivity (fun i ↦ Real.sqrt n * ε i) = Real.sqrt n * avgSensitivity ε := by
    rw [avgSensitivity_def, avgSensitivity_def, ← Finset.mul_sum]
    ring
  obtain ⟨D₁, ℓ, g, hsc₁, θ₀, hgrad₁, hsmooth, hsens₁, hdiv₁⟩ :=
    exists_gaussian_instance_multiAgentMap_diverge (d := d) hμ hL hμL
      (fun i ↦ mul_pos hsqrt_pos (hε i)) (havg_eq.symm ▸ hε_ge)
  let φ : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun ϑ ↦ avgIterate (fun j ↦ ϑ j)
  have hφ_cons : ∀ θ : EuclideanSpace ℝ (Fin d), φ (consensusProfile n θ) = θ := fun θ ↦ by
    simp only [φ, avgIterate_def, consensusProfile_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne',
      one_smul]
  have hφ_lip : ∀ ϑ ϑ' : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)),
      ‖φ ϑ - φ ϑ'‖ ≤ (Real.sqrt n)⁻¹ * ‖ϑ - ϑ'‖ := by
    intro ϑ ϑ'
    dsimp [φ]
    rw [avgIterate_def, avgIterate_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hsum_norm : ‖∑ j : Fin n, (ϑ j - ϑ' j)‖ ≤ Real.sqrt n * ‖ϑ - ϑ'‖ := by
      have h1 : ‖∑ j : Fin n, (ϑ j - ϑ' j)‖ ≤ ∑ j : Fin n, ‖(ϑ - ϑ') j‖ :=
        norm_sum_le _ _
      have hcs : (∑ j : Fin n, ‖(ϑ - ϑ') j‖) ^ 2 ≤ (Real.sqrt n * ‖ϑ - ϑ'‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le, PiLp.norm_sq_eq_of_L2]
        have hraw := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin n ↦ (1 : ℝ)) (fun j : Fin n ↦ ‖(ϑ - ϑ') j‖)
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow,
          mul_one, one_mul] using hraw
      exact h1.trans (le_of_sq_le_sq hcs (by positivity))
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, (ϑ j - ϑ' j)‖
        ≤ (n : ℝ)⁻¹ * (Real.sqrt n * ‖ϑ - ϑ'‖) :=
          mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hn_pos.le)
      _ = (Real.sqrt n * Real.sqrt n)⁻¹ * (Real.sqrt n * ‖ϑ - ϑ'‖) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = (Real.sqrt n)⁻¹ * ‖ϑ - ϑ'‖ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hsqrt_pos.ne']
  let D : Fin n → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) → Measure ℝ :=
    fun i ϑ ↦ D₁ i (φ ϑ)
  have hD_eq : (fun i θ ↦ D i (consensusProfile n θ)) = D₁ := by
    ext i θ : 2
    dsimp [D]
    rw [hφ_cons]
  have hjoint : IsJointProfileSensitive D ε := by
    intro i
    refine ⟨hε i, (hε i).le, fun ϑ ϑ' ↦ ?_⟩
    have hW := (hsens₁ i).2.2 (φ ϑ) (φ ϑ')
    refine hW.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [dist_eq_norm, dist_eq_norm]
    calc Real.sqrt n * ε i * ‖φ ϑ - φ ϑ'‖
        ≤ Real.sqrt n * ε i * ((Real.sqrt n)⁻¹ * ‖ϑ - ϑ'‖) :=
          mul_le_mul_of_nonneg_left (hφ_lip ϑ ϑ') (mul_nonneg hsqrt_pos.le (hε i).le)
      _ = ε i * ‖ϑ - ϑ'‖ := by field_simp [hsqrt_pos.ne']
  have hsc : IsExpectedStronglyConvex (fun i θ ↦ D i (consensusProfile n θ)) ℓ μ :=
    hD_eq.symm ▸ hsc₁
  have hgrad : HasExpectedGradient (fun i θ ↦ D i (consensusProfile n θ)) ℓ g :=
    hD_eq.symm ▸ hgrad₁
  have hmap_eq : jointMultiAgentMap hsc = multiAgentMap hsc₁ := by
    ext θ k
    have heq_fn : multiAgentMap hsc θ = multiAgentMap hsc₁ θ := by
      rw [multiAgentMap_eq_iff]
      have hmin₁ := multiAgentMap_isMinOn hsc₁ θ
      simpa only [hD_eq] using hmin₁
    rw [jointMultiAgentMap, heq_fn]
  refine ⟨D, ℓ, g, hsc, θ₀, hgrad, hsmooth, hjoint, ?_⟩
  rwa [hmap_eq]

/-- Repaired Cauchy--Schwarz comparison in Appendix G (`L1561`):
`(1 / \sqrt{n}) \sum_{i=1}^n \epsilon_i = \sqrt{n} \epsilon_{\mathrm{avg}} \le
\sqrt{\sum_{i=1}^n \epsilon_i^2}`, showing that the cooperative consensus threshold
`\sqrt{n} \epsilon_{\mathrm{avg}} < \mu / L` is strictly laxer than (or equal to) the competitive
threshold `\sqrt{\sum_i \epsilon_i^2} < \mu / L`. -/
theorem inv_sqrt_mul_sum_le_sqrt_sum_sq (ε : Fin n → ℝ) :
    (Real.sqrt n)⁻¹ * (∑ i : Fin n, ε i) ≤ Real.sqrt (∑ i : Fin n, ε i ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    rw [inv_mul_le_iff₀ hsqrt_pos]
    by_cases hsum_neg : ∑ i : Fin n, ε i ≤ 0
    · exact hsum_neg.trans (mul_nonneg hsqrt_pos.le (Real.sqrt_nonneg _))
    · push Not at hsum_neg
      have hcs : (∑ i : Fin n, ε i) ^ 2 ≤
          (Real.sqrt n * Real.sqrt (∑ i : Fin n, ε i ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le,
          Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (ε i))]
        have hraw := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) ε
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow,
          mul_one, one_mul] using hraw
      exact le_of_sq_le_sq hcs (by positivity)

end JointDeployment

end Papers.arxiv_2209_03811
