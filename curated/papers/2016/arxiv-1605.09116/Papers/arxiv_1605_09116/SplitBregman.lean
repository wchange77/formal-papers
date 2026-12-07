module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1605_09116.SplitBregmanStep
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Global Primal and Dual Convergence of the Split Bregman Method

Formalization under standard Lean axioms of global primal convergence (Theorem 3.2,
Eqs. `(3.20a)`–`(3.20d)`) and Fejér-monotone dual multiplier convergence (Remark 3.2) for the
alternating Split Bregman method from Baoli Shi, Zhi-Feng Pang, and Jing Xu, *Image segmentation
based on the hybrid total variation model and the K-means clustering strategy*
(`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.tendsto_splitBregmanIter`: global primal iterate and residual
  convergence under `ker(A) = {0}` (Theorem 3.2, Eqs. `(3.20a)`–`(3.20d)`).
- `Papers.arxiv_1605_09116.tendsto_dual_splitBregmanIter`: Fejér-monotone convergence of the
  dual multiplier sequence `(b^k, c^k, d^k)` to an existential KKT triple (Remark 3.2).

## Source correspondence

Anchored to `arXiv:1605.09116v1`: Section 3.2 (Theorem 3.2, Eqs. `(3.20a)`–`(3.20d)`,
lines 345–455, and Remark 3.2, lines 460–462).

## Formalization notes

See `PeriodicOperators.lean`, `FFTSolver.lean`, `SplitBregmanKKT.lean`, `SplitBregmanStep.lean`,
and `README.md` (`## Formalization Notes`) for the data-fidelity parameter `α > 0`, Theorem 3.2's
problem reference `(3.13)` vs. `(3.14)`, and Remark 3.2's existential KKT dual limit via Fejér
monotonicity.
-/

public section

namespace Papers.arxiv_1605_09116

open Set Filter Topology
open scoped BigOperators InnerProductSpace Matrix

section PrivateHelpers

private lemma mulVec_leftInv_of_injective {κ : Type*} [Fintype κ]
    {A : Matrix κ κ ℝ} (hinj : Function.Injective A.mulVecLin) :
    ∃ B : Matrix κ κ ℝ, ∀ w, B *ᵥ (A *ᵥ w) = w := by
  classical
  have hpd : (Aᵀ * A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul], fun u hu ↦ ?_⟩
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    obtain ⟨p₀, hp₀⟩ :=
      Function.ne_iff.mp (fun h0 ↦ hu (hinj (by simpa using h0)) : A *ᵥ u ≠ 0)
    exact Finset.sum_pos' (fun p _ ↦ mul_self_nonneg ((A *ᵥ u) p))
      ⟨p₀, Finset.mem_univ p₀, mul_self_pos.mpr hp₀⟩
  have hu : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  exact ⟨(Aᵀ * A)⁻¹ * Aᵀ, fun w ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Aᵀ * A)⁻¹ Aᵀ A, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]⟩

private lemma tendsto_sum_univ {α M : Type*} [Fintype α] [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {φ : α → ℕ → M} {L : α → M}
    (hφ : ∀ i, Tendsto (φ i) atTop (𝓝 (L i))) :
    Tendsto (fun k ↦ ∑ i : α, φ i k) atTop (𝓝 (∑ i : α, L i)) := by
  classical
  have hs : ∀ s : Finset α, Tendsto (fun k ↦ ∑ i ∈ s, φ i k) atTop (𝓝 (∑ i ∈ s, L i)) :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hφ a).add ih
  exact hs Finset.univ

private lemma tendsto_zero_of_lyapunov_step (V R : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k)
    (hR : ∀ k, 0 ≤ R k) (hstep : ∀ k, V (k + 1) + R k ≤ V k) :
    Antitone V ∧ Tendsto R atTop (𝓝 0) := by
  have hanti : Antitone V := antitone_nat_of_succ_le fun k ↦ by linarith [hstep k, hR k]
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact hV k⟩
  have hdiff : Tendsto (fun k ↦ V k - V (k + 1)) atTop (𝓝 0) := by
    simpa using hlim.sub ((tendsto_add_atTop_iff_nat 1).mpr hlim)
  exact ⟨hanti, squeeze_zero hR (fun k ↦ by linarith [hstep k]) hdiff⟩

private lemma tendsto_zero_of_mul_le {c : ℝ} (hc : 0 < c) {F R : ℕ → ℝ} (hF : ∀ k, 0 ≤ F k)
    (hle : ∀ k, c * F k ≤ R k) (hR : Tendsto R atTop (𝓝 0)) : Tendsto F atTop (𝓝 0) :=
  squeeze_zero hF (fun k ↦ (le_inv_mul_iff₀ hc).mpr (hle k)) (by simpa using hR.const_mul c⁻¹)

private lemma tendsto_zero_of_sum_norm_sq_tendsto_zero {κ : Type*} [Fintype κ] {E : Type*}
    [SeminormedAddCommGroup E] {F : ℕ → κ → E}
    (h : Tendsto (fun k ↦ ∑ p : κ, ‖F k p‖ ^ 2) atTop (𝓝 0)) : Tendsto F atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsq := squeeze_zero (fun _ ↦ sq_nonneg _)
    (fun k ↦ Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖F k q‖) (Finset.mem_univ p)) h
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma tendsto_sum_norm_sq_zero {κ : Type*} [Fintype κ] {E : Type*}
    [SeminormedAddCommGroup E] {F : ℕ → κ → E} (h : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ p : κ, ‖F k p‖ ^ 2) atTop (𝓝 0) := by
  simpa only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero] using
    tendsto_sum_univ fun p : κ ↦ (((tendsto_pi_nhds.mp h p).norm).pow 2)

private lemma tendsto_of_sub_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousAdd E] {u : ℕ → E} {L : E} (h : Tendsto (fun k ↦ u k - L) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 L) := by
  simpa only [sub_add_cancel, zero_add] using h.add (tendsto_const_nhds (x := L))

private lemma sub_tendsto_zero_of_tendsto {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {u : ℕ → E} {L : E} (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun k ↦ u k - L) atTop (𝓝 0) := by
  simpa only [sub_self] using h.sub (tendsto_const_nhds (x := L))

private lemma tendsto_eq_of_sum_norm_sub_sq_zero {κ : Type*} [Fintype κ] {E : Type*}
    [NormedAddCommGroup E] {u v : ℕ → κ → E} {L : κ → E} (hu : Tendsto u atTop (𝓝 L))
    (hres : Tendsto (fun k ↦ ∑ p : κ, ‖u k p - v k p‖ ^ 2) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 L) := by
  have hd : Tendsto (fun k ↦ u k - v k) atTop (𝓝 0) :=
    tendsto_zero_of_sum_norm_sq_tendsto_zero hres
  simpa only [sub_sub_cancel, sub_zero] using hu.sub hd

private lemma norm_pi_le_of_sum_sq_le {κ : Type*} [Fintype κ] {E : Type*}
    [SeminormedAddCommGroup E] {μ V₀ : ℝ} (hμ : 0 < μ) (u uStar : κ → E)
    (hle : (μ / 2) * (∑ p : κ, ‖u p - uStar p‖ ^ 2) ≤ V₀) :
    ‖u‖ ≤ Real.sqrt (2 * V₀ / μ) + ‖uStar‖ := by
  refine
    (pi_norm_le_iff_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg uStar))).mpr
      fun p ↦ ?_
  have hp_sq : ‖u p - uStar p‖ ^ 2 ≤ 2 * V₀ / μ := by
    have h1 := Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖u q - uStar q‖) (Finset.mem_univ p)
    rw [le_div_iff₀ hμ]; nlinarith
  have hp_rt : ‖u p - uStar p‖ ≤ Real.sqrt (2 * V₀ / μ) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hp_sq
  calc ‖u p‖ = ‖(u p - uStar p) + uStar p‖ := by rw [sub_add_cancel]
    _ ≤ ‖u p - uStar p‖ + ‖uStar p‖ := norm_add_le _ _
    _ ≤ Real.sqrt (2 * V₀ / μ) + ‖uStar‖ := add_le_add hp_rt (norm_le_pi_norm uStar p)

private lemma exists_limit_norm_subgrad {κ : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {w : κ → ℝ} (hw : ∀ p, 0 ≤ w p) (μ : ℝ)
    {qSeq bSeq : ℕ → κ → H} {qStar bHat : κ → H}
    (hq : Tendsto qSeq atTop (𝓝 qStar)) (hb : Tendsto bSeq atTop (𝓝 bHat))
    (hstep : ∀ j, ∃ r : κ → H,
      (∀ p, r p ∈ TauCeti.subdifferential (innerₗ H) (fun u ↦ (‖u‖ : EReal)) (qSeq j p)) ∧
      ∀ p, w p • r p - μ • bSeq j p = 0) :
    ∃ rHat : κ → H,
      (∀ p, rHat p ∈ TauCeti.subdifferential (innerₗ H) (fun u ↦ (‖u‖ : EReal)) (qStar p)) ∧
      ∀ p, w p • rHat p - μ • bHat p = 0 := by
  have hpt : ∀ (p : κ) (u : H),
      w p * ‖qStar p‖ + ⟪u - qStar p, μ • bHat p⟫_ℝ ≤ w p * ‖u‖ := fun p u ↦ by
    have hj : ∀ j, w p * ‖qSeq j p‖ + ⟪u - qSeq j p, μ • bSeq j p⟫_ℝ ≤ w p * ‖u‖ := fun j ↦ by
      obtain ⟨r, hr_sub, hr_eq⟩ := hstep j
      have hs : ‖qSeq j p‖ + ⟪u - qSeq j p, r p⟫_ℝ ≤ ‖u‖ :=
        (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun x ↦ ‖x‖)).mp (hr_sub p) u
      have hmul := mul_le_mul_of_nonneg_left hs (hw p)
      have hinn : w p * ⟪u - qSeq j p, r p⟫_ℝ = ⟪u - qSeq j p, μ • bSeq j p⟫_ℝ := by
        rw [← real_inner_smul_right, sub_eq_zero.mp (hr_eq p)]
      linarith
    have hL : Tendsto (fun j ↦ w p * ‖qSeq j p‖ + ⟪u - qSeq j p, μ • bSeq j p⟫_ℝ) atTop
        (𝓝 (w p * ‖qStar p‖ + ⟪u - qStar p, μ • bHat p⟫_ℝ)) :=
      (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hq p).norm)).add
        ((tendsto_const_nhds.sub (tendsto_pi_nhds.mp hq p)).inner
          (tendsto_const_nhds.smul (tendsto_pi_nhds.mp hb p)))
    exact le_of_tendsto_of_tendsto hL tendsto_const_nhds (Eventually.of_forall hj)
  choose rHat hr_sub hr_eq using fun p ↦
    exists_norm_subgrad_of_scaled_le (hw p) (qStar p) (μ • bHat p) (hpt p)
  exact ⟨rHat, hr_sub, fun p ↦ sub_eq_zero.mpr (hr_eq p)⟩

section GridHelpers

variable {m n : ℕ} [NeZero m] [NeZero n]

private lemma continuous_discreteDiv2 : Continuous (discreteDiv2 (m := m) (n := n)) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := discreteDiv2, map_add' := discreteDiv2_add, map_smul' := discreteDiv2_smul }

private lemma continuous_discreteDiv : Continuous (discreteDiv (m := m) (n := n)) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := discreteDiv, map_add' := discreteDiv_add, map_smul' := discreteDiv_smul }

end GridHelpers

private lemma isBounded_dual_of_lyapunov_le {m n : ℕ} {μ₁ μ₂ μ₃ V₀ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (qStar bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (vStar cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (zStar dStar : Fin m × Fin n → ℝ)
    (s : ℕ → SplitBregmanIterate m n)
    (hV : ∀ k,
      splitBregmanLyapunov μ₁ μ₂ μ₃ qStar vStar zStar bStar cStar dStar (s k) ≤ V₀) :
    Bornology.IsBounded
      (Set.range fun k ↦
        (splitBregmanB (s k), splitBregmanC (s k), splitBregmanD (s k))) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max (Real.sqrt (2 * V₀ / μ₁) + ‖bStar‖)
    (max (Real.sqrt (2 * V₀ / μ₂) + ‖cStar‖) (Real.sqrt (2 * V₀ / μ₃) + ‖dStar‖)), ?_⟩
  rintro _ ⟨k, rfl⟩; have hk := hV k; rw [splitBregmanLyapunov_apply] at hk
  have hb0 : 0 ≤ (μ₁ / 2) * ∑ p, ‖splitBregmanB (s k) p - bStar p‖ ^ 2 := by positivity
  have hc0 : 0 ≤ (μ₂ / 2) * ∑ p, ‖splitBregmanC (s k) p - cStar p‖ ^ 2 := by positivity
  have hd0 : 0 ≤ (μ₃ / 2) * ∑ p, (splitBregmanD (s k) p - dStar p) ^ 2 := by positivity
  have hp0 : 0 ≤ (μ₁ / 2) * (∑ p, ‖splitBregmanQ (s k) p - qStar p‖ ^ 2) +
      (μ₂ / 2) * (∑ p, ‖splitBregmanV (s k) p - vStar p‖ ^ 2) +
      (μ₃ / 2) * (∑ p, (splitBregmanZ (s k) p - zStar p) ^ 2) := by positivity
  have hb_le := norm_pi_le_of_sum_sq_le hμ₁ (splitBregmanB (s k)) bStar
    (show (μ₁ / 2) * ∑ p, ‖splitBregmanB (s k) p - bStar p‖ ^ 2 ≤ V₀ by linarith)
  have hc_le := norm_pi_le_of_sum_sq_le hμ₂ (splitBregmanC (s k)) cStar
    (show (μ₂ / 2) * ∑ p, ‖splitBregmanC (s k) p - cStar p‖ ^ 2 ≤ V₀ by linarith)
  have hd_le := norm_pi_le_of_sum_sq_le hμ₃ (splitBregmanD (s k)) dStar (by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (show (μ₃ / 2) * ∑ p, (splitBregmanD (s k) p - dStar p) ^ 2 ≤ V₀ by linarith))
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨hb_le.trans (le_max_left _ _),
    (hc_le.trans (le_max_left _ _)).trans (le_max_right _ _),
    (hd_le.trans (le_max_right _ _)).trans (le_max_right _ _)⟩

end PrivateHelpers

section GlobalConvergence

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- **Global Primal Convergence of Split Bregman (Theorem 3.2, Eqs. `(3.20a)`–`(3.20d)`)**: when
`ker(A) = {0}` (`Function.Injective A.mulVecLin`) and `(gStar, qStar, vStar, zStar)` solves
problem Eq. `(3.13)` (`IsDiscreteSplitSolution`), for every initial iterate `s₀`,
`(g^k, q^k, v^k, z^k)` converges to `(gStar, qStar, vStar, zStar)` and all four residual limits
Eqs. `(3.20a)`–`(3.20d)` vanish as `k → ∞`. -/
theorem tendsto_splitBregmanIter
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {f ω : Fin m × Fin n → ℝ}
    {α lam γ ι μ₁ μ₂ μ₃ : ℝ} (hι : 0 ≤ ι) (hα : 0 < α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hinj : Function.Injective A.mulVecLin)
    {gStar : Fin m × Fin n → ℝ} {qStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)}
    {vStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)} {zStar : Fin m × Fin n → ℝ}
    (hsol : IsDiscreteSplitSolution A f ω α lam γ ι gStar qStar vStar zStar)
    (s₀ : SplitBregmanIterate m n) :
    let s := fun k ↦ splitBregmanIter A f ω α lam γ ι μ₁ μ₂ μ₃ k s₀
    let g := fun k ↦ splitBregmanG (s k); let q := fun k ↦ splitBregmanQ (s k)
    let v := fun k ↦ splitBregmanV (s k); let z := fun k ↦ splitBregmanZ (s k)
    Tendsto (fun k ↦ (g k, q k, v k, z k)) atTop (𝓝 (gStar, qStar, vStar, zStar)) ∧
      Tendsto (fun k ↦ ∑ p, ((A *ᵥ (g k - gStar)) p) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∑ p, ‖discreteHess (g k - gStar) p - (q k p - qStar p)‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∑ p, ‖discreteGrad (g k - gStar) p - (v k p - vStar p)‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∑ p, ((g k p - gStar p) - (z k p - zStar p)) ^ 2) atTop (𝓝 0) := by
  intro s g q v z
  obtain ⟨hqS, hvS, hzS, hmin⟩ := (isDiscreteSplitSolution_iff A f ω α lam γ ι _ _ _ _).mp hsol
  obtain ⟨bStar, cStar, dStar, hkkt⟩ :=
    exists_isSplitBregmanKKT hι hα hlam hγ hω hμ₁ hμ₂ hμ₃ hmin
  have hkkt' : IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃
      gStar qStar vStar zStar bStar cStar dStar := by rwa [hqS, hvS, hzS]
  let V := fun k ↦ splitBregmanLyapunov μ₁ μ₂ μ₃ qStar vStar zStar bStar cStar dStar (s k)
  let R := fun k ↦ α * (∑ p, ((A *ᵥ (g (k + 1) - gStar)) p) ^ 2) +
    (μ₁ / 2) * (∑ p, ‖discreteHess (g (k + 1)) p - q k p‖ ^ 2) +
    (μ₂ / 2) * (∑ p, ‖discreteGrad (g (k + 1)) p - v k p‖ ^ 2) +
    (μ₃ / 2) * (∑ p, (g (k + 1) p - z k p) ^ 2)
  have hA_nn (k : ℕ) : 0 ≤ ∑ p, ((A *ᵥ (g (k + 1) - gStar)) p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ_nn (k : ℕ) : 0 ≤ ∑ p, ‖discreteHess (g (k + 1)) p - q k p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV_nn (k : ℕ) : 0 ≤ ∑ p, ‖discreteGrad (g (k + 1)) p - v k p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hZ_nn (k : ℕ) : 0 ≤ ∑ p, (g (k + 1) p - z k p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hR_zero : Tendsto R atTop (𝓝 0) :=
    (tendsto_zero_of_lyapunov_step V R
      (fun k ↦ splitBregmanLyapunov_nonneg hμ₁.le hμ₂.le hμ₃.le _ _ _ _ _ _ (s k))
      (fun k ↦ by dsimp only [R]; positivity) fun k ↦ by
        have hs :=
          splitBregmanLyapunov_step_add_le hι hα.le hlam hγ hω hμ₁ hμ₂ hμ₃ hkkt' (s k)
        dsimp only at hs; rw [← splitBregmanIter_succ] at hs
        change V (k + 1) + _ + _ + _ + _ ≤ V k at hs; dsimp only [R]; linarith).2
  have h18a : Tendsto (fun k ↦ ∑ p, ((A *ᵥ (g k - gStar)) p) ^ 2) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (tendsto_zero_of_mul_le hα hA_nn
      (fun k ↦ by dsimp only [R]; linarith [mul_nonneg (half_pos hμ₁).le (hQ_nn k),
        mul_nonneg (half_pos hμ₂).le (hV_nn k), mul_nonneg (half_pos hμ₃).le (hZ_nn k)])
      hR_zero)
  have hAg0 : Tendsto (fun k ↦ A *ᵥ (g k - gStar)) atTop (𝓝 0) :=
    tendsto_zero_of_sum_norm_sq_tendsto_zero
      (by simpa only [Real.norm_eq_abs, sq_abs] using h18a)
  obtain ⟨B, hB⟩ := mulVec_leftInv_of_injective hinj
  have hg_diff0 : Tendsto (fun k ↦ g k - gStar) atTop (𝓝 0) := by
    have hcomp := (((Matrix.mulVecLin B).continuous_of_finiteDimensional).tendsto 0).comp hAg0
    simpa only [Function.comp_def, Matrix.mulVecLin_apply, hB, map_zero] using hcomp
  have hg_lim : Tendsto g atTop (𝓝 gStar) := tendsto_of_sub_tendsto_zero hg_diff0
  have hg_succ : Tendsto (fun k ↦ g (k + 1)) atTop (𝓝 gStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hg_lim
  have hq_lim : Tendsto q atTop (𝓝 qStar) :=
    tendsto_eq_of_sum_norm_sub_sq_zero
      (hqS ▸ (continuous_discreteHess.tendsto gStar).comp hg_succ)
      (tendsto_zero_of_mul_le (half_pos hμ₁) hQ_nn (fun k ↦ by
        dsimp only [R]; linarith [mul_nonneg hα.le (hA_nn k),
          mul_nonneg (half_pos hμ₂).le (hV_nn k), mul_nonneg (half_pos hμ₃).le (hZ_nn k)])
        hR_zero)
  have hv_lim : Tendsto v atTop (𝓝 vStar) :=
    tendsto_eq_of_sum_norm_sub_sq_zero
      (hvS ▸ (continuous_discreteGrad.tendsto gStar).comp hg_succ)
      (tendsto_zero_of_mul_le (half_pos hμ₂) hV_nn (fun k ↦ by
        dsimp only [R]; linarith [mul_nonneg hα.le (hA_nn k),
          mul_nonneg (half_pos hμ₁).le (hQ_nn k), mul_nonneg (half_pos hμ₃).le (hZ_nn k)])
        hR_zero)
  have hz_lim : Tendsto z atTop (𝓝 zStar) :=
    tendsto_eq_of_sum_norm_sub_sq_zero (hzS ▸ hg_succ) (by
      simpa only [Real.norm_eq_abs, sq_abs] using tendsto_zero_of_mul_le (half_pos hμ₃) hZ_nn
        (fun k ↦ by dsimp only [R]; linarith [mul_nonneg hα.le (hA_nn k),
          mul_nonneg (half_pos hμ₁).le (hQ_nn k), mul_nonneg (half_pos hμ₂).le (hV_nn k)])
        hR_zero)
  have h18b : Tendsto (fun k ↦ ∑ p, ‖discreteHess (g k - gStar) p - (q k p - qStar p)‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_sum_norm_sq_zero (F := fun k ↦ discreteHess (g k - gStar) - (q k - qStar)) (by
      have h0 : discreteHess (0 : Fin m × Fin n → ℝ) = 0 := by
        rw [show (0 : Fin m × Fin n → ℝ) = fun _ ↦ 0 from rfl, discreteHess_const 0]
      simpa only [Function.comp_def, h0, sub_zero] using
        ((continuous_discreteHess.tendsto 0).comp hg_diff0).sub
          (sub_tendsto_zero_of_tendsto hq_lim))
  have h18c : Tendsto (fun k ↦ ∑ p, ‖discreteGrad (g k - gStar) p - (v k p - vStar p)‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_sum_norm_sq_zero (F := fun k ↦ discreteGrad (g k - gStar) - (v k - vStar)) (by
      have h0 : discreteGrad (0 : Fin m × Fin n → ℝ) = 0 := by
        rw [show (0 : Fin m × Fin n → ℝ) = fun _ ↦ 0 from rfl, discreteGrad_const 0]
      simpa only [Function.comp_def, h0, sub_zero] using
        ((continuous_discreteGrad.tendsto 0).comp hg_diff0).sub
          (sub_tendsto_zero_of_tendsto hv_lim))
  have h18d : Tendsto (fun k ↦ ∑ p, ((g k p - gStar p) - (z k p - zStar p)) ^ 2)
      atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
      tendsto_sum_norm_sq_zero (F := fun k ↦ (g k - gStar) - (z k - zStar))
        (by simpa only [sub_zero] using hg_diff0.sub (sub_tendsto_zero_of_tendsto hz_lim))
  exact ⟨hg_lim.prodMk_nhds (hq_lim.prodMk_nhds (hv_lim.prodMk_nhds hz_lim)),
    h18a, h18b, h18c, h18d⟩

/-- **Dual Multiplier Convergence of Split Bregman (Remark 3.2)**: under the hypotheses of
Theorem 3.2, for every initial iterate `s₀`, the dual sequence `(b^k, c^k, d^k)` converges to an
existential stationary multiplier triple `(bHat, cHat, dHat)` satisfying `IsSplitBregmanKKT`. -/
theorem tendsto_dual_splitBregmanIter
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {f ω : Fin m × Fin n → ℝ}
    {α lam γ ι μ₁ μ₂ μ₃ : ℝ} (hι : 0 ≤ ι) (hα : 0 < α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hinj : Function.Injective A.mulVecLin)
    {gStar : Fin m × Fin n → ℝ} {qStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)}
    {vStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)} {zStar : Fin m × Fin n → ℝ}
    (hsol : IsDiscreteSplitSolution A f ω α lam γ ι gStar qStar vStar zStar)
    (s₀ : SplitBregmanIterate m n) :
    let s := fun k ↦ splitBregmanIter A f ω α lam γ ι μ₁ μ₂ μ₃ k s₀
    ∃ (bHat : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
      (cHat : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dHat : Fin m × Fin n → ℝ),
      IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃ gStar qStar vStar zStar bHat cHat dHat ∧
      Tendsto
        (fun k ↦ (splitBregmanB (s k), splitBregmanC (s k), splitBregmanD (s k)))
        atTop (𝓝 (bHat, cHat, dHat)) := by
  intro s
  let g := fun k ↦ splitBregmanG (s k); let q := fun k ↦ splitBregmanQ (s k)
  let v := fun k ↦ splitBregmanV (s k); let z := fun k ↦ splitBregmanZ (s k)
  let b := fun k ↦ splitBregmanB (s k); let c := fun k ↦ splitBregmanC (s k)
  let d := fun k ↦ splitBregmanD (s k)
  have hprim := (tendsto_splitBregmanIter hι hα hlam hγ hω hμ₁ hμ₂ hμ₃ hinj hsol s₀).1
  dsimp only at hprim
  have hg_lim : Tendsto g atTop (𝓝 gStar) := (continuous_fst.tendsto _).comp hprim
  have hq_lim : Tendsto q atTop (𝓝 qStar) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hprim)
  have hv_lim : Tendsto v atTop (𝓝 vStar) :=
    (continuous_fst.tendsto _).comp
      ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hprim))
  have hz_lim : Tendsto z atTop (𝓝 zStar) :=
    (continuous_snd.tendsto _).comp
      ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hprim))
  obtain ⟨hqS, hvS, hzS, hmin⟩ := (isDiscreteSplitSolution_iff A f ω α lam γ ι _ _ _ _).mp hsol
  obtain ⟨bStar, cStar, dStar, hkkt0⟩ :=
    exists_isSplitBregmanKKT hι hα hlam hγ hω hμ₁ hμ₂ hμ₃ hmin
  have hkktS : IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃
      gStar qStar vStar zStar bStar cStar dStar := by rwa [hqS, hvS, hzS]
  let dualDist (b' : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
      (c' : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d' : Fin m × Fin n → ℝ) (k : ℕ) : ℝ :=
    (μ₁ / 2) * (∑ p, ‖b k p - b' p‖ ^ 2) + (μ₂ / 2) * (∑ p, ‖c k p - c' p‖ ^ 2) +
      (μ₃ / 2) * (∑ p, (d k p - d' p) ^ 2)
  have hlyap_anti : ∀ b' c' d',
      IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃ gStar qStar vStar zStar b' c' d' →
      Antitone (fun k ↦ splitBregmanLyapunov μ₁ μ₂ μ₃ qStar vStar zStar b' c' d' (s k)) :=
    fun b' c' d' hk' ↦ antitone_nat_of_succ_le fun k ↦ by
      have hs := splitBregmanLyapunov_step_add_le hι hα.le hlam hγ hω hμ₁ hμ₂ hμ₃ hk' (s k)
      dsimp only at hs; rw [← splitBregmanIter_succ] at hs
      have hres_nn : 0 ≤ α * ∑ p, ((A *ᵥ (g (k + 1) - gStar)) p) ^ 2 +
          (μ₁ / 2) * ∑ p, ‖discreteHess (g (k + 1)) p - q k p‖ ^ 2 +
          (μ₂ / 2) * ∑ p, ‖discreteGrad (g (k + 1)) p - v k p‖ ^ 2 +
          (μ₃ / 2) * ∑ p, (g (k + 1) p - z k p) ^ 2 := by positivity
      linarith
  have hdual_conv : ∀ b' c' d',
      IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃ gStar qStar vStar zStar b' c' d' →
      ∃ L, Tendsto (dualDist b' c' d') atTop (𝓝 L) := fun b' c' d' hk' ↦ by
    have hV := tendsto_atTop_ciInf (hlyap_anti b' c' d' hk') ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact splitBregmanLyapunov_nonneg hμ₁.le hμ₂.le hμ₃.le _ _ _ _ _ _ (s k)⟩
    let P := fun k ↦ (μ₁ / 2) * (∑ p, ‖q k p - qStar p‖ ^ 2) +
      (μ₂ / 2) * (∑ p, ‖v k p - vStar p‖ ^ 2) + (μ₃ / 2) * (∑ p, (z k p - zStar p) ^ 2)
    have hP0 : Tendsto P atTop (𝓝 0) := by
      have h1 :=
        (tendsto_sum_norm_sq_zero (sub_tendsto_zero_of_tendsto hq_lim)).const_mul (μ₁ / 2)
      have h2 :=
        (tendsto_sum_norm_sq_zero (sub_tendsto_zero_of_tendsto hv_lim)).const_mul (μ₂ / 2)
      have h3 : Tendsto (fun k ↦ (μ₃ / 2) * ∑ p, (z k p - zStar p) ^ 2) atTop (𝓝 0) := by
        simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, mul_zero] using
          (tendsto_sum_norm_sq_zero (sub_tendsto_zero_of_tendsto hz_lim)).const_mul (μ₃ / 2)
      simpa only [P, Pi.sub_apply, mul_zero, add_zero] using (h1.add h2).add h3
    have heq : dualDist b' c' d' = fun k ↦
        splitBregmanLyapunov μ₁ μ₂ μ₃ qStar vStar zStar b' c' d' (s k) - P k := by
      ext k; simp only [dualDist, P, splitBregmanLyapunov_apply, b, c, d, q, v, z]; ring
    exact ⟨_, by rw [heq]; simpa only [sub_zero] using hV.sub hP0⟩
  have hbdd := isBounded_dual_of_lyapunov_le hμ₁ hμ₂ hμ₃ qStar bStar vStar cStar zStar dStar
    (fun k ↦ s (k + 1)) fun k ↦ hlyap_anti bStar cStar dStar hkktS (Nat.zero_le (k + 1))
  obtain ⟨⟨bHat, cHat, dHat⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded hbdd (fun k ↦ Set.mem_range_self k)
  have hb_sub : Tendsto (fun j ↦ b (φ j + 1)) atTop (𝓝 bHat) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hc_sub : Tendsto (fun j ↦ c (φ j + 1)) atTop (𝓝 cHat) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hφ_lim)
  have hd_sub : Tendsto (fun j ↦ d (φ j + 1)) atTop (𝓝 dHat) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hφ_lim)
  have hφ_top := hφ_mono.tendsto_atTop
  have hφ1_top : Tendsto (fun j ↦ φ j + 1) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ hij ↦ Nat.add_lt_add_right (hφ_mono hij) 1
  have hkkt_hat : IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃
      gStar qStar vStar zStar bHat cHat dHat := by
    rw [isSplitBregmanKKT_def]; refine ⟨⟨hqS, hvS, hzS⟩, ?_, ?_, ?_, ?_⟩
    · have hb_arg : Tendsto (fun j ↦ discreteHess (g (φ j + 1)) + b (φ j) - q (φ j))
          atTop (𝓝 bHat) := by
        have hid : (fun j ↦ discreteHess (g (φ j + 1)) + b (φ j) - q (φ j)) =
            fun j ↦ b (φ j + 1) + (q (φ j + 1) - q (φ j)) := by
          ext j p l; dsimp only [b, q, g]
          rw [show s (φ j + 1) = splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ (s (φ j)) from
            splitBregmanIter_succ _ _ _ _ _ _ _ _ _ _ (φ j) s₀, splitBregmanB_step]
          simp only [Pi.add_apply, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply]; ring
        rw [hid]; simpa only [Function.comp_def, sub_self, add_zero] using
          hb_sub.add ((hq_lim.comp hφ1_top).sub (hq_lim.comp hφ_top))
      have hc_arg : Tendsto (fun j ↦ discreteGrad (g (φ j + 1)) + c (φ j) - v (φ j))
          atTop (𝓝 cHat) := by
        have hid : (fun j ↦ discreteGrad (g (φ j + 1)) + c (φ j) - v (φ j)) =
            fun j ↦ c (φ j + 1) + (v (φ j + 1) - v (φ j)) := by
          ext j p l; dsimp only [c, v, g]
          rw [show s (φ j + 1) = splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ (s (φ j)) from
            splitBregmanIter_succ _ _ _ _ _ _ _ _ _ _ (φ j) s₀, splitBregmanC_step]
          simp only [Pi.add_apply, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply]; ring
        rw [hid]; simpa only [Function.comp_def, sub_self, add_zero] using
          hc_sub.add ((hv_lim.comp hφ1_top).sub (hv_lim.comp hφ_top))
      have hd_arg : Tendsto (fun j ↦ g (φ j + 1) + d (φ j) - z (φ j)) atTop (𝓝 dHat) := by
        have hid : (fun j ↦ g (φ j + 1) + d (φ j) - z (φ j)) =
            fun j ↦ d (φ j + 1) + (z (φ j + 1) - z (φ j)) := by
          ext j p; dsimp only [d, z, g]
          rw [show s (φ j + 1) = splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ (s (φ j)) from
            splitBregmanIter_succ _ _ _ _ _ _ _ _ _ _ (φ j) s₀, splitBregmanD_step]
          simp only [Pi.add_apply, Pi.sub_apply]; ring
        rw [hid]; simpa only [Function.comp_def, sub_self, add_zero] using
          hd_sub.add ((hz_lim.comp hφ1_top).sub (hz_lim.comp hφ_top))
      have hA_cont : Continuous (fun u : Fin m × Fin n → ℝ ↦ α • (Aᵀ *ᵥ (A *ᵥ u - f))) := by
        have h1 : Continuous (fun u : Fin m × Fin n → ℝ ↦ A *ᵥ u - f) :=
          (Matrix.mulVecLin A).continuous_of_finiteDimensional.sub continuous_const
        have h2 : Continuous (fun u : Fin m × Fin n → ℝ ↦ Aᵀ *ᵥ (A *ᵥ u - f)) :=
          (Matrix.mulVecLin Aᵀ).continuous_of_finiteDimensional.comp h1
        exact h2.const_smul α
      have hlhs_lim : Tendsto (fun j ↦ α • (Aᵀ *ᵥ (A *ᵥ g (φ j + 1) - f)) +
          μ₁ • discreteDiv2 (discreteHess (g (φ j + 1)) + b (φ j) - q (φ j)) -
          μ₂ • discreteDiv (discreteGrad (g (φ j + 1)) + c (φ j) - v (φ j)) +
          μ₃ • (g (φ j + 1) + d (φ j) - z (φ j))) atTop
          (𝓝 (α • (Aᵀ *ᵥ (A *ᵥ gStar - f)) + μ₁ • discreteDiv2 bHat -
            μ₂ • discreteDiv cHat + μ₃ • dHat)) :=
        ((((hA_cont.tendsto gStar).comp (hg_lim.comp hφ1_top)).add
          (((continuous_discreteDiv2.tendsto bHat).comp hb_arg).const_smul μ₁)).sub
          (((continuous_discreteDiv.tendsto cHat).comp hc_arg).const_smul μ₂)).add
          (hd_arg.const_smul μ₃)
      have hlhs_zero : ∀ j, α • (Aᵀ *ᵥ (A *ᵥ g (φ j + 1) - f)) +
          μ₁ • discreteDiv2 (discreteHess (g (φ j + 1)) + b (φ j) - q (φ j)) -
          μ₂ • discreteDiv (discreteGrad (g (φ j + 1)) + c (φ j) - v (φ j)) +
          μ₃ • (g (φ j + 1) + d (φ j) - z (φ j)) = 0 := fun j ↦ by
        simpa only [g, s, splitBregmanIter_succ] using
          (splitBregmanStep_optimality A f ω hι hα.le hlam hγ hω hμ₁ hμ₂ hμ₃ (s (φ j))).1
      exact tendsto_nhds_unique hlhs_lim (by simp_rw [hlhs_zero]; exact tendsto_const_nhds)
    · refine exists_limit_norm_subgrad (fun p ↦ mul_nonneg hlam (sub_nonneg.mpr (hω p).2)) μ₁
        (hq_lim.comp hφ1_top) hb_sub fun j ↦ ?_
      obtain ⟨rN, hr_sub, _, hr_eq⟩ :=
        (splitBregmanStep_optimality A f ω hι hα.le hlam hγ hω hμ₁ hμ₂ hμ₃ (s (φ j))).2.1
      exact ⟨rN, fun p ↦ by
          simpa only [Function.comp_def, q, s, splitBregmanIter_succ] using hr_sub p,
        fun p ↦ by simpa only [b, s, splitBregmanIter_succ] using hr_eq p⟩
    · refine exists_limit_norm_subgrad (fun p ↦ mul_nonneg hγ (hω p).1) μ₂
        (hv_lim.comp hφ1_top) hc_sub fun j ↦ ?_
      obtain ⟨sN, hs_sub, _, hs_eq⟩ :=
        (splitBregmanStep_optimality A f ω hι hα.le hlam hγ hω hμ₁ hμ₂ hμ₃ (s (φ j))).2.2.1
      exact ⟨sN, fun p ↦ by
          simpa only [Function.comp_def, v, s, splitBregmanIter_succ] using hs_sub p,
        fun p ↦ by simpa only [c, s, splitBregmanIter_succ] using hs_eq p⟩
    · have hzS_mem : ∀ p, zStar p ∈ Set.Icc 0 ι := fun p ↦ hzS ▸ hkktS.mem_Icc p
      refine ⟨μ₃ • dHat, ?_, sub_self _⟩
      rw [TauCeti.mem_subdifferential_iff, boxIndicatorGrid_of_mem hzS_mem]
      refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z' ↦ ?_⟩
      by_cases hz' : ∀ p, z' p ∈ Set.Icc 0 ι
      · rw [boxIndicatorGrid_of_mem hz', zero_add, EReal.coe_nonpos, gridDotPairing_apply]
        have hj : ∀ j, dotProduct (z' - z (φ j + 1)) (μ₃ • d (φ j + 1)) ≤ 0 := fun j ↦ by
          obtain ⟨wN, hw_sub, _, hw_eq⟩ := (splitBregmanStep_optimality
            A f ω hι hα.le hlam hγ hω hμ₁ hμ₂ hμ₃ (s (φ j))).2.2.2.1
          have hzN_mem : ∀ p, splitBregmanZ (s (φ j + 1)) p ∈ Set.Icc 0 ι := by
            dsimp only [s]; rw [splitBregmanIter_succ, splitBregmanZ_step]
            exact boxProject_mem_Icc hι _
          have hw := ((TauCeti.mem_subdifferential_iff (gridDotPairing _)).mp hw_sub).2.2 z'
          rw [← splitBregmanIter_succ] at hw hw_eq
          rwa [boxIndicatorGrid_of_mem hzN_mem, boxIndicatorGrid_of_mem hz', zero_add,
            EReal.coe_nonpos, gridDotPairing_apply, sub_eq_zero.mp hw_eq] at hw
        have hlimD : Tendsto (fun j ↦ dotProduct (z' - z (φ j + 1)) (μ₃ • d (φ j + 1)))
            atTop (𝓝 (dotProduct (z' - zStar) (μ₃ • dHat))) :=
          tendsto_sum_univ fun p : Fin m × Fin n ↦
            ((tendsto_const_nhds.sub
              (tendsto_pi_nhds.mp (hz_lim.comp hφ1_top) p)).mul
              (tendsto_const_nhds.mul (tendsto_pi_nhds.mp hd_sub p)))
        exact le_of_tendsto_of_tendsto hlimD tendsto_const_nhds (Eventually.of_forall hj)
      · rw [boxIndicatorGrid_of_not_mem hz']; exact le_top
  obtain ⟨L, hL⟩ := hdual_conv bHat cHat dHat hkkt_hat
  have hsub0 : Tendsto (fun j ↦ dualDist bHat cHat dHat (φ j + 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_sum_norm_sq_zero (sub_tendsto_zero_of_tendsto hb_sub)).const_mul (μ₁ / 2)
    have h2 := (tendsto_sum_norm_sq_zero (sub_tendsto_zero_of_tendsto hc_sub)).const_mul (μ₂ / 2)
    have h3 : Tendsto (fun j ↦ (μ₃ / 2) * ∑ p, (d (φ j + 1) p - dHat p) ^ 2) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, mul_zero] using
        (tendsto_sum_norm_sq_zero (sub_tendsto_zero_of_tendsto hd_sub)).const_mul (μ₃ / 2)
    simpa only [dualDist, Pi.sub_apply, mul_zero, add_zero] using (h1.add h2).add h3
  rw [tendsto_nhds_unique (hL.comp hφ1_top) hsub0] at hL
  have hb_nn (k : ℕ) : 0 ≤ ∑ p, ‖b k p - bHat p‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_nn (k : ℕ) : 0 ≤ ∑ p, ‖c k p - cHat p‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd_nn (k : ℕ) : 0 ≤ ∑ p, (d k p - dHat p) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_lim : Tendsto b atTop (𝓝 bHat) := by
    refine tendsto_of_sub_tendsto_zero (tendsto_zero_of_sum_norm_sq_tendsto_zero ?_)
    have hle : ∀ k, (μ₁ / 2) * ∑ p, ‖(b k - bHat) p‖ ^ 2 ≤ dualDist bHat cHat dHat k := by
      intro k; dsimp only [dualDist]; simp only [Pi.sub_apply]
      linarith [mul_nonneg (half_pos hμ₂).le (hc_nn k), mul_nonneg (half_pos hμ₃).le (hd_nn k)]
    exact tendsto_zero_of_mul_le (half_pos hμ₁)
      (fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle hL
  have hc_lim : Tendsto c atTop (𝓝 cHat) := by
    refine tendsto_of_sub_tendsto_zero (tendsto_zero_of_sum_norm_sq_tendsto_zero ?_)
    have hle : ∀ k, (μ₂ / 2) * ∑ p, ‖(c k - cHat) p‖ ^ 2 ≤ dualDist bHat cHat dHat k := by
      intro k; dsimp only [dualDist]; simp only [Pi.sub_apply]
      linarith [mul_nonneg (half_pos hμ₁).le (hb_nn k), mul_nonneg (half_pos hμ₃).le (hd_nn k)]
    exact tendsto_zero_of_mul_le (half_pos hμ₂)
      (fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle hL
  have hd_lim : Tendsto d atTop (𝓝 dHat) := by
    refine tendsto_of_sub_tendsto_zero (tendsto_zero_of_sum_norm_sq_tendsto_zero ?_)
    have hle : ∀ k, (μ₃ / 2) * ∑ p, (d k p - dHat p) ^ 2 ≤ dualDist bHat cHat dHat k := by
      intro k; dsimp only [dualDist]
      linarith [mul_nonneg (half_pos hμ₁).le (hb_nn k), mul_nonneg (half_pos hμ₂).le (hc_nn k)]
    simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
      tendsto_zero_of_mul_le (half_pos hμ₃) hd_nn hle hL
  exact ⟨bHat, cHat, dHat, hkkt_hat, hb_lim.prodMk_nhds (hc_lim.prodMk_nhds hd_lim)⟩

end GlobalConvergence

end Papers.arxiv_1605_09116
