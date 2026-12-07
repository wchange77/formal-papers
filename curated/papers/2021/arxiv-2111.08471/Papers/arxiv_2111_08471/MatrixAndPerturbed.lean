module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang,
   "Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
   Directed Networks", arXiv:2111.08471 (v1), https://arxiv.org/abs/2111.08471, DOI:
   https://doi.org/10.1109/TCYB.2022.3191938. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08471.Defs
public import Mathlib.LinearAlgebra.Matrix.Vec
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Vec
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.LyapunovComparison

import Papers.arxiv_2111_08471.ConverseLyapunov

/-!
# Kronecker Matrix Identities and Perturbed System Stability for `arXiv:2111.08471v1`

This module formalizes (under standard Lean axioms) the Kronecker matrix algebra identities,
converse-Lyapunov vanishing-perturbation exponential stability theorem, and input-to-state
exponential decay comparison lemmas for Jin Zhang, Lu Liu, Haibo Ji, and Xinghu Wang,
*Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
Directed Networks* (`arXiv:2111.08471v1`).

## Main declarations

* `lemma2_trace_vec`, `lemma2_trace_vec_fintype`, `lemma2_trace_outer`,
  `lemma2_trace_outer_fintype`: Cyclic trace identity `tr(E F) = tr(F E) = vec(Eᵀ)ᵀ vec(F)` and
  outer-product trace identity `tr(b aᵀ) = aᵀ b`.
* `lemma3_vec_triple`, `lemma3_vec_triple_fintype`: Triple matrix product vectorization identity
  `vec(E F G) = (Gᵀ ⊗ E) vec(F)`.
* `lemma4_perturbed_exp_stable_tail`, `lemma4_perturbed_exp_stable`: Converse-Lyapunov
  exponential stability of the origin for `ẋ = g(t, x) + κ(t, x)` under a vanishing perturbation
  `‖κ(t, x)‖ ≤ γ(t) ‖x‖` with `lim_{t → ∞} γ(t) = 0`, using `converseLyap` from
  `Papers.arxiv_2111_08471.ConverseLyapunov`.
* `iss_quadratic_exp_decay`, `iss_quadratic_exp_decay_tail`, `iss_norm_sq_exp_decay_tail`:
  Exponential decay comparison for quadratic Lyapunov functions driven by exponentially decaying
  inputs, both globally on `[0, ∞)` and after a transient interval `[0, T₀]`.

## Source correspondence

* Lemma 2 (``, `arXiv.tex:131-134`): `lemma2_trace_vec`, `lemma2_trace_outer`.
* Lemma 3 (``, `arXiv.tex:136-138`): `lemma3_vec_triple`.
* Lemma 4 (``, `arXiv.tex:143-153`): `lemma4_perturbed_exp_stable`,
  `lemma4_perturbed_exp_stable_tail`.

## Formalization Notes

* None in these preliminary results.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_08471

section KroneckerMatrixAlgebra

/-- Cyclic trace and column-stacking vectorization inner-product identity over finite index
types: `tr(E * F) = tr(F * E) = vec(Eᵀ) ⬝ᵥ vec(F)`. -/
theorem lemma2_trace_vec_fintype {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    (E : Matrix ι κ R) (F : Matrix κ ι R) :
    (E * F).trace = (F * E).trace ∧ (E * F).trace = Eᵀ.vec ⬝ᵥ F.vec := by
  refine ⟨Matrix.trace_mul_comm E F, ?_⟩
  rw [Matrix.vec_dotProduct_vec, Matrix.transpose_transpose]

/-- Cyclic trace and column-stacking vectorization inner-product identity for real matrices:
`tr(E * F) = tr(F * E) = vec(Eᵀ) ⬝ᵥ vec(F)`. -/
theorem lemma2_trace_vec {n m : ℕ}
    (E : Matrix (Fin n) (Fin m) ℝ) (F : Matrix (Fin m) (Fin n) ℝ) :
    (E * F).trace = (F * E).trace ∧ (E * F).trace = Eᵀ.vec ⬝ᵥ F.vec :=
  lemma2_trace_vec_fintype E F

/-- Outer-product trace identity over a finite index type: `tr(b aᵀ) = a ⬝ᵥ b`. -/
theorem lemma2_trace_outer_fintype {R ι : Type*} [CommSemiring R] [Fintype ι] (a b : ι → R) :
    (Matrix.vecMulVec b a).trace = a ⬝ᵥ b := by
  rw [Matrix.trace_vecMulVec, dotProduct_comm]

/-- Outer-product trace identity for real column vectors: `tr(b aᵀ) = a ⬝ᵥ b`. -/
theorem lemma2_trace_outer {n : ℕ} (a b : Fin n → ℝ) :
    (Matrix.vecMulVec b a).trace = a ⬝ᵥ b :=
  lemma2_trace_outer_fintype a b

/-- Triple matrix product vectorization identity over finite index types:
`vec(E * F * G) = (Gᵀ ⊗ₖ E) *ᵥ vec(F)`. -/
theorem lemma3_vec_triple_fintype {R ι κ ν μ : Type*} [CommSemiring R]
    [Fintype κ] [Fintype ν]
    (E : Matrix ι κ R) (F : Matrix κ ν R) (G : Matrix ν μ R) :
    (E * F * G).vec = (Gᵀ ⊗ₖ E) *ᵥ F.vec := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-- Triple matrix product vectorization identity for real matrices:
`vec(E * F * G) = (Gᵀ ⊗ₖ E) *ᵥ vec(F)`. -/
theorem lemma3_vec_triple {n m l k : ℕ}
    (E : Matrix (Fin n) (Fin m) ℝ) (F : Matrix (Fin m) (Fin l) ℝ)
    (G : Matrix (Fin l) (Fin k) ℝ) :
    (E * F * G).vec = (Gᵀ ⊗ₖ E) *ᵥ F.vec :=
  lemma3_vec_triple_fintype E F G

end KroneckerMatrixAlgebra

section PerturbedSystemStability

section PerturbedTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Tail exponential stability under vanishing perturbations**: if `ẋ = g(t, x)` has `0` as an
exponentially stable equilibrium with `C^1` regularity and uniformly bounded spatial Jacobian, and
`‖κ(t, x)‖ ≤ γ(t) ‖x‖` with `lim_{t → ∞} γ(t) = 0`, then there exists `T₀ ≥ 0` and uniform decay
constants `K > 0`, `α > 0` such that every trajectory starting at `t₀ ≥ T₀` decays exponentially.
-/
theorem lemma4_perturbed_exp_stable_tail
    {g κ : ℝ → E → E} {γ : ℝ → ℝ}
    (hg_zero : ∀ t, g t 0 = 0)
    (hg_smooth : ∀ t, ContDiff ℝ 1 (g t))
    (hg_iter : ∀ k : ℕ, k ≤ 1 → Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2))
    (hg_jac : ∃ M_J > 0, ∀ t x, ‖fderiv ℝ (g t) x‖ ≤ M_J)
    (hg_exp : ∃ K_0 > 0, ∃ α_0 > 0, ∀ t₀ ≥ 0, ∀ x₀, ∀ t ≥ t₀,
      ‖ODE.nonautFlowGlobal g t₀ x₀ t‖ ≤ K_0 * ‖x₀‖ * Real.exp (-α_0 * (t - t₀)))
    (hγ_nonneg : ∀ t ≥ 0, 0 ≤ γ t)
    (hκ_bound : ∀ t ≥ 0, ∀ x, ‖κ t x‖ ≤ γ t * ‖x‖)
    (hγ_lim : Tendsto γ atTop (𝓝 0)) :
    ∃ T₀ ≥ (0 : ℝ), ∃ K > 0, ∃ α > 0, ∀ {t₀ : ℝ}, T₀ ≤ t₀ → ∀ {x : ℝ → E},
      ContinuousOn x (Ici t₀) →
      (∀ t ∈ Ici t₀, HasDerivWithinAt x (g t (x t) + κ t (x t)) (Ici t₀) t) →
      ∀ t ≥ t₀, ‖x t‖ ≤ K * ‖x t₀‖ * Real.exp (-α * (t - t₀)) := by
  obtain ⟨M_J, hMJ, hg_jac_le⟩ := hg_jac
  obtain ⟨K_0, hK0, α_0, hα0, hg_exp_le⟩ := hg_exp
  have hg_cont := continuous_uncurry_of_iter0 (hg_iter 0 (by simp))
  have hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖ :=
    lipschitz_of_fderiv_bound hg_smooth hg_jac_le
  let T : ℝ := Real.log (2 * K_0 ^ 2 + 2) / (2 * α_0)
  have hlog_pos : 0 < Real.log (2 * K_0 ^ 2 + 2) := Real.log_pos (by nlinarith)
  have hT : 0 < T := div_pos hlog_pos (by positivity)
  have hT_decay : K_0 ^ 2 * Real.exp (-2 * α_0 * T) ≤ 1 / 2 := by
    have hexp : Real.exp (-2 * α_0 * T) = (2 * K_0 ^ 2 + 2)⁻¹ := by
      rw [show -2 * α_0 * T = -(2 * α_0 * T) by ring, Real.exp_neg]
      congr 1
      dsimp only [T]
      rw [mul_div_cancel₀ _ (by positivity)]
      exact Real.exp_log (by positivity)
    rw [hexp]
    have hpos : 0 < 2 * K_0 ^ 2 + 2 := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num)]
    nlinarith
  let c₁ : ℝ := T * Real.exp (-2 * M_J * T)
  let c₂ : ℝ := T * K_0 ^ 2
  let c₃ : ℝ := 2 * T * K_0 * Real.exp (M_J * T)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hc₃ : 0 < c₃ := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hγ_lim (1 / (4 * c₃)) (by positivity)
  let T₀ : ℝ := max N₀ 0
  refine ⟨T₀, le_max_right _ _, Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁),
    1 / (8 * c₂), by positivity, ?_⟩
  intro t₀ ht₀ x hx_cont hx_deriv t ht
  have ht₀_nonneg : 0 ≤ t₀ := (le_max_right N₀ 0).trans ht₀
  let V : ℝ → ℝ := fun s ↦ converseLyap g T s (x s)
  have hV_cont : ContinuousOn V (Ici t₀) :=
    converseLyap_continuousOn hT ht₀_nonneg hg_smooth hg_iter hg_lip hx_cont
  have hVd_ex : ∀ s ∈ Ici t₀, ∃ v' : ℝ,
      HasDerivWithinAt V v' (Ici s) s ∧ v' ≤ -(1 / 4) * ‖x s‖ ^ 2 := by
    intro s hs
    obtain ⟨v', hvd, hle⟩ := converseLyap_traj_deriv hMJ hK0 hα0 hT hT_decay ht₀_nonneg hs
      hg_smooth hg_iter hg_lip hg_exp_le hx_deriv
    have hs_nonneg : 0 ≤ s := ht₀_nonneg.trans hs
    have hs_N₀ : N₀ ≤ s := (le_max_left N₀ 0).trans (ht₀.trans hs)
    have hγ_small : γ s ≤ 1 / (4 * c₃) := by
      have habs := hN₀ s hs_N₀
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hγ_nonneg s hs_nonneg)] at habs
      exact habs.le
    have hκ_le : ‖κ s (x s)‖ ≤ (1 / (4 * c₃)) * ‖x s‖ :=
      (hκ_bound s hs_nonneg (x s)).trans (mul_le_mul_of_nonneg_right hγ_small (norm_nonneg _))
    refine ⟨v', hvd.mono (Ici_subset_Ici.mpr hs), ?_⟩
    have hc3_mul : c₃ * ‖x s‖ * ((1 / (4 * c₃)) * ‖x s‖) = (1 / 4) * ‖x s‖ ^ 2 := by
      field_simp [hc₃.ne']
    have hmul : c₃ * ‖x s‖ * ‖κ s (x s)‖ ≤ (1 / 4) * ‖x s‖ ^ 2 := by
      calc c₃ * ‖x s‖ * ‖κ s (x s)‖
        _ ≤ c₃ * ‖x s‖ * ((1 / (4 * c₃)) * ‖x s‖) :=
            mul_le_mul_of_nonneg_left hκ_le (by positivity)
        _ = (1 / 4) * ‖x s‖ ^ 2 := hc3_mul
    dsimp only [c₃] at hmul
    linarith
  let V' : ℝ → ℝ := fun s ↦ if hs : s ∈ Ici t₀ then Classical.choose (hVd_ex s hs) else 0
  have hVd : ∀ s ∈ Ici t₀, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    dsimp only [V']; simp only [hs, ↓reduceDIte]
    exact (Classical.choose_spec (hVd_ex s hs)).1
  have hV_dec : ∀ s ∈ Ici t₀, V' s ≤ -(1 / 4) * ‖x s‖ ^ 2 := fun s hs ↦ by
    dsimp only [V']; simp only [hs, ↓reduceDIte]
    exact (Classical.choose_spec (hVd_ex s hs)).2
  have hdec := (ODE.quadraticLyapunov_exp_decay hc₁ hc₂ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hV_cont (fun s hs ↦ hVd s hs)
    (fun s hs ↦ (converseLyap_bounds hMJ hK0 hα0 hT hg_cont hg_lip hg_zero hg_exp_le
      (ht₀_nonneg.trans hs) (x s)).1)
    (fun s hs ↦ (converseLyap_bounds hMJ hK0 hα0 hT hg_cont hg_lip hg_zero hg_exp_le
      (ht₀_nonneg.trans hs) (x s)).2)
    (fun s hs ↦ hV_dec s hs) ht).2
  rw [show (1 / (8 * c₂) : ℝ) = (1 / 4) / (2 * c₂) by ring]
  exact hdec

/-- **Exponential stability of perturbed nonautonomous systems**: if `ẋ = g(t, x)` has `0` as an
exponentially stable equilibrium with `C^1` regularity and uniformly bounded spatial Jacobian, and
`‖κ(t, x)‖ ≤ γ(t) ‖x‖` with `γ` locally bounded on `[0, ∞)` and `lim_{t → ∞} γ(t) = 0`, then `0`
is uniformly exponentially stable for `ẋ = g(t, x) + κ(t, x)` on `[0, ∞)`. -/
theorem lemma4_perturbed_exp_stable
    {g κ : ℝ → E → E} {γ : ℝ → ℝ}
    (hg_zero : ∀ t, g t 0 = 0)
    (hg_smooth : ∀ t, ContDiff ℝ 1 (g t))
    (hg_iter : ∀ k : ℕ, k ≤ 1 → Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g p.1) p.2))
    (hg_jac : ∃ M_J > 0, ∀ t x, ‖fderiv ℝ (g t) x‖ ≤ M_J)
    (hg_exp : ∃ K_0 > 0, ∃ α_0 > 0, ∀ t₀ ≥ 0, ∀ x₀, ∀ t ≥ t₀,
      ‖ODE.nonautFlowGlobal g t₀ x₀ t‖ ≤ K_0 * ‖x₀‖ * Real.exp (-α_0 * (t - t₀)))
    (hγ_nonneg : ∀ t ≥ 0, 0 ≤ γ t)
    (hγ_loc : ∀ T ≥ 0, BddAbove (γ '' Icc 0 T))
    (hκ_bound : ∀ t ≥ 0, ∀ x, ‖κ t x‖ ≤ γ t * ‖x‖)
    (hγ_lim : Tendsto γ atTop (𝓝 0)) :
    ∃ K > 0, ∃ α > 0, ∀ {t₀ : ℝ}, 0 ≤ t₀ → ∀ {x : ℝ → E},
      ContinuousOn x (Ici t₀) →
      (∀ t ∈ Ici t₀, HasDerivWithinAt x (g t (x t) + κ t (x t)) (Ici t₀) t) →
      ∀ t ≥ t₀, ‖x t‖ ≤ K * ‖x t₀‖ * Real.exp (-α * (t - t₀)) := by
  obtain ⟨M_J, hMJ, hg_jac_le⟩ := hg_jac
  have hg_lip : ∀ τ x y, ‖g τ x - g τ y‖ ≤ M_J * ‖x - y‖ :=
    lipschitz_of_fderiv_bound hg_smooth hg_jac_le
  obtain ⟨T₀, hT₀, K_tail, hK_tail, α, hα, htail⟩ := lemma4_perturbed_exp_stable_tail
    hg_zero hg_smooth hg_iter ⟨M_J, hMJ, hg_jac_le⟩ hg_exp hγ_nonneg hκ_bound hγ_lim
  obtain ⟨B, hB⟩ := hγ_loc T₀ hT₀
  let B_γ : ℝ := max B 0
  have hB_γ : ∀ s ∈ Icc 0 T₀, γ s ≤ B_γ := fun s hs ↦
    (hB ⟨s, hs, rfl⟩).trans (le_max_left B 0)
  let L : ℝ := M_J + B_γ
  have hL : 0 < L := by dsimp only [L, B_γ]; linarith [le_max_right B 0]
  let E_fac : ℝ := Real.exp ((L + α) * T₀)
  let K : ℝ := max K_tail (max E_fac (K_tail * E_fac))
  have hK : 0 < K := lt_of_lt_of_le hK_tail (le_max_left _ _)
  refine ⟨K, hK, α, hα, ?_⟩
  intro t₀ ht₀ x hx_cont hx_deriv t ht
  rcases le_total T₀ t₀ with ht₀_ge | ht₀_lt
  · exact (htail ht₀_ge hx_cont hx_deriv t ht).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (Real.exp_pos _).le)
  · have hgr : ∀ s ∈ Icc t₀ T₀, ‖x s‖ ≤ ‖x t₀‖ * Real.exp (L * (s - t₀)) := by
      intro s hs
      have hsub : Icc t₀ s ⊆ Ici t₀ := fun r hr ↦ hr.1
      have hsq := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -(2 * L))
        (V := fun r ↦ ‖x r‖ ^ 2) (V' := fun r ↦ 2 * ⟪x r, g r (x r) + κ r (x r)⟫)
        ((hx_cont.mono hsub).norm.pow 2)
        (fun r hr ↦ ODE.hasDerivWithinAt_norm_sq ((hx_deriv r (hsub (Ico_subset_Icc_self hr))).mono
          (Ici_subset_Ici.mpr (hsub (Ico_subset_Icc_self hr)))))
        (fun r hr ↦ by
          have hr_t₀ : t₀ ≤ r := hr.1
          have hr_T₀ : r ≤ T₀ := hr.2.le.trans hs.2
          have hr_nonneg : 0 ≤ r := ht₀.trans hr_t₀
          have hgr_le : ‖g r (x r)‖ ≤ M_J * ‖x r‖ := by
            simpa [hg_zero r] using hg_lip r (x r) 0
          have hκr_le : ‖κ r (x r)‖ ≤ B_γ * ‖x r‖ :=
            (hκ_bound r hr_nonneg (x r)).trans
              (mul_le_mul_of_nonneg_right (hB_γ r ⟨hr_nonneg, hr_T₀⟩) (norm_nonneg _))
          have hinner : ⟪x r, g r (x r) + κ r (x r)⟫ ≤ L * ‖x r‖ ^ 2 := by
            calc ⟪x r, g r (x r) + κ r (x r)⟫
              _ ≤ ‖x r‖ * ‖g r (x r) + κ r (x r)‖ := real_inner_le_norm _ _
              _ ≤ ‖x r‖ * (‖g r (x r)‖ + ‖κ r (x r)‖) :=
                  mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
              _ ≤ ‖x r‖ * (M_J * ‖x r‖ + B_γ * ‖x r‖) :=
                  mul_le_mul_of_nonneg_left (add_le_add hgr_le hκr_le) (norm_nonneg _)
              _ = L * ‖x r‖ ^ 2 := by dsimp only [L]; ring
          linarith) ⟨hs.1, le_rfl⟩
      refine le_of_sq_le_sq ?_ (by positivity)
      calc ‖x s‖ ^ 2 ≤ ‖x t₀‖ ^ 2 * Real.exp (-(-(2 * L) * (s - t₀))) := hsq
        _ = (‖x t₀‖ * Real.exp (L * (s - t₀))) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
    rcases le_total t T₀ with ht_le | ht_ge
    · have h1 := hgr t ⟨ht, ht_le⟩
      have hexp_le : Real.exp (L * (t - t₀)) ≤ E_fac * Real.exp (-α * (t - t₀)) := by
        dsimp only [E_fac]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [ht, ht_le, ht₀]
      calc ‖x t‖ ≤ ‖x t₀‖ * Real.exp (L * (t - t₀)) := h1
        _ ≤ ‖x t₀‖ * (E_fac * Real.exp (-α * (t - t₀))) :=
            mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
        _ = E_fac * ‖x t₀‖ * Real.exp (-α * (t - t₀)) := by ring
        _ ≤ K * ‖x t₀‖ * Real.exp (-α * (t - t₀)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
                (norm_nonneg _)) (Real.exp_pos _).le
    · have hsub_T₀ : Ici T₀ ⊆ Ici t₀ := Ici_subset_Ici.mpr ht₀_lt
      have h1 := htail (le_refl T₀) (hx_cont.mono hsub_T₀)
        (fun s hs ↦ (hx_deriv s (hsub_T₀ hs)).mono hsub_T₀) t ht_ge
      have h2 := hgr T₀ ⟨ht₀_lt, le_rfl⟩
      have hexp_le : Real.exp (L * (T₀ - t₀)) * Real.exp (-α * (t - T₀)) ≤
          E_fac * Real.exp (-α * (t - t₀)) := by
        dsimp only [E_fac]
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [ht₀, ht₀_lt]
      calc ‖x t‖ ≤ K_tail * ‖x T₀‖ * Real.exp (-α * (t - T₀)) := h1
        _ ≤ K_tail * (‖x t₀‖ * Real.exp (L * (T₀ - t₀))) * Real.exp (-α * (t - T₀)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 hK_tail.le) (Real.exp_pos _).le
        _ = K_tail * ‖x t₀‖ * (Real.exp (L * (T₀ - t₀)) * Real.exp (-α * (t - T₀))) := by ring
        _ ≤ K_tail * ‖x t₀‖ * (E_fac * Real.exp (-α * (t - t₀))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (K_tail * E_fac) * ‖x t₀‖ * Real.exp (-α * (t - t₀)) := by ring
        _ ≤ K * ‖x t₀‖ * Real.exp (-α * (t - t₀)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
                (norm_nonneg _)) (Real.exp_pos _).le

end PerturbedTheorems

end PerturbedSystemStability

section ISSExponentialDecay

/-- **Quadratic ISS exponential decay on `[a, ∞)`**: if `V` is continuous and nonnegative on
`[a, ∞)` with right-hand derivative `V' t ≤ -μ * V t + B * exp (-2 * α * (t - a))` (`0 < μ`,
`0 ≤ B`, `0 < α`), then for `lam = min (μ / 2) α > 0`,
`V t ≤ (V a + B / (2 * α - lam)) * exp (-lam * (t - a))` for all `t ≥ a`. -/
theorem iss_quadratic_exp_decay_from {V V' : ℝ → ℝ} {a μ B α : ℝ}
    (hμ : 0 < μ) (hB : 0 ≤ B) (hα : 0 < α)
    (hV : ContinuousOn V (Ici a))
    (hV_nonneg : ∀ t ∈ Ici a, 0 ≤ V t)
    (hVd : ∀ t ∈ Ici a, HasDerivWithinAt V (V' t) (Ici a) t)
    (hle : ∀ t ∈ Ici a, V' t ≤ -μ * V t + B * Real.exp (-2 * α * (t - a)))
    {t : ℝ} (ht : a ≤ t) :
    let lam := min (μ / 2) α
    V t ≤ (V a + B / (2 * α - lam)) * Real.exp (-lam * (t - a)) := by
  intro lam
  have hlam_pos : 0 < lam := lt_min (half_pos hμ) hα
  have hlam_le_μ : lam ≤ μ := (min_le_left _ _).trans (by linarith)
  have hlam_le_α : lam ≤ α := min_le_right _ _
  have hden : 0 < 2 * α - lam := by linarith
  let W : ℝ → ℝ := fun s ↦
    Real.exp (lam * (s - a)) * V s + (B / (2 * α - lam)) * Real.exp ((lam - 2 * α) * (s - a))
  let W' : ℝ → ℝ := fun s ↦
    Real.exp (lam * (s - a)) * (V' s + lam * V s - B * Real.exp (-2 * α * (s - a)))
  have hW_cont : ContinuousOn W (Ici a) := by
    have hc1 : ContinuousOn (fun s ↦ Real.exp (lam * (s - a))) (Ici a) := by fun_prop
    have hc2 : ContinuousOn (fun s ↦ (B / (2 * α - lam)) *
        Real.exp ((lam - 2 * α) * (s - a))) (Ici a) := by fun_prop
    exact (hc1.mul hV).add hc2
  have hWd : ∀ s ∈ Ici a, HasDerivWithinAt W (W' s) (Ici s) s := by
    intro s hs
    have hd1 : HasDerivWithinAt (fun r ↦ Real.exp (lam * (r - a)))
        (lam * Real.exp (lam * (s - a))) (Ici a) s := by
      have hlin : HasDerivAt (fun r ↦ lam * (r - a)) lam s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul lam
      exact (hlin.exp.congr_deriv (by ring)).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun r ↦ (B / (2 * α - lam)) *
        Real.exp ((lam - 2 * α) * (r - a)))
        (-B * Real.exp ((lam - 2 * α) * (s - a))) (Ici a) s := by
      have hlin : HasDerivAt (fun r ↦ (lam - 2 * α) * (r - a)) (lam - 2 * α) s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul (lam - 2 * α)
      refine ((hlin.exp.const_mul (B / (2 * α - lam))).congr_deriv ?_).hasDerivWithinAt
      have hne : 2 * α - lam ≠ 0 := hden.ne'
      have hcoef : (B / (2 * α - lam)) * (lam - 2 * α) = -B := by
        rw [show lam - 2 * α = -(2 * α - lam) by ring]; field_simp [hne]
      calc (B / (2 * α - lam)) * (Real.exp ((lam - 2 * α) * (s - a)) * (lam - 2 * α))
        _ = ((B / (2 * α - lam)) * (lam - 2 * α)) * Real.exp ((lam - 2 * α) * (s - a)) := by ring
        _ = -B * Real.exp ((lam - 2 * α) * (s - a)) := by rw [hcoef]
    have hsum := ((hd1.mul (hVd s hs)).add hd2).mono (Ici_subset_Ici.mpr hs)
    refine hsum.congr_deriv ?_
    dsimp only [W']
    have hexp_split : Real.exp ((lam - 2 * α) * (s - a)) =
        Real.exp (lam * (s - a)) * Real.exp (-2 * α * (s - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]; ring
  have hW_anti := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (a := a) (lam := 0)
    hW_cont hWd (fun s hs ↦ by
      simp only [neg_zero, zero_mul]
      dsimp only [W']
      have h1 : V' s + lam * V s - B * Real.exp (-2 * α * (s - a)) ≤ 0 := by
        nlinarith [hle s hs, hV_nonneg s hs]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h1) ht
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hW_anti
  have hW_a : W a = V a + B / (2 * α - lam) := by
    simp [W]
  have hW_t : Real.exp (lam * (t - a)) * V t ≤ W t := by
    dsimp only [W]
    linarith [mul_nonneg (div_nonneg hB hden.le) (Real.exp_pos ((lam - 2 * α) * (t - a))).le]
  have hmul : Real.exp (lam * (t - a)) * V t ≤ V a + B / (2 * α - lam) := by linarith
  calc V t = Real.exp (-lam * (t - a)) * (Real.exp (lam * (t - a)) * V t) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-lam * (t - a)) * (V a + B / (2 * α - lam)) :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = (V a + B / (2 * α - lam)) * Real.exp (-lam * (t - a)) := mul_comm _ _

/-- **Global quadratic ISS exponential decay on `[0, ∞)`**: if `V` is continuous and nonnegative
on `[0, ∞)` with right-hand derivative `V' t ≤ -μ * V t + A * exp (-2 * α * t)` (`0 < μ`,
`0 ≤ A`, `0 < α`), then for `lam = min (μ / 2) α > 0`,
`V t ≤ (V 0 + A / (2 * α - lam)) * exp (-lam * t)` for all `t ≥ 0`. -/
theorem iss_quadratic_exp_decay {V V' : ℝ → ℝ} {μ A α : ℝ}
    (hμ : 0 < μ) (hA : 0 ≤ A) (hα : 0 < α)
    (hV : ContinuousOn V (Ici 0))
    (hV_nonneg : ∀ t ∈ Ici 0, 0 ≤ V t)
    (hVd : ∀ t ∈ Ici 0, HasDerivWithinAt V (V' t) (Ici 0) t)
    (hle : ∀ t ∈ Ici 0, V' t ≤ -μ * V t + A * Real.exp (-2 * α * t))
    {t : ℝ} (ht : 0 ≤ t) :
    let lam := min (μ / 2) α
    V t ≤ (V 0 + A / (2 * α - lam)) * Real.exp (-lam * t) := by
  have h := iss_quadratic_exp_decay_from (a := 0) (B := A) hμ hA hα hV hV_nonneg hVd
    (fun s hs ↦ by simpa using hle s hs) ht
  simpa using h

/-- **Tail quadratic ISS exponential decay on `[0, ∞)`**: if `V` is continuous and nonnegative
on `[0, ∞)`, satisfies an affine bound `V' t ≤ c_0 * V t + d_0` on `[0, T₀)` (`0 ≤ T₀`,
`0 ≤ d_0`), and satisfies `V' t ≤ -μ * V t + A * exp (-2 * α * t)` on `[T₀, ∞)`
(`0 < μ`, `0 ≤ A`, `0 < α`), then `V` decays exponentially on the entire half-line `[0, ∞)`. -/
theorem iss_quadratic_exp_decay_tail {V V' : ℝ → ℝ} {T₀ c_0 d_0 μ A α : ℝ}
    (hT₀ : 0 ≤ T₀) (hd₀ : 0 ≤ d_0)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hα : 0 < α)
    (hV : ContinuousOn V (Ici 0))
    (hV_nonneg : ∀ t ∈ Ici 0, 0 ≤ V t)
    (hVd : ∀ t ∈ Ici 0, HasDerivWithinAt V (V' t) (Ici 0) t)
    (hpre : ∀ t ∈ Ico 0 T₀, V' t ≤ c_0 * V t + d_0)
    (htail : ∀ t ∈ Ici T₀, V' t ≤ -μ * V t + A * Real.exp (-2 * α * t)) :
    let lam := min (μ / 2) α
    let c₁ := max c_0 1
    let B₀ := (V 0 + d_0 / c₁) * Real.exp (c₁ * T₀)
    ∀ t ∈ Ici (0 : ℝ),
      V t ≤ ((B₀ + A / (2 * α - lam)) * Real.exp (lam * T₀)) * Real.exp (-lam * t) := by
  intro lam c₁ B₀ t ht
  have hlam_pos : 0 < lam := lt_min (half_pos hμ) hα
  have hden : 0 < 2 * α - lam := by
    have : lam ≤ α := min_le_right _ _
    linarith
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_right c_0 1)
  have hB₀_nonneg : 0 ≤ B₀ := by
    have hV0 := hV_nonneg 0 (le_refl 0)
    dsimp only [B₀]; positivity
  have hpre_bound : ∀ s ∈ Icc 0 T₀, V s ≤ B₀ := by
    intro s hs
    have hsub : Icc 0 s ⊆ Ici 0 := fun r hr ↦ hr.1
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -c₁)
      (V := fun r ↦ V r + d_0 / c₁) (V' := V')
      ((hV.mono hsub).add continuousOn_const)
      (fun r hr ↦ ((hVd r (hsub (Ico_subset_Icc_self hr))).add_const (d_0 / c₁)).mono
        (Ici_subset_Ici.mpr hr.1))
      (fun r hr ↦ by
        have hr_T₀ : r ∈ Ico 0 T₀ := ⟨hr.1, hr.2.trans_le hs.2⟩
        have hc_le : c_0 ≤ c₁ := le_max_left c_0 1
        have hVr := hV_nonneg r hr.1
        have hstep : -(-c₁) * (V r + d_0 / c₁) = c₁ * V r + d_0 := by
          field_simp [hc₁_pos.ne']
        rw [hstep]
        nlinarith [hpre r hr_T₀]) ⟨hs.1, le_rfl⟩
    have hexp_le : Real.exp (c₁ * s) ≤ Real.exp (c₁ * T₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hc₁_pos.le)
    have h1 : V s + d_0 / c₁ ≤ (V 0 + d_0 / c₁) * Real.exp (c₁ * s) := by
      simpa [neg_neg, sub_zero] using hgr
    calc V s ≤ V s + d_0 / c₁ := le_add_of_nonneg_right (div_nonneg hd₀ hc₁_pos.le)
      _ ≤ (V 0 + d_0 / c₁) * Real.exp (c₁ * s) := h1
      _ ≤ B₀ := mul_le_mul_of_nonneg_left hexp_le
          (add_nonneg (hV_nonneg 0 (le_refl 0)) (div_nonneg hd₀ hc₁_pos.le))
  rcases le_total t T₀ with ht_le | ht_ge
  · have h1 := hpre_bound t ⟨ht, ht_le⟩
    have h2 : B₀ ≤ B₀ + A / (2 * α - lam) := le_add_of_nonneg_right (div_nonneg hA hden.le)
    have h3 : 1 ≤ Real.exp (lam * T₀) * Real.exp (-lam * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [ht, ht_le])
    calc V t ≤ B₀ := h1
      _ ≤ B₀ + A / (2 * α - lam) := h2
      _ = (B₀ + A / (2 * α - lam)) * 1 := (mul_one _).symm
      _ ≤ (B₀ + A / (2 * α - lam)) * (Real.exp (lam * T₀) * Real.exp (-lam * t)) :=
          mul_le_mul_of_nonneg_left h3 (add_nonneg hB₀_nonneg (div_nonneg hA hden.le))
      _ = ((B₀ + A / (2 * α - lam)) * Real.exp (lam * T₀)) * Real.exp (-lam * t) := by ring
  · have hsub_T₀ : Ici T₀ ⊆ Ici 0 := Ici_subset_Ici.mpr hT₀
    have htail_res := iss_quadratic_exp_decay_from (a := T₀) (B := A * Real.exp (-2 * α * T₀))
      hμ (mul_nonneg hA (Real.exp_pos _).le) hα (hV.mono hsub_T₀)
      (fun s hs ↦ hV_nonneg s (hsub_T₀ hs))
      (fun s hs ↦ (hVd s (hsub_T₀ hs)).mono hsub_T₀)
      (fun s hs ↦ by
        have hexp : (A * Real.exp (-2 * α * T₀)) * Real.exp (-2 * α * (s - T₀)) =
            A * Real.exp (-2 * α * s) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hexp]; exact htail s hs) ht_ge
    have hVT₀ : V T₀ ≤ B₀ := hpre_bound T₀ ⟨hT₀, le_rfl⟩
    have hexp_A : A * Real.exp (-2 * α * T₀) ≤ A := by
      have hexp1 : Real.exp (-2 * α * T₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc A * Real.exp (-2 * α * T₀) ≤ A * 1 := mul_le_mul_of_nonneg_left hexp1 hA
        _ = A := mul_one A
    have hcoeff : V T₀ + (A * Real.exp (-2 * α * T₀)) / (2 * α - lam) ≤
        B₀ + A / (2 * α - lam) :=
      add_le_add hVT₀ (div_le_div_of_nonneg_right hexp_A hden.le)
    have hexp_t : Real.exp (-lam * (t - T₀)) = Real.exp (lam * T₀) * Real.exp (-lam * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc V t ≤ (V T₀ + (A * Real.exp (-2 * α * T₀)) / (2 * α - lam)) *
          Real.exp (-lam * (t - T₀)) := htail_res
      _ ≤ (B₀ + A / (2 * α - lam)) * (Real.exp (lam * T₀) * Real.exp (-lam * t)) := by
          rw [hexp_t]
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = ((B₀ + A / (2 * α - lam)) * Real.exp (lam * T₀)) * Real.exp (-lam * t) := by ring

/-- **Vector-norm corollary of tail quadratic ISS exponential decay**: if `m₁ ‖y t‖ ^ 2 ≤ V t`
(`0 < m₁`) and `V` satisfies the hypotheses of `iss_quadratic_exp_decay_tail`, then `‖y t‖` decays
exponentially on `[0, ∞)`. -/
theorem iss_norm_sq_exp_decay_tail {E : Type*} [SeminormedAddCommGroup E]
    {y : ℝ → E} {V V' : ℝ → ℝ} {T₀ c_0 d_0 μ A α m₁ : ℝ}
    (hT₀ : 0 ≤ T₀) (hd₀ : 0 ≤ d_0)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hα : 0 < α) (hm₁ : 0 < m₁)
    (hV : ContinuousOn V (Ici 0))
    (hlow : ∀ t ∈ Ici 0, m₁ * ‖y t‖ ^ 2 ≤ V t)
    (hVd : ∀ t ∈ Ici 0, HasDerivWithinAt V (V' t) (Ici 0) t)
    (hpre : ∀ t ∈ Ico 0 T₀, V' t ≤ c_0 * V t + d_0)
    (htail : ∀ t ∈ Ici T₀, V' t ≤ -μ * V t + A * Real.exp (-2 * α * t)) :
    ∃ K > 0, ∃ β > 0, ∀ t ∈ Ici (0 : ℝ), ‖y t‖ ≤ K * Real.exp (-β * t) := by
  have hV_nonneg : ∀ t ∈ Ici 0, 0 ≤ V t := fun t ht ↦
    (mul_nonneg hm₁.le (sq_nonneg _)).trans (hlow t ht)
  let lam := min (μ / 2) α
  let c₁ := max c_0 1
  let B₀ := (V 0 + d_0 / c₁) * Real.exp (c₁ * T₀)
  let C_V := (B₀ + A / (2 * α - lam)) * Real.exp (lam * T₀)
  have hlam_pos : 0 < lam := lt_min (half_pos hμ) hα
  have hden : 0 < 2 * α - lam := by
    have : lam ≤ α := min_le_right _ _
    linarith
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_right c_0 1)
  have hB₀_nonneg : 0 ≤ B₀ := by
    dsimp only [B₀]; positivity [hV_nonneg 0 (le_refl 0)]
  have hCV_nonneg : 0 ≤ C_V := by
    dsimp only [C_V]; positivity
  have hdecay := iss_quadratic_exp_decay_tail hT₀ hd₀ hμ hA hα hV hV_nonneg hVd hpre htail
  refine ⟨Real.sqrt (C_V / m₁) + 1, by positivity, lam / 2, half_pos hlam_pos, fun t ht ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  have hVt := hdecay t ht
  have h1 : m₁ * ‖y t‖ ^ 2 ≤ C_V * Real.exp (-lam * t) := (hlow t ht).trans hVt
  have h2 : ‖y t‖ ^ 2 ≤ (C_V / m₁) * Real.exp (-lam * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]; linarith
  have hsq_exp : (Real.exp (-(lam / 2) * t)) ^ 2 = Real.exp (-lam * t) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
  have hK_le : C_V / m₁ ≤ (Real.sqrt (C_V / m₁) + 1) ^ 2 := by
    calc C_V / m₁ = (Real.sqrt (C_V / m₁)) ^ 2 := (Real.sq_sqrt (div_nonneg hCV_nonneg hm₁.le)).symm
      _ ≤ (Real.sqrt (C_V / m₁) + 1) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  calc ‖y t‖ ^ 2 ≤ (C_V / m₁) * Real.exp (-lam * t) := h2
    _ ≤ (Real.sqrt (C_V / m₁) + 1) ^ 2 * (Real.exp (-(lam / 2) * t)) ^ 2 := by
        rw [hsq_exp]; exact mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le
    _ = ((Real.sqrt (C_V / m₁) + 1) * Real.exp (-(lam / 2) * t)) ^ 2 := by ring

end ISSExponentialDecay

end Papers.arxiv_2111_08471
