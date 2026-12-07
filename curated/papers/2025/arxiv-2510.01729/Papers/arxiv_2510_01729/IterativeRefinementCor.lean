module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Ta Duy Nguyen, Adrian Vladu,
   "Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares", arXiv:2510.01729
   (v1), https://arxiv.org/abs/2510.01729. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.IterativeRefinement
public import Papers.arxiv_2510_01729.Defs

/-!
# Appendix G Iterative Refinement Bridges, $\eta = 1/(4p)$ Disproof, and Repaired Corollary

Formalization of Appendix G (`omitted-proofs.tex:839-938`) of Ene–Nguyen–Vladu
(`arXiv:2510.01729v1`) under standard Lean axioms:

- **Bridges**: `convex_affineSubspace`, `appendixG_general_iter_refinement`
  (`omitted-proofs.tex:847-866`), `appendixG_lp_div_sandwich` (`omitted-proofs.tex:896-900`), and
  `appendixG_lp_model_sandwich` (`η = 1 / (16 * p)`).
- **Disproof of `η = 1 / (4 * p)` (`omitted-proofs.tex:905, 933`)**: concrete counterexample
  (`cor_iter_refinement_eta_quarter_counterexample`: `3/2 > 1` at `p = 2, f = ![1], Δf = ![1]`),
  universal disproof under all standing hypotheses
  (`not_lpBregman_model_sandwich_eta_quarter`), and nondegenerate standing witness
  (`appendix_g_eta_quarter_standing_nonvacuous`).
- **Repaired Corollary (`η = 1 / (16 * p)`)**: `appendix_g_lp_iterative_refinement_step`,
  `appendix_g_lp_iterative_refinement_cor`, and concrete `Fin 2` witness
  (`appendix_g_fin_two_witness`).
- **Source notes**: `omitted-proofs.tex:905, 933` claims `(1/η) h_f(η Δf)` lower-bounds the
  $\ell_p$ Bregman gap for `η = 1/(4p)`, refuted in `cor_iter_refinement_eta_quarter_counterexample`
  and `not_lpBregman_model_sandwich_eta_quarter`, and repaired at `η = 1/(16p)` in
  `appendix_g_lp_iterative_refinement_cor`. Minor source typos normalized:
  `omitted-proofs.tex:850` (`η > 0`), `858` (`x + δ^♯`), `881` (`x^* - x`), and `931`
  (`- ⟨p f^{p-1}, Δf⟩`).
-/

public section

namespace Papers.arxiv_2510_01729

open Finset Real Set
open scoped BigOperators InnerProductSpace Matrix

private lemma inner_toLp_left {n : ℕ} (u : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 u, v⟫_ℝ = u ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma dotProduct_vecSignedPow_eq_lpPowerGrad {n : ℕ} (p : ℝ) (x δ : Fin n → ℝ) :
    (p • vecSignedPow p x) ⬝ᵥ δ = ∑ i : Fin n, Optimization.lpPowerGrad p x i * δ i :=
  Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, vecSignedPow_apply, Optimization.lpPowerGrad_apply,
      mul_assoc]

private lemma lpPowerGrad_dotProduct {n : ℕ} (p : ℝ) (x δ : Fin n → ℝ) :
    Optimization.lpPowerGrad p x ⬝ᵥ δ = (p • vecSignedPow p x) ⬝ᵥ δ :=
  (dotProduct_vecSignedPow_eq_lpPowerGrad p x δ).symm

private lemma lpPowerSum_eq_lpNormVec {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ) :
    Optimization.lpPowerSum p x = lpNormVec p x ^ p := by
  rw [Optimization.lpPowerSum_def, lpNormVec_rpow_eq_sum hp]

variable {m n : ℕ}

/-- Convexity of `{f : EuclideanSpace ℝ (Fin n) | Bᵀ *ᵥ f.ofLp = d}`. -/
theorem convex_affineSubspace (B : Matrix (Fin n) (Fin m) ℝ) (d : Fin m → ℝ) :
    Convex ℝ {f : EuclideanSpace ℝ (Fin n) | Bᵀ *ᵥ f.ofLp = d} := by
  intro f₁ hf₁ f₂ hf₂ a b _ _ hab
  simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul] at hf₁ hf₂ ⊢
  rw [hf₁, hf₂, ← add_smul, hab, one_smul]

/-- Bridge of `Optimization.iterRefinementStep_le` and `Optimization.iterRefinement_seq_eps_le`
(`omitted-proofs.tex:847-866`) to `Fin n → ℝ` with `dotProduct`. -/
theorem appendixG_general_iter_refinement {D : Set (Fin n → ℝ)} (hD : Convex ℝ D)
    {f : (Fin n → ℝ) → ℝ} {grad : (Fin n → ℝ) → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {xStar : Fin n → ℝ} (hxStar : xStar ∈ D)
    {η κ ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hηκ : η ≤ κ) (hε : 0 < ε)
    (hsand : ∀ x ∈ D, ∀ δ, x + δ ∈ D →
      η⁻¹ * h x (η • δ) ≤ f (x + δ) - f x - grad x ⬝ᵥ δ ∧
      f (x + δ) - f x - grad x ⬝ᵥ δ ≤ h x δ)
    {xSeq : ℕ → Fin n → ℝ} (hxSeq : ∀ t : ℕ, xSeq t ∈ D)
    (hsolve : ∀ t : ℕ, ∀ δ, xSeq t + δ ∈ D →
      grad (xSeq t) ⬝ᵥ (xSeq (t + 1) - xSeq t) + h (xSeq t) (xSeq (t + 1) - xSeq t) ≤
        κ⁻¹ * (grad (xSeq t) ⬝ᵥ δ + h (xSeq t) δ))
    {T : ℕ}
    (hT : Nat.ceil ((κ / η) * Real.log (max 1 ((f (xSeq 0) - f xStar) / ε))) ≤ T) :
    (∀ t : ℕ, f (xSeq (t + 1)) - f xStar ≤ (1 - η / κ) * (f (xSeq t) - f xStar)) ∧
      f (xSeq T) - f xStar ≤ ε := by
  let D' : Set (EuclideanSpace ℝ (Fin n)) := {z | z.ofLp ∈ D}
  have hD' : Convex ℝ D' := fun _ hz₁ _ hz₂ _ _ ha hb hab ↦ hD hz₁ hz₂ ha hb hab
  have hsand' : ∀ x ∈ D', ∀ δ : EuclideanSpace ℝ (Fin n), x + δ ∈ D' →
      η⁻¹ * h x.ofLp (η • δ.ofLp) ≤
        f (x + δ).ofLp - f x.ofLp - ⟪WithLp.toLp 2 (grad x.ofLp), δ⟫_ℝ ∧
      f (x + δ).ofLp - f x.ofLp - ⟪WithLp.toLp 2 (grad x.ofLp), δ⟫_ℝ ≤ h x.ofLp δ.ofLp :=
    fun x hx δ hδ ↦ by
      simpa only [inner_toLp_left, WithLp.ofLp_add, WithLp.ofLp_smul] using
        hsand x.ofLp hx δ.ofLp hδ
  have hsolve' : ∀ t : ℕ, ∀ δ : EuclideanSpace ℝ (Fin n), WithLp.toLp 2 (xSeq t) + δ ∈ D' →
      ⟪WithLp.toLp 2 (grad (xSeq t)),
          WithLp.toLp 2 (xSeq (t + 1)) - WithLp.toLp 2 (xSeq t)⟫_ℝ +
        h (xSeq t) (WithLp.toLp 2 (xSeq (t + 1)) - WithLp.toLp 2 (xSeq t)).ofLp ≤
      κ⁻¹ * (⟪WithLp.toLp 2 (grad (xSeq t)), δ⟫_ℝ + h (xSeq t) δ.ofLp) := fun t δ hδ ↦ by
    simpa only [inner_toLp_left, WithLp.ofLp_sub] using hsolve t δ.ofLp hδ
  refine ⟨fun t ↦ ?_, Optimization.iterRefinement_seq_eps_le hD' (f := fun z ↦ f z.ofLp)
    (grad := fun z ↦ WithLp.toLp 2 (grad z.ofLp)) (h := fun u v ↦ h u.ofLp v.ofLp)
    (xStar := WithLp.toLp 2 xStar) hxStar hη hη1 hηκ hε hsand'
    (xSeq := fun t ↦ WithLp.toLp 2 (xSeq t)) hxSeq hsolve' hT⟩
  simpa only [add_sub_cancel] using Optimization.iterRefinementStep_le hD'
    (f := fun z ↦ f z.ofLp) (grad := fun z ↦ WithLp.toLp 2 (grad z.ofLp))
    (h := fun u v ↦ h u.ofLp v.ofLp) (hx := hxSeq t) (hxStar := hxStar) hη hη1
    (lt_of_lt_of_le hη hηκ) (hsand' _ (hxSeq t))
    (by change (WithLp.toLp 2 (xSeq t) + (WithLp.toLp 2 (xSeq (t + 1)) -
      WithLp.toLp 2 (xSeq t))).ofLp ∈ D; rw [add_sub_cancel]; exact hxSeq (t + 1)) (hsolve' t)

/-- Bridge of `Optimization.lpBregmanSandwich_scalar` and `Optimization.lpBregmanSandwich`
(`omitted-proofs.tex:896-900`). -/
theorem appendixG_lp_div_sandwich {p : ℝ} (hp : 2 ≤ p) (x δ : Fin n → ℝ) :
    (∀ i : Fin n,
      (p / 8) * |x i| ^ (p - 2) * δ i ^ 2 + (1 / 2 ^ (p + 1)) * |δ i| ^ p ≤
        |x i + δ i| ^ p - |x i| ^ p - p * |x i| ^ (p - 2) * x i * δ i ∧
      |x i + δ i| ^ p - |x i| ^ p - p * |x i| ^ (p - 2) * x i * δ i ≤
        2 * p ^ 2 * |x i| ^ (p - 2) * δ i ^ 2 + p ^ p * |δ i| ^ p) ∧
    (p / 8) * Optimization.lpWeightedQuad p x δ + (1 / 2 ^ (p + 1)) * lpNormVec p δ ^ p ≤
      lpNormVec p (x + δ) ^ p - lpNormVec p x ^ p - (p • vecSignedPow p x) ⬝ᵥ δ ∧
    lpNormVec p (x + δ) ^ p - lpNormVec p x ^ p - (p • vecSignedPow p x) ⬝ᵥ δ ≤
      2 * p ^ 2 * Optimization.lpWeightedQuad p x δ + p ^ p * lpNormVec p δ ^ p := by
  have hp0 : 0 < p := by linarith
  have hsand := Optimization.lpBregmanSandwich hp x δ
  simp only [lpPowerSum_eq_lpNormVec hp0, ← dotProduct_vecSignedPow_eq_lpPowerGrad] at hsand
  exact ⟨fun i ↦ Optimization.lpBregmanSandwich_scalar hp (x i) (δ i), hsand⟩

/-- Bridge of `Optimization.lpBregman_model_sandwich` (`η = 1 / (16 * p)`). -/
theorem appendixG_lp_model_sandwich {p : ℝ} (hp : 2 ≤ p) (x δ : Fin n → ℝ) :
    let η : ℝ := 1 / (16 * p)
    let h : (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
      fun u v ↦ 2 * p ^ 2 * Optimization.lpWeightedQuad p u v + p ^ p * lpNormVec p v ^ p
    η⁻¹ * h x (η • δ) ≤
      lpNormVec p (x + δ) ^ p - lpNormVec p x ^ p - (p • vecSignedPow p x) ⬝ᵥ δ ∧
    lpNormVec p (x + δ) ^ p - lpNormVec p x ^ p - (p • vecSignedPow p x) ⬝ᵥ δ ≤ h x δ := by
  have hp0 : 0 < p := by linarith
  simpa only [lpPowerSum_eq_lpNormVec hp0, ← dotProduct_vecSignedPow_eq_lpPowerGrad] using
    Optimization.lpBregman_model_sandwich hp x δ

/-- **Disproof of `η = 1 / (4 * p)`** (`omitted-proofs.tex:905, 933`): at `n = 1, p = 2, f = ![1],
Δf = ![1], η = 1 / (4 * p)`, `η⁻¹ * h f (η • Δf) = 3 / 2 > 1`. -/
theorem cor_iter_refinement_eta_quarter_counterexample :
    let p : ℝ := 2
    let f : Fin 1 → ℝ := ![1]
    let Δf : Fin 1 → ℝ := ![1]
    let η : ℝ := 1 / (4 * p)
    let h : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun u v ↦ 2 * p ^ 2 * Optimization.lpWeightedQuad p u v + p ^ p * Optimization.lpPowerSum p v
    η⁻¹ * h f (η • Δf) = 3 / 2 ∧
      Optimization.lpPowerSum p (f + Δf) - Optimization.lpPowerSum p f -
        ∑ i : Fin 1, Optimization.lpPowerGrad p f i * Δf i = 1 ∧
      Optimization.lpPowerSum p (f + Δf) - Optimization.lpPowerSum p f -
        ∑ i : Fin 1, Optimization.lpPowerGrad p f i * Δf i < η⁻¹ * h f (η • Δf) := by
  intro p f Δf η h
  have h1 : η⁻¹ * h f (η • Δf) = 3 / 2 := by
    simp only [h, η, p, Optimization.lpWeightedQuad_def, Optimization.lpPowerSum_def, f, Δf]
    norm_num
  have h2 : Optimization.lpPowerSum p (f + Δf) - Optimization.lpPowerSum p f -
      ∑ i : Fin 1, Optimization.lpPowerGrad p f i * Δf i = 1 := by
    simp only [p, Optimization.lpPowerSum_def, Optimization.lpPowerGrad_apply, f, Δf]; norm_num
  exact ⟨h1, h2, by linarith⟩

/-- **Universal disproof of `omitted-proofs.tex:905, 933`** under all standing assumptions
(`2 ≤ p`, `Bᵀ *ᵥ f = d`, `Bᵀ *ᵥ Δf = 0`). -/
theorem not_lpBregman_model_sandwich_eta_quarter :
    ¬ ∀ (n m : ℕ) (p : ℝ), 2 ≤ p →
      ∀ (B : Matrix (Fin n) (Fin m) ℝ) (d : Fin m → ℝ) (f Δf : Fin n → ℝ),
        Bᵀ *ᵥ f = d → Bᵀ *ᵥ Δf = 0 →
        let η : ℝ := 1 / (4 * p)
        let h : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun u v ↦
          2 * p ^ 2 * Optimization.lpWeightedQuad p u v + p ^ p * Optimization.lpPowerSum p v
        η⁻¹ * h f (η • Δf) ≤
          Optimization.lpPowerSum p (f + Δf) - Optimization.lpPowerSum p f -
            ∑ i : Fin n, Optimization.lpPowerGrad p f i * Δf i := by
  intro hfor
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let f : Fin 2 → ℝ := ![1, 1]
  have hbad := hfor 2 1 2 le_rfl B ![0] f f
    (by ext i; fin_cases i; simp [B, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by ext i; fin_cases i; simp [B, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  dsimp only at hbad
  have hlhs : (1 / (4 * (2 : ℝ)))⁻¹ *
      (2 * (2 : ℝ) ^ 2 * Optimization.lpWeightedQuad 2 f ((1 / (4 * (2 : ℝ))) • f) +
        (2 : ℝ) ^ (2 : ℝ) * Optimization.lpPowerSum 2 ((1 / (4 * (2 : ℝ))) • f)) = 3 := by
    simp only [Optimization.lpWeightedQuad_def, Optimization.lpPowerSum_def, Fin.sum_univ_two, f]
    norm_num
  have hrhs : Optimization.lpPowerSum 2 (f + f) - Optimization.lpPowerSum 2 f -
      ∑ i : Fin 2, Optimization.lpPowerGrad 2 f i * f i = 2 := by
    simp only [Optimization.lpPowerSum_def, Optimization.lpPowerGrad_apply, Fin.sum_univ_two,
      Pi.add_apply, f]; norm_num
  linarith

/-- Non-vacuity witness for the standing assumptions of
`not_lpBregman_model_sandwich_eta_quarter`. -/
theorem appendix_g_eta_quarter_standing_nonvacuous :
    ∃ (n m : ℕ) (p : ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (d : Fin m → ℝ) (f Δf : Fin n → ℝ),
      2 ≤ p ∧ B ≠ 0 ∧ Bᵀ *ᵥ f = d ∧ Bᵀ *ᵥ Δf = 0 ∧ f ≠ 0 ∧ Δf ≠ 0 := by
  refine ⟨2, 1, 2, Matrix.of ![![1], ![-1]], ![0], ![1, 1], ![1, 1], le_rfl,
    fun h0 ↦ by have := congrFun (congrFun h0 0) 0; norm_num at this,
    by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    fun h0 ↦ by have := congrFun h0 0; norm_num at this,
    fun h0 ↦ by have := congrFun h0 0; norm_num at this⟩

/-- **Repaired single-step iterative refinement bound** (`omitted-proofs.tex:909-925`) with
`η = 1 / (16 * p)` on `{f : EuclideanSpace ℝ (Fin n) | Bᵀ *ᵥ f.ofLp = d}`. -/
theorem appendix_g_lp_iterative_refinement_step {B : Matrix (Fin n) (Fin m) ℝ} {d : Fin m → ℝ}
    {p : ℝ} (hp : 2 ≤ p) {f fStar δSharp : EuclideanSpace ℝ (Fin n)}
    (hf : Bᵀ *ᵥ f.ofLp = d) (hfStar : Bᵀ *ᵥ fStar.ofLp = d) {κ : ℝ} (hκ : 0 < κ)
    (hstep : Bᵀ *ᵥ δSharp.ofLp = 0)
    (hsolve : ∀ Δ : Fin n → ℝ, Bᵀ *ᵥ Δ = 0 →
      (p • vecSignedPow p f.ofLp) ⬝ᵥ δSharp.ofLp +
        (2 * p ^ 2 * Optimization.lpWeightedQuad p f.ofLp δSharp.ofLp +
          p ^ p * lpNormVec p δSharp.ofLp ^ p) ≤
      κ⁻¹ * ((p • vecSignedPow p f.ofLp) ⬝ᵥ Δ +
        (2 * p ^ 2 * Optimization.lpWeightedQuad p f.ofLp Δ + p ^ p * lpNormVec p Δ ^ p))) :
    lpNormVec p (f + δSharp).ofLp ^ p - lpNormVec p fStar.ofLp ^ p ≤
      (1 - (1 / (16 * p)) / κ) * (lpNormVec p f.ofLp ^ p - lpNormVec p fStar.ofLp ^ p) := by
  have hp0 : 0 < p := by linarith
  have hmem : f + δSharp ∈ {z : EuclideanSpace ℝ (Fin n) | Bᵀ *ᵥ z.ofLp = d} := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Matrix.mulVec_add, hf, hstep, add_zero]
  have hres := Optimization.lpPowerSum_iterRefinementStep_le (convex_affineSubspace B d) hp
    (x := f) (xStar := fStar) (δSharp := δSharp) hf hfStar hκ hmem fun δ hδ ↦ by
      simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Matrix.mulVec_add, hf] at hδ
      simpa only [inner_toLp_left, lpPowerGrad_dotProduct,
        lpPowerSum_eq_lpNormVec hp0] using hsolve δ.ofLp (add_eq_left.mp hδ)
  simpa only [lpPowerSum_eq_lpNormVec hp0] using hres

/-- **Repaired Appendix G Corollary (`omitted-proofs.tex:909-925`)**: with `η = 1 / (16 * p)`
on `{f : EuclideanSpace ℝ (Fin n) | Bᵀ *ᵥ f.ofLp = d}`, after
`T ≥ ⌈16 * κ * p * log (max 1 ((‖f₀‖_p^p - ‖f*‖_p^p) / ε))⌉` oracle steps with
`1 / (16 * p) ≤ κ`, `‖f_T‖_p^p ≤ ‖f*‖_p^p + ε`. -/
theorem appendix_g_lp_iterative_refinement_cor {B : Matrix (Fin n) (Fin m) ℝ} {d : Fin m → ℝ}
    {p κ ε : ℝ} (hp : 2 ≤ p) (hκ : 1 / (16 * p) ≤ κ) (hε : 0 < ε)
    {fStar : EuclideanSpace ℝ (Fin n)} (hfStar : Bᵀ *ᵥ fStar.ofLp = d)
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hfSeq0 : Bᵀ *ᵥ (fSeq 0).ofLp = d)
    (hstep : ∀ t : ℕ, Bᵀ *ᵥ (fSeq (t + 1) - fSeq t).ofLp = 0)
    (hsolve : ∀ t : ℕ, ∀ Δ : Fin n → ℝ, Bᵀ *ᵥ Δ = 0 →
      (p • vecSignedPow p (fSeq t).ofLp) ⬝ᵥ (fSeq (t + 1) - fSeq t).ofLp +
        (2 * p ^ 2 * Optimization.lpWeightedQuad p (fSeq t).ofLp (fSeq (t + 1) - fSeq t).ofLp +
          p ^ p * lpNormVec p (fSeq (t + 1) - fSeq t).ofLp ^ p) ≤
      κ⁻¹ * ((p • vecSignedPow p (fSeq t).ofLp) ⬝ᵥ Δ +
        (2 * p ^ 2 * Optimization.lpWeightedQuad p (fSeq t).ofLp Δ +
          p ^ p * lpNormVec p Δ ^ p)))
    {T : ℕ}
    (hT : Nat.ceil ((16 * κ * p) *
      Real.log (max 1 ((lpNormVec p (fSeq 0).ofLp ^ p - lpNormVec p fStar.ofLp ^ p) / ε))) ≤ T) :
    lpNormVec p (fSeq T).ofLp ^ p ≤ lpNormVec p fStar.ofLp ^ p + ε := by
  have hp0 : 0 < p := by linarith
  let η : ℝ := 1 / (16 * p)
  have hD : Convex ℝ {z : Fin n → ℝ | Bᵀ *ᵥ z = d} := fun x hx y hy a b _ _ hab ↦ by
    simp only [Set.mem_ofPred_eq, Matrix.mulVec_add, Matrix.mulVec_smul] at hx hy ⊢
    rw [hx, hy, ← add_smul, hab, one_smul]
  have hfSeq : ∀ t : ℕ, (fSeq t).ofLp ∈ {z : Fin n → ℝ | Bᵀ *ᵥ z = d} := fun t ↦ by
    induction t with
    | zero => exact hfSeq0
    | succ k ih =>
        rw [Set.mem_ofPred_eq] at ih ⊢
        rw [show (fSeq (k + 1)).ofLp = (fSeq k).ofLp + (fSeq (k + 1) - fSeq k).ofLp by simp,
          Matrix.mulVec_add, ih, hstep k, add_zero]
  have hT' : Nat.ceil ((κ / η) * Real.log (max 1
      ((lpNormVec p (fSeq 0).ofLp ^ p - lpNormVec p fStar.ofLp ^ p) / ε))) ≤ T := by
    rwa [show κ / η = 16 * κ * p by dsimp only [η]; rw [one_div, div_inv_eq_mul]; ring]
  have hres := (appendixG_general_iter_refinement hD
    (f := fun z ↦ lpNormVec p z ^ p) (grad := fun z ↦ p • vecSignedPow p z)
    (h := fun u v ↦ 2 * p ^ 2 * Optimization.lpWeightedQuad p u v + p ^ p * lpNormVec p v ^ p)
    hfStar (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) hκ hε
    (fun x _ δ _ ↦ appendixG_lp_model_sandwich hp x δ) hfSeq
    (fun t δ hδ ↦ by
      have hft : Bᵀ *ᵥ (fSeq t).ofLp = d := hfSeq t
      simp only [Set.mem_ofPred_eq, Matrix.mulVec_add, hft] at hδ
      simpa only [WithLp.ofLp_sub] using hsolve t δ (add_eq_left.mp hδ)) hT').2
  linarith

/-- Concrete `Fin 2` non-vacuity witness for Appendix G
(`appendix_g_lp_iterative_refinement_cor`). -/
theorem appendix_g_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let d : Fin 1 → ℝ := ![2]
    let fStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let fSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![1 + (11 / 12 : ℝ) ^ t, 1 - (11 / 12 : ℝ) ^ t]
    Bᵀ *ᵥ fStar.ofLp = d ∧ Bᵀ *ᵥ (fSeq 0).ofLp = d ∧
      lpNormVec 2 (fSeq 32).ofLp ^ 2 ≤ lpNormVec 2 fStar.ofLp ^ 2 + 1 := by
  intro B d fStar fSeq
  have hfStar : Bᵀ *ᵥ fStar.ofLp = d := by
    ext i; fin_cases i; simp [B, d, fStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hfSeq0 : Bᵀ *ᵥ (fSeq 0).ofLp = d := by
    ext i; fin_cases i; simp [B, d, fSeq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hstep : ∀ t : ℕ, Bᵀ *ᵥ (fSeq (t + 1) - fSeq t).ofLp = 0 := fun t ↦ by
    ext i; fin_cases i; simp [B, fSeq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsolve : ∀ t : ℕ, ∀ Δ : Fin 2 → ℝ, Bᵀ *ᵥ Δ = 0 →
      ((2 : ℝ) • vecSignedPow 2 (fSeq t).ofLp) ⬝ᵥ (fSeq (t + 1) - fSeq t).ofLp +
        (2 * (2 : ℝ) ^ 2 *
            Optimization.lpWeightedQuad 2 (fSeq t).ofLp (fSeq (t + 1) - fSeq t).ofLp +
          (2 : ℝ) ^ (2 : ℝ) * lpNormVec 2 (fSeq (t + 1) - fSeq t).ofLp ^ (2 : ℝ)) ≤
      (1 : ℝ)⁻¹ * (((2 : ℝ) • vecSignedPow 2 (fSeq t).ofLp) ⬝ᵥ Δ +
        (2 * (2 : ℝ) ^ 2 * Optimization.lpWeightedQuad 2 (fSeq t).ofLp Δ +
          (2 : ℝ) ^ (2 : ℝ) * lpNormVec 2 Δ ^ (2 : ℝ))) := by
    intro t Δ hΔ
    have hΔ1 : Δ 1 = -Δ 0 := eq_neg_of_add_eq_zero_right (by
      simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hΔ 0)
    have hq : ∀ u v : Fin 2 → ℝ, Optimization.lpWeightedQuad 2 u v = v 0 ^ 2 + v 1 ^ 2 :=
      fun _ _ ↦ by simp [Optimization.lpWeightedQuad_def, Fin.sum_univ_two]
    have hn : ∀ v : Fin 2 → ℝ, lpNormVec 2 v ^ (2 : ℝ) = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
      rw [lpNormVec_rpow_eq_sum (by norm_num), Fin.sum_univ_two]; simp
    have hlhs : ((2 : ℝ) • vecSignedPow 2 (fSeq t).ofLp) ⬝ᵥ (fSeq (t + 1) - fSeq t).ofLp +
        (2 * (2 : ℝ) ^ 2 *
            Optimization.lpWeightedQuad 2 (fSeq t).ofLp (fSeq (t + 1) - fSeq t).ofLp +
          (2 : ℝ) ^ (2 : ℝ) * lpNormVec 2 (fSeq (t + 1) - fSeq t).ofLp ^ (2 : ℝ)) =
        -(1 / 6 : ℝ) * ((11 / 12 : ℝ) ^ t) ^ 2 := by
      rw [hq, hn, dotProduct, Fin.sum_univ_two]; simp [vecSignedPow_apply, fSeq]; ring
    have hrhs : (1 : ℝ)⁻¹ * (((2 : ℝ) • vecSignedPow 2 (fSeq t).ofLp) ⬝ᵥ Δ +
        (2 * (2 : ℝ) ^ 2 * Optimization.lpWeightedQuad 2 (fSeq t).ofLp Δ +
          (2 : ℝ) ^ (2 : ℝ) * lpNormVec 2 Δ ^ (2 : ℝ))) =
        -(1 / 6 : ℝ) * ((11 / 12 : ℝ) ^ t) ^ 2 + 24 * (Δ 0 + (11 / 12 : ℝ) ^ t / 12) ^ 2 := by
      rw [hq, hn, dotProduct, Fin.sum_univ_two, hΔ1]; simp [vecSignedPow_apply, fSeq]; ring
    rw [hlhs, hrhs]; nlinarith [sq_nonneg (Δ 0 + (11 / 12 : ℝ) ^ t / 12)]
  have hT : Nat.ceil ((16 * (1 : ℝ) * 2) * Real.log (max 1
      ((lpNormVec 2 (fSeq 0).ofLp ^ (2 : ℝ) - lpNormVec 2 fStar.ofLp ^ (2 : ℝ)) / 1))) ≤ 32 := by
    have h0 : lpNormVec 2 (fSeq 0).ofLp ^ (2 : ℝ) = 4 := by
      rw [lpNormVec_rpow_eq_sum (by norm_num), Fin.sum_univ_two]; simp [fSeq]; norm_num
    have hs : lpNormVec 2 fStar.ofLp ^ (2 : ℝ) = 2 := by
      rw [lpNormVec_rpow_eq_sum (by norm_num), Fin.sum_univ_two]; simp [fStar]; norm_num
    have hlog2 : Real.log 2 ≤ 1 :=
      Real.log_le_iff_le_exp (by norm_num) |>.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rw [h0, hs, show max (1 : ℝ) ((4 - 2) / 1) = 2 by norm_num]
    exact Nat.ceil_le.mpr (by norm_num; linarith)
  have hcor := appendix_g_lp_iterative_refinement_cor (B := B) (d := d) (p := 2) (κ := 1) (ε := 1)
    le_rfl (by norm_num) one_pos hfStar hfSeq0 hstep hsolve hT
  exact ⟨hfStar, hfSeq0, by simpa only [Real.rpow_two] using hcor⟩

end Papers.arxiv_2510_01729
