module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14378.FilterDefs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Centralized `𝕋_k`-Proper Fusion Filtering Algorithm (Theorem 1 & Appendix A)

This module formalizes Theorem 1 (`teo centralized filter`, `template.tex:647-768`) and its
complete Appendix A proof (`Append1`, `template.tex:1144-1205`) of `arXiv:2410.14378v1`:

- Span equivalences relating `{y_k(1), …, y_k(t)}` and recursive innovations updates.
- Causal orthogonality and exact cross/auto-covariance formulas for `Θ_k(t)`, `Ω_k(t)`,
  `E[u_k(t) ε_k(t)ᴴ]`, `P_k(t | t)`, and `P_k(t + 1 | t)` at both `t = 1` and `t ≥ 2`.
- `theorem1_centralized_filter_upto` and `theorem1_centralized_filter_reduced`: general-`k`
  inductive proof of Theorem 1 under reduced-dimension dynamics and `Π̄_k^{γ⃗}(t) = Π_k(t) Δ_k`.
- `theorem1_T1_proper_filter` and `theorem1_T2_proper_filter`: specialized `𝕋_1`-proper (`k = 1`)
  and `𝕋_2`-proper (`k = 2`) Theorem 1 statements establishing BOTH reduced-dimension optimality
  AND full widely linear (WL) LLMS optimality of `x̂^{𝕋_k}(t | t)` over `{y⃗(1), …, y⃗(t)}`
  together with exact error pseudo-covariance `P^{𝕋_k}(t | t)` and global WL MSE minimization.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Theorem 1 (`teo centralized filter`, `template.tex:647-768`): `theorem1_centralized_filter_upto`,
  `theorem1_centralized_filter_reduced`, `theorem1_T1_proper_filter`, `theorem1_T2_proper_filter`.
- Appendix A (`Append1`, `template.tex:1144-1205`): innovation moment and error-covariance recursion
  lemmas (`errCov_pred_step`, `step_succ_succ_moments`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace Papers.arxiv_2410_14378

namespace TessarinePacketDropoutModel

section SpanAndOrthogonality

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

private lemma isLLMSProj_stackedObsK_one_iff {β : Type*}
    (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    {X Xhat : Ω → β → Tessarine} (hX : IsL2 P X) :
    IsLLMSProj P X (M.obsK k hk 1) Xhat ↔ IsLLMSProj P X (M.stackedObsK k hk 1) Xhat := by
  let A : Matrix (R × Fin k × ι) (Fin 1 × R × Fin k × ι) Tessarine :=
    Matrix.of fun p q ↦ if p = q.2 then 1 else 0
  let B : Matrix (Fin 1 × R × Fin k × ι) (R × Fin k × ι) Tessarine :=
    Matrix.of fun q p ↦ if q.2 = p then 1 else 0
  have hAB : ∀ ω, M.obsK k hk 1 ω = A *ᵥ M.stackedObsK k hk 1 ω := fun ω ↦ by
    funext p
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, stackedObsK_apply, Fin.val_zero, zero_add, A, Matrix.of_apply]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  have hBA : ∀ ω, M.stackedObsK k hk 1 ω = B *ᵥ M.obsK k hk 1 ω := fun ω ↦ by
    funext ⟨s, p⟩
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    simp only [Matrix.mulVec, dotProduct, stackedObsK_apply, Fin.val_zero, zero_add,
      B, Matrix.of_apply]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  exact ⟨fun h ↦ h.of_equiv_span hX (M.obsK_L2 k hk 1) A B hAB hBA,
    fun h ↦ h.of_equiv_span hX (M.stackedObsK_L2 k hk 1) B A hBA hAB⟩

private lemma isLLMSProj_stackedObsK_succ_iff {β : Type*}
    (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4) (t : ℕ)
    {X Xhat : Ω → β → Tessarine} (hX : IsL2 P X) :
    IsLLMSProj P X (fun ω ↦ Sum.elim (M.stackedObsK k hk t ω) (M.obsK k hk (t + 1) ω)) Xhat ↔
      IsLLMSProj P X (M.stackedObsK k hk (t + 1)) Xhat := by
  let e : ((Fin t × R × Fin k × ι) ⊕ (R × Fin k × ι)) ≃ (Fin (t + 1) × R × Fin k × ι) :=
    { toFun := fun q ↦ match q with
        | Sum.inl (s, p) => (s.castSucc, p)
        | Sum.inr p => (Fin.last t, p)
      invFun := fun ⟨s, p⟩ ↦ Fin.lastCases (Sum.inr p) (fun s' ↦ Sum.inl (s', p)) s
      left_inv := fun q ↦ by
        rcases q with ⟨s, p⟩ | p
        · simp [Fin.lastCases_castSucc]
        · simp [Fin.lastCases_last]
      right_inv := fun ⟨s, p⟩ ↦ by
        refine Fin.lastCases ?_ (fun s' ↦ ?_) s
        · simp [Fin.lastCases_last]
        · simp [Fin.lastCases_castSucc] }
  let A : Matrix ((Fin t × R × Fin k × ι) ⊕ (R × Fin k × ι))
      (Fin (t + 1) × R × Fin k × ι) Tessarine :=
    Matrix.of fun q r ↦ if e q = r then 1 else 0
  let B : Matrix (Fin (t + 1) × R × Fin k × ι)
      ((Fin t × R × Fin k × ι) ⊕ (R × Fin k × ι)) Tessarine :=
    Matrix.of fun r q ↦ if e q = r then 1 else 0
  have hAB : ∀ ω, Sum.elim (M.stackedObsK k hk t ω) (M.obsK k hk (t + 1) ω) =
      A *ᵥ M.stackedObsK k hk (t + 1) ω := fun ω ↦ by
    funext q
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    rw [Finset.sum_eq_single (e q)]
    · rcases q with ⟨s, p⟩ | p
      · simp [e, stackedObsK_apply]
      · simp [e, stackedObsK_apply]
    · intro r _ hr; simp [Ne.symm hr]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hBA : ∀ ω, M.stackedObsK k hk (t + 1) ω =
      B *ᵥ Sum.elim (M.stackedObsK k hk t ω) (M.obsK k hk (t + 1) ω) := fun ω ↦ by
    funext r
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm r)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      rcases r with ⟨s, p⟩
      refine Fin.lastCases ?_ (fun s' ↦ ?_) s
      · simp [e, stackedObsK_apply, Fin.lastCases_last]
      · simp [e, stackedObsK_apply, Fin.lastCases_castSucc]
    · intro q _ hq
      have hne : e q ≠ r := fun heq ↦ hq (e.injective (by simpa using heq))
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hsumL2 : IsL2 P (fun ω ↦ Sum.elim (M.stackedObsK k hk t ω) (M.obsK k hk (t + 1) ω)) := by
    rintro (q | p)
    · exact M.stackedObsK_L2 k hk t q
    · exact M.obsK_L2 k hk (t + 1) p
  exact ⟨fun h ↦ h.of_equiv_span hX hsumL2 A B hAB hBA,
    fun h ↦ h.of_equiv_span hX (M.stackedObsK_L2 k hk (t + 1)) B A hBA hAB⟩

private lemma obsK_eq_mulVec_stackedObsK_last (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    ∃ G : Matrix (R × Fin k × ι) (Fin (t + 1) × R × Fin k × ι) Tessarine,
      M.obsK k hk (t + 1) = fun ω ↦ G *ᵥ M.stackedObsK k hk (t + 1) ω := by
  let G : Matrix (R × Fin k × ι) (Fin (t + 1) × R × Fin k × ι) Tessarine :=
    Matrix.of fun q p ↦ if p.1 = Fin.last t ∧ p.2 = q then 1 else 0
  refine ⟨G, funext fun ω ↦ funext fun q ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [G, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.last t)]
  · rw [Finset.sum_eq_single q]
    · simp [stackedObsK_apply]
    · intro q' _ hq'; simp [hq']
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  · intro s _ hs
    refine Finset.sum_eq_zero fun q' _ ↦ ?_; simp [hs]
  · intro hs; exact False.elim (hs (Finset.mem_univ _))

private lemma isLLMSProj_obsK_stackedObsK_last (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) :
    IsLLMSProj P (M.obsK k hk (t + 1)) (M.stackedObsK k hk (t + 1)) (M.obsK k hk (t + 1)) := by
  obtain ⟨G, hG⟩ := M.obsK_eq_mulVec_stackedObsK_last k hk t
  rw [hG]
  exact isLLMSProj_of_eq_mulVec G (M.stackedObsK k hk (t + 1))

private lemma pseudoCorr_noiseUK_stackedObsK_of_lt (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) {t m : ℕ} (hm : m < t) :
    pseudoCorr P (M.noiseUK k hk t) (M.stackedObsK k hk m) = 0 := by
  refine Matrix.ext fun ⟨a, i⟩ ⟨s, r, b, j⟩ ↦ ?_
  have hs_lt : s.val + 1 < t := Nat.lt_of_le_of_lt s.isLt hm
  have hyu := M.pseudoCorr_vecY_u_of_lt hs_lt
  have huy : pseudoCorr P (fun ω ↦ augVec (M.u t ω)) (M.vecY (s.val + 1)) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.vecY_L2 (s.val + 1)) (M.u_L2 t).augVec, hyu,
      Matrix.conjTranspose_zero]
  have h1 : M.obsK k hk (s.val + 1) = fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecY (s.val + 1) ω := rfl
  have h2 : M.noiseUK k hk t = fun ω ↦ projBlock k hk ι *ᵥ augVec (M.u t ω) := rfl
  have h0 : pseudoCorr P (M.noiseUK k hk t) (M.obsK k hk (s.val + 1)) = 0 := by
    rw [h1, h2, pseudoCorr_mulVec_left _ (M.u_L2 t).augVec ((M.vecY_L2 (s.val + 1)).mulVec _),
      pseudoCorr_mulVec_right _ (M.u_L2 t).augVec (M.vecY_L2 (s.val + 1)), huy,
      Matrix.zero_mul, Matrix.mul_zero]
  simpa [pseudoCorr_apply, stackedObsK_apply] using congrArg (fun A ↦ A (a, i) (r, b, j)) h0

private lemma pseudoCorr_vecV_stackedObsK_of_lt (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) {t m : ℕ} (hm : m < t) :
    pseudoCorr P (M.vecV t) (M.stackedObsK k hk m) = 0 := by
  refine Matrix.ext fun p ⟨s, r, b, j⟩ ↦ ?_
  have hs_lt : s.val + 1 < t := Nat.lt_of_le_of_lt s.isLt hm
  have hyv := M.pseudoCorr_vecY_vecV_of_lt hs_lt
  have hvy : pseudoCorr P (M.vecV t) (M.vecY (s.val + 1)) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.vecY_L2 (s.val + 1)) (M.vecV_L2 t), hyv,
      Matrix.conjTranspose_zero]
  have h1 : M.obsK k hk (s.val + 1) = fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecY (s.val + 1) ω := rfl
  have h0 : pseudoCorr P (M.vecV t) (M.obsK k hk (s.val + 1)) = 0 := by
    rw [h1, pseudoCorr_mulVec_right _ (M.vecV_L2 t) (M.vecY_L2 (s.val + 1)), hvy, Matrix.zero_mul]
  simpa [pseudoCorr_apply, stackedObsK_apply] using congrArg (fun A ↦ A p (r, b, j)) h0

private lemma pseudoCorr_stateK_vecV_of_le (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) {t s : ℕ} (hts : t ≤ s) :
    pseudoCorr P (M.stateK k hk t) (M.vecV s) = 0 := by
  change pseudoCorr P (fun ω ↦ projBlock k hk ι *ᵥ augVec (M.state t ω)) (M.vecV s) = 0
  rw [pseudoCorr_mulVec_left _ (M.state_L2 t).augVec (M.vecV_L2 s),
    M.pseudoCorr_state_vecV_of_le hts, Matrix.mul_zero]

private lemma pseudoCorr_noiseUK_stateK_of_le (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) {t s : ℕ} (hst : s ≤ t) :
    pseudoCorr P (M.noiseUK k hk t) (M.stateK k hk s) = 0 := by
  have hsu := M.pseudoCorr_state_u_of_le hst
  have hus : pseudoCorr P (fun ω ↦ augVec (M.u t ω)) (fun ω ↦ augVec (M.state s ω)) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.state_L2 s).augVec (M.u_L2 t).augVec, hsu,
      Matrix.conjTranspose_zero]
  change pseudoCorr P (fun ω ↦ projBlock k hk ι *ᵥ augVec (M.u t ω))
      (fun ω ↦ projBlock k hk ι *ᵥ augVec (M.state s ω)) = 0
  rw [pseudoCorr_mulVec_left _ (M.u_L2 t).augVec ((M.state_L2 s).augVec.mulVec _),
    pseudoCorr_mulVec_right _ (M.u_L2 t).augVec (M.state_L2 s).augVec, hus,
    Matrix.zero_mul, Matrix.mul_zero]

private lemma matDVecGammaK_eq_matDeltaK_mul (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) (ω : Ω) :
    M.matDVecGammaK k hk t ω = matDeltaK k hk R ι * M.matDVecGamma t ω := by
  change matUpsilonK k hk R ι * _ * (matUpsilon R ι)ᴴ =
    matDeltaK k hk R ι * (matUpsilon R ι * _ * (matUpsilon R ι)ᴴ)
  rw [matUpsilonK_eq_matDeltaK_mul_matUpsilon]
  simp only [Matrix.mul_assoc]

private lemma pseudoCorr_matDVecGammaK_vecV_left (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) {β : Type*} {Y : Ω → β → Tessarine}
    (hY_L2 : IsL2 P Y) (hY_pm : M.IsPastMeasurable t Y) :
    pseudoCorr P (fun ω ↦ M.matDVecGammaK k hk t ω *ᵥ M.vecV t ω) Y =
      M.matBarPiK k hk t * pseudoCorr P (M.vecV t) Y := by
  have hrew : (fun ω ↦ M.matDVecGammaK k hk t ω *ᵥ M.vecV t ω) =
      fun ω ↦ matDeltaK k hk R ι *ᵥ (M.matDVecGamma t ω *ᵥ M.vecV t ω) := by
    funext ω; rw [M.matDVecGammaK_eq_matDeltaK_mul k hk t ω, Matrix.mulVec_mulVec]
  rw [hrew, pseudoCorr_mulVec_left _ (M.matDVecGamma_mulVec_L2 t (M.vecV_L2 t)) hY_L2,
    M.pseudoCorr_matDVecGamma_left t (M.vecV_L2 t) hY_L2 (M.isPastMeasurable_vecV t t) hY_pm,
    ← Matrix.mul_assoc, ← M.matBarPiK_eq_matDeltaK_mul k hk t]

private lemma pseudoCorr_matDVecGammaK_vecV_right (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) {β : Type*} {X : Ω → β → Tessarine}
    (hX_L2 : IsL2 P X) (hX_pm : M.IsPastMeasurable t X) :
    pseudoCorr P X (fun ω ↦ M.matDVecGammaK k hk t ω *ᵥ M.vecV t ω) =
      pseudoCorr P X (M.vecV t) * (M.matBarPiK k hk t)ᴴ := by
  rw [← pseudoCorr_conjTranspose (M.matDVecGammaK_mulVec_L2 k hk t (M.vecV_L2 t)) hX_L2,
    M.pseudoCorr_matDVecGammaK_vecV_left k hk t hX_L2 hX_pm, Matrix.conjTranspose_mul,
    pseudoCorr_conjTranspose (M.vecV_L2 t) hX_L2]

private lemma pseudoCorr_matDeltaDVecGammaK_right (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) {β : Type*}
    {X : Ω → β → Tessarine} {Y : Ω → R × Fin 4 × ι → Tessarine}
    (hX_L2 : IsL2 P X) (hY_L2 : IsL2 P Y)
    (hX_pm : M.IsPastMeasurable t X) (hY_pm : M.IsPastMeasurable t Y) :
    pseudoCorr P X (fun ω ↦ M.matDeltaDVecGammaK k hk t ω *ᵥ Y ω) = 0 := by
  rw [← pseudoCorr_conjTranspose (M.matDeltaDVecGammaK_mulVec_L2 k hk t hY_L2) hX_L2,
    M.pseudoCorr_matDeltaDVecGammaK_left k hk t hY_L2 hX_L2 hY_pm hX_pm,
    Matrix.conjTranspose_zero]

private lemma obsK_one_eq_add (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (ω : Ω) :
    M.obsK k hk 1 ω = matCk k R ι *ᵥ M.stateK k hk 1 ω + M.noiseVK k hk 1 ω := by
  rw [M.obsK_one k hk ω, M.vecZ_eq 1 ω, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    matDeltaK_mul_matC, ← Matrix.mulVec_mulVec]
  rfl

end SpanAndOrthogonality

section StepLemmas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

private lemma pseudoCorr_stateK_innovK_one (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    pseudoCorr P (M.stateK k hk 1) (M.innovK k hk PiK 1) = M.matThetaK k hk PiK 1 := by
  have heps : M.innovK k hk PiK 1 =
      fun ω ↦ matCk k R ι *ᵥ M.stateK k hk 1 ω + M.noiseVK k hk 1 ω :=
    funext (M.obsK_one_eq_add k hk)
  have hxv : pseudoCorr P (M.stateK k hk 1) (M.noiseVK k hk 1) = 0 := by
    change pseudoCorr P (M.stateK k hk 1) (fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecV 1 ω) = 0
    rw [pseudoCorr_mulVec_right _ (M.stateK_L2 k hk 1) (M.vecV_L2 1),
      M.pseudoCorr_stateK_vecV_of_le k hk le_rfl, Matrix.zero_mul]
  rw [heps, pseudoCorr_add_right (M.stateK_L2 k hk 1) ((M.stateK_L2 k hk 1).mulVec _)
      (M.noiseVK_L2 k hk 1),
    pseudoCorr_mulVec_right _ (M.stateK_L2 k hk 1) (M.stateK_L2 k hk 1),
    hxv, add_zero, matCk_conjTranspose, ← M.matDK1_eq_pseudoCorr k hk, matThetaK_one]

private lemma pseudoCorr_innovK_innovK_one (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    pseudoCorr P (M.innovK k hk PiK 1) (M.innovK k hk PiK 1) = M.matOmegaK k hk PiK 1 := by
  have heps : M.innovK k hk PiK 1 =
      fun ω ↦ matCk k R ι *ᵥ M.stateK k hk 1 ω + M.noiseVK k hk 1 ω :=
    funext (M.obsK_one_eq_add k hk)
  have hxv : pseudoCorr P (M.stateK k hk 1) (M.noiseVK k hk 1) = 0 := by
    change pseudoCorr P (M.stateK k hk 1) (fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecV 1 ω) = 0
    rw [pseudoCorr_mulVec_right _ (M.stateK_L2 k hk 1) (M.vecV_L2 1),
      M.pseudoCorr_stateK_vecV_of_le k hk le_rfl, Matrix.zero_mul]
  have hvx : pseudoCorr P (M.noiseVK k hk 1) (M.stateK k hk 1) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.stateK_L2 k hk 1) (M.noiseVK_L2 k hk 1), hxv,
      Matrix.conjTranspose_zero]
  rw [heps,
    pseudoCorr_add_left ((M.stateK_L2 k hk 1).mulVec _) (M.noiseVK_L2 k hk 1)
      (((M.stateK_L2 k hk 1).mulVec _).add (M.noiseVK_L2 k hk 1)),
    pseudoCorr_add_right ((M.stateK_L2 k hk 1).mulVec _) ((M.stateK_L2 k hk 1).mulVec _)
      (M.noiseVK_L2 k hk 1),
    pseudoCorr_add_right (M.noiseVK_L2 k hk 1) ((M.stateK_L2 k hk 1).mulVec _)
      (M.noiseVK_L2 k hk 1),
    pseudoCorr_mulVec_left _ (M.stateK_L2 k hk 1) ((M.stateK_L2 k hk 1).mulVec _),
    pseudoCorr_mulVec_right _ (M.stateK_L2 k hk 1) (M.stateK_L2 k hk 1),
    pseudoCorr_mulVec_left _ (M.stateK_L2 k hk 1) (M.noiseVK_L2 k hk 1),
    pseudoCorr_mulVec_right _ (M.noiseVK_L2 k hk 1) (M.stateK_L2 k hk 1),
    hxv, hvx, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, matCk_conjTranspose,
    ← M.matDK1_eq_pseudoCorr k hk, ← Matrix.mul_assoc, matOmegaK_one]
  rfl

private lemma pseudoCorr_noiseUK_innovK_one (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) :
    pseudoCorr P (M.noiseUK k hk 1) (M.innovK k hk PiK 1) = M.matSK k hk 1 := by
  have heps : M.innovK k hk PiK 1 =
      fun ω ↦ matCk k R ι *ᵥ M.stateK k hk 1 ω + M.noiseVK k hk 1 ω :=
    funext (M.obsK_one_eq_add k hk)
  rw [heps, pseudoCorr_add_right (M.noiseUK_L2 k hk 1) ((M.stateK_L2 k hk 1).mulVec _)
      (M.noiseVK_L2 k hk 1),
    pseudoCorr_mulVec_right _ (M.noiseUK_L2 k hk 1) (M.stateK_L2 k hk 1),
    M.pseudoCorr_noiseUK_stateK_of_le k hk le_rfl, Matrix.zero_mul, zero_add]
  rfl

private lemma step_succ_succ_moments (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (m : ℕ)
    (hPiK : M.matBarPiK k hk (m + 2) = PiK (m + 2) * matDeltaK k hk R ι)
    (hPiKHerm : (PiK (m + 2)).IsHermitian)
    (hpred : IsLLMSProj P (M.stateK k hk (m + 2)) (M.stackedObsK k hk (m + 1))
      (M.hatXKPred k hk PiK (m + 2)))
    (hPpred : pseudoCorr P
      (fun ω ↦ M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω)
      (fun ω ↦ M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) =
      M.matPKPred k hk PiK (m + 2)) :
    IsLLMSProj P (M.obsK k hk (m + 2)) (M.stackedObsK k hk (m + 1))
      (M.hatYKPred k hk PiK (m + 2)) ∧
    pseudoCorr P (M.stateK k hk (m + 2)) (M.innovK k hk PiK (m + 2)) =
      M.matThetaK k hk PiK (m + 2) ∧
    pseudoCorr P (M.innovK k hk PiK (m + 2)) (M.innovK k hk PiK (m + 2)) =
      M.matOmegaK k hk PiK (m + 2) ∧
    pseudoCorr P (M.noiseUK k hk (m + 2)) (M.innovK k hk PiK (m + 2)) =
      M.matSK k hk (m + 2) * PiK (m + 2) := by
  let A : Ω → R × Fin k × ι → Tessarine := fun ω ↦
    M.matDeltaDVecGammaK k hk (m + 2) ω *ᵥ
      (matC R ι *ᵥ augVec (M.state (m + 2) ω) - M.vecY (m + 1) ω)
  let B : Ω → R × Fin k × ι → Tessarine := fun ω ↦
    PiK (m + 2) *ᵥ (matCk k R ι *ᵥ (M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω))
  let C : Ω → R × Fin k × ι → Tessarine := fun ω ↦
    M.matDVecGammaK k hk (m + 2) ω *ᵥ M.vecV (m + 2) ω
  let Xsig : Ω → R × Fin 4 × ι → Tessarine :=
    fun ω ↦ matC R ι *ᵥ augVec (M.state (m + 2) ω) - M.vecY (m + 1) ω
  have hXsig_L2 : IsL2 P Xsig := ((M.state_L2 (m + 2)).augVec.mulVec _).sub (M.vecY_L2 (m + 1))
  have hXsig_pm : M.IsPastMeasurable (m + 2) Xsig :=
    ((M.isPastMeasurable_augState (m + 2) (m + 2)).mulVec _).sub
      (M.isPastMeasurable_vecY (Nat.lt_succ_self (m + 1)))
  have hEp_L2 : IsL2 P (fun ω ↦ M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) :=
    (M.stateK_L2 k hk (m + 2)).sub (M.hatXKPred_L2 k hk PiK (m + 2))
  have hEp_pm : M.IsPastMeasurable (m + 2)
      (fun ω ↦ M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) :=
    ((M.isPastMeasurable_augState (m + 2) (m + 2)).mulVec _).sub
      (M.isPastMeasurable_hatXKPred k hk PiK (m + 2))
  have hA_L2 : IsL2 P A := M.matDeltaDVecGammaK_mulVec_L2 k hk (m + 2) hXsig_L2
  have hB_L2 : IsL2 P B := (hEp_L2.mulVec _).mulVec _
  have hB_pm : M.IsPastMeasurable (m + 2) B := (hEp_pm.mulVec _).mulVec _
  have hC_L2 : IsL2 P C := M.matDVecGammaK_mulVec_L2 k hk (m + 2) (M.vecV_L2 (m + 2))
  have heps_eq : M.innovK k hk PiK (m + 2) = fun ω ↦ (A ω + B ω) + C ω :=
    funext (M.innovK_succ_succ_decomp k hk PiK m hPiK)
  -- Span membership of hatYKPred and pred
  rcases hpred with ⟨⟨Gp, hGp⟩, hpred_orth⟩
  have hYhat_span :
      ∃ Gy, M.hatYKPred k hk PiK (m + 2) = fun ω ↦ Gy *ᵥ M.stackedObsK k hk (m + 1) ω := by
    obtain ⟨Glast, hGlast⟩ := M.obsK_eq_mulVec_stackedObsK_last k hk m
    refine ⟨PiK (m + 2) * matCk k R ι * Gp + (1 - PiK (m + 2)) * Glast, funext fun ω ↦ ?_⟩
    change PiK (m + 2) *ᵥ (matCk k R ι *ᵥ M.hatXKPred k hk PiK (m + 2) ω) +
        (1 - PiK (m + 2)) *ᵥ M.obsK k hk (m + 1) ω = _
    rw [hGp, hGlast, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  -- (1) IsLLMSProj for hatYKPred
  have hYproj : IsLLMSProj P (M.obsK k hk (m + 2)) (M.stackedObsK k hk (m + 1))
      (M.hatYKPred k hk PiK (m + 2)) := by
    refine ⟨hYhat_span, ?_⟩
    have hdiff : (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω) =
        fun ω ↦ (A ω + B ω) + C ω := by
      funext ω
      rw [← M.innovK_succ_succ_eq_sub_hatYKPred k hk PiK m ω]
      exact congrFun heps_eq ω
    have hAY : pseudoCorr P A (M.stackedObsK k hk (m + 1)) = 0 :=
      M.pseudoCorr_matDeltaDVecGammaK_left k hk (m + 2) hXsig_L2 (M.stackedObsK_L2 k hk (m + 1))
        hXsig_pm (M.isPastMeasurable_stackedObsK k hk (Nat.lt_succ_self (m + 1)))
    have hBY : pseudoCorr P B (M.stackedObsK k hk (m + 1)) = 0 := by
      rw [show B = fun ω ↦ (PiK (m + 2) * matCk k R ι) *ᵥ
            (M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) from by
          funext ω; rw [← Matrix.mulVec_mulVec],
        pseudoCorr_mulVec_left _ hEp_L2 (M.stackedObsK_L2 k hk (m + 1)), hpred_orth,
        Matrix.mul_zero]
    have hCY : pseudoCorr P C (M.stackedObsK k hk (m + 1)) = 0 := by
      rw [M.pseudoCorr_matDVecGammaK_vecV_left k hk (m + 2) (M.stackedObsK_L2 k hk (m + 1))
          (M.isPastMeasurable_stackedObsK k hk (Nat.lt_succ_self (m + 1))),
        M.pseudoCorr_vecV_stackedObsK_of_lt k hk (Nat.lt_succ_self (m + 1)), Matrix.mul_zero]
    rw [hdiff, pseudoCorr_add_left (hA_L2.add hB_L2) hC_L2 (M.stackedObsK_L2 k hk (m + 1)),
      pseudoCorr_add_left hA_L2 hB_L2 (M.stackedObsK_L2 k hk (m + 1)), hAY, hBY, hCY,
      add_zero, add_zero]
  -- (2) Θ_k(m + 2) = E[x_k(m + 2) ε_k(m + 2)ᴴ]
  have hTheta : pseudoCorr P (M.stateK k hk (m + 2)) (M.innovK k hk PiK (m + 2)) =
      M.matThetaK k hk PiK (m + 2) := by
    have hxA : pseudoCorr P (M.stateK k hk (m + 2)) A = 0 :=
      M.pseudoCorr_matDeltaDVecGammaK_right k hk (m + 2) (M.stateK_L2 k hk (m + 2)) hXsig_L2
        ((M.isPastMeasurable_augState (m + 2) (m + 2)).mulVec _) hXsig_pm
    have hxC : pseudoCorr P (M.stateK k hk (m + 2)) C = 0 := by
      rw [M.pseudoCorr_matDVecGammaK_vecV_right k hk (m + 2) (M.stateK_L2 k hk (m + 2))
          ((M.isPastMeasurable_augState (m + 2) (m + 2)).mulVec _),
        M.pseudoCorr_stateK_vecV_of_le k hk le_rfl, Matrix.zero_mul]
    have hxhat_Ep : pseudoCorr P (M.hatXKPred k hk PiK (m + 2))
        (fun ω ↦ M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) = 0 := by
      have hYp_Ep : pseudoCorr P (M.stackedObsK k hk (m + 1))
          (fun ω ↦ M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) = 0 := by
        rw [← pseudoCorr_conjTranspose hEp_L2 (M.stackedObsK_L2 k hk (m + 1)), hpred_orth,
          Matrix.conjTranspose_zero]
      nth_rw 1 [hGp]
      rw [pseudoCorr_mulVec_left Gp (M.stackedObsK_L2 k hk (m + 1)) hEp_L2, hYp_Ep,
        Matrix.mul_zero]
    have hxB : pseudoCorr P (M.stateK k hk (m + 2)) B = M.matThetaK k hk PiK (m + 2) := by
      rw [show B = fun ω ↦ (PiK (m + 2) * matCk k R ι) *ᵥ
            (M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) from by
          funext ω; rw [← Matrix.mulVec_mulVec],
        pseudoCorr_mulVec_right _ (M.stateK_L2 k hk (m + 2)) hEp_L2, Matrix.conjTranspose_mul,
        matCk_conjTranspose, hPiKHerm]
      have hsub : pseudoCorr P (M.stateK k hk (m + 2))
          (fun ω ↦ M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) =
          M.matPKPred k hk PiK (m + 2) := by
        rw [← hPpred, pseudoCorr_sub_left (M.stateK_L2 k hk (m + 2))
          (M.hatXKPred_L2 k hk PiK (m + 2)) hEp_L2, hxhat_Ep, sub_zero]
      rw [hsub, ← Matrix.mul_assoc, matThetaK_succ_succ]
    rw [heps_eq, pseudoCorr_add_right (M.stateK_L2 k hk (m + 2)) (hA_L2.add hB_L2) hC_L2,
      pseudoCorr_add_right (M.stateK_L2 k hk (m + 2)) hA_L2 hB_L2, hxA, hxB, hxC,
      zero_add, add_zero]
  -- (3) Ω_k(m + 2) = E[ε_k(m + 2) ε_k(m + 2)ᴴ]
  have hOmega : pseudoCorr P (M.innovK k hk PiK (m + 2)) (M.innovK k hk PiK (m + 2)) =
      M.matOmegaK k hk PiK (m + 2) := by
    have hAB : pseudoCorr P A B = 0 :=
      M.pseudoCorr_matDeltaDVecGammaK_left k hk (m + 2) hXsig_L2 hB_L2 hXsig_pm hB_pm
    have hBA : pseudoCorr P B A = 0 := by
      rw [← pseudoCorr_conjTranspose hA_L2 hB_L2, hAB, Matrix.conjTranspose_zero]
    have hCB : pseudoCorr P C B = 0 := by
      have hv_x : pseudoCorr P (M.vecV (m + 2)) (M.stateK k hk (m + 2)) = 0 := by
        rw [← pseudoCorr_conjTranspose (M.stateK_L2 k hk (m + 2)) (M.vecV_L2 (m + 2)),
          M.pseudoCorr_stateK_vecV_of_le k hk le_rfl, Matrix.conjTranspose_zero]
      have hv_xh : pseudoCorr P (M.vecV (m + 2)) (M.hatXKPred k hk PiK (m + 2)) = 0 := by
        rw [hGp, pseudoCorr_mulVec_right Gp (M.vecV_L2 (m + 2)) (M.stackedObsK_L2 k hk (m + 1)),
          M.pseudoCorr_vecV_stackedObsK_of_lt k hk (Nat.lt_succ_self (m + 1)), Matrix.zero_mul]
      have hv_B : pseudoCorr P (M.vecV (m + 2)) B = 0 := by
        rw [show B = fun ω ↦ (PiK (m + 2) * matCk k R ι) *ᵥ
              (M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) from by
            funext ω; rw [← Matrix.mulVec_mulVec],
          pseudoCorr_mulVec_right _ (M.vecV_L2 (m + 2)) hEp_L2,
          pseudoCorr_sub_right (M.vecV_L2 (m + 2)) (M.stateK_L2 k hk (m + 2))
            (M.hatXKPred_L2 k hk PiK (m + 2)), hv_x, hv_xh, sub_self, Matrix.zero_mul]
      rw [M.pseudoCorr_matDVecGammaK_vecV_left k hk (m + 2) hB_L2 hB_pm, hv_B, Matrix.mul_zero]
    have hBC : pseudoCorr P B C = 0 := by
      rw [← pseudoCorr_conjTranspose hC_L2 hB_L2, hCB, Matrix.conjTranspose_zero]
    have hAC : pseudoCorr P A C = 0 := by
      have hhad := pseudoCorr_sandwich_hadamard
        (matUpsilonK k hk R ι) (matUpsilon R ι)ᴴ (matUpsilonK k hk R ι) (matUpsilon R ι)ᴴ
        (g := fun ω p ↦ M.vecGammaReal (m + 2) ω p - (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ))
        (h := M.vecGammaReal (m + 2))
        (fun p ↦
          ((M.measurable_vecGammaReal_apply (m + 2) p).sub measurable_const).aestronglyMeasurable)
        (fun p ↦ (M.measurable_vecGammaReal_apply (m + 2) p).aestronglyMeasurable)
        (fun p ↦ ⟨1, M.gammaReal_sub_prob_ae_abs_le_one p.1 (m + 2) p.2.1 p.2.2⟩)
        (fun p ↦ ⟨1, M.gammaReal_ae_abs_le_one p.1 (m + 2) p.2.1 p.2.2⟩)
        hXsig_L2 (M.vecV_L2 (m + 2))
        (fun p q ↦ M.indepFun_gamma_past_mul_star (m + 2)
          (fun g ↦ (g p - (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ)) * g q)
          (((measurable_pi_apply p).sub measurable_const).mul (measurable_pi_apply q))
          (matUpsilon R ι)ᴴ (matUpsilon R ι)ᴴ hXsig_pm (M.isPastMeasurable_vecV (m + 2) (m + 2))
          p q)
      have hXsig_v : pseudoCorr P Xsig (M.vecV (m + 2)) = 0 := by
        rw [pseudoCorr_sub_left ((M.state_L2 (m + 2)).augVec.mulVec _) (M.vecY_L2 (m + 1))
            (M.vecV_L2 (m + 2)),
          pseudoCorr_mulVec_left _ (M.state_L2 (m + 2)).augVec (M.vecV_L2 (m + 2)),
          M.pseudoCorr_state_vecV_of_le le_rfl,
          M.pseudoCorr_vecY_vecV_of_lt (Nat.lt_succ_self (m + 1)), Matrix.mul_zero, sub_self]
      have hAC_eq : pseudoCorr P A C =
          matUpsilonK k hk R ι *
            ((realCorr P (fun ω p ↦ M.vecGammaReal (m + 2) ω p -
                (M.prob p.1 (m + 2) p.2.1 p.2.2 : ℝ)) (M.vecGammaReal (m + 2))).map
              (algebraMap ℝ Tessarine) ⊙
              ((matUpsilon R ι)ᴴ * pseudoCorr P Xsig (M.vecV (m + 2)) * (matUpsilon R ι)ᴴᴴ)) *
            (matUpsilonK k hk R ι)ᴴ := hhad
      rw [hAC_eq, hXsig_v, Matrix.mul_zero, Matrix.zero_mul]
      have hhad0 : ∀ M₀ : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine,
          M₀ ⊙ (0 : Matrix _ _ Tessarine) = 0 := fun M₀ ↦ by
        refine Matrix.ext fun p q ↦ ?_; simp [Matrix.hadamard_apply]
      rw [hhad0, Matrix.mul_zero, Matrix.zero_mul]
    have hCA : pseudoCorr P C A = 0 := by
      rw [← pseudoCorr_conjTranspose hA_L2 hC_L2, hAC, Matrix.conjTranspose_zero]
    have hAA : pseudoCorr P A A = M.matOmegaTerm1 k hk (m + 2) :=
      M.pseudoCorr_deltaD_signal_eq_matOmegaTerm1 k hk m
    have hCC : pseudoCorr P C C = M.matOmegaTerm2 k hk (m + 2) :=
      M.pseudoCorr_matDVecGammaK_vecV_eq_matOmegaTerm2 k hk (m + 2)
    have hBB : pseudoCorr P B B =
        PiK (m + 2) * matCk k R ι * M.matPKPred k hk PiK (m + 2) *
          (matCk k R ι)ᵀ * PiK (m + 2) := by
      have hBrew : B = fun ω ↦ (PiK (m + 2) * matCk k R ι) *ᵥ
          (M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) := by
        funext ω; rw [← Matrix.mulVec_mulVec]
      rw [hBrew, pseudoCorr_mulVec_left _ hEp_L2 (hEp_L2.mulVec _),
        pseudoCorr_mulVec_right _ hEp_L2 hEp_L2, hPpred, Matrix.conjTranspose_mul,
        matCk_conjTranspose, hPiKHerm]
      simp only [Matrix.mul_assoc]
    rw [heps_eq,
      pseudoCorr_add_left (hA_L2.add hB_L2) hC_L2 ((hA_L2.add hB_L2).add hC_L2),
      pseudoCorr_add_right (hA_L2.add hB_L2) (hA_L2.add hB_L2) hC_L2,
      pseudoCorr_add_right hC_L2 (hA_L2.add hB_L2) hC_L2,
      pseudoCorr_add_left hA_L2 hB_L2 (hA_L2.add hB_L2),
      pseudoCorr_add_right hA_L2 hA_L2 hB_L2,
      pseudoCorr_add_right hB_L2 hA_L2 hB_L2,
      pseudoCorr_add_left hA_L2 hB_L2 hC_L2,
      pseudoCorr_add_right hC_L2 hA_L2 hB_L2,
      hAA, hBB, hCC, hAB, hBA, hAC, hCA, hBC, hCB]
    simp only [add_zero, zero_add, matOmegaK_succ_succ]
    abel
  -- (4) E[u_k(m + 2) ε_k(m + 2)ᴴ] = S_k(m + 2) Π_k(m + 2)
  have huEps : pseudoCorr P (M.noiseUK k hk (m + 2)) (M.innovK k hk PiK (m + 2)) =
      M.matSK k hk (m + 2) * PiK (m + 2) := by
    have huA : pseudoCorr P (M.noiseUK k hk (m + 2)) A = 0 :=
      M.pseudoCorr_matDeltaDVecGammaK_right k hk (m + 2) (M.noiseUK_L2 k hk (m + 2)) hXsig_L2
        ((M.isPastMeasurable_augU (m + 2) (m + 2)).mulVec _) hXsig_pm
    have huB : pseudoCorr P (M.noiseUK k hk (m + 2)) B = 0 := by
      have hu_xh : pseudoCorr P (M.noiseUK k hk (m + 2)) (M.hatXKPred k hk PiK (m + 2)) = 0 := by
        rw [hGp, pseudoCorr_mulVec_right Gp (M.noiseUK_L2 k hk (m + 2))
            (M.stackedObsK_L2 k hk (m + 1)),
          M.pseudoCorr_noiseUK_stackedObsK_of_lt k hk (Nat.lt_succ_self (m + 1)), Matrix.zero_mul]
      rw [show B = fun ω ↦ (PiK (m + 2) * matCk k R ι) *ᵥ
            (M.stateK k hk (m + 2) ω - M.hatXKPred k hk PiK (m + 2) ω) from by
          funext ω; rw [← Matrix.mulVec_mulVec],
        pseudoCorr_mulVec_right _ (M.noiseUK_L2 k hk (m + 2)) hEp_L2,
        pseudoCorr_sub_right (M.noiseUK_L2 k hk (m + 2)) (M.stateK_L2 k hk (m + 2))
          (M.hatXKPred_L2 k hk PiK (m + 2)),
        M.pseudoCorr_noiseUK_stateK_of_le k hk le_rfl, hu_xh, sub_self, Matrix.zero_mul]
    have huC : pseudoCorr P (M.noiseUK k hk (m + 2)) C = M.matSK k hk (m + 2) * PiK (m + 2) := by
      rw [M.pseudoCorr_matDVecGammaK_vecV_right k hk (m + 2) (M.noiseUK_L2 k hk (m + 2))
          ((M.isPastMeasurable_augU (m + 2) (m + 2)).mulVec _),
        hPiK, Matrix.conjTranspose_mul, hPiKHerm, ← Matrix.mul_assoc]
      have hSK : pseudoCorr P (M.noiseUK k hk (m + 2)) (M.vecV (m + 2)) * (matDeltaK k hk R ι)ᴴ =
          M.matSK k hk (m + 2) := by
        rw [← pseudoCorr_mulVec_right (matDeltaK k hk R ι) (M.noiseUK_L2 k hk (m + 2))
            (M.vecV_L2 (m + 2))]
        rfl
      rw [hSK]
    rw [heps_eq, pseudoCorr_add_right (M.noiseUK_L2 k hk (m + 2)) (hA_L2.add hB_L2) hC_L2,
      pseudoCorr_add_right (M.noiseUK_L2 k hk (m + 2)) hA_L2 hB_L2, huA, huB, huC,
      add_zero, zero_add]
  exact ⟨hYproj, hTheta, hOmega, huEps⟩

/-- Unified algebraic verification of the prediction error pseudo-covariance recursion
for any step `t = n + 1 ≥ 1`. -/
private lemma errCov_pred_step (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (n : ℕ)
    (hPhi : ∀ (a : Fin k) (b : Fin 4) (i j : ι), k ≤ b.val →
      barPhi (M.F (n + 1)) (Fin.castLE hk a, i) (b, j) = 0)
    (hfil : IsLLMSProj P (M.stateK k hk (n + 1)) (M.stackedObsK k hk (n + 1))
      (M.hatXKFil k hk PiK (n + 1)))
    (hPfil : pseudoCorr P
      (fun ω ↦ M.stateK k hk (n + 1) ω - M.hatXKFil k hk PiK (n + 1) ω)
      (fun ω ↦ M.stateK k hk (n + 1) ω - M.hatXKFil k hk PiK (n + 1) ω) =
      M.matPKFil k hk PiK (n + 1))
    (hOmega : pseudoCorr P (M.innovK k hk PiK (n + 1)) (M.innovK k hk PiK (n + 1)) =
      M.matOmegaK k hk PiK (n + 1))
    (hOmegaUnit : IsUnit (M.matOmegaK k hk PiK (n + 1)))
    (hH_eq : M.matHK k hk PiK (n + 1) =
      pseudoCorr P (M.noiseUK k hk (n + 1)) (M.innovK k hk PiK (n + 1)) *
        (M.matOmegaK k hk PiK (n + 1))⁻¹)
    (heps_span : ∃ Ge, M.innovK k hk PiK (n + 1) = fun ω ↦ Ge *ᵥ M.stackedObsK k hk (n + 1) ω)
    (hu_orth_pred : pseudoCorr P (M.noiseUK k hk (n + 1)) (M.hatXKPred k hk PiK (n + 1)) = 0) :
    pseudoCorr P
      (fun ω ↦ M.stateK k hk (n + 2) ω - M.hatXKPred k hk PiK (n + 2) ω)
      (fun ω ↦ M.stateK k hk (n + 2) ω - M.hatXKPred k hk PiK (n + 2) ω) =
      M.matPKPred k hk PiK (n + 2) := by
  let t := n + 1
  let efil : Ω → Fin k × ι → Tessarine := fun ω ↦ M.stateK k hk t ω - M.hatXKFil k hk PiK t ω
  let eps : Ω → R × Fin k × ι → Tessarine := M.innovK k hk PiK t
  let Φ := M.matPhiK k hk t
  let Θ := M.matThetaK k hk PiK t
  let Ωm := M.matOmegaK k hk PiK t
  let L := M.matLK k hk PiK t
  let H := M.matHK k hk PiK t
  let Mu := pseudoCorr P (M.noiseUK k hk t) eps
  have hefil_L2 : IsL2 P efil := (M.stateK_L2 k hk t).sub (M.hatXKFil_L2 k hk PiK t)
  have heps_L2 : IsL2 P eps := M.innovK_L2 k hk PiK t
  have hu_L2 : IsL2 P (M.noiseUK k hk t) := M.noiseUK_L2 k hk t
  have hinvL : Ωm⁻¹ * Ωm = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hOmegaUnit)
  have hinvR : Ωm * Ωm⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hOmegaUnit)
  have hOmega' : pseudoCorr P eps eps = Ωm := hOmega
  have hH_eq' : H = Mu * Ωm⁻¹ := hH_eq
  have hHerm : Ωmᴴ = Ωm := by rw [← hOmega']; exact pseudoCorr_self_isHermitian heps_L2
  have hinvH : (Ωm⁻¹)ᴴ = Ωm⁻¹ := by
    have h1 : Ωm * (Ωm⁻¹)ᴴ = 1 := by
      have hmul := congrArg Matrix.conjTranspose hinvL
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hHerm] at hmul
      exact hmul
    calc
      (Ωm⁻¹)ᴴ = (Ωm⁻¹ * Ωm) * (Ωm⁻¹)ᴴ := by rw [hinvL, Matrix.one_mul]
      _ = Ωm⁻¹ * (Ωm * (Ωm⁻¹)ᴴ) := by rw [Matrix.mul_assoc]
      _ = Ωm⁻¹ := by rw [h1, Matrix.mul_one]
  -- Error decomposition: e_pred(t+1) = Φ e_fil(t) + (u_k(t) - H ε_k(t))
  have hsplit : (fun ω ↦ M.stateK k hk (n + 2) ω - M.hatXKPred k hk PiK (n + 2) ω) =
      fun ω ↦ Φ *ᵥ efil ω + (M.noiseUK k hk t ω - H *ᵥ eps ω) := by
    funext ω
    rw [M.stateK_succ_of_blockDiag k hk t hPhi ω, M.hatXKPred_succ_succ k hk PiK n ω,
      Matrix.mulVec_sub]
    abel
  -- efil ⊥ eps (since efil ⊥ stackedObsK t and eps is in span of stackedObsK t)
  have hefil_eps : pseudoCorr P efil eps = 0 := by
    rcases heps_span with ⟨Ge, hGe⟩
    have hGe' : eps = fun ω ↦ Ge *ᵥ M.stackedObsK k hk t ω := hGe
    rw [hGe', pseudoCorr_mulVec_right Ge hefil_L2 (M.stackedObsK_L2 k hk t), hfil.2,
      Matrix.zero_mul]
  -- E[efil * u_k(t)ᴴ] = - Θ * Hᴴ
  have hefil_u : pseudoCorr P efil (M.noiseUK k hk t) = - (Θ * Hᴴ) := by
    have hefil_eq : efil = fun ω ↦
        (M.stateK k hk t ω - M.hatXKPred k hk PiK t ω) - L *ᵥ eps ω := by
      funext ω
      change M.stateK k hk t ω - (M.hatXKPred k hk PiK t ω + L *ᵥ eps ω) = _
      abel
    have hep_u : pseudoCorr P (fun ω ↦ M.stateK k hk t ω - M.hatXKPred k hk PiK t ω)
        (M.noiseUK k hk t) = 0 := by
      have hu_ep : pseudoCorr P (M.noiseUK k hk t)
          (fun ω ↦ M.stateK k hk t ω - M.hatXKPred k hk PiK t ω) = 0 := by
        rw [pseudoCorr_sub_right hu_L2 (M.stateK_L2 k hk t) (M.hatXKPred_L2 k hk PiK t),
          M.pseudoCorr_noiseUK_stateK_of_le k hk le_rfl, hu_orth_pred, sub_self]
      rw [← pseudoCorr_conjTranspose hu_L2
        ((M.stateK_L2 k hk t).sub (M.hatXKPred_L2 k hk PiK t)), hu_ep, Matrix.conjTranspose_zero]
    have heps_u : pseudoCorr P eps (M.noiseUK k hk t) = Muᴴ := by
      rw [← pseudoCorr_conjTranspose hu_L2 heps_L2]
    rw [hefil_eq, pseudoCorr_sub_left ((M.stateK_L2 k hk t).sub (M.hatXKPred_L2 k hk PiK t))
        (heps_L2.mulVec L) hu_L2,
      hep_u, pseudoCorr_mulVec_left L heps_L2 hu_L2, heps_u, zero_sub]
    have hL_MuH : L * Muᴴ = Θ * Hᴴ := by
      change (Θ * Ωm⁻¹) * Muᴴ = Θ * Hᴴ
      rw [hH_eq', Matrix.conjTranspose_mul, hinvH, Matrix.mul_assoc]
    rw [hL_MuH]
  -- E[(u - H ε)(u - H ε)ᴴ] = Q_k(t) - H Ω Hᴴ
  have hQ_term : pseudoCorr P (fun ω ↦ M.noiseUK k hk t ω - H *ᵥ eps ω)
      (fun ω ↦ M.noiseUK k hk t ω - H *ᵥ eps ω) = M.matQK k hk t - H * Ωm * Hᴴ := by
    have hu_proj : IsLLMSProj P (M.noiseUK k hk t) eps (fun ω ↦ H *ᵥ eps ω) := by
      rw [isLLMSProj_iff_normalEq hu_L2 heps_L2, hOmega', hH_eq', Matrix.mul_assoc, hinvL,
        Matrix.mul_one]
    rw [errCov_of_isLLMSProj hu_L2 heps_L2 hu_proj]
    have h1 : H * pseudoCorr P eps (M.noiseUK k hk t) = H * Ωm * Hᴴ := by
      rw [← pseudoCorr_conjTranspose hu_L2 heps_L2]
      calc
        H * Muᴴ = H * ((1 : Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) * Muᴴ) := by
          rw [Matrix.one_mul]
        _ = H * ((Ωm * Ωm⁻¹) * Muᴴ) := by rw [hinvR]
        _ = H * Ωm * (Ωm⁻¹ * Muᴴ) := by simp only [Matrix.mul_assoc]
        _ = H * Ωm * Hᴴ := by rw [hH_eq', Matrix.conjTranspose_mul, hinvH]
    rw [h1]
    rfl
  -- Cross term E[(Φ efil)(u - H ε)ᴴ] = - Φ Θ Hᴴ
  have hcross1 : pseudoCorr P (fun ω ↦ Φ *ᵥ efil ω) (fun ω ↦ M.noiseUK k hk t ω - H *ᵥ eps ω) =
      -(Φ * Θ * Hᴴ) := by
    rw [pseudoCorr_mulVec_left Φ hefil_L2 (hu_L2.sub (heps_L2.mulVec H)),
      pseudoCorr_sub_right hefil_L2 hu_L2 (heps_L2.mulVec H),
      pseudoCorr_mulVec_right H hefil_L2 heps_L2, hefil_eps, Matrix.zero_mul, sub_zero,
      hefil_u, Matrix.mul_neg, Matrix.mul_assoc]
  have hcross2 : pseudoCorr P (fun ω ↦ M.noiseUK k hk t ω - H *ᵥ eps ω) (fun ω ↦ Φ *ᵥ efil ω) =
      -(H * Θᴴ * Φᴴ) := by
    rw [← pseudoCorr_conjTranspose (hefil_L2.mulVec Φ) (hu_L2.sub (heps_L2.mulVec H)),
      hcross1, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hPhi_term : pseudoCorr P (fun ω ↦ Φ *ᵥ efil ω) (fun ω ↦ Φ *ᵥ efil ω) =
      Φ * M.matPKFil k hk PiK t * Φᴴ := by
    rw [pseudoCorr_mulVec_left Φ hefil_L2 (hefil_L2.mulVec Φ),
      pseudoCorr_mulVec_right Φ hefil_L2 hefil_L2, hPfil, Matrix.mul_assoc]
  have hA1 : IsL2 P (fun ω ↦ Φ *ᵥ efil ω) := hefil_L2.mulVec Φ
  have hA2 : IsL2 P (fun ω ↦ M.noiseUK k hk t ω - H *ᵥ eps ω) := hu_L2.sub (heps_L2.mulVec H)
  rw [hsplit, pseudoCorr_add_left hA1 hA2 (hA1.add hA2),
    pseudoCorr_add_right hA1 hA1 hA2, pseudoCorr_add_right hA2 hA1 hA2,
    hPhi_term, hcross1, hcross2, hQ_term, matPKPred_succ_succ]
  abel

end StepLemmas

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Finite-horizon induction up to `N` for the reduced-dimension centralized fusion filter:
under reduced-dimension state dynamics (`hPhi`), expected dropout factorization (`hPiK`),
Hermitian `PiK` (`hPiKHerm`), and invertible innovation covariance matrices `Ω_k(t)` for
`1 ≤ t ≤ N`, all recursive filter, predictor, innovation, and error pseudo-covariance identities
hold for every `1 ≤ t ≤ N`. -/
theorem theorem1_centralized_filter_upto (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (hPhi : ∀ (t : ℕ) (a : Fin k) (b : Fin 4) (i j : ι), k ≤ b.val →
      barPhi (M.F t) (Fin.castLE hk a, i) (b, j) = 0)
    (hPiK : ∀ t, 2 ≤ t → M.matBarPiK k hk t = PiK t * matDeltaK k hk R ι)
    (hPiKHerm : ∀ t, 2 ≤ t → (PiK t).IsHermitian) :
    ∀ N : ℕ, (∀ t, 1 ≤ t → t ≤ N → IsUnit (M.matOmegaK k hk PiK t)) →
      ∀ t, 1 ≤ t → t ≤ N →
        IsLLMSProj P (M.stateK k hk t) (M.stackedObsK k hk t) (M.hatXKFil k hk PiK t) ∧
        IsLLMSProj P (M.stateK k hk (t + 1)) (M.stackedObsK k hk t)
          (M.hatXKPred k hk PiK (t + 1)) ∧
        pseudoCorr P
          (fun ω ↦ M.stateK k hk t ω - M.hatXKFil k hk PiK t ω)
          (fun ω ↦ M.stateK k hk t ω - M.hatXKFil k hk PiK t ω) =
          M.matPKFil k hk PiK t ∧
        pseudoCorr P
          (fun ω ↦ M.stateK k hk (t + 1) ω - M.hatXKPred k hk PiK (t + 1) ω)
          (fun ω ↦ M.stateK k hk (t + 1) ω - M.hatXKPred k hk PiK (t + 1) ω) =
          M.matPKPred k hk PiK (t + 1) ∧
        pseudoCorr P (M.stateK k hk t) (M.innovK k hk PiK t) = M.matThetaK k hk PiK t ∧
        pseudoCorr P (M.innovK k hk PiK t) (M.innovK k hk PiK t) = M.matOmegaK k hk PiK t ∧
        (2 ≤ t → IsLLMSProj P (M.obsK k hk t) (M.stackedObsK k hk (t - 1))
          (M.hatYKPred k hk PiK t))
  | 0, _, t, ht1, ht0 => by omega
  | N + 1, hUnit, t, ht1, htN => by
      have hPrev : ∀ s, 1 ≤ s → s ≤ N →
          IsLLMSProj P (M.stateK k hk s) (M.stackedObsK k hk s) (M.hatXKFil k hk PiK s) ∧
          IsLLMSProj P (M.stateK k hk (s + 1)) (M.stackedObsK k hk s)
            (M.hatXKPred k hk PiK (s + 1)) ∧
          pseudoCorr P
            (fun ω ↦ M.stateK k hk s ω - M.hatXKFil k hk PiK s ω)
            (fun ω ↦ M.stateK k hk s ω - M.hatXKFil k hk PiK s ω) =
            M.matPKFil k hk PiK s ∧
          pseudoCorr P
            (fun ω ↦ M.stateK k hk (s + 1) ω - M.hatXKPred k hk PiK (s + 1) ω)
            (fun ω ↦ M.stateK k hk (s + 1) ω - M.hatXKPred k hk PiK (s + 1) ω) =
            M.matPKPred k hk PiK (s + 1) ∧
          pseudoCorr P (M.stateK k hk s) (M.innovK k hk PiK s) = M.matThetaK k hk PiK s ∧
          pseudoCorr P (M.innovK k hk PiK s) (M.innovK k hk PiK s) = M.matOmegaK k hk PiK s ∧
          (2 ≤ s → IsLLMSProj P (M.obsK k hk s) (M.stackedObsK k hk (s - 1))
            (M.hatYKPred k hk PiK s)) :=
        M.theorem1_centralized_filter_upto k hk PiK hPhi hPiK hPiKHerm N
          (fun s hs1 hsN ↦ hUnit s hs1 (Nat.le_succ_of_le hsN))
      by_cases hlt : t ≤ N
      · exact hPrev t ht1 hlt
      · have ht_eq : t = N + 1 := by omega
        subst ht_eq
        cases N with
        | zero =>
            -- Base case t = 1
            have hTheta1 := M.pseudoCorr_stateK_innovK_one k hk PiK
            have hOmega1 := M.pseudoCorr_innovK_innovK_one k hk PiK
            have huEps1 := M.pseudoCorr_noiseUK_innovK_one k hk PiK
            have hUnit1 : IsUnit (M.matOmegaK k hk PiK 1) := hUnit 1 le_rfl le_rfl
            have hfil1_obs : IsLLMSProj P (M.stateK k hk 1) (M.obsK k hk 1)
                (M.hatXKFil k hk PiK 1) := by
              have hrew : M.hatXKFil k hk PiK 1 =
                  fun ω ↦ (pseudoCorr P (M.stateK k hk 1) (M.obsK k hk 1) *
                    (pseudoCorr P (M.obsK k hk 1) (M.obsK k hk 1))⁻¹) *ᵥ M.obsK k hk 1 ω := by
                funext ω
                change (0 : Fin k × ι → Tessarine) + M.matLK k hk PiK 1 *ᵥ M.obsK k hk 1 ω = _
                rw [zero_add, matLK_eq, ← hTheta1, ← hOmega1]
                rfl
              rw [hrew]
              exact isLLMSProj_mul_inv (M.stateK_L2 k hk 1) (M.obsK_L2 k hk 1)
                (hOmega1.symm ▸ hUnit1)
            have hfil1 : IsLLMSProj P (M.stateK k hk 1) (M.stackedObsK k hk 1)
                (M.hatXKFil k hk PiK 1) :=
              (M.isLLMSProj_stackedObsK_one_iff k hk (M.stateK_L2 k hk 1)).1 hfil1_obs
            have hPfil1 : pseudoCorr P
                (fun ω ↦ M.stateK k hk 1 ω - M.hatXKFil k hk PiK 1 ω)
                (fun ω ↦ M.stateK k hk 1 ω - M.hatXKFil k hk PiK 1 ω) =
                M.matPKFil k hk PiK 1 := by
              have hrew : M.hatXKFil k hk PiK 1 =
                  fun ω ↦ M.matLK k hk PiK 1 *ᵥ M.obsK k hk 1 ω := by
                funext ω
                change (0 : Fin k × ι → Tessarine) + M.matLK k hk PiK 1 *ᵥ M.obsK k hk 1 ω = _
                rw [zero_add]
              have hfil1' : IsLLMSProj P (M.stateK k hk 1) (M.obsK k hk 1)
                  (fun ω ↦ M.matLK k hk PiK 1 *ᵥ M.obsK k hk 1 ω) := hrew ▸ hfil1_obs
              rw [hrew, errCov_of_isLLMSProj (M.stateK_L2 k hk 1) (M.obsK_L2 k hk 1) hfil1',
                ← M.matDK1_eq_pseudoCorr k hk,
                ← pseudoCorr_conjTranspose (M.stateK_L2 k hk 1) (M.obsK_L2 k hk 1)]
              change M.matDK1 k hk - M.matLK k hk PiK 1 *
                  (pseudoCorr P (M.stateK k hk 1) (M.innovK k hk PiK 1))ᴴ = _
              rw [hTheta1, matLK_eq, matPKFil_succ]
              rfl
            have hu1_proj : IsLLMSProj P (M.noiseUK k hk 1) (M.stackedObsK k hk 1)
                (fun ω ↦ M.matHK k hk PiK 1 *ᵥ M.innovK k hk PiK 1 ω) := by
              rw [← M.isLLMSProj_stackedObsK_one_iff k hk (M.noiseUK_L2 k hk 1)]
              have hrew : (fun ω ↦ M.matHK k hk PiK 1 *ᵥ M.innovK k hk PiK 1 ω) =
                  fun ω ↦ (pseudoCorr P (M.noiseUK k hk 1) (M.obsK k hk 1) *
                    (pseudoCorr P (M.obsK k hk 1) (M.obsK k hk 1))⁻¹) *ᵥ M.obsK k hk 1 ω := by
                funext ω
                rw [matHK_one]
                change (M.matSK k hk 1 * (M.matOmegaK k hk PiK 1)⁻¹) *ᵥ M.obsK k hk 1 ω = _
                rw [← huEps1, ← hOmega1]
                rfl
              rw [hrew]
              exact isLLMSProj_mul_inv (M.noiseUK_L2 k hk 1) (M.obsK_L2 k hk 1)
                (hOmega1.symm ▸ hUnit1)
            have hpred2 : IsLLMSProj P (M.stateK k hk 2) (M.stackedObsK k hk 1)
                (M.hatXKPred k hk PiK 2) := by
              have hx2 : M.stateK k hk 2 = fun ω ↦
                  M.matPhiK k hk 1 *ᵥ M.stateK k hk 1 ω + M.noiseUK k hk 1 ω :=
                funext (M.stateK_succ_of_blockDiag k hk 1 (hPhi 1))
              rw [hx2]
              exact (hfil1.mulVec (M.matPhiK k hk 1) (M.stateK_L2 k hk 1)
                  (M.stackedObsK_L2 k hk 1)).add
                ((M.stateK_L2 k hk 1).mulVec _) (M.noiseUK_L2 k hk 1)
                (M.stackedObsK_L2 k hk 1) hu1_proj
            have hPpred2 : pseudoCorr P
                (fun ω ↦ M.stateK k hk 2 ω - M.hatXKPred k hk PiK 2 ω)
                (fun ω ↦ M.stateK k hk 2 ω - M.hatXKPred k hk PiK 2 ω) =
                M.matPKPred k hk PiK 2 := by
              refine M.errCov_pred_step k hk PiK 0 (hPhi 1) hfil1 hPfil1 hOmega1 hUnit1
                (by rw [matHK_one, huEps1]) (M.obsK_eq_mulVec_stackedObsK_last k hk 0) ?_
              change pseudoCorr P (M.noiseUK k hk 1) (fun _ _ ↦ 0) = 0
              exact pseudoCorr_zero_right P _
            exact ⟨hfil1, hpred2, hPfil1, hPpred2, hTheta1, hOmega1, fun h ↦ by omega⟩
        | succ m =>
            -- Inductive step t = m + 2 ≥ 2
            obtain ⟨_, hpred_t, _, hPpred_t, _, _, _⟩ := hPrev (m + 1) (by omega) le_rfl
            obtain ⟨hYproj, hTheta, hOmega, huEps⟩ :=
              M.step_succ_succ_moments k hk PiK m (hPiK (m + 2) (by omega))
                (hPiKHerm (m + 2) (by omega)) hpred_t hPpred_t
            have hUnit_t : IsUnit (M.matOmegaK k hk PiK (m + 2)) := hUnit (m + 2) (by omega) le_rfl
            have hOmega_diff : pseudoCorr P
                (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω)
                (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω) =
                M.matOmegaK k hk PiK (m + 2) := by
              have hrew : (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω) =
                  M.innovK k hk PiK (m + 2) :=
                funext fun ω ↦ (M.innovK_succ_succ_eq_sub_hatYKPred k hk PiK m ω).symm
              rw [hrew, hOmega]
            have hTheta_diff : pseudoCorr P (M.stateK k hk (m + 2))
                (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω) =
                M.matThetaK k hk PiK (m + 2) := by
              have hrew : (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω) =
                  M.innovK k hk PiK (m + 2) :=
                funext fun ω ↦ (M.innovK_succ_succ_eq_sub_hatYKPred k hk PiK m ω).symm
              rw [hrew, hTheta]
            -- Filtering LLMS projection via isLLMSProj_innovations_step
            have hfil_t : IsLLMSProj P (M.stateK k hk (m + 2)) (M.stackedObsK k hk (m + 2))
                (M.hatXKFil k hk PiK (m + 2)) := by
              rw [← M.isLLMSProj_stackedObsK_succ_iff k hk (m + 1) (M.stateK_L2 k hk (m + 2))]
              have hstep := isLLMSProj_innovations_step (M.stateK_L2 k hk (m + 2))
                (M.stackedObsK_L2 k hk (m + 1)) (M.obsK_L2 k hk (m + 2))
                hYproj hpred_t (hOmega_diff.symm ▸ hUnit_t)
              have hrew : (fun ω ↦ M.hatXKPred k hk PiK (m + 2) ω +
                  (pseudoCorr P (M.stateK k hk (m + 2))
                      (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω) *
                    (pseudoCorr P
                      (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω)
                      (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω))⁻¹) *ᵥ
                    (M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω)) =
                  M.hatXKFil k hk PiK (m + 2) := by
                funext ω
                rw [hTheta_diff, hOmega_diff, ← M.innovK_succ_succ_eq_sub_hatYKPred k hk PiK m ω]
                rfl
              exact hrew ▸ hstep
            -- Filtering error covariance via errCov_innovations_step
            have hPfil_t : pseudoCorr P
                (fun ω ↦ M.stateK k hk (m + 2) ω - M.hatXKFil k hk PiK (m + 2) ω)
                (fun ω ↦ M.stateK k hk (m + 2) ω - M.hatXKFil k hk PiK (m + 2) ω) =
                M.matPKFil k hk PiK (m + 2) := by
              have hstep := errCov_innovations_step (M.stateK_L2 k hk (m + 2))
                (M.stackedObsK_L2 k hk (m + 1)) (M.obsK_L2 k hk (m + 2))
                hYproj hpred_t (hOmega_diff.symm ▸ hUnit_t)
              dsimp only at hstep
              simp_rw [hTheta_diff, hOmega_diff,
                ← M.innovK_succ_succ_eq_sub_hatYKPred k hk PiK m] at hstep
              rw [hPpred_t] at hstep
              exact hstep
            -- One-step prediction LLMS projection
            have hu_proj : IsLLMSProj P (M.noiseUK k hk (m + 2)) (M.stackedObsK k hk (m + 2))
                (fun ω ↦ M.matHK k hk PiK (m + 2) *ᵥ M.innovK k hk PiK (m + 2) ω) := by
              rw [← M.isLLMSProj_stackedObsK_succ_iff k hk (m + 1) (M.noiseUK_L2 k hk (m + 2))]
              have hu_prev : IsLLMSProj P (M.noiseUK k hk (m + 2)) (M.stackedObsK k hk (m + 1))
                  (fun _ _ ↦ (0 : Tessarine)) :=
                isLLMSProj_zero_of_orth
                  (M.pseudoCorr_noiseUK_stackedObsK_of_lt k hk (Nat.lt_succ_self (m + 1)))
              have hstep := isLLMSProj_innovations_step (M.noiseUK_L2 k hk (m + 2))
                (M.stackedObsK_L2 k hk (m + 1)) (M.obsK_L2 k hk (m + 2))
                hYproj hu_prev (hOmega_diff.symm ▸ hUnit_t)
              have hu_diff : pseudoCorr P (M.noiseUK k hk (m + 2))
                  (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω) =
                  M.matSK k hk (m + 2) * PiK (m + 2) := by
                have hrew : (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω) =
                    M.innovK k hk PiK (m + 2) :=
                  funext fun ω ↦ (M.innovK_succ_succ_eq_sub_hatYKPred k hk PiK m ω).symm
                rw [hrew, huEps]
              have hrew : (fun ω ↦ (fun _ ↦ (0 : Tessarine)) +
                  (pseudoCorr P (M.noiseUK k hk (m + 2))
                      (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω) *
                    (pseudoCorr P
                      (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω)
                      (fun ω ↦ M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω))⁻¹) *ᵥ
                    (M.obsK k hk (m + 2) ω - M.hatYKPred k hk PiK (m + 2) ω)) =
                  fun ω ↦ M.matHK k hk PiK (m + 2) *ᵥ M.innovK k hk PiK (m + 2) ω := by
                funext ω
                change (0 : Fin k × ι → Tessarine) + _ = _
                rw [zero_add, hu_diff, hOmega_diff,
                  ← M.innovK_succ_succ_eq_sub_hatYKPred k hk PiK m ω, matHK_succ_succ]
              exact hrew ▸ hstep
            have hpred_next : IsLLMSProj P (M.stateK k hk (m + 3)) (M.stackedObsK k hk (m + 2))
                (M.hatXKPred k hk PiK (m + 3)) := by
              have hx_next : M.stateK k hk (m + 3) = fun ω ↦
                  M.matPhiK k hk (m + 2) *ᵥ M.stateK k hk (m + 2) ω + M.noiseUK k hk (m + 2) ω :=
                funext (M.stateK_succ_of_blockDiag k hk (m + 2) (hPhi (m + 2)))
              rw [hx_next]
              exact (hfil_t.mulVec (M.matPhiK k hk (m + 2)) (M.stateK_L2 k hk (m + 2))
                  (M.stackedObsK_L2 k hk (m + 2))).add
                ((M.stateK_L2 k hk (m + 2)).mulVec _) (M.noiseUK_L2 k hk (m + 2))
                (M.stackedObsK_L2 k hk (m + 2)) hu_proj
            -- Span membership of innovK (m + 2) in stackedObsK (m + 2)
            have heps_span : ∃ Ge, M.innovK k hk PiK (m + 2) =
                fun ω ↦ Ge *ᵥ M.stackedObsK k hk (m + 2) ω := by
              obtain ⟨Glast, hGlast⟩ := M.obsK_eq_mulVec_stackedObsK_last k hk (m + 1)
              rcases hYproj.1 with ⟨Gy, hGy⟩
              let Rprev : Matrix (Fin (m + 1) × R × Fin k × ι)
                  (Fin (m + 2) × R × Fin k × ι) Tessarine :=
                Matrix.of fun p q ↦ if p.1.castSucc = q.1 ∧ p.2 = q.2 then 1 else 0
              have hRprev : ∀ ω, M.stackedObsK k hk (m + 1) ω =
                  Rprev *ᵥ M.stackedObsK k hk (m + 2) ω := fun ω ↦ by
                funext ⟨s, p⟩
                simp only [Matrix.mulVec, dotProduct]
                rw [Fintype.sum_prod_type]
                simp only [Rprev, Matrix.of_apply]
                rw [Finset.sum_eq_single s.castSucc]
                · rw [Finset.sum_eq_single p]
                  · simp [stackedObsK_apply]
                  · intro q _ hq; simp [Ne.symm hq]
                  · intro hp; exact False.elim (hp (Finset.mem_univ p))
                · intro s' _ hs'
                  refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [Ne.symm hs']
                · intro hs; exact False.elim (hs (Finset.mem_univ _))
              refine ⟨Glast - Gy * Rprev, funext fun ω ↦ ?_⟩
              rw [M.innovK_succ_succ_eq_sub_hatYKPred k hk PiK m ω, hGlast, hGy]
              dsimp only
              rw [hRprev ω, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
            -- u_k(m + 2) ⊥ hatXKPred (m + 2)
            have hu_orth_pred : pseudoCorr P (M.noiseUK k hk (m + 2))
                (M.hatXKPred k hk PiK (m + 2)) = 0 := by
              rcases hpred_t.1 with ⟨Gp, hGp⟩
              rw [hGp, pseudoCorr_mulVec_right Gp (M.noiseUK_L2 k hk (m + 2))
                  (M.stackedObsK_L2 k hk (m + 1)),
                M.pseudoCorr_noiseUK_stackedObsK_of_lt k hk (Nat.lt_succ_self (m + 1)),
                Matrix.zero_mul]
            have hPpred_next : pseudoCorr P
                (fun ω ↦ M.stateK k hk (m + 3) ω - M.hatXKPred k hk PiK (m + 3) ω)
                (fun ω ↦ M.stateK k hk (m + 3) ω - M.hatXKPred k hk PiK (m + 3) ω) =
                M.matPKPred k hk PiK (m + 3) :=
              M.errCov_pred_step k hk PiK (m + 1) (hPhi (m + 2)) hfil_t hPfil_t hOmega
                hUnit_t (by rw [matHK_succ_succ, huEps]) heps_span hu_orth_pred
            exact ⟨hfil_t, hpred_next, hPfil_t, hPpred_next, hTheta, hOmega, fun _ ↦ hYproj⟩

/-- Reduced-dimension centralized fusion filter at time `t ≥ 1`: given invertibility of
`Ω_k(1), …, Ω_k(t)`, all recursive filter, predictor, innovation, and error pseudo-covariance
equations hold at time `t`. -/
theorem theorem1_centralized_filter_reduced (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (hPhi : ∀ (t : ℕ) (a : Fin k) (b : Fin 4) (i j : ι), k ≤ b.val →
      barPhi (M.F t) (Fin.castLE hk a, i) (b, j) = 0)
    (hPiK : ∀ t, 2 ≤ t → M.matBarPiK k hk t = PiK t * matDeltaK k hk R ι)
    (hPiKHerm : ∀ t, 2 ≤ t → (PiK t).IsHermitian)
    (t : ℕ) (ht : 1 ≤ t) (hUnit : ∀ s, 1 ≤ s → s ≤ t → IsUnit (M.matOmegaK k hk PiK s)) :
    IsLLMSProj P (M.stateK k hk t) (M.stackedObsK k hk t) (M.hatXKFil k hk PiK t) ∧
    IsLLMSProj P (M.stateK k hk (t + 1)) (M.stackedObsK k hk t) (M.hatXKPred k hk PiK (t + 1)) ∧
    pseudoCorr P
      (fun ω ↦ M.stateK k hk t ω - M.hatXKFil k hk PiK t ω)
      (fun ω ↦ M.stateK k hk t ω - M.hatXKFil k hk PiK t ω) = M.matPKFil k hk PiK t ∧
    pseudoCorr P
      (fun ω ↦ M.stateK k hk (t + 1) ω - M.hatXKPred k hk PiK (t + 1) ω)
      (fun ω ↦ M.stateK k hk (t + 1) ω - M.hatXKPred k hk PiK (t + 1) ω) =
      M.matPKPred k hk PiK (t + 1) ∧
    pseudoCorr P (M.stateK k hk t) (M.innovK k hk PiK t) = M.matThetaK k hk PiK t ∧
    pseudoCorr P (M.innovK k hk PiK t) (M.innovK k hk PiK t) = M.matOmegaK k hk PiK t ∧
    (2 ≤ t → IsLLMSProj P (M.obsK k hk t) (M.stackedObsK k hk (t - 1)) (M.hatYKPred k hk PiK t)) :=
  M.theorem1_centralized_filter_upto k hk PiK hPhi hPiK hPiKHerm t hUnit t ht le_rfl

/-- Bridge lifting a reduced-dimension LLMS projection onto `stackedObsK` to a full widely linear
(WL) LLMS projection of `M.state t` onto `stackedObsFull` (`{y⃗(1), …, y⃗(t)}`), together with the
exact extracted filtering error pseudo-covariance `P^{𝕋_k}(t | t)`. -/
private lemma wl_lift_and_extract (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk0 : 0 < k) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine) (t : ℕ)
    (hcross : ∀ (s : ℕ) (a : Fin k) (b : Fin 4) (r : R) (i j : ι), k ≤ b.val →
      pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecY s)
        (Fin.castLE hk a, i) (r, b, j) = 0)
    (hauto : ∀ (s₁ s₂ : ℕ) (r₁ r₂ : R) (a : Fin k) (b : Fin 4) (i j : ι), k ≤ b.val →
      pseudoCorr P (M.vecY s₁) (M.vecY s₂) (r₁, Fin.castLE hk a, i) (r₂, b, j) = 0)
    (hfil : IsLLMSProj P (M.stateK k hk t) (M.stackedObsK k hk t) (M.hatXKFil k hk PiK t))
    (hPfil : pseudoCorr P
      (fun ω ↦ M.stateK k hk t ω - M.hatXKFil k hk PiK t ω)
      (fun ω ↦ M.stateK k hk t ω - M.hatXKFil k hk PiK t ω) = M.matPKFil k hk PiK t) :
    IsLLMSProj P (M.state t) (M.stackedObsFull t) (M.hatXTkFil k hk0 hk PiK t) ∧
    pseudoCorr P
      (fun ω ↦ M.state t ω - M.hatXTkFil k hk0 hk PiK t ω)
      (fun ω ↦ M.state t ω - M.hatXTkFil k hk0 hk PiK t ω) = M.matPTkFil k hk0 hk PiK t ∧
    (∀ H : Matrix ι (Fin t × R × Fin 4 × ι) Tessarine,
      mse P (M.state t) (M.hatXTkFil k hk0 hk PiK t) ≤
        mse P (M.state t) (fun ω ↦ H *ᵥ M.stackedObsFull t ω)) := by
  -- Reassociate index (Fin t × R) × (Fin k × ι) ↔ Fin t × R × Fin k × ι
  let A_k : Matrix (Fin t × R × Fin k × ι) ((Fin t × R) × Fin k × ι) Tessarine :=
    Matrix.of fun p q ↦ if p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 then 1 else 0
  let B_k : Matrix ((Fin t × R) × Fin k × ι) (Fin t × R × Fin k × ι) Tessarine :=
    Matrix.of fun q p ↦ if p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 then 1 else 0
  let Y_red : Ω → (Fin t × R) × Fin k × ι → Tessarine := fun ω p ↦
    (projBlock k hk ι *ᵥ augVec (M.availObs p.1.2 (p.1.1.val + 1) ω)) p.2
  have hYred_eq : ∀ ω (s : Fin t) (r : R) (a : Fin k) (i : ι),
      Y_red ω ((s, r), (a, i)) = M.stackedObsK k hk t ω (s, r, a, i) := fun ω s r a i ↦ by
    change (projBlock k hk ι *ᵥ augVec (M.availObs r (s.val + 1) ω)) (a, i) =
      (matDeltaK k hk R ι *ᵥ M.vecY (s.val + 1) ω) (r, a, i)
    rw [projBlock_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · simp only [matDeltaK_apply, ↓reduceIte, one_mul]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.castLE hk a)]
      · rw [Finset.sum_eq_single i]
        · simp only [projBlock_apply, and_self, ↓reduceIte, one_mul]; rfl
        · intro j _ hj; simp [projBlock_apply, Ne.symm hj]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [projBlock_apply, Ne.symm hb]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [matDeltaK_apply, Ne.symm hr']
    · intro hr; exact False.elim (hr (Finset.mem_univ r))
  have hAB_k : ∀ ω, M.stackedObsK k hk t ω = A_k *ᵥ Y_red ω := fun ω ↦ by
    funext ⟨s, r, a, i⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, A_k, Matrix.of_apply]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single i]
          · simp [hYred_eq]
          · intro j _ hj; simp [Ne.symm hj]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · intro b _ hb
          refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [Ne.symm hb]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_; simp [Ne.symm hr']
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun j _ ↦ ?_; simp [Ne.symm hs']
    · intro hs; exact False.elim (hs (Finset.mem_univ s))
  have hBA_k : ∀ ω, Y_red ω = B_k *ᵥ M.stackedObsK k hk t ω := fun ω ↦ by
    funext ⟨⟨s, r⟩, ⟨a, i⟩⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, B_k, Matrix.of_apply]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single i]
          · simp [hYred_eq]
          · intro j _ hj; simp [hj]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · intro b _ hb
          refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hb]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_; simp [hr']
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun j _ ↦ ?_; simp [hs']
    · intro hs; exact False.elim (hs (Finset.mem_univ s))
  have hfil_assoc : IsLLMSProj P (M.stateK k hk t) Y_red (M.hatXKFil k hk PiK t) :=
    hfil.of_equiv_span (M.stateK_L2 k hk t) (M.stackedObsK_L2 k hk t) A_k B_k hAB_k hBA_k
  -- Apply the `𝕋_k`-proper dimension-reduction theorem (Remark 1 and Section 3)
  have hwl_assoc : IsLLMSProj P (M.stateK k hk t)
      (fun ω (p : (Fin t × R) × Fin 4 × ι) ↦ augVec (M.availObs p.1.2 (p.1.1.val + 1) ω) p.2)
      (M.hatXKFil k hk PiK t) :=
    isLLMSProj_wl_of_proper_blockDiag k hk (M.state_L2 t)
      (fun p : Fin t × R ↦ M.availObs_L2 p.2 (p.1.val + 1))
      (fun ⟨s, r⟩ a b i j hb ↦ hcross (s.val + 1) a b r i j hb)
      (fun ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ a b i j hb ↦ hauto (s₁.val + 1) (s₂.val + 1) r₁ r₂ a b i j hb)
      hfil_assoc
  -- Reassociate back to Fin t × R × Fin 4 × ι
  let A_4 : Matrix ((Fin t × R) × Fin 4 × ι) (Fin t × R × Fin 4 × ι) Tessarine :=
    Matrix.of fun q p ↦ if p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 then 1 else 0
  let B_4 : Matrix (Fin t × R × Fin 4 × ι) ((Fin t × R) × Fin 4 × ι) Tessarine :=
    Matrix.of fun p q ↦ if p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 then 1 else 0
  let Y_full_a : Ω → (Fin t × R) × Fin 4 × ι → Tessarine :=
    fun ω p ↦ augVec (M.availObs p.1.2 (p.1.1.val + 1) ω) p.2
  have hYfa_L2 : IsL2 P Y_full_a := fun ⟨⟨s, r⟩, q⟩ ↦ (M.availObs_L2 r (s.val + 1)).augVec q
  have hAB_4 : ∀ ω, Y_full_a ω = A_4 *ᵥ M.stackedObsFull t ω := fun ω ↦ by
    funext ⟨⟨s, r⟩, ⟨b, j⟩⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, A_4, Matrix.of_apply]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single j]
          · simp only [Y_full_a, stackedObsFull_apply, and_self, ↓reduceIte, one_mul]; rfl
          · intro l _ hl; simp [hl]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro c _ hc
          refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [hc]
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_; simp [hr']
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun l _ ↦ ?_; simp [hs']
    · intro hs; exact False.elim (hs (Finset.mem_univ s))
  have hBA_4 : ∀ ω, M.stackedObsFull t ω = B_4 *ᵥ Y_full_a ω := fun ω ↦ by
    funext ⟨s, r, b, j⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, B_4, Matrix.of_apply]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single j]
          · simp only [Y_full_a, stackedObsFull_apply, and_self, ↓reduceIte, one_mul]; rfl
          · intro l _ hl; simp [Ne.symm hl]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro c _ hc
          refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [Ne.symm hc]
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_; simp [Ne.symm hr']
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun l _ ↦ ?_; simp [Ne.symm hs']
    · intro hs; exact False.elim (hs (Finset.mem_univ s))
  have hwl_k : IsLLMSProj P (M.stateK k hk t) (M.stackedObsFull t) (M.hatXKFil k hk PiK t) :=
    hwl_assoc.of_equiv_span (M.stateK_L2 k hk t) hYfa_L2 A_4 B_4 hAB_4 hBA_4
  -- Extract first n components to obtain x̂^{𝕋_k}(t | t)
  have hwl_x : IsLLMSProj P (M.state t) (M.stackedObsFull t) (M.hatXTkFil k hk0 hk PiK t) := by
    have hmul := hwl_k.mulVec (extractFirst k hk0 ι) (M.stateK_L2 k hk t) (M.stackedObsFull_L2 t)
    have hx_eq : (fun ω ↦ extractFirst k hk0 ι *ᵥ M.stateK k hk t ω) = M.state t :=
      funext (M.extractFirst_mulVec_stateK k hk0 hk t)
    rw [hx_eq] at hmul
    exact hmul
  have hPTk : pseudoCorr P
      (fun ω ↦ M.state t ω - M.hatXTkFil k hk0 hk PiK t ω)
      (fun ω ↦ M.state t ω - M.hatXTkFil k hk0 hk PiK t ω) = M.matPTkFil k hk0 hk PiK t := by
    have hdiff : (fun ω ↦ M.state t ω - M.hatXTkFil k hk0 hk PiK t ω) =
        fun ω ↦ extractFirst k hk0 ι *ᵥ (M.stateK k hk t ω - M.hatXKFil k hk PiK t ω) := by
      funext ω
      rw [Matrix.mulVec_sub, M.extractFirst_mulVec_stateK k hk0 hk t ω]
      rfl
    have hefil_L2 := (M.stateK_L2 k hk t).sub (M.hatXKFil_L2 k hk PiK t)
    rw [hdiff, pseudoCorr_mulVec_left _ hefil_L2 (hefil_L2.mulVec _),
      pseudoCorr_mulVec_right _ hefil_L2 hefil_L2, hPfil, extractFirst_conjTranspose,
      ← Matrix.mul_assoc]
    rfl
  exact ⟨hwl_x, hPTk, fun H ↦ mse_le_of_isLLMSProj (M.state_L2 t) (M.stackedObsFull_L2 t) hwl_x H⟩

/-- Full widely linear (WL) LLMS optimality of the `𝕋_1`-proper (`k = 1`) centralized fusion
filter: under `𝕋_1`-properness of `(x(0), u, Φ̄, v^{(r)}, (u, v^{(r)}))`, component-independent
Bernoulli rates `p_{j,ν}^{(r)}(t) = p_{j,r}^{(r)}(t)`, and invertible innovation covariances
`Ω_1(1), …, Ω_1(t)`, the recursive `n`-dimensional filter `x̂^{𝕋_1}(t | t)` is the optimal full WL
LLMS estimator of `x(t)` given `{y⃗(1), …, y⃗(t)}`, attains the global WL minimum MSE, and has error
pseudo-covariance `P^{𝕋_1}(t | t) = P_1(t | t)`. -/
theorem theorem1_T1_proper_filter (M : TessarinePacketDropoutModel P R ι)
    (hx0 : IsT1Proper P (fun _ : Unit ↦ M.x0))
    (hu : IsT1Proper P M.u)
    (hF : ∀ t, M.F t 1 = 0 ∧ M.F t 2 = 0 ∧ M.F t 3 = 0)
    (hv : ∀ r, IsT1Proper P (M.v r))
    (huv : ∀ r, IsCrossT1Proper P M.u (M.v r))
    (hp : ∀ r t μ j, M.prob r t μ j = M.prob r t 0 j)
    (t : ℕ) (ht : 1 ≤ t)
    (hUnit : ∀ s, 1 ≤ s → s ≤ t → IsUnit (M.matOmegaK 1 (by decide) M.matPiK1 s)) :
    IsLLMSProj P (M.state t) (M.stackedObsFull t)
      (M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t) ∧
    pseudoCorr P
      (fun ω ↦ M.state t ω - M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t ω)
      (fun ω ↦ M.state t ω - M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t ω) =
      M.matPTkFil 1 (by decide) (by decide) M.matPiK1 t ∧
    (∀ H : Matrix ι (Fin t × R × Fin 4 × ι) Tessarine,
      mse P (M.state t) (M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t) ≤
        mse P (M.state t) (fun ω ↦ H *ᵥ M.stackedObsFull t ω)) ∧
    IsLLMSProj P (M.stateK 1 (by decide) (t + 1)) (M.stackedObsK 1 (by decide) t)
      (M.hatXKPred 1 (by decide) M.matPiK1 (t + 1)) ∧
    pseudoCorr P
      (fun ω ↦ M.stateK 1 (by decide) (t + 1) ω - M.hatXKPred 1 (by decide) M.matPiK1 (t + 1) ω)
      (fun ω ↦ M.stateK 1 (by decide) (t + 1) ω - M.hatXKPred 1 (by decide) M.matPiK1 (t + 1) ω) =
      M.matPKPred 1 (by decide) M.matPiK1 (t + 1) := by
  obtain ⟨_, _, hxy_bd, hyy_bd⟩ := M.prop1_joint_T1 hx0 hu hF hv huv hp
  have hPhi : ∀ (s : ℕ) (a : Fin 1) (b : Fin 4) (i j : ι), 1 ≤ b.val →
      barPhi (M.F s) (Fin.castLE (by decide) a, i) (b, j) = 0 := fun s a b i j hb ↦
    (isBlockDiagT1_barPhi_iff (M.F s)).2 (hF s) (Fin.castLE (by decide) a) b i j
      (by intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
  obtain ⟨hfil, hpred, hPfil, hPpred, _, _, _⟩ :=
    M.theorem1_centralized_filter_reduced 1 (by decide) M.matPiK1 hPhi
      (fun s _ ↦ M.matBarPiK_one_eq s (fun r μ j ↦ hp r s μ j))
      (fun s _ ↦ M.matPiK1_isHermitian s) t ht hUnit
  obtain ⟨hwl, hPTk, hmse⟩ := M.wl_lift_and_extract 1 (by decide) (by decide) M.matPiK1 t
    (fun s a b r i j hb ↦ hxy_bd t s (Fin.castLE (by decide) a) b r i j
      (by intro heq; have hval := congrArg Fin.val heq; simp at hval; omega))
    (fun s₁ s₂ r₁ r₂ a b i j hb ↦ hyy_bd s₁ s₂ r₁ r₂ (Fin.castLE (by decide) a) b i j
      (by intro heq; have hval := congrArg Fin.val heq; simp at hval; omega))
    hfil hPfil
  exact ⟨hwl, hPTk, hmse, hpred, hPpred⟩

/-- Full widely linear (WL) LLMS optimality of the `𝕋_2`-proper (`k = 2`) centralized fusion
filter: under `𝕋_2`-properness of `(x(0), u, Φ̄, v^{(r)}, (u, v^{(r)}))`, the paired Bernoulli
rates `p_{j,η'}^{(r)}(t) = p_{j,r}^{(r)}(t)` and `p_{j,η''}^{(r)}(t) = p_{j,η}^{(r)}(t)`, and
invertible innovation covariances `Ω_2(1), …, Ω_2(t)`, the extracted `n`-dimensional filter
`x̂^{𝕋_2}(t | t) = [I_n, 0_n] x̂_2(t | t)` is the optimal full WL LLMS estimator of `x(t)` given
`{y⃗(1), …, y⃗(t)}`, attains the global WL minimum MSE, and has error pseudo-covariance
`P^{𝕋_2}(t | t) = [I_n, 0_n] P_2(t | t) [I_n, 0_n]ᵀ`. -/
theorem theorem1_T2_proper_filter (M : TessarinePacketDropoutModel P R ι)
    (hx0 : IsT2Proper P (fun _ : Unit ↦ M.x0))
    (hu : IsT2Proper P M.u)
    (hF : ∀ t, M.F t 2 = 0 ∧ M.F t 3 = 0)
    (hv : ∀ r, IsT2Proper P (M.v r))
    (huv : ∀ r, IsCrossT2Proper P M.u (M.v r))
    (hp02 : ∀ r t j, M.prob r t 2 j = M.prob r t 0 j)
    (hp13 : ∀ r t j, M.prob r t 3 j = M.prob r t 1 j)
    (t : ℕ) (ht : 1 ≤ t)
    (hUnit : ∀ s, 1 ≤ s → s ≤ t → IsUnit (M.matOmegaK 2 (by decide) M.matPiK2 s)) :
    IsLLMSProj P (M.state t) (M.stackedObsFull t)
      (M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t) ∧
    pseudoCorr P
      (fun ω ↦ M.state t ω - M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t ω)
      (fun ω ↦ M.state t ω - M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t ω) =
      M.matPTkFil 2 (by decide) (by decide) M.matPiK2 t ∧
    (∀ H : Matrix ι (Fin t × R × Fin 4 × ι) Tessarine,
      mse P (M.state t) (M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t) ≤
        mse P (M.state t) (fun ω ↦ H *ᵥ M.stackedObsFull t ω)) ∧
    IsLLMSProj P (M.stateK 2 (by decide) (t + 1)) (M.stackedObsK 2 (by decide) t)
      (M.hatXKPred 2 (by decide) M.matPiK2 (t + 1)) ∧
    pseudoCorr P
      (fun ω ↦ M.stateK 2 (by decide) (t + 1) ω - M.hatXKPred 2 (by decide) M.matPiK2 (t + 1) ω)
      (fun ω ↦ M.stateK 2 (by decide) (t + 1) ω - M.hatXKPred 2 (by decide) M.matPiK2 (t + 1) ω) =
      M.matPKPred 2 (by decide) M.matPiK2 (t + 1) := by
  obtain ⟨_, _, hxy_bd, hyy_bd⟩ := M.prop1_joint_T2 hx0 hu hF hv huv hp02 hp13
  have hPhi : ∀ (s : ℕ) (a : Fin 2) (b : Fin 4) (i j : ι), 2 ≤ b.val →
      barPhi (M.F s) (Fin.castLE (by decide) a, i) (b, j) = 0 := fun s a b i j hb ↦
    (isBlockDiagT2_barPhi_iff (M.F s)).2 (hF s) (Fin.castLE (by decide) a) b i j
      (by
        dsimp only
        have ha : (Fin.castLE (by decide) a : Fin 4).val < 2 := a.isLt
        omega)
  obtain ⟨hfil, hpred, hPfil, hPpred, _, _, _⟩ :=
    M.theorem1_centralized_filter_reduced 2 (by decide) M.matPiK2 hPhi
      (fun s _ ↦ M.matBarPiK_two_eq s (fun r j ↦ hp02 r s j) (fun r j ↦ hp13 r s j))
      (fun s _ ↦ M.matPiK2_isHermitian s) t ht hUnit
  obtain ⟨hwl, hPTk, hmse⟩ := M.wl_lift_and_extract 2 (by decide) (by decide) M.matPiK2 t
    (fun s a b r i j hb ↦ hxy_bd t s (Fin.castLE (by decide) a) b r i j
      (by dsimp only; have ha : (Fin.castLE (by decide) a : Fin 4).val < 2 := a.isLt; omega))
    (fun s₁ s₂ r₁ r₂ a b i j hb ↦ hyy_bd s₁ s₂ r₁ r₂ (Fin.castLE (by decide) a) b i j
      (by dsimp only; have ha : (Fin.castLE (by decide) a : Fin 4).val < 2 := a.isLt; omega))
    hfil hPfil
  exact ⟨hwl, hPTk, hmse, hpred, hPpred⟩

end MainTheorems

end TessarinePacketDropoutModel

end Papers.arxiv_2410_14378
