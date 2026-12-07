module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.ExamplesMultiOcf
public import Papers.arxiv_2608_18804.GeneralSystemOCF
public import Papers.arxiv_2608_18804.MultiOutputGeneralOCF

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.VectorField

/-!
# Formalization Notes Counterexamples

Compiling counterexamples for mathematical inaccuracies identified in the compiled source
`FMCF_arXiv.tex` (`arXiv:2608.18804v1`):

- `erratum_printedBlockStart_counterexample` (`FMCF_arXiv.tex:663`): printed formula
  `s_i = (v - 1) i + 1` instead of `s_i = v (i - 1) + 1`.
- `erratum_spacecraftB1_counterexample` (`FMCF_arXiv.tex:888--890`): printed claim
  `B_{k, 1}(y) = 0` for all `k = 1, 2, 3` in the spacecraft relative motion example, omitting the
  nonzero Coriolis terms `B_{0, 1}(y) = (2 ω_n / m) y₂` and `B_{1, 1}(y) = -(2 ω_n / m) y₁`.
- `erratum_appC_sameIndexComm_counterexample`, `erratum_appC_sameIndexComm_not_multiOCF`,
  `erratum_appC_underdeterminedTau_counterexample`, and `erratum_appC_repaired_tau_unique`
  (`FMCF_arXiv.tex:1128`): Appendix C prints `[τ_{ik}, τ_{jk}] = 0` (same second index `k` rather
  than `[τ_{ik}, τ_{jm}] = 0` for all `k, m = 1, ..., v`) and omits cross-channel orthogonality
  `δ_{m, i}` in the defining linear system for `τ_{i1}`, repaired in
  `lem_multi_ocf_iff_observability_and_commuting`.

Note that the Section 5.1 Frobenius frame counterexample (`erratum_exampleSingleTau_counterexample`,
`FMCF_arXiv.tex:798--800`) resides alongside `exampleSingleP` in `ExamplesSingle.lean`.

## Source correspondence

- `FMCF_arXiv.tex` §4 (`(663)`, `(709)`), §5.2 (`(888)`--`(890)`), Appendix C (`(1128)`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix

/-! ### Erratum 1: Printed Block-Start Index Formula (`FMCF_arXiv.tex:663`) -/

/-- Block-start index formula `s_i = (v - 1) i + 1` as printed at `FMCF_arXiv.tex:663`
(1-based block index `i ≥ 1`), contrasting with the consistent formula `s_i = v (i - 1) + 1`
(0-based `multiBlockStart v a = v * a`). -/
def paperPrintedBlockStart (v i : ℕ) : ℕ :=
  (v - 1) * i + 1

@[simp]
theorem paperPrintedBlockStart_apply (v i : ℕ) :
    paperPrintedBlockStart v i = (v - 1) * i + 1 := by
  unfold paperPrintedBlockStart
  rfl

/-- Compiling counterexample for `FMCF_arXiv.tex:663` (`v = 3, ω = 3, n = 9`):
1. `paperPrintedBlockStart 3 1 = 3 ≠ 1` (first block fails to start at state index `1`),
2. `paperPrintedBlockStart 3 2 = 5`, giving offset `5 - 5 = 0 ≠ 1` at `i = 5` and contradicting
   `FMCF_arXiv.tex:709` (`î = i - s_{a(5)} = 1`, which requires `s_2 = 3 * (2 - 1) + 1 = 4`),
3. `paperPrintedBlockStart 3 1 + 2 = paperPrintedBlockStart 3 2` (block 1 overlaps block 2 at
   state index `5`). -/
theorem erratum_printedBlockStart_counterexample :
    paperPrintedBlockStart 3 1 = 3 ∧
    paperPrintedBlockStart 3 1 ≠ 1 ∧
    paperPrintedBlockStart 3 2 = 5 ∧
    5 - paperPrintedBlockStart 3 2 ≠ 1 ∧
    5 - (multiBlockStart 3 1 + 1) = 1 ∧
    paperPrintedBlockStart 3 1 + 2 = paperPrintedBlockStart 3 2 := by
  simp only [multiBlockStart_def]
  decide

/-! ### Erratum 3: Spacecraft `B_{k, 1}` Coriolis Terms (`FMCF_arXiv.tex:888--890`) -/

/-- Compiling counterexample for `FMCF_arXiv.tex:888--890` under the physical Section 5.2
parameters (`m > 0`, `G > 0`, `M > 0`, `R_e > 0`, `ω_n = √(G M / R_e³)`):
1. `2 * ω_n / m > 0`,
2. `B_{0, 1}(y) ≠ 0` whenever `y₂ ≠ 0`, and `B_{1, 1}(y) ≠ 0` whenever `y₁ ≠ 0`,
3. No choice of output-only functions `B_{k, 0}(y)` with `B_{k, 1} = 0` can realize `spacecraftP`
   on `spacecraftOrbitalDomain R_e`, because `p₁(x)` depends strictly on velocity `v₂ = x₄`. -/
theorem erratum_spacecraftB1_counterexample
    {m G M R_e ω_n : ℝ} (hm : 0 < m) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R_e)
    (hω : ω_n = Real.sqrt (G * M / R_e ^ 3)) :
    0 < 2 * ω_n / m ∧
    (∀ y : Fin 3 → ℝ, y 1 ≠ 0 →
      multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 0 1 y ≠ 0) ∧
    (∀ y : Fin 3 → ℝ, y 0 ≠ 0 →
      multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 1 1 y ≠ 0) ∧
    ¬ ∃ B₀ : Fin 3 → (Fin 3 → ℝ) → ℝ,
      ∀ k : Fin 3, ∀ x ∈ spacecraftOrbitalDomain R_e,
        spacecraftP m G M R_e ω_n k x = B₀ k (multiOutputProj 3 2 (by decide) x) := by
  have hω_pos : 0 < ω_n := by
    rw [hω]
    exact Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < 2 * ω_n / m := by positivity
  have hc_ne : 2 * ω_n / m ≠ 0 := ne_of_gt hc_pos
  refine ⟨hc_pos, ?_, ?_, ?_⟩
  · intro y hy1
    rw [multiPascalHessianB_spacecraftP_one_zero]
    exact mul_ne_zero hc_ne hy1
  · intro y hy0
    rw [multiPascalHessianB_spacecraftP_one_one]
    exact mul_ne_zero (neg_ne_zero.mpr hc_ne) hy0
  · rintro ⟨B₀, hB₀⟩
    let x₀ : Fin 6 → ℝ := 0
    let x₁ : Fin 6 → ℝ := ![0, 0, 0, 1, 0, 0]
    have hx₀_mem : x₀ ∈ spacecraftOrbitalDomain R_e := by
      rw [mem_spacecraftOrbitalDomain, spacecraftRadiusSq_apply]
      simpa [x₀] using sq_pos_of_pos hR
    have hx₁_mem : x₁ ∈ spacecraftOrbitalDomain R_e := by
      rw [mem_spacecraftOrbitalDomain, spacecraftRadiusSq_apply]
      simpa [x₁] using sq_pos_of_pos hR
    have hproj_eq : multiOutputProj 3 2 (by decide) x₀ = multiOutputProj 3 2 (by decide) x₁ := by
      ext a
      fin_cases a <;> simp [multiOutputProj_apply, x₀, x₁]
    have hp_eq : spacecraftP m G M R_e ω_n 0 x₁ = spacecraftP m G M R_e ω_n 0 x₀ := by
      rw [hB₀ 0 x₁ hx₁_mem, hB₀ 0 x₀ hx₀_mem, hproj_eq]
    have hsq_eq : spacecraftRadiusSq R_e x₁ = spacecraftRadiusSq R_e x₀ := by
      simp [spacecraftRadiusSq_apply, x₀, x₁]
    have hdiff : spacecraftP m G M R_e ω_n 0 x₁ - spacecraftP m G M R_e ω_n 0 x₀ =
        2 * ω_n / m := by
      simp only [spacecraftP_zero, hsq_eq]
      simp only [x₀, x₁, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hp_eq, sub_self] at hdiff
    exact hc_ne hdiff.symm

/-! ### Erratum 4: Appendix C Multi-Output OCF Condition (`FMCF_arXiv.tex:1128`) -/

/-- Counterexample nonlinearity `p(x) = x₂²` for `ω = 1, v = 2` (`n = 2`) violating the Pascal--
Hessian condition (`∂²p/∂x₂² = 2 ≠ 0`) while trivially satisfying the printed same-index
commutativity condition `[τ_{ik}, τ_{jk}] = 0` at `FMCF_arXiv.tex:1128`. -/
def appCCounterexampleP (x : Fin 2 → ℝ) : ℝ :=
  x 1 ^ 2

@[simp]
theorem appCCounterexampleP_apply (x : Fin 2 → ℝ) :
    appCCounterexampleP x = x 1 ^ 2 := by
  unfold appCCounterexampleP
  rfl

theorem appCCounterexampleP_contDiff :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) appCCounterexampleP := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin 2 → ℝ ↦ x 1) :=
    contDiff_pi.mp contDiff_id 1
  have hfn : appCCounterexampleP = fun x : Fin 2 → ℝ ↦ x 1 ^ 2 :=
    funext appCCounterexampleP_apply
  rw [hfn]
  exact h1.pow 2

private lemma fderiv_pi_eval_errata {n : ℕ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hg : DifferentiableAt ℝ g x) (i : Fin n) (u : Fin n → ℝ) :
    (fderiv ℝ g x u) i = fderiv ℝ (fun y ↦ g y i) x u := by
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  exact (DFunLike.congr_fun (proj.hasFDerivAt.comp x hg.hasFDerivAt).fderiv u).symm

private lemma partialCoord_appCCounterexampleP_one (x : Fin 2 → ℝ) :
    partialCoord 1 appCCounterexampleP x = 2 * x 1 := by
  rw [partialCoord_def]
  have hd1 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := x)
  have hd := hd1.pow 2
  have hfn : appCCounterexampleP = fun y : Fin 2 → ℝ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 y) ^ 2 :=
    funext appCCounterexampleP_apply
  rw [hfn, hd.fderiv]
  simp

private lemma obsCodistributionMatrix_appCCounterexample (χ : Fin 2 → ℝ) :
    obsCodistributionMatrix 2 (observerVectorField 2 appCCounterexampleP) (fun x ↦ x 0) χ = 1 := by
  let f := observerVectorField 2 appCCounterexampleP
  let h : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
  have hl0 : iterLieDeriv 0 f h = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 := by
    rw [iterLieDeriv_zero]
    rfl
  have hl1 : iterLieDeriv 1 f h = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
    ext x
    rw [iterLieDeriv_succ, iterLieDeriv_zero, lieDeriv_def]
    have hproj0 : h = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 := rfl
    rw [hproj0, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.proj_apply]
    exact observerVectorField_apply_lt appCCounterexampleP x 0 (by decide)
  ext r j
  rw [obsCodistributionMatrix_apply, partialCoord_def]
  fin_cases r <;> dsimp only
  · change fderiv ℝ (iterLieDeriv 0 f h) χ (Pi.single j 1) = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j
    rw [hl0, ContinuousLinearMap.fderiv]
    by_cases hj : j = 0
    · subst hj; simp
    · have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1; simp
  · change fderiv ℝ (iterLieDeriv 1 f h) χ (Pi.single j 1) = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j
    rw [hl1, ContinuousLinearMap.fderiv]
    by_cases hj : j = 0
    · subst hj; simp
    · have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1; simp

/-- The `(ω = 1, v = 2)` counterexample system `(f_p, x₁)` has full observability rank `2`
everywhere on `ℝ²`. -/
theorem appCCounterexample_hasFullObservabilityRank :
    HasFullObservabilityRank 2 (observerVectorField 2 appCCounterexampleP)
      (fun x ↦ x 0) Set.univ := by
  rw [hasFullObservabilityRank_def]
  intro χ _
  rw [obsCodistributionMatrix_appCCounterexample χ, Matrix.det_one]
  norm_num

private lemma generalTauVec_appCCounterexample_eq (k : ℕ) :
    generalTauVec 2 (observerVectorField 2 appCCounterexampleP) (fun x ↦ x 0) k =
      observerTauVec 2 appCCounterexampleP k := by
  induction k with
  | zero =>
    ext χ i
    rw [generalTauVec_zero, observerTauVec_zero, dite_eq_left (by decide),
      dite_eq_left (by decide), obsCodistributionMatrix_appCCounterexample χ,
      inv_one, Matrix.one_mulVec]
  | succ k ih =>
    rw [generalTauVec_succ_fn, observerTauVec_succ_fn, ih]

private lemma appCCounterexample_tau_zero (χ : Fin 2 → ℝ) :
    generalTauVec 2 (observerVectorField 2 appCCounterexampleP) (fun x ↦ x 0) 0 χ = ![0, 1] := by
  rw [generalTauVec_appCCounterexample_eq, observerTauVec_zero, dite_eq_left (by decide)]
  ext i
  fin_cases i <;> simp

private lemma appCCounterexample_tau_one (χ : Fin 2 → ℝ) :
    generalTauVec 2 (observerVectorField 2 appCCounterexampleP) (fun x ↦ x 0) 1 χ =
      ![1, 2 * χ 1] := by
  rw [generalTauVec_appCCounterexample_eq, observerTauVec_succ, VectorField.lieBracket_eq]
  dsimp only
  have h0 : observerTauVec 2 appCCounterexampleP 0 = fun _ ↦ (![0, 1] : Fin 2 → ℝ) := by
    ext y i
    have h := appCCounterexample_tau_zero y
    rw [generalTauVec_appCCounterexample_eq] at h
    exact congrFun h i
  have hfd0 : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (![0, 1] : Fin 2 → ℝ)) χ = 0 :=
    (hasFDerivAt_const _ χ).fderiv
  rw [h0, hfd0, zero_apply, sub_zero]
  have hf_diff : DifferentiableAt ℝ (observerVectorField 2 appCCounterexampleP) χ :=
    (contDiff_observerVectorField appCCounterexampleP_contDiff).contDiffAt.differentiableAt
      (by simp)
  ext i
  rw [fderiv_pi_eval_errata hf_diff i (![0, 1] : Fin 2 → ℝ)]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hfn : (fun y : Fin 2 → ℝ ↦ observerVectorField 2 appCCounterexampleP y 0) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
      ext y
      exact observerVectorField_apply_lt appCCounterexampleP y 0 (by decide)
    rw [hfn, ContinuousLinearMap.fderiv]
    simp
  · have hfn : (fun y : Fin 2 → ℝ ↦ observerVectorField 2 appCCounterexampleP y 1) =
        appCCounterexampleP := by
      ext y
      exact observerVectorField_apply_last (by decide) appCCounterexampleP y
    have hpi : (![0, 1] : Fin 2 → ℝ) = Pi.single 1 1 := by
      ext j
      fin_cases j <;> simp
    rw [hfn, hpi, ← partialCoord_def, partialCoord_appCCounterexampleP_one]
    simp

/-- Compiling counterexample for the involutivity condition printed at `FMCF_arXiv.tex:1128`
(`ω = 1, v = 2, n = 2`, `f = observerVectorField 2 (fun x ↦ x 1 ^ 2)`, `h(x) = x 0`):
1. The system has full observability rank `2` everywhere (`HasFullObservabilityRank`),
2. The printed same-index condition `[τ_{ik}, τ_{jk}] = 0` holds for all `i, j : Fin 1` and
   `k : Fin 2`,
3. Yet the cross-index bracket `[τ_{0,0}, τ_{0,1}] = [0, 2]ᵀ ≠ 0` everywhere,
4. `appCCounterexampleP` fails both `SatisfiesPascalHessian 2` and
   `SatisfiesMultiPascalHessian 1 2`,
5. The system is not transformable into OCF (`¬ IsTransformableToOCF`). -/
theorem erratum_appC_sameIndexComm_counterexample :
    let f := observerVectorField 2 appCCounterexampleP
    let h : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    let τ : Fin 1 → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ k ↦ generalTauVec 2 f h k.val
    HasFullObservabilityRank 2 f h Set.univ ∧
    (∀ i j : Fin 1, ∀ k : Fin 2, ∀ χ : Fin 2 → ℝ,
      VectorField.lieBracket ℝ (τ i k) (τ j k) χ = 0) ∧
    (∀ χ : Fin 2 → ℝ, VectorField.lieBracket ℝ (τ 0 0) (τ 0 1) χ = ![0, 2] ∧
      VectorField.lieBracket ℝ (τ 0 0) (τ 0 1) χ ≠ 0) ∧
    ¬ SatisfiesPascalHessian 2 appCCounterexampleP Set.univ ∧
    ¬ SatisfiesMultiPascalHessian 1 2 (by decide) (fun _ ↦ appCCounterexampleP) Set.univ ∧
    ¬ IsTransformableToOCF 2 f h Set.univ := by
  intro f h τ
  have hbr : ∀ χ : Fin 2 → ℝ, VectorField.lieBracket ℝ (τ 0 0) (τ 0 1) χ = ![0, 2] := by
    intro χ
    rw [VectorField.lieBracket_eq]
    dsimp only [τ]
    simp only [Fin.val_zero, Fin.val_one]
    have h0 : generalTauVec 2 f h 0 = fun _ : Fin 2 → ℝ ↦ (![0, 1] : Fin 2 → ℝ) :=
      funext appCCounterexample_tau_zero
    have h1 : generalTauVec 2 f h 1 = fun y : Fin 2 → ℝ ↦ ![1, 2 * y 1] :=
      funext appCCounterexample_tau_one
    have hfd0 : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (![0, 1] : Fin 2 → ℝ)) χ = 0 :=
      (hasFDerivAt_const _ χ).fderiv
    rw [h0, h1, hfd0, zero_apply, sub_zero]
    have hf_diff : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (![1, 2 * y 1] : Fin 2 → ℝ)) χ := by
      refine differentiableAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact differentiableAt_const _
      · exact
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt.const_mul
            2
    ext i
    rw [fderiv_pi_eval_errata hf_diff i (![0, 1] : Fin 2 → ℝ)]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hfn : (fun y : Fin 2 → ℝ ↦ (![1, 2 * y 1] : Fin 2 → ℝ) 0) =
          fun _ : Fin 2 → ℝ ↦ (1 : ℝ) := rfl
      have hfd : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) χ = 0 :=
        (hasFDerivAt_const (1 : ℝ) χ).fderiv
      rw [hfn, hfd, zero_apply]
      simp
    · let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
        (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
      have hfn : (fun y : Fin 2 → ℝ ↦ (![1, 2 * y 1] : Fin 2 → ℝ) 1) = L := by
        ext y
        simp [L]
      rw [hfn, L.fderiv]
      simp [L]
  have hbr_ne : ∀ χ : Fin 2 → ℝ, VectorField.lieBracket ℝ (τ 0 0) (τ 0 1) χ ≠ 0 := by
    intro χ heq
    have h2 := congrFun ((hbr χ).symm.trans heq) 1
    norm_num at h2
  have hpart2 : secondPartialCoord (1 : Fin 2) 1 appCCounterexampleP 0 = 2 := by
    rw [secondPartialCoord_def]
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hfn : partialCoord 1 appCCounterexampleP = L := by
      ext y
      simp [L, partialCoord_appCCounterexampleP_one]
    rw [partialCoord_def, hfn, L.fderiv]
    simp [L]
  have hnot_ph : ¬ SatisfiesPascalHessian 2 appCCounterexampleP Set.univ := by
    intro hph
    rw [satisfiesPascalHessian_def] at hph
    have h11 := hph 0 (Set.mem_univ _) 1 1
    simp only [Fin.val_one, Nat.reduceAdd, lt_self_iff_false, ↓reduceDIte] at h11
    linarith
  have hnot_mph :
      ¬ SatisfiesMultiPascalHessian 1 2 (by decide) (fun _ ↦ appCCounterexampleP) Set.univ := by
    intro hmph
    rw [satisfiesMultiPascalHessian_def] at hmph
    have h11 := hmph 0 0 (Set.mem_univ _) 1 1
    dsimp only at h11
    simp only [Fin.val_one, lt_self_iff_false, ↓reduceDIte] at h11
    linarith
  have hnot_ocf : ¬ IsTransformableToOCF 2 f h Set.univ := by
    intro hocf
    have hcomm := ((lem_ocf_iff_observability_and_commuting (by decide) isOpen_univ
      (contDiff_observerVectorField appCCounterexampleP_contDiff).contDiffOn
      (contDiff_pi.mp contDiff_id 0).contDiffOn).mp hocf).2
    exact hbr_ne 0 (hcomm 0 1 0 (Set.mem_univ _))
  refine ⟨appCCounterexample_hasFullObservabilityRank, ?_, ?_, hnot_ph, hnot_mph, hnot_ocf⟩
  · intro i j k χ
    have hij : i = j := Subsingleton.elim i j
    subst hij
    rw [VectorField.lieBracket_eq]
    dsimp only
    rw [sub_self]
  · intro χ
    exact ⟨hbr χ, hbr_ne χ⟩

/-- Compiling witness for the missing cross-channel Kronecker orthogonality in the linear system
`⟨d(L_f^ℓ h_i), τ_{i1}⟩ = δ_{ℓ, v-1}` at `FMCF_arXiv.tex:1128` (`ω = 2, v = 1, n = 2`,
`f = 0`, `h_i(x) = x_i`):
- Without cross-channel conditions (`m ≠ i`), `τ₁'(x) = [1, x₂]ᵀ` also solves the printed
  equation for `i = 1`, yet fails to commute with `τ₂(x) = [0, 1]ᵀ` (`[τ₁', τ₂] = [0, -1]ᵀ ≠ 0`);
- Enforcing cross-channel orthogonality `⟨d(L_f^ℓ h_m), τ_{i1}⟩ = δ_{m, i} δ_{ℓ, v-1}` uniquely
  determines `τ₁(x) = [1, 0]ᵀ`. -/
theorem erratum_appC_underdeterminedTau_counterexample :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
    let h : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
    let τ₁' : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![1, x 1]
    let τ₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![0, 1]
    (∀ x : Fin 2 → ℝ, ∀ ℓ : Fin 1,
      fderiv ℝ (iterLieDeriv ℓ.val f (h 0)) x (τ₁' x) = if ℓ.val + 1 = 1 then 1 else 0) ∧
    (∀ x : Fin 2 → ℝ, VectorField.lieBracket ℝ τ₁' τ₂ x = ![0, -1] ∧
      VectorField.lieBracket ℝ τ₁' τ₂ x ≠ 0) ∧
    (∀ (x : Fin 2 → ℝ) (v : Fin 2 → ℝ),
      (∀ m : Fin 2, ∀ ℓ : Fin 1,
        fderiv ℝ (iterLieDeriv ℓ.val f (h m)) x v =
          if m = 0 ∧ ℓ.val + 1 = 1 then 1 else 0) ↔ v = ![1, 0]) := by
  intro f h τ₁' τ₂
  have hderiv : ∀ (m : Fin 2) (x v : Fin 2 → ℝ),
      fderiv ℝ (iterLieDeriv 0 f (h m)) x v = v m := by
    intro m x v
    have hm : h m = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m := rfl
    rw [iterLieDeriv_zero, hm, ContinuousLinearMap.fderiv]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x ℓ
    have hℓ : ℓ = ⟨0, by decide⟩ := Subsingleton.elim ℓ _
    subst hℓ
    rw [hderiv 0 x (τ₁' x)]
    simp [τ₁']
  · intro x
    have hbr : VectorField.lieBracket ℝ τ₁' τ₂ x = ![0, -1] := by
      rw [VectorField.lieBracket_eq]
      dsimp only
      have hfd2 : fderiv ℝ τ₂ x = 0 := (hasFDerivAt_const (![0, 1] : Fin 2 → ℝ) x).fderiv
      rw [hfd2, zero_apply, zero_sub]
      have hdiff1 : DifferentiableAt ℝ τ₁' x := by
        refine differentiableAt_pi.mpr fun i ↦ ?_
        fin_cases i
        · exact differentiableAt_const _
        · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
      ext i
      rw [Pi.neg_apply, fderiv_pi_eval_errata hdiff1 i (![0, 1] : Fin 2 → ℝ)]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have hfn : (fun y : Fin 2 → ℝ ↦ τ₁' y 0) = fun _ : Fin 2 → ℝ ↦ (1 : ℝ) := rfl
        have hfd : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) x = 0 :=
          (hasFDerivAt_const (1 : ℝ) x).fderiv
        rw [hfn, hfd, zero_apply]
        simp
      · have hfn : (fun y : Fin 2 → ℝ ↦ τ₁' y 1) =
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := rfl
        rw [hfn, ContinuousLinearMap.fderiv]
        simp
    refine ⟨hbr, fun heq ↦ ?_⟩
    have h1 := congrFun (hbr.symm.trans heq) 1
    norm_num at h1
  · intro x v
    constructor
    · intro hv
      have hv0 := hv 0 ⟨0, by decide⟩
      have hv1 := hv 1 ⟨0, by decide⟩
      rw [hderiv 0 x v] at hv0
      rw [hderiv 1 x v] at hv1
      ext i
      fin_cases i <;> simp [hv0, hv1]
    · rintro rfl m ℓ
      have hℓ : ℓ = ⟨0, by decide⟩ := Subsingleton.elim ℓ _
      subst hℓ
      rw [hderiv m x ![1, 0]]
      fin_cases m <;> simp

/-- Companion multi-output OCF non-transformability witness for the Appendix C same-index
involutivity counterexample (`FMCF_arXiv.tex:1128`, `ω = 1, v = 2, n = 2`): the smooth observer
system `(multiObserverVectorField 1 2 (by decide) (fun _ ↦ appCCounterexampleP),
fun a y ↦ multiOutputProj 1 2 (by decide) y a)` is not transformable into Kronecker-structured
multi-output OCF (`¬ IsTransformableToMultiOCF`) on `Set.univ`. -/
theorem erratum_appC_sameIndexComm_not_multiOCF :
    ¬ IsTransformableToMultiOCF 1 2
      (multiObserverVectorField 1 2 (by decide) (fun _ ↦ appCCounterexampleP))
      (fun a y ↦ multiOutputProj 1 2 (by decide) y a) Set.univ := by
  rw [thm_multiObserver_ocf_iff_pascalHessian 1 2 (by decide) isOpen_univ
    (fun _ ↦ appCCounterexampleP_contDiff.contDiffOn)]
  exact erratum_appC_sameIndexComm_counterexample.2.2.2.2.1

/-- Companion uniqueness witness for the repaired Appendix C `n × n` linear system
(`FMCF_arXiv.tex:1128`, `ω = 2, v = 1, n = 2`, `f = 0`, `h_i(x) = x_i`): the system has full
multi-output observability rank on `Set.univ`, and `multiGeneralTauVec 2 1 (by decide) f h i 0 x`
is the unique solution of the cross-channel Kronecker system
`⟨d(L_f^ℓ h_m)(x), w⟩ = δ_{m, i} δ_{ℓ, 0}`, evaluating to `![1, 0]` for `i = 0` and `![0, 1]`
for `i = 1`. -/
theorem erratum_appC_repaired_tau_unique :
    let f : (Fin (2 * 1) → ℝ) → (Fin (2 * 1) → ℝ) := fun _ ↦ 0
    let h : Fin 2 → (Fin (2 * 1) → ℝ) → ℝ := fun i x ↦ x i
    HasFullMultiObservabilityRank 2 1 (by decide) f h Set.univ ∧
    (∀ (x : Fin (2 * 1) → ℝ) (i : Fin 2) (w : Fin (2 * 1) → ℝ),
      (∀ (m : Fin 2) (ℓ : Fin 1),
        fderiv ℝ (iterLieDeriv ℓ.val f (h m)) x w =
          if m = i ∧ ℓ.val + 1 = 1 then 1 else 0) ↔
        w = multiGeneralTauVec 2 1 (by decide) f h i 0 x) ∧
    (∀ x : Fin (2 * 1) → ℝ,
      multiGeneralTauVec 2 1 (by decide) f h 0 0 x = ![1, 0] ∧
      multiGeneralTauVec 2 1 (by decide) f h 1 0 x = ![0, 1]) := by
  intro f h
  have hderiv : ∀ (m : Fin 2) (x v : Fin (2 * 1) → ℝ),
      fderiv ℝ (iterLieDeriv 0 f (h m)) x v = v m := by
    intro m x v
    have hm : h m = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * 1) ↦ ℝ) m := rfl
    rw [iterLieDeriv_zero, hm, ContinuousLinearMap.fderiv]
    rfl
  have hObs : HasFullMultiObservabilityRank 2 1 (by decide) f h Set.univ := by
    rw [hasFullMultiObservabilityRank_def]
    intro x _
    have hmat : multiObsCodistributionMatrix 2 1 (by decide) f h x = 1 := by
      ext i j
      rw [multiObsCodistributionMatrix_apply, partialCoord_def]
      have hi_div : i.val / 1 = i.val := Nat.div_one i.val
      have hi_mod : i.val % 1 = 0 := Nat.mod_one i.val
      simp only [hi_mod]
      rw [hderiv ⟨i.val / 1, by omega⟩ x (Pi.single j 1), Pi.single_apply, Matrix.one_apply]
      have hfin : (⟨i.val / 1, by omega⟩ : Fin 2) = i := Fin.ext hi_div
      rw [hfin]
    rw [hmat, Matrix.det_one]
    exact one_ne_zero
  refine ⟨hObs, fun x i w ↦ multiGeneralTauVec_zero_unique (by decide) hObs (Set.mem_univ x) i w,
    fun x ↦ ⟨?_, ?_⟩⟩
  · symm
    rw [← multiGeneralTauVec_zero_unique (by decide) hObs (Set.mem_univ x) 0 ![1, 0]]
    intro m ℓ
    have hℓ : ℓ = ⟨0, by decide⟩ := Subsingleton.elim ℓ _
    subst hℓ
    rw [hderiv m x ![1, 0]]
    fin_cases m <;> simp
  · symm
    rw [← multiGeneralTauVec_zero_unique (by decide) hObs (Set.mem_univ x) 1 ![0, 1]]
    intro m ℓ
    have hℓ : ℓ = ⟨0, by decide⟩ := Subsingleton.elim ℓ _
    subst hℓ
    rw [hderiv m x ![0, 1]]
    fin_cases m <;> simp

end Papers.arxiv_2608_18804
