module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sebek, "Computing Left Eigenvalues
   of Quaternion Matrices", arXiv:2603.00018, https://arxiv.org/abs/2603.00018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.LeftEigenvalue
public import Papers.arxiv_2603_00018.NewtonConvergence
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Illustrative Non-Generic Phenomena in Quaternionic Left Spectra

This module formalizes all three non-generic left-spectrum phenomena in Section 7 of Sebek's
paper on computing left eigenvalues of quaternion matrices (`arXiv:2603.00018`), under standard
Lean axioms:

1. **More than $n$ isolated left eigenvalues** (`matByprodFive`): a $3 \times 3$ integer
   quaternion matrix possessing five pairwise well-separated ($\|\lambda_i - \lambda_j\| > 3$)
   isolated simple left eigenvalues in `matByprodFive.quatLeftSpectrum`, certified via exact
   pivot elimination to an eight-real-coordinate quadratic system and Banach contraction of a
   rational chord-Newton operator on five disjoint closed balls within $10^{-2}$ of the reported
   numerical candidates.
2. **Left-spectrum deficiency** (`matByprodDeficient`): a $4 \times 4$ integer quaternion matrix
   whose exact left spectrum equals $\{\lambda_1, \lambda_2\}$ of cardinality $2 < 4$, proved
   via an explicit unimodular integer similarity transformation to upper triangular form.
3. **Coexistence of a spherical component and isolated eigenvalues** (`matByprodSpherical`): a
   $4 \times 4$ integer quaternion matrix whose exact left spectrum decomposes as the union of a
   two-dimensional sphere of radius $8$ centered at
   $10 + 4\mathbf{i} - 6\mathbf{j} + 4\mathbf{k}$ in
   $\{\lambda \in \mathbb{H} \mid \mathrm{imJ}(\lambda) = -6\}$ (all non-isolated) together with
   two isolated simple left eigenvalues in $\mathrm{imJ} = -4$ and $\mathrm{imJ} = -8$.

## Main declarations

* `IsSimpleGaugedLeftEigenpair.isolated_in_quatLeftSpectrum`: isolation of simple gauged left
  eigenvalues in `Matrix.quatLeftSpectrum`.
* `matByprodFive`, `byprodFiveApprox`, `three_lt_norm_sub_byprodFiveApprox`,
  `existsUnique_zero_of_quadratic_chordNewton`, `byprodFiveEigenpair`, `byprodFiveEigenvalue`,
  `byprodFiveEigenvalue_mem_quatLeftSpectrum`,
  `isSimpleGaugedLeftEigenpair_byprodFiveEigenpair`,
  `exists_isSimpleGaugedLeftEigenpair_byprodFiveEigenvalue`,
  `norm_byprodFiveEigenvalue_sub_approx_lt`, `three_lt_norm_sub_byprodFiveEigenvalue`,
  `isolated_byprodFiveEigenvalue`, `exists_five_isolated_leftEigenvalues_matByprodFive`:
  $3 \times 3$ matrix with five certified isolated simple left eigenvalues.
* `matByprodDeficient`, `lamDef1`, `lamDef2`, `lamDef1_ne_lamDef2`,
  `matByprodDeficient_quatLeftSpectrum`, `natCard_matByprodDeficient_quatLeftSpectrum`:
  $4 \times 4$ left-spectrum-deficient matrix with exact two-point left spectrum.
* `matByprodSpherical`, `sphCenter`, `sphSphereSet`, `mem_sphSphereSet_iff`, `sphIso1`,
  `sphIso2`, `sphIso1_ne_sphIso2`, `matByprodSpherical_quatLeftSpectrum`,
  `imJ_eq_neg_six_of_mem_sphSphereSet`, `sphIso1_notMem_sphSphereSet`,
  `sphIso2_notMem_sphSphereSet`, `sphIso1_isolated_in_quatLeftSpectrum`,
  `sphIso2_isolated_in_quatLeftSpectrum`, `exists_isSimpleGaugedLeftEigenpair_sphIso1`,
  `exists_isSimpleGaugedLeftEigenpair_sphIso2`, `accPt_quatLeftSpectrum_of_mem_sphSphereSet`:
  $4 \times 4$ matrix with a spherical component and two isolated simple left eigenvalues.

## Source correspondence (`main.tex` lines 1497–1599)

* Example 18 (`\label{ex:byprod_3x3_five}`, lines 1508–1537): `matByprodFive`,
  `byprodFiveApprox`, `three_lt_norm_sub_byprodFiveApprox`, `byprodFiveEigenvalue`,
  `norm_byprodFiveEigenvalue_sub_approx_lt`,
  `exists_five_isolated_leftEigenvalues_matByprodFive`.
* Example 19 (`\label{ex:byprod_4x4_two}`, lines 1539–1566): `matByprodDeficient`, `lamDef1`,
  `lamDef2`, `matByprodDeficient_quatLeftSpectrum`,
  `natCard_matByprodDeficient_quatLeftSpectrum`.
* Example 20 (`\label{ex:byprod_spherical}`, lines 1568–1598): `matByprodSpherical`,
  `sphCenter`, `sphSphereSet`, `sphIso1`, `sphIso2`, `matByprodSpherical_quatLeftSpectrum`,
  `sphIso1_isolated_in_quatLeftSpectrum`, `sphIso2_isolated_in_quatLeftSpectrum`,
  `exists_isSimpleGaugedLeftEigenpair_sphIso1`,
  `exists_isSimpleGaugedLeftEigenpair_sphIso2`,
  `accPt_quatLeftSpectrum_of_mem_sphSphereSet`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix Topology
open Filter

namespace Papers.arxiv_2603_00018

/-! ### Topological isolation and real-similarity transport of simple gauged left eigenpairs -/

private theorem map_coe_mul_map_coe {m n p : Type*} [Fintype n] (M : Matrix m n ℝ)
    (N : Matrix n p ℝ) :
    M.map Quaternion.coe * N.map Quaternion.coe = (M * N).map Quaternion.coe :=
  Matrix.ext fun i k ↦ by
    simp only [Matrix.mul_apply, Matrix.map_apply, ← Quaternion.algebraMap_def,
      map_sum, map_mul]

private theorem map_coe_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Quaternion.coe = (1 : Matrix n n ℍ[ℝ]) :=
  Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private theorem coe_mul_comm (r : ℝ) (q : ℍ[ℝ]) : (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]) := by
  ext <;> simp <;> ring

private theorem map_coe_mulVec_left_smul {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (μ : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    M.map Quaternion.coe *ᵥ (μ • x) = μ • (M.map Quaternion.coe *ᵥ x) :=
  funext fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← mul_assoc, coe_mul_comm]

private theorem map_coe_diagonal {n : Type*} [Fintype n] [DecidableEq n] (S : (Matrix n n ℝ)ˣ)
    (μ : ℍ[ℝ]) :
    (S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe * Matrix.diagonal (fun _ ↦ μ) *
        S.1.map Quaternion.coe = Matrix.diagonal (fun _ ↦ μ) := by
  have hqd : (S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe * Matrix.diagonal (fun _ ↦ μ) =
      Matrix.of fun i k ↦ ((S⁻¹ : (Matrix n n ℝ)ˣ).1 i k : ℍ[ℝ]) * μ :=
    Matrix.ext fun i k ↦ by simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
  rw [hqd]; refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  have hmul : ∑ k : n, ((S⁻¹ : (Matrix n n ℝ)ˣ).1 i k : ℍ[ℝ]) * μ * (S.1 k j : ℍ[ℝ]) =
      (∑ k : n, ((S⁻¹ : (Matrix n n ℝ)ˣ).1 i k : ℍ[ℝ]) * (S.1 k j : ℍ[ℝ])) * μ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_assoc, ← coe_mul_comm (S.1 k j) μ, mul_assoc]
  have hij : ∑ k : n, ((S⁻¹ : (Matrix n n ℝ)ˣ).1 i k : ℍ[ℝ]) * (S.1 k j : ℍ[ℝ]) =
      (1 : Matrix n n ℍ[ℝ]) i j := by
    have hprod : (S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe * S.1.map Quaternion.coe = 1 := by
      rw [map_coe_mul_map_coe, Units.inv_mul, map_coe_one]
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hprod i) j
  rw [hmul, hij]; by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- Every simple gauged left eigenvalue is an isolated point of `A.quatLeftSpectrum`. -/
theorem IsSimpleGaugedLeftEigenpair.isolated_in_quatLeftSpectrum {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℍ[ℝ]} {j : n} {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    ∃ δ > 0, Metric.ball lamStar δ ∩ A.quatLeftSpectrum = {lamStar} := by
  obtain ⟨_, _, _, hker, _⟩ := (isSimpleGaugedLeftEigenpair_iff A j lamStar xStar).mp h
  have hnot_acc : ¬ AccPt lamStar (𝓟 A.quatLeftSpectrum) := by
    intro hacc
    have hseq : ∀ m : ℕ, ∃ lam ∈ A.quatLeftSpectrum,
        lam ≠ lamStar ∧ dist lam lamStar < 1 / ((m : ℝ) + 1) := fun m ↦ by
      obtain ⟨lam, ⟨hball, hspec⟩, hne⟩ := accPt_iff_nhds.mp hacc
        (Metric.ball lamStar (1 / ((m : ℝ) + 1))) (Metric.ball_mem_nhds lamStar (by positivity))
      exact ⟨lam, hspec, hne, Metric.mem_ball.mp hball⟩
    choose lam hlam_mem hlam_ne hlam_dist using hseq
    have hlam_tend : Tendsto lam atTop (nhds lamStar) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun m ↦ (hlam_dist m).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hex_y : ∀ m : ℕ, ∃ y : n → ℍ[ℝ], y ≠ 0 ∧ A *ᵥ y = lam m • y := fun m ↦ by
      simpa only [Matrix.mem_quatLeftSpectrum_iff, Matrix.isQuatLeftEigenpair_iff]
        using hlam_mem m
    choose y hy_ne hy_eig using hex_y
    let u : ℕ → PiLp 2 (fun _ : n ↦ ℍ[ℝ]) :=
      fun m ↦ ‖WithLp.toLp 2 (y m)‖⁻¹ • WithLp.toLp 2 (y m)
    have hu_mem : ∀ m, u m ∈ Metric.sphere (0 : PiLp 2 (fun _ : n ↦ ℍ[ℝ])) 1 := fun m ↦ by
      have hpos : 0 < ‖WithLp.toLp 2 (y m)‖ :=
        norm_pos_iff.mpr fun h0 ↦ hy_ne m (congr_arg WithLp.ofLp h0)
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨uStar, huStar_mem, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_sphere (0 : PiLp 2 (fun _ : n ↦ ℍ[ℝ])) 1).tendsto_subseq hu_mem
    have hv_tend : Tendsto (fun k ↦ (u (φ k)).ofLp) atTop (nhds uStar.ofLp) :=
      (PiLp.continuous_ofLp 2 _).continuousAt.tendsto.comp hφ_tend
    have hu_eig : ∀ m, A *ᵥ (u m).ofLp = lam m • (u m).ofLp := fun m ↦ funext fun i ↦ by
      have hi := congr_fun (hy_eig m) i
      simp only [u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Algebra.mul_smul_comm, ← Finset.smul_sum] at hi ⊢; rw [hi]
    have huStar_eig : A *ᵥ uStar.ofLp = lamStar • uStar.ofLp := by
      let mulLin : (n → ℍ[ℝ]) →ₗ[ℝ] (n → ℍ[ℝ]) :=
        { toFun := A.mulVec, map_add' := A.mulVec_add
          map_smul' := fun r v ↦ funext fun i ↦ by
            simp [Matrix.mulVec, dotProduct, Finset.smul_sum, Algebra.mul_smul_comm] }
      exact tendsto_nhds_unique
        ((mulLin.toContinuousLinearMap.continuous.tendsto uStar.ofLp).comp hv_tend)
        (((hlam_tend.comp hφ_mono.tendsto_atTop).smul hv_tend).congr
          fun k ↦ (hu_eig (φ k)).symm)
    have hshift : (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ uStar.ofLp = 0 := by
      rw [← eigenDefect_eq_sub_diagonal_mulVec, eigenDefect_eq_zero_iff]; exact huStar_eig
    obtain ⟨q, hq⟩ := (hker uStar.ofLp).mp hshift
    have hq_ne : q ≠ 0 := fun hq0 ↦ by
      have hnorm1 : ‖uStar‖ = 1 := by simpa using huStar_mem
      have hu0 : uStar = 0 := WithLp.ofLp_injective 2 (by simp [hq, hq0]); simp [hu0] at hnorm1
    have huStar_j : uStar.ofLp j ≠ 0 := by
      rw [hq, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      exact mul_ne_zero h.pivot_ne_zero hq_ne
    have hreg_tend : Tendsto (fun k ↦ regauge j (u (φ k)).ofLp) atTop (nhds xStar) := by
      rw [← show regauge j uStar.ofLp = xStar by
        rw [hq, regauge_op_smul h.pivot_ne_zero hq_ne, h.regauge_eq]]
      exact ((contDiffAt_regauge huStar_j).continuousAt.tendsto).comp hv_tend
    have hj_ev : ∀ᶠ k in atTop, (u (φ k)).ofLp j ≠ 0 :=
      (tendsto_pi_nhds.mp hv_tend j).eventually_ne huStar_j
    have hacc_pair : AccPt (lamStar, xStar) (𝓟 (gaugedDefectMap A j ⁻¹' {0})) := by
      rw [accPt_iff_nhds]; intro U hU
      have hpair_tend : Tendsto (fun k ↦ (lam (φ k), regauge j (u (φ k)).ofLp)) atTop
          (nhds (lamStar, xStar)) :=
        (hlam_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hreg_tend
      obtain ⟨k, hkU, hkj⟩ := ((hpair_tend.eventually hU).and hj_ev).exists
      refine ⟨(lam (φ k), regauge j (u (φ k)).ofLp), ⟨hkU, ?_⟩, fun heq ↦
        hlam_ne (φ k) (congr_arg Prod.fst heq)⟩
      exact gaugedDefectMap_regauge_eq_zero A hkj (hu_eig (φ k))
    exact not_bijective_gaugedJacobian_of_accPt_zero A j h.gaugedDefectMap_eq_zero hacc_pair
      h.bijective_gaugedJacobian
  rw [accPt_iff_nhds] at hnot_acc; push Not at hnot_acc
  obtain ⟨U, hU_nhds, hU_sub⟩ := hnot_acc
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨δ, hδ_pos, Set.Subset.antisymm (fun μ ⟨hball, hspec⟩ ↦
    hU_sub μ ⟨hball_sub hball, hspec⟩) ?_⟩
  rintro _ rfl; exact ⟨Metric.mem_ball_self hδ_pos, Matrix.mem_quatLeftSpectrum_iff.mpr
    ⟨xStar, Matrix.isQuatLeftEigenpair_iff.mpr
      ⟨fun h0 ↦ h.pivot_ne_zero (congr_fun h0 j), h.mulVec_eq⟩⟩⟩

private theorem isSimpleGaugedLeftEigenpair_of_conj_real_units {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℍ[ℝ]} (S : (Matrix n n ℝ)ˣ) {j : n} {lam : ℍ[ℝ]}
    {y : n → ℍ[ℝ]}
    (hT_eig : ((S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe * A *
        S.1.map Quaternion.coe) *ᵥ y = lam • y)
    (hT_ker : ∀ v : n → ℍ[ℝ], (((S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe * A *
        S.1.map Quaternion.coe) - Matrix.diagonal (fun _ ↦ lam)) *ᵥ v = 0 ↔
      ∃ q : ℍ[ℝ], v = MulOpposite.op q • y)
    (hT_range : ∀ mu : ℍ[ℝ], mu ≠ 0 → mu • y ∉ rightRange
      (((S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe * A * S.1.map Quaternion.coe) -
        Matrix.diagonal (fun _ ↦ lam)))
    (hy_real : ∀ k : n, y k = ((y k).re : ℍ[ℝ]))
    (hpos : 0 < ((S.1.map Quaternion.coe *ᵥ y) j).re) :
    IsSimpleGaugedLeftEigenpair A j lam (regauge j (S.1.map Quaternion.coe *ᵥ y)) := by
  set P : Matrix n n ℍ[ℝ] := S.1.map Quaternion.coe
  set Q : Matrix n n ℍ[ℝ] := (S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe
  set T : Matrix n n ℍ[ℝ] := Q * A * P; set u : n → ℍ[ℝ] := P *ᵥ y
  have hQP : Q * P = 1 := by rw [map_coe_mul_map_coe, Units.inv_mul, map_coe_one]
  have hPQ : P * Q = 1 := by rw [map_coe_mul_map_coe, Units.mul_inv, map_coe_one]
  have hu_real : ∀ k : n, u k = ((u k).re : ℍ[ℝ]) := fun k ↦ by
    have hk : u k = ∑ i : n, ((S.1 k i * (y i).re : ℝ) : ℍ[ℝ]) := by
      simp only [u, P, Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        conv_lhs => rw [hy_real i]; rw [← Quaternion.algebraMap_def, ← map_mul]
        rfl
    rw [hk, ← Quaternion.algebraMap_def, ← map_sum, Quaternion.algebraMap_def,
      Quaternion.re_coe]
  have huj_ne : u j ≠ 0 := fun h0 ↦ by rw [h0, Quaternion.re_zero] at hpos; linarith
  have hphase : regaugePhase j u = 1 := by
    have hnorm : ((‖u j‖ : ℝ) : ℍ[ℝ]) = u j := by
      conv_lhs => rw [hu_real j]
      rw [Quaternion.norm_coe, Real.norm_of_nonneg hpos.le, ← hu_real j]
    rw [regaugePhase_def, hnorm, inv_mul_cancel₀ huj_ne]
  have htilde : regaugeTilde j u = u := funext fun k ↦ by simp [hphase]
  set c : ℝ := regaugeScale j u; have hc_ne : c ≠ 0 := (regaugeScale_pos huj_ne).ne'
  have hreg_eq : regauge j u = c • u := by rw [regauge_def, htilde]
  have hreg_real : ∀ k : n, (regauge j u) k = (((regauge j u) k).re : ℍ[ℝ]) := fun k ↦ by
    rw [hreg_eq, Pi.smul_apply, hu_real k]; ext <;> simp
  have hu_eig : A *ᵥ u = lam • u := calc
    A *ᵥ (P *ᵥ y) = (P * Q) *ᵥ (A *ᵥ (P *ᵥ y)) := by rw [hPQ, Matrix.one_mulVec]
    _ = P *ᵥ (T *ᵥ y) := by simp only [T, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = lam • u := by rw [hT_eig, map_coe_mulVec_left_smul]
  have hT_sub : T - Matrix.diagonal (fun _ ↦ lam) =
      Q * (A - Matrix.diagonal (fun _ ↦ lam)) * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, map_coe_diagonal S lam]
  rw [isSimpleGaugedLeftEigenpair_of_real_entries hreg_real (regauge_pivot_re_pos huj_ne),
    isLiteralSimpleGaugedLeftEigenpair_iff]
  refine ⟨mulVec_regauge_of_leftEigen A lam hu_eig j, gaugeMap_regauge huj_ne,
    regauge_pivot_ne_zero huj_ne, fun v ↦ ?_, ?_⟩
  · refine ⟨fun hv ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hQv : (T - Matrix.diagonal (fun _ ↦ lam)) *ᵥ (Q *ᵥ v) = 0 := by
        rw [hT_sub]
        calc (Q * (A - Matrix.diagonal (fun _ ↦ lam)) * P) *ᵥ (Q *ᵥ v)
            = Q *ᵥ ((A - Matrix.diagonal (fun _ ↦ lam)) *ᵥ ((P * Q) *ᵥ v)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hPQ, Matrix.one_mulVec, hv, Matrix.mulVec_zero]
      obtain ⟨q, hq⟩ := (hT_ker (Q *ᵥ v)).mp hQv; refine ⟨c⁻¹ • q, ?_⟩
      rw [show v = P *ᵥ (MulOpposite.op q • y) by
        rw [← Matrix.one_mulVec v, ← hPQ, ← Matrix.mulVec_mulVec, hq], mulVec_op_smul, hreg_eq]
      funext k
      simp only [u, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hc_ne,
        one_smul]
    · rw [hq, mulVec_op_smul, ← eigenDefect_eq_sub_diagonal_mulVec,
        (eigenDefect_eq_zero_iff A lam _).mpr (mulVec_regauge_of_leftEigen A lam hu_eig j),
        smul_zero]
  · rw [mem_rightRange_iff]; rintro ⟨w, hw⟩
    refine hT_range 1 one_ne_zero (mem_rightRange_iff.mpr ⟨c⁻¹ • (Q *ᵥ w), ?_⟩)
    have hsmul : ∀ (M : Matrix n n ℍ[ℝ]) (r : ℝ) (z : n → ℍ[ℝ]), M *ᵥ (r • z) = r • (M *ᵥ z) :=
      fun M r z ↦ funext fun i ↦ by
        simp [Matrix.mulVec, dotProduct, Finset.smul_sum, Algebra.mul_smul_comm]
    rw [one_smul, hT_sub, hsmul]
    calc c⁻¹ • ((Q * (A - Matrix.diagonal (fun _ ↦ lam)) * P) *ᵥ (Q *ᵥ w))
        = c⁻¹ • (Q *ᵥ ((A - Matrix.diagonal (fun _ ↦ lam)) *ᵥ ((P * Q) *ᵥ w))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = c⁻¹ • (Q *ᵥ (c • (P *ᵥ y))) := by rw [hPQ, Matrix.one_mulVec, hw, hreg_eq]
      _ = (c⁻¹ * c) • ((Q * P) *ᵥ y) := by rw [hsmul, smul_smul, Matrix.mulVec_mulVec]
      _ = y := by rw [inv_mul_cancel₀ hc_ne, one_smul, hQP, Matrix.one_mulVec]

/-! ### Example: $3 \times 3$ matrix with five isolated left eigenvalues (`matByprodFive`) -/

/-- The $3 \times 3$ integer quaternion matrix possessing five distinct isolated simple left
eigenvalues in $\mathbb{H}$. -/
def matByprodFive : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![
    ![⟨-7, 6, -6, -7⟩, ⟨3, -7, 11, -2⟩, ⟨11, -9, 0, 0⟩],
    ![⟨6, 1, -5, 3⟩, ⟨9, 7, -6, -10⟩, ⟨-5, 15, 14, -1⟩],
    ![⟨16, 6, 14, 11⟩, ⟨20, -3, 4, 6⟩, ⟨-5, 19, 1, -3⟩]]

/-- Defining equation for `matByprodFive`. -/
theorem matByprodFive_def :
    matByprodFive = Matrix.of ![
      ![⟨-7, 6, -6, -7⟩, ⟨3, -7, 11, -2⟩, ⟨11, -9, 0, 0⟩],
      ![⟨6, 1, -5, 3⟩, ⟨9, 7, -6, -10⟩, ⟨-5, 15, 14, -1⟩],
      ![⟨16, 6, 14, 11⟩, ⟨20, -3, 4, 6⟩, ⟨-5, 19, 1, -3⟩]] := (rfl)

/-- The five six-decimal-place candidate left eigenvalues reported for `matByprodFive`. -/
noncomputable def byprodFiveApprox : Fin 5 → ℍ[ℝ] :=
  ![⟨-22877487 / 1000000, 15850469 / 1000000, -17069787 / 1000000, -11791606 / 1000000⟩,
    ⟨11833188 / 1000000, 9698189 / 1000000, -13382634 / 1000000, -19325731 / 1000000⟩,
    ⟨13399540 / 1000000, 15934883 / 1000000, -12000914 / 1000000, -414566 / 1000000⟩,
    ⟨14897483 / 1000000, 16835221 / 1000000, -11965564 / 1000000, -2863713 / 1000000⟩,
    ⟨21109974 / 1000000, 21579378 / 1000000, 5435201 / 1000000, -2138868 / 1000000⟩]

/-- Defining equation for `byprodFiveApprox`. -/
theorem byprodFiveApprox_def :
    byprodFiveApprox =
      ![⟨-22877487 / 1000000, 15850469 / 1000000, -17069787 / 1000000, -11791606 / 1000000⟩,
        ⟨11833188 / 1000000, 9698189 / 1000000, -13382634 / 1000000, -19325731 / 1000000⟩,
        ⟨13399540 / 1000000, 15934883 / 1000000, -12000914 / 1000000, -414566 / 1000000⟩,
        ⟨14897483 / 1000000, 16835221 / 1000000, -11965564 / 1000000, -2863713 / 1000000⟩,
        ⟨21109974 / 1000000, 21579378 / 1000000, 5435201 / 1000000, -2138868 / 1000000⟩] :=
  (rfl)

private theorem lt_norm_quat_of_sq_lt {q : ℍ[ℝ]} {r : ℝ} (hr : 0 ≤ r)
    (h : r ^ 2 < q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) : r < ‖q‖ := by
  have hsq : r ^ 2 < ‖q‖ ^ 2 := by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simpa using h
  nlinarith [norm_nonneg q]

private theorem norm_quat_lt_of_sq_lt {q : ℍ[ℝ]} {r : ℝ} (hr : 0 < r)
    (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 < r ^ 2) : ‖q‖ < r := by
  have hsq : ‖q‖ ^ 2 < r ^ 2 := by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simpa using h
  nlinarith [norm_nonneg q]

/-- Pairwise Euclidean separation exceeding $3$ among the five candidate left eigenvalues
`byprodFiveApprox`. -/
theorem three_lt_norm_sub_byprodFiveApprox {i j : Fin 5} (hij : i ≠ j) :
    3 < ‖byprodFiveApprox i - byprodFiveApprox j‖ := by
  refine lt_norm_quat_of_sq_lt (by norm_num) ?_
  fin_cases i <;> fin_cases j <;> simp_all [byprodFiveApprox] <;> norm_num

private theorem norm_toEuclideanLin_le_of_sum_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∑ p : n × n, (A p.1 p.2) ^ 2 ≤ c ^ 2) (v : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin v‖ ≤ c * ‖v‖ := by
  have hsq1 : ‖A.toEuclideanLin v‖ ^ 2 ≤ (∑ p : n × n, (A p.1 p.2) ^ 2) * ‖v‖ ^ 2 := by
    rw [Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 :=
    hsq1.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hA (sq_nonneg ‖v‖))
  nlinarith [norm_nonneg (A.toEuclideanLin v), mul_nonneg hc (norm_nonneg v)]

/-- Certified existence, local uniqueness, and Jacobian bijectivity for a quadratic map
$F(z) = c_0 + L z + B(z, z)$ on $\mathbb{R}^8$ via Banach contraction of the chord-Newton map
$z \mapsto z - M F(z)$ on $\overline{B}(z_0, r)$. -/
theorem existsUnique_zero_of_quadratic_chordNewton
    (c₀ : EuclideanSpace ℝ (Fin 8)) (L : Matrix (Fin 8) (Fin 8) ℝ)
    (B : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 8))
    (z₀ : EuclideanSpace ℝ (Fin 8)) (J₀ M : Matrix (Fin 8) (Fin 8) ℝ)
    {K_B κ μ η r : ℝ} (hKB : 0 ≤ K_B) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hB : ∀ u v, ‖B u v‖ ≤ K_B * ‖u‖ * ‖v‖)
    (hJ₀ : ∀ h, L.toEuclideanLin h + B z₀ h + B h z₀ = J₀.toEuclideanLin h)
    (hκ_bound : ∑ p : Fin 8 × Fin 8, ((1 - M * J₀) p.1 p.2) ^ 2 ≤ κ ^ 2)
    (hμ_bound : ∑ p : Fin 8 × Fin 8, (M p.1 p.2) ^ 2 ≤ μ ^ 2)
    (hη_bound : ‖M.toEuclideanLin (c₀ + L.toEuclideanLin z₀ + B z₀ z₀)‖ ^ 2 ≤ η ^ 2)
    (hself : η + κ * r + μ * K_B * r ^ 2 ≤ r) (hcontract : κ + 2 * μ * K_B * r < 1) :
    ∃ zStar ∈ Metric.closedBall z₀ r, c₀ + L.toEuclideanLin zStar + B zStar zStar = 0 ∧
      (∀ z ∈ Metric.closedBall z₀ r, c₀ + L.toEuclideanLin z + B z z = 0 → z = zStar) ∧
      Function.Bijective (fun h : EuclideanSpace ℝ (Fin 8) ↦
        L.toEuclideanLin h + B zStar h + B h zStar) := by
  let F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8) :=
    fun z ↦ c₀ + L.toEuclideanLin z + B z z
  let T : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8) :=
    fun z ↦ z - M.toEuclideanLin (F z)
  have hR_norm := norm_toEuclideanLin_le_of_sum_sq_le hκ hκ_bound
  have hM_norm := norm_toEuclideanLin_le_of_sum_sq_le hμ hμ_bound
  have hMF0_norm : ‖M.toEuclideanLin (F z₀)‖ ≤ η := by
    nlinarith [norm_nonneg (M.toEuclideanLin (F z₀)), hη, hη_bound]
  have hres_lin : ∀ v, v - M.toEuclideanLin (J₀.toEuclideanLin v) =
      (1 - M * J₀).toEuclideanLin v := fun v ↦ by
    apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hstep_bound : ∀ u₁ u₂ w, ‖u₁‖ ≤ r → ‖u₂‖ ≤ r →
      ‖w - M.toEuclideanLin (J₀.toEuclideanLin w + B u₁ w + B w u₂)‖ ≤
        (κ + 2 * μ * K_B * r) * ‖w‖ := fun u₁ u₂ w hu₁ hu₂ ↦ by
    have heq : w - M.toEuclideanLin (J₀.toEuclideanLin w + B u₁ w + B w u₂) =
        (1 - M * J₀).toEuclideanLin w - M.toEuclideanLin (B u₁ w + B w u₂) := by
      rw [add_assoc, map_add, ← sub_sub, hres_lin]
    have hb1 : ‖B u₁ w‖ ≤ K_B * r * ‖w‖ := (hB u₁ w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₁ hKB) (norm_nonneg w))
    have hb2 : ‖B w u₂‖ ≤ K_B * ‖w‖ * r := (hB w u₂).trans
      (mul_le_mul_of_nonneg_left hu₂ (mul_nonneg hKB (norm_nonneg w)))
    have hsum : ‖B u₁ w + B w u₂‖ ≤ 2 * K_B * r * ‖w‖ := by
      have := norm_add_le (B u₁ w) (B w u₂); linarith
    have hMB : ‖M.toEuclideanLin (B u₁ w + B w u₂)‖ ≤ 2 * μ * K_B * r * ‖w‖ :=
      (hM_norm _).trans (by nlinarith [hsum, hμ])
    rw [heq]; linarith [norm_sub_le ((1 - M * J₀).toEuclideanLin w)
      (M.toEuclideanLin (B u₁ w + B w u₂)), hR_norm w]
  have hF_diff : ∀ x y, F x - F y =
      J₀.toEuclideanLin (x - y) + B (x - z₀) (x - y) + B (x - y) (y - z₀) := fun x y ↦ by
    have h1 : B x (x - y) = B z₀ (x - y) + B (x - z₀) (x - y) := by
      rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
    have h2 : B (x - y) y = B (x - y) z₀ + B (x - y) (y - z₀) := by
      rw [← map_add, add_sub_cancel]
    calc F x - F y = L.toEuclideanLin (x - y) + (B x (x - y) + B (x - y) y) := by
          simp only [F, map_sub, LinearMap.sub_apply]; abel
      _ = (L.toEuclideanLin (x - y) + B z₀ (x - y) + B (x - y) z₀) +
            B (x - z₀) (x - y) + B (x - y) (y - z₀) := by rw [h1, h2]; abel
      _ = J₀.toEuclideanLin (x - y) + B (x - z₀) (x - y) + B (x - y) (y - z₀) := by rw [hJ₀]
  have hT_ball : ∀ x ∈ Metric.closedBall z₀ r, T x ∈ Metric.closedBall z₀ r := fun x hx ↦ by
    have hxr : ‖x - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hFx : F x = F z₀ + J₀.toEuclideanLin (x - z₀) + B (x - z₀) (x - z₀) := by
      have hd := hF_diff x z₀; rw [sub_self, map_zero, add_zero] at hd
      calc F x = F z₀ + (F x - F z₀) := (add_sub_cancel _ _).symm
        _ = F z₀ + J₀.toEuclideanLin (x - z₀) + B (x - z₀) (x - z₀) := by rw [hd]; abel
    have hTx : T x - z₀ = -M.toEuclideanLin (F z₀) +
        (1 - M * J₀).toEuclideanLin (x - z₀) - M.toEuclideanLin (B (x - z₀) (x - z₀)) := by
      simp only [T, hFx, map_add, ← hres_lin]; abel
    rw [Metric.mem_closedBall, dist_eq_norm, hTx]
    have hb1 : ‖(1 - M * J₀).toEuclideanLin (x - z₀)‖ ≤ κ * r :=
      (hR_norm _).trans (mul_le_mul_of_nonneg_left hxr hκ)
    have hBxx : ‖B (x - z₀) (x - z₀)‖ ≤ K_B * r ^ 2 :=
      (hB _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hxr hKB, norm_nonneg (x - z₀)])
    have hb2 : ‖M.toEuclideanLin (B (x - z₀) (x - z₀))‖ ≤ μ * K_B * r ^ 2 :=
      (hM_norm _).trans (by nlinarith [hBxx, hμ])
    have ht1 := norm_sub_le (-M.toEuclideanLin (F z₀) + (1 - M * J₀).toEuclideanLin (x - z₀))
      (M.toEuclideanLin (B (x - z₀) (x - z₀)))
    have ht2 := norm_add_le (-M.toEuclideanLin (F z₀)) ((1 - M * J₀).toEuclideanLin (x - z₀))
    rw [norm_neg] at ht2; linarith
  let q : NNReal := ⟨κ + 2 * μ * K_B * r, by positivity⟩; let S := Metric.closedBall z₀ r
  have : Nonempty S := ⟨⟨z₀, Metric.mem_closedBall_self hr⟩⟩
  let TS : S → S := fun z ↦ ⟨T z.1, hT_ball z.1 z.2⟩
  have hCon : ContractingWith q TS := by
    refine ⟨Subtype.mk_lt_mk.mpr hcontract, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hxr : ‖x.1 - z₀‖ ≤ r := dist_eq_norm x.1 z₀ ▸ Metric.mem_closedBall.mp x.2
    have hyr : ‖y.1 - z₀‖ ≤ r := dist_eq_norm y.1 z₀ ▸ Metric.mem_closedBall.mp y.2
    have hdiff : T x.1 - T y.1 = (x.1 - y.1) - M.toEuclideanLin (F x.1 - F y.1) := by
      rw [map_sub]; simp only [T]; abel
    change ‖T x.1 - T y.1‖ ≤ (κ + 2 * μ * K_B * r) * ‖x.1 - y.1‖
    rw [hdiff, hF_diff x.1 y.1]; exact hstep_bound (x.1 - z₀) (y.1 - z₀) (x.1 - y.1) hxr hyr
  let zStarSub : S := ContractingWith.fixedPoint TS hCon
  let zStar : EuclideanSpace ℝ (Fin 8) := zStarSub.1
  have hzStar_mem : zStar ∈ Metric.closedBall z₀ r := zStarSub.2
  have hMinj : Function.Injective M.toEuclideanLin := by
    have hMJ_inj : ∀ u, M.toEuclideanLin (J₀.toEuclideanLin u) = 0 → u = 0 := fun u hu ↦ by
      have hb := hstep_bound 0 0 u (by simpa using hr) (by simpa using hr)
      simp only [map_zero, LinearMap.zero_apply, add_zero, hu, sub_zero] at hb
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
    have hJ_inj : Function.Injective J₀.toEuclideanLin := fun u v huv ↦ by
      rw [← sub_eq_zero, ← map_sub] at huv
      exact sub_eq_zero.mp (hMJ_inj (u - v) (by rw [huv, map_zero]))
    intro u v huv; rw [← sub_eq_zero, ← map_sub] at huv
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hJ_inj (u - v)
    rw [← hw] at huv; exact sub_eq_zero.mp (hw ▸ by rw [hMJ_inj w huv, map_zero])
  have hFzStar : F zStar = 0 := by
    have hfix : T zStar = zStar :=
      congr_arg Subtype.val (ContractingWith.fixedPoint_isFixedPt hCon)
    refine hMinj ?_; rw [map_zero, ← sub_eq_zero]
    calc M.toEuclideanLin (F zStar) - 0 = zStar - T zStar := by simp [T]
      _ = 0 := by rw [hfix, sub_self]
  refine ⟨zStar, hzStar_mem, hFzStar, fun z hz hFz ↦ ?_, ?_⟩
  · have hTz : T z = z := by dsimp only [T, F]; rw [hFz, map_zero, sub_zero]
    exact congr_arg Subtype.val
      (ContractingWith.fixedPoint_unique hCon (Subtype.ext hTz : TS ⟨z, hz⟩ = ⟨z, hz⟩))
  · let DFStar : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) :=
      L.toEuclideanLin + B zStar + B.flip zStar
    change Function.Bijective DFStar
    have hinj : Function.Injective DFStar := fun u v huv ↦ by
      rw [← sub_eq_zero, ← map_sub] at huv; set w := u - v
      have hzr : ‖zStar - z₀‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hzStar_mem
      have hDFw : DFStar w = J₀.toEuclideanLin w + B (zStar - z₀) w + B w (zStar - z₀) := by
        have h1 : B zStar w = B z₀ w + B (zStar - z₀) w := by
          rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
        have h2 : B w zStar = B w z₀ + B w (zStar - z₀) := by rw [← map_add, add_sub_cancel]
        calc DFStar w = (L.toEuclideanLin w + B z₀ w + B w z₀) +
              B (zStar - z₀) w + B w (zStar - z₀) := by
              change L.toEuclideanLin w + B zStar w + B w zStar = _; rw [h1, h2]; abel
          _ = J₀.toEuclideanLin w + B (zStar - z₀) w + B w (zStar - z₀) := by rw [hJ₀ w]
      have hb := hstep_bound (zStar - z₀) (zStar - z₀) w hzr hzr
      rw [← hDFw, huv, map_zero, sub_zero] at hb
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg w]))
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private def e8Fst (z : EuclideanSpace ℝ (Fin 8)) : ℍ[ℝ] :=
  ⟨z.ofLp 0, z.ofLp 1, z.ofLp 2, z.ofLp 3⟩
private def e8Snd (z : EuclideanSpace ℝ (Fin 8)) : ℍ[ℝ] :=
  ⟨z.ofLp 4, z.ofLp 5, z.ofLp 6, z.ofLp 7⟩
private noncomputable def pairToE8 (p : ℍ[ℝ] × ℍ[ℝ]) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![p.1.re, p.1.imI, p.1.imJ, p.1.imK, p.2.re, p.2.imI, p.2.imJ, p.2.imK]

private theorem norm_e8_comp (p : ℍ[ℝ] × ℍ[ℝ]) (z : EuclideanSpace ℝ (Fin 8)) :
    ‖pairToE8 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ∧ ‖e8Fst z‖ ^ 2 + ‖e8Snd z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_eight, Fin.sum_univ_eight]
  simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', pairToE8, e8Fst,
    e8Snd, Real.norm_eq_abs]
  constructor <;> simp <;> ring

private theorem norm_e8Fst_sub_le (u v : EuclideanSpace ℝ (Fin 8)) :
    ‖e8Fst u - e8Fst v‖ ≤ ‖u - v‖ := by
  rw [show e8Fst u - e8Fst v = e8Fst (u - v) by ext <;> rfl]
  nlinarith [(norm_e8_comp (0, 0) (u - v)).2, sq_nonneg ‖e8Snd (u - v)‖,
    norm_nonneg (e8Fst (u - v)), norm_nonneg (u - v)]

private noncomputable def fiveScaledVec (lam w : ℍ[ℝ]) : Fin 3 → ℍ[ℝ] :=
  ![⟨202, 0, 0, 0⟩, (202 : ℝ) • w,
    -⟨11, 9, 0, 0⟩ * ((matByprodFive 0 0 - lam) + matByprodFive 0 1 * w)]

private def fiveConstInt : Fin 8 → ℤ := ![691, 4019, -1153, -93, 3024, 3856, 464, 1234]
private def fiveLinInt : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![
    ![-190, -120, -145, 137, 3417, 1493, 756, 4324],
    ![120, -190, 137, 145, -1493, 3417, 4324, -756],
    ![145, -137, -190, -120, -756, -4324, 3417, 1493],
    ![-137, -145, 120, -190, -4324, 756, -1493, 3417],
    ![-357, -167, 19, 173, 3478, 3174, -2720, 806],
    ![167, -357, -89, -13, -3174, 3478, 806, 2720],
    ![-19, 89, -357, -161, 2720, -806, 3478, 3174],
    ![-173, 13, 161, -357, -806, -2720, -3174, 3478]]
private def quatMulInt (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]
private def fiveBilinInt (u v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  let p1 : Fin 4 → ℤ := ![u 0, u 1, u 2, u 3]
  let q1 : Fin 4 → ℤ := ![v 0, v 1, v 2, v 3]; let q2 : Fin 4 → ℤ := ![v 4, v 5, v 6, v 7]
  let r1 : Fin 4 → ℤ := -((202 : ℤ) • quatMulInt p1 q2)
  let r2 : Fin 4 → ℤ :=
    -quatMulInt p1 (quatMulInt ![11, 9, 0, 0] (q1 - quatMulInt ![3, -7, 11, -2] q2))
  ![r1 0, r1 1, r1 2, r1 3, r2 0, r2 1, r2 2, r2 3]

private noncomputable def fiveBilinRaw (u v : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) :=
  pairToE8 (-((202 : ℝ) • (e8Fst u * e8Snd v)),
    -(e8Fst u * (⟨11, 9, 0, 0⟩ * (e8Fst v - ⟨3, -7, 11, -2⟩ * e8Snd v))))

private noncomputable def fiveBilin :
    EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 8) :=
  have ha1 : ∀ u v : EuclideanSpace ℝ (Fin 8), e8Fst (u + v) = e8Fst u + e8Fst v := fun _ _ ↦
    by ext <;> rfl
  have hs1 : ∀ (r : ℝ) u, e8Fst (r • u) = r • e8Fst u := fun _ _ ↦ by ext <;> rfl
  have ha2 : ∀ u v : EuclideanSpace ℝ (Fin 8), e8Snd (u + v) = e8Snd u + e8Snd v := fun _ _ ↦
    by ext <;> rfl
  have hs2 : ∀ (r : ℝ) u, e8Snd (r • u) = r • e8Snd u := fun _ _ ↦ by ext <;> rfl
  have hpa : ∀ p q, pairToE8 (p + q) = pairToE8 p + pairToE8 q := fun _ _ ↦
    WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> rfl
  have hps : ∀ (r : ℝ) p, pairToE8 (r • p) = r • pairToE8 p := fun _ _ ↦
    WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> rfl
  LinearMap.mk₂ ℝ fiveBilinRaw
    (fun u₁ u₂ v ↦ by simp only [fiveBilinRaw, ha1, add_mul, smul_add, neg_add,
      ← Prod.mk_add_mk, hpa])
    (fun r u v ↦ by simp only [fiveBilinRaw, hs1, smul_mul_assoc, smul_comm (202 : ℝ) r,
      ← smul_neg, ← Prod.smul_mk, hps])
    (fun u v₁ v₂ ↦ by
      simp only [fiveBilinRaw, ha1, ha2, mul_add]
      have hsub : e8Fst v₁ + e8Fst v₂ -
          (⟨3, -7, 11, -2⟩ * e8Snd v₁ + ⟨3, -7, 11, -2⟩ * e8Snd v₂) =
          (e8Fst v₁ - ⟨3, -7, 11, -2⟩ * e8Snd v₁) +
            (e8Fst v₂ - ⟨3, -7, 11, -2⟩ * e8Snd v₂) := by abel
      simp only [hsub, mul_add, smul_add, neg_add, ← Prod.mk_add_mk, hpa])
    (fun r u v ↦ by
      have hr1 : -((202 : ℝ) • (e8Fst u * (r • e8Snd v))) =
          r • -((202 : ℝ) • (e8Fst u * e8Snd v)) := by
        rw [mul_smul_comm, smul_comm (202 : ℝ) r, ← smul_neg]
      have hr2 : -(e8Fst u * (⟨11, 9, 0, 0⟩ *
            (r • e8Fst v - ⟨3, -7, 11, -2⟩ * (r • e8Snd v)))) =
          r • -(e8Fst u * (⟨11, 9, 0, 0⟩ * (e8Fst v - ⟨3, -7, 11, -2⟩ * e8Snd v))) := by
        rw [mul_smul_comm, ← smul_sub, mul_smul_comm, mul_smul_comm, ← smul_neg]
      simp only [fiveBilinRaw, hs1, hs2, hr1, hr2, ← Prod.smul_mk, hps])

private theorem fiveBilin_apply_apply (u v : EuclideanSpace ℝ (Fin 8)) :
    fiveBilin u v = fiveBilinRaw u v := rfl

private theorem norm_fiveBilin_le (u v : EuclideanSpace ℝ (Fin 8)) :
    ‖fiveBilin u v‖ ≤ 340 * ‖u‖ * ‖v‖ := by
  let c₁ : ℍ[ℝ] := ⟨11, 9, 0, 0⟩; let c₂ : ℍ[ℝ] := ⟨3, -7, 11, -2⟩
  have hc₁ : ‖c₁‖ ^ 2 = 202 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num [c₁]
  have hc₂ : ‖c₂‖ ^ 2 = 183 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num [c₂]
  have hsub : ‖e8Fst v - c₂ * e8Snd v‖ ^ 2 ≤ 184 * ‖v‖ ^ 2 := by
    have htri : ‖e8Fst v - c₂ * e8Snd v‖ ≤ ‖e8Fst v‖ + ‖c₂‖ * ‖e8Snd v‖ := by
      simpa only [norm_mul] using norm_sub_le (e8Fst v) (c₂ * e8Snd v)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖c₂‖ * ‖e8Fst v‖ - ‖e8Snd v‖), hc₂, (norm_e8_comp (0, 0) v).2]
  have hsq : ‖fiveBilin u v‖ ^ 2 ≤ (340 * ‖u‖ * ‖v‖) ^ 2 := by
    rw [fiveBilin_apply_apply]
    change ‖pairToE8 (-((202 : ℝ) • (e8Fst u * e8Snd v)),
      -(e8Fst u * (c₁ * (e8Fst v - c₂ * e8Snd v))))‖ ^ 2 ≤ (340 * ‖u‖ * ‖v‖) ^ 2
    rw [(norm_e8_comp _ 0).1, norm_neg, norm_smul, norm_mul, norm_neg, norm_mul, norm_mul,
      show ‖(202 : ℝ)‖ = 202 by norm_num, mul_pow, mul_pow, mul_pow, mul_pow, hc₁]
    have hfu : ‖e8Fst u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      linarith [(norm_e8_comp (0, 0) u).2, sq_nonneg ‖e8Snd u‖]
    have hsv : ‖e8Snd v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      linarith [(norm_e8_comp (0, 0) v).2, sq_nonneg ‖e8Fst v‖]
    have hsum_sq : 202 ^ 2 * ‖e8Fst u‖ ^ 2 * ‖e8Snd v‖ ^ 2 +
        ‖e8Fst u‖ ^ 2 * (202 * ‖e8Fst v - c₂ * e8Snd v‖ ^ 2) ≤
        ‖u‖ ^ 2 * (202 ^ 2 * ‖v‖ ^ 2 + 202 * (184 * ‖v‖ ^ 2)) := by
      nlinarith [mul_le_mul_of_nonneg_left hsv (sq_nonneg ‖e8Fst u‖),
        mul_le_mul_of_nonneg_left hsub (sq_nonneg ‖e8Fst u‖), sq_nonneg ‖v‖]
    linarith [show ‖u‖ ^ 2 * (202 ^ 2 * ‖v‖ ^ 2 + 202 * (184 * ‖v‖ ^ 2)) ≤
      (340 * ‖u‖ * ‖v‖) ^ 2 by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]]
  have hrhs : 0 ≤ 340 * ‖u‖ * ‖v‖ := by positivity
  nlinarith [norm_nonneg (fiveBilin u v)]

private noncomputable def fiveConstVec : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i ↦ (fiveConstInt i : ℝ)
private noncomputable def fiveLinMat : Matrix (Fin 8) (Fin 8) ℝ := fiveLinInt.map Int.cast
private noncomputable def fiveMap (z : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  fiveConstVec + fiveLinMat.toEuclideanLin z + fiveBilin z z
private noncomputable def fiveDF (z h : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  fiveLinMat.toEuclideanLin h + fiveBilin z h + fiveBilin h z

private theorem eigenDefect_fiveScaledVec_zero (lam w : ℍ[ℝ]) :
    eigenDefect matByprodFive lam (fiveScaledVec lam w) 0 = 0 := by
  ext <;> simp [fiveScaledVec, matByprodFive, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private theorem fiveMap_eq_eigenDefect (z : EuclideanSpace ℝ (Fin 8)) :
    fiveMap z = pairToE8
      (eigenDefect matByprodFive (e8Fst z) (fiveScaledVec (e8Fst z) (e8Snd z)) 1,
       eigenDefect matByprodFive (e8Fst z) (fiveScaledVec (e8Fst z) (e8Snd z)) 2) := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;>
    simp [fiveMap, fiveConstVec, fiveConstInt, fiveLinMat, fiveLinInt, fiveBilin_apply_apply,
      fiveBilinRaw, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      Fin.sum_univ_three, fiveScaledVec, matByprodFive, pairToE8, e8Fst, e8Snd] <;> ring

private theorem fiveDF_eq_homog (z : EuclideanSpace ℝ (Fin 8)) (mu dw : ℍ[ℝ]) :
    let vp : Fin 3 → ℍ[ℝ] := ![0, (202 : ℝ) • dw, ⟨11, 9, 0, 0⟩ * (mu - matByprodFive 0 1 * dw)]
    let r : Fin 3 → ℍ[ℝ] :=
      eigenDefect matByprodFive (e8Fst z) vp - mu • fiveScaledVec (e8Fst z) (e8Snd z)
    fiveDF z (pairToE8 (mu, dw)) = pairToE8 (r 1, r 2) := by
  intro vp r; dsimp only [vp, r]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eigenDefect_apply]
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;>
    simp [fiveDF, fiveLinMat, fiveLinInt, fiveBilin_apply_apply, fiveBilinRaw,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three,
      fiveScaledVec, matByprodFive, pairToE8, e8Fst, e8Snd] <;> ring

private theorem five_homog_eq_zero {z : EuclideanSpace ℝ (Fin 8)}
    (hbij : Function.Bijective (fiveDF z)) {mu : ℍ[ℝ]} {d : Fin 3 → ℍ[ℝ]} (hd0 : d 0 = 0)
    (hd : (matByprodFive - Matrix.diagonal (fun _ ↦ e8Fst z)) *ᵥ d -
      mu • fiveScaledVec (e8Fst z) (e8Snd z) = 0) :
    mu = 0 ∧ d = 0 := by
  rw [← eigenDefect_eq_sub_diagonal_mulVec] at hd
  let dw : ℍ[ℝ] := (1 / 202 : ℝ) • d 1
  have hd1 : d 1 = (202 : ℝ) • dw := by simp [dw]
  have hd2 : d 2 = ⟨11, 9, 0, 0⟩ * (mu - matByprodFive 0 1 * dw) := by
    have h0 := congr_fun hd 0
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, eigenDefect_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Fin.isValue, hd0, mul_zero, zero_add, sub_zero,
      smul_eq_mul] at h0
    have hc : ⟨11, -9, 0, 0⟩ * d 2 = mu * ⟨202, 0, 0, 0⟩ - matByprodFive 0 1 * d 1 := by
      change matByprodFive 0 1 * d 1 + ⟨11, -9, 0, 0⟩ * d 2 - mu * ⟨202, 0, 0, 0⟩ = 0 at h0
      calc ⟨11, -9, 0, 0⟩ * d 2
          = (matByprodFive 0 1 * d 1 + ⟨11, -9, 0, 0⟩ * d 2 - mu * ⟨202, 0, 0, 0⟩) +
              mu * ⟨202, 0, 0, 0⟩ - matByprodFive 0 1 * d 1 := by abel
        _ = mu * ⟨202, 0, 0, 0⟩ - matByprodFive 0 1 * d 1 := by rw [h0, zero_add]
    have hinv : ((1 / 202 : ℝ) • (⟨11, 9, 0, 0⟩ : ℍ[ℝ])) * ⟨11, -9, 0, 0⟩ = 1 := by
      ext <;> norm_num
    have hmul := congr_arg (((1 / 202 : ℝ) • (⟨11, 9, 0, 0⟩ : ℍ[ℝ])) * ·) hc
    rw [← mul_assoc, hinv, one_mul, hd1] at hmul; rw [hmul]
    ext <;> simp [matByprodFive] <;> ring
  have hd_eq : d = ![0, (202 : ℝ) • dw, ⟨11, 9, 0, 0⟩ * (mu - matByprodFive 0 1 * dw)] := by
    funext i; fin_cases i <;> simp [hd0, hd1, hd2]
  have hDF0 : fiveDF z (pairToE8 (mu, dw)) = 0 := by
    have hid := fiveDF_eq_homog z mu dw; dsimp only at hid; rw [← hd_eq, hd] at hid
    exact hid.trans (WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> rfl)
  have hp0 : pairToE8 (mu, dw) = 0 := hbij.injective (hDF0.trans (by simp [fiveDF]))
  have hp_entry : ∀ i : Fin 8, (pairToE8 (mu, dw)).ofLp i = 0 :=
    fun i ↦ congr_fun (congr_arg WithLp.ofLp hp0) i
  have hmu : mu = 0 := by ext; exacts [hp_entry 0, hp_entry 1, hp_entry 2, hp_entry 3]
  have hdw : dw = 0 := by ext; exacts [hp_entry 4, hp_entry 5, hp_entry 6, hp_entry 7]
  exact ⟨hmu, by rw [hd_eq, hmu, hdw]; funext i; fin_cases i <;> simp⟩

private theorem five_isSimpleGaugedLeftEigenpair_of_root {z : EuclideanSpace ℝ (Fin 8)}
    (hzero : fiveMap z = 0) (hbij : Function.Bijective (fiveDF z)) :
    IsSimpleGaugedLeftEigenpair matByprodFive 0 (e8Fst z)
      (regauge 0 (fiveScaledVec (e8Fst z) (e8Snd z))) := by
  set lam := e8Fst z; set w := e8Snd z; set u := fiveScaledVec lam w
  have hu_def0 : eigenDefect matByprodFive lam u = 0 := by
    have hm := hzero.symm.trans (fiveMap_eq_eigenDefect z)
    have hm_entry : ∀ i : Fin 8,
        (pairToE8 (eigenDefect matByprodFive lam u 1,
          eigenDefect matByprodFive lam u 2)).ofLp i = 0 :=
      fun i ↦ (congr_fun (congr_arg WithLp.ofLp hm) i).symm
    funext i; fin_cases i
    · exact eigenDefect_fiveScaledVec_zero lam w
    · ext; exacts [hm_entry 0, hm_entry 1, hm_entry 2, hm_entry 3]
    · ext; exacts [hm_entry 4, hm_entry 5, hm_entry 6, hm_entry 7]
  have hu_eig : matByprodFive *ᵥ u = lam • u := (eigenDefect_eq_zero_iff _ _ _).mp hu_def0
  have hu_shift : (matByprodFive - Matrix.diagonal (fun _ ↦ lam)) *ᵥ u = 0 := by
    rwa [← eigenDefect_eq_sub_diagonal_mulVec]
  have hu0_eq : u 0 = ⟨202, 0, 0, 0⟩ := rfl
  have hu0_coe : u 0 = ((202 : ℝ) : ℍ[ℝ]) := by ext <;> simp [hu0_eq]
  have hu0_ne : u 0 ≠ 0 := by rw [hu0_coe]; exact Quaternion.coe_injective.ne (by norm_num)
  have hphase : regaugePhase 0 u = 1 := by
    rw [regaugePhase_def, hu0_coe, Quaternion.norm_coe,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 202), inv_mul_cancel₀ (by rwa [← hu0_coe])]
  have htilde : regaugeTilde 0 u = u := funext fun k ↦ by simp [hphase]
  set c : ℝ := regaugeScale 0 u; have hc_ne : c ≠ 0 := (regaugeScale_pos hu0_ne).ne'
  have hreg_eq : regauge 0 u = c • u := by rw [regauge_def, htilde]
  have hd0_lem : ∀ v : Fin 3 → ℍ[ℝ], (v - MulOpposite.op ((1 / 202 : ℝ) • v 0) • u) 0 = 0 :=
    fun v ↦ by simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, hu0_eq]; ext <;> simp
  rw [isSimpleGaugedLeftEigenpair_iff]
  refine ⟨mulVec_regauge_of_leftEigen matByprodFive lam hu_eig 0, gaugeMap_regauge hu0_ne,
    regauge_pivot_re_pos hu0_ne, fun v ↦ ?_, fun mu hmu hmem ↦ ?_⟩
  · refine ⟨fun hv ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · let q₀ : ℍ[ℝ] := (1 / 202 : ℝ) • v 0
      have hd_eq : (matByprodFive - Matrix.diagonal (fun _ ↦ lam)) *ᵥ
          (v - MulOpposite.op q₀ • u) - (0 : ℍ[ℝ]) • u = 0 := by
        simp only [Matrix.mulVec_sub, mulVec_op_smul, hv, hu_shift, smul_zero, sub_self,
          zero_smul]
      have hv_eq := sub_eq_zero.mp (five_homog_eq_zero hbij (hd0_lem v) hd_eq).2
      refine ⟨c⁻¹ • q₀, ?_⟩; rw [hv_eq, hreg_eq]; funext k
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, q₀,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      rw [mul_right_comm, inv_mul_cancel₀ hc_ne, one_mul]
    · rw [hq, mulVec_op_smul, ← eigenDefect_eq_sub_diagonal_mulVec,
        (eigenDefect_eq_zero_iff matByprodFive lam _).mpr
          (mulVec_regauge_of_leftEigen matByprodFive lam hu_eig 0), smul_zero]
  · obtain ⟨v, hv⟩ := mem_rightRange_iff.mp hmem
    have hcmu : mu • regauge 0 u = (c • mu) • u := by
      rw [hreg_eq]; funext k
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hd_eq : (matByprodFive - Matrix.diagonal (fun _ ↦ lam)) *ᵥ
        (v - MulOpposite.op ((1 / 202 : ℝ) • v 0) • u) - (c • mu) • u = 0 := by
      simp only [Matrix.mulVec_sub, mulVec_op_smul, hu_shift, smul_zero, sub_zero, hv, hcmu,
        sub_self]
    exact hmu ((smul_eq_zero.mp
      (five_homog_eq_zero hbij (hd0_lem v) hd_eq).1).resolve_left hc_ne)

private def fiveCenterInt : Fin 5 → Fin 8 → ℤ
  | 0 => ![-22877, 15850, -17070, -11792, -534, 270, 433, 98]
  | 1 => ![11833, 9698, -13383, -19326, -501, 742, -831, -566]
  | 2 => ![13400, 15935, -12001, -415, -451, 88, -790, 159]
  | 3 => ![14897, 16835, -11966, -2864, -460, 230, -832, 132]
  | 4 => ![21110, 21579, 5435, -2139, -226, 852, -549, 727]

private def fiveInvInt : Fin 5 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => Matrix.of ![![-63, -22, -94, 117, 176, 160, 58, -56],
      ![-97, -97, 96, 136, -25, 288, -154, -41], ![148, -36, -13, -1, -142, -10, 184, 28],
      ![-38, -199, -18, -146, -17, 40, -44, 378], ![10, -6, 2, -2, -1, 1, 3, 1],
      ![6, 15, -1, 2, 0, -2, 0, -12], ![0, 0, 9, -8, -5, -3, 1, 5],
      ![-3, -1, 7, 12, 3, 10, -6, 0]]
  | 1 => Matrix.of ![![249, -280, 194, 774, -246, 118, 230, -168],
      ![552, -32, -116, 1090, -201, 48, 480, -166], ![-212, 146, 92, 49, 75, 37, -35, -86],
      ![103, -502, -153, 673, -208, 224, 232, -2], ![-14, -9, 8, -1, 9, 4, -2, -3],
      ![6, 21, 13, -7, 5, 1, -4, -10], ![-9, 13, -2, -16, 4, -2, 4, 0],
      ![32, -9, -9, 68, -12, 9, 31, 1]]
  | 2 => Matrix.of ![![1293, 303, -2161, -2510, -1404, -1291, -1398, 1483],
      ![881, 522, -1490, -1416, -651, -1006, -884, 1005],
      ![-160, 231, 151, -177, 138, 133, -207, 43],
      ![-1595, -165, 3379, 3145, 1996, 1808, 1513, -2252], ![-13, -8, 18, 1, 11, 12, 5, -6],
      ![107, 25, -199, -205, -114, -105, -107, 132], ![-42, 2, 66, 69, 44, 37, 44, -45],
      ![-6, 17, 34, 24, 24, 12, 6, -11]]
  | 3 => Matrix.of ![![-813, -239, 1983, 2017, 786, 931, 1070, -1442],
      ![-362, 234, 1015, 1241, 680, 354, 573, -757],
      ![-226, 244, 257, -101, 196, 184, -161, -55],
      ![1759, 793, -3316, -4493, -1460, -1773, -2663, 2548], ![-2, -5, -5, -25, -1, 0, -10, 11],
      ![-91, -29, 193, 233, 89, 105, 133, -148], ![18, 18, -52, -62, -18, -26, -27, 38],
      ![29, 30, -37, -64, -11, -25, -42, 41]]
  | 4 => Matrix.of ![![-48, -170, 76, -4, -83, -24, 19, -136],
      ![76, 37, 143, 106, 98, -107, 75, -34], ![250, -152, -342, 203, -217, -252, -104, 232],
      ![233, 64, -72, -223, 98, -14, -264, 46], ![-2, -11, -10, -4, -4, 0, 0, 5],
      ![-1, -13, -4, 15, -10, -2, 12, -6], ![7, 3, -13, 5, -10, -10, 5, 10],
      ![20, -5, -6, 3, -6, -8, -8, 13]]

private def fiveJacScaledInt (c : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    1000 * fiveLinInt i j + fiveBilinInt c (Pi.single j 1) i + fiveBilinInt (Pi.single j 1) c i
private def fiveValScaledInt (c : Fin 8 → ℤ) : Fin 8 → ℤ :=
  (1000000 : ℤ) • fiveConstInt + (1000 : ℤ) • (fiveLinInt *ᵥ c) + fiveBilinInt c c
private noncomputable def fiveCenter (k : Fin 5) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i ↦ (fiveCenterInt k i : ℝ) / 1000
private noncomputable def fiveJacCenter (k : Fin 5) : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 1000 : ℝ) • (fiveJacScaledInt (fiveCenterInt k)).map Int.cast
private noncomputable def fiveInvMat (k : Fin 5) : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 100000 : ℝ) • (fiveInvInt k).map Int.cast

private theorem fiveDF_center_eq (k : Fin 5) (h : EuclideanSpace ℝ (Fin 8)) :
    fiveLinMat.toEuclideanLin h + fiveBilin (fiveCenter k) h + fiveBilin h (fiveCenter k) =
      (fiveJacCenter k).toEuclideanLin h := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
    simp [fiveLinMat, fiveJacCenter, fiveJacScaledInt, fiveBilin_apply_apply, fiveBilinRaw,
      fiveBilinInt, quatMulInt, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight, Pi.single_apply, fiveCenter, e8Fst, e8Snd, pairToE8] <;> ring

private theorem fiveMap_center_eq (k : Fin 5) :
    fiveConstVec + fiveLinMat.toEuclideanLin (fiveCenter k) +
      fiveBilin (fiveCenter k) (fiveCenter k) =
      WithLp.toLp 2 fun i ↦ (fiveValScaledInt (fiveCenterInt k) i : ℝ) / 1000000 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
    simp [fiveConstVec, fiveLinMat, fiveCenter, fiveValScaledInt, fiveBilin_apply_apply,
      fiveBilinRaw, fiveBilinInt, quatMulInt, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight, e8Fst, e8Snd, pairToE8] <;> ring

private theorem exists_certified_fiveRoot (k : Fin 5) :
    ∃ zStar ∈ Metric.closedBall (fiveCenter k) (1 / 400), fiveMap zStar = 0 ∧
      (∀ z ∈ Metric.closedBall (fiveCenter k) (1 / 400), fiveMap z = 0 → z = zStar) ∧
      Function.Bijective (fiveDF zStar) := by
  refine existsUnique_zero_of_quadratic_chordNewton fiveConstVec fiveLinMat fiveBilin
    (fiveCenter k) (fiveJacCenter k) (fiveInvMat k)
    (K_B := 340) (κ := 1 / 4) (μ := 1 / 10) (η := 3 / 2500) (r := 1 / 400)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_fiveBilin_le (fiveDF_center_eq k) ?_ ?_ ?_ (by norm_num) (by norm_num)
  · let R : Matrix (Fin 8) (Fin 8) ℤ := (100000000 : ℤ) • 1 -
      fiveInvInt k * fiveJacScaledInt (fiveCenterInt k)
    have hR_real : ∑ p : Fin 8 × Fin 8, ((R p.1 p.2 : ℝ)) ^ 2 ≤ (25000000 : ℝ) ^ 2 := by
      exact_mod_cast (show ∑ p : Fin 8 × Fin 8, (R p.1 p.2) ^ 2 ≤ 25000000 ^ 2 by
        rw [Fintype.sum_prod_type]; fin_cases k <;> decide)
    have hentry : ∀ p : Fin 8 × Fin 8, ((1 - fiveInvMat k * fiveJacCenter k) p.1 p.2) ^ 2 =
          ((R p.1 p.2 : ℝ)) ^ 2 / (100000000 : ℝ) ^ 2 := fun ⟨i, j⟩ ↦ by
      have hsub : (1 - fiveInvMat k * fiveJacCenter k) i j = (R i j : ℝ) / 100000000 := by
        dsimp [R]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, fiveInvMat,
          fiveJacCenter, Matrix.mul_apply, Matrix.map_apply]
        by_cases hij : i = j <;> simp [hij, Fin.sum_univ_eight] <;> ring
      rw [hsub, div_pow]
    simp_rw [hentry, ← Finset.sum_div]; linarith
  · have hM_real : ∑ p : Fin 8 × Fin 8, ((fiveInvInt k p.1 p.2 : ℝ)) ^ 2 ≤ (10000 : ℝ) ^ 2 := by
      exact_mod_cast (show ∑ p : Fin 8 × Fin 8, (fiveInvInt k p.1 p.2) ^ 2 ≤ 10000 ^ 2 by
        rw [Fintype.sum_prod_type]; fin_cases k <;> decide)
    simp_rw [show ∀ p : Fin 8 × Fin 8, (fiveInvMat k p.1 p.2) ^ 2 =
      ((fiveInvInt k p.1 p.2 : ℝ)) ^ 2 / (100000 : ℝ) ^ 2 from fun ⟨i, j⟩ ↦ by
        simp [fiveInvMat]; ring, ← Finset.sum_div]; linarith
  · have hE_real : ∑ i : Fin 8,
        (((fiveInvInt k *ᵥ fiveValScaledInt (fiveCenterInt k)) i : ℝ)) ^ 2 ≤
          (120000000 : ℝ) ^ 2 := by
      exact_mod_cast (show ∑ i : Fin 8,
          ((fiveInvInt k *ᵥ fiveValScaledInt (fiveCenterInt k)) i) ^ 2 ≤ 120000000 ^ 2 by
        fin_cases k <;> decide)
    rw [fiveMap_center_eq k, Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2]
    have hentry : ∀ i : Fin 8,
        ‖(fiveInvMat k *ᵥ fun j ↦ (fiveValScaledInt (fiveCenterInt k) j : ℝ) / 1000000) i‖ ^ 2 =
          (((fiveInvInt k *ᵥ fiveValScaledInt (fiveCenterInt k)) i : ℝ)) ^ 2 /
            (100000000000 : ℝ) ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, show (fiveInvMat k *ᵥ fun j ↦
          (fiveValScaledInt (fiveCenterInt k) j : ℝ) / 1000000) i =
        ((fiveInvInt k *ᵥ fiveValScaledInt (fiveCenterInt k)) i : ℝ) / 100000000000 from by
          simp [fiveInvMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring, div_pow]
    simp_rw [hentry, ← Finset.sum_div]; linarith

private noncomputable def fiveRoot (k : Fin 5) : EuclideanSpace ℝ (Fin 8) :=
  (exists_certified_fiveRoot k).choose

/-- The $k$-th certified simple gauged left eigenpair $(\lambda_k, x_k)$ of `matByprodFive`
at pivot $0$. -/
noncomputable def byprodFiveEigenpair (k : Fin 5) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
  (e8Fst (fiveRoot k), regauge 0 (fiveScaledVec (e8Fst (fiveRoot k)) (e8Snd (fiveRoot k))))

/-- The $k$-th certified simple left eigenvalue of `matByprodFive`. -/
noncomputable def byprodFiveEigenvalue (k : Fin 5) : ℍ[ℝ] := (byprodFiveEigenpair k).1
/-- Defining equation for `byprodFiveEigenvalue`. -/
theorem byprodFiveEigenvalue_def (k : Fin 5) :
    byprodFiveEigenvalue k = (byprodFiveEigenpair k).1 := (rfl)

/-- Every `byprodFiveEigenpair k` is a simple gauged left eigenpair of `matByprodFive`
at pivot $0$. -/
theorem isSimpleGaugedLeftEigenpair_byprodFiveEigenpair (k : Fin 5) :
    IsSimpleGaugedLeftEigenpair matByprodFive 0 (byprodFiveEigenvalue k)
      (byprodFiveEigenpair k).2 :=
  five_isSimpleGaugedLeftEigenpair_of_root (exists_certified_fiveRoot k).choose_spec.2.1
    (exists_certified_fiveRoot k).choose_spec.2.2.2

/-- Every `byprodFiveEigenvalue k` admits a simple gauged left eigenpair of `matByprodFive`
at pivot $0$. -/
theorem exists_isSimpleGaugedLeftEigenpair_byprodFiveEigenvalue (k : Fin 5) :
    ∃ x : Fin 3 → ℍ[ℝ],
      IsSimpleGaugedLeftEigenpair matByprodFive 0 (byprodFiveEigenvalue k) x :=
  ⟨(byprodFiveEigenpair k).2, isSimpleGaugedLeftEigenpair_byprodFiveEigenpair k⟩

/-- Every `byprodFiveEigenvalue k` belongs to `matByprodFive.quatLeftSpectrum`. -/
theorem byprodFiveEigenvalue_mem_quatLeftSpectrum (k : Fin 5) :
    byprodFiveEigenvalue k ∈ matByprodFive.quatLeftSpectrum := by
  have hs := isSimpleGaugedLeftEigenpair_byprodFiveEigenpair k
  exact Matrix.mem_quatLeftSpectrum_iff.mpr ⟨(byprodFiveEigenpair k).2,
    Matrix.isQuatLeftEigenpair_iff.mpr
      ⟨fun h0 ↦ hs.pivot_ne_zero (congr_fun h0 0), hs.mulVec_eq⟩⟩

/-- Each certified exact left eigenvalue `byprodFiveEigenvalue k` lies within $10^{-2}$ of the
reported candidate `byprodFiveApprox k`. -/
theorem norm_byprodFiveEigenvalue_sub_approx_lt (k : Fin 5) :
    ‖byprodFiveEigenvalue k - byprodFiveApprox k‖ < 1 / 100 := by
  have h1 : ‖byprodFiveEigenvalue k - e8Fst (fiveCenter k)‖ ≤ 1 / 400 :=
    (norm_e8Fst_sub_le (fiveRoot k) (fiveCenter k)).trans (by
      simpa only [fiveRoot, Metric.mem_closedBall, dist_eq_norm] using
        (exists_certified_fiveRoot k).choose_spec.1)
  have h2 : ‖e8Fst (fiveCenter k) - byprodFiveApprox k‖ < 1 / 1000 := by
    refine norm_quat_lt_of_sq_lt (by norm_num) ?_
    fin_cases k <;> simp [fiveCenter, fiveCenterInt, byprodFiveApprox, e8Fst] <;> norm_num
  have htri : ‖byprodFiveEigenvalue k - byprodFiveApprox k‖ ≤
      ‖byprodFiveEigenvalue k - e8Fst (fiveCenter k)‖ +
        ‖e8Fst (fiveCenter k) - byprodFiveApprox k‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le
      (byprodFiveEigenvalue k - e8Fst (fiveCenter k))
      (e8Fst (fiveCenter k) - byprodFiveApprox k)
  linarith

/-- Pairwise Euclidean separation exceeding $3$ among the five certified exact left eigenvalues
`byprodFiveEigenvalue`. -/
theorem three_lt_norm_sub_byprodFiveEigenvalue {i j : Fin 5} (hij : i ≠ j) :
    3 < ‖byprodFiveEigenvalue i - byprodFiveEigenvalue j‖ := by
  have hi : ‖byprodFiveEigenvalue i - e8Fst (fiveCenter i)‖ ≤ 1 / 400 :=
    (norm_e8Fst_sub_le (fiveRoot i) (fiveCenter i)).trans (by
      simpa only [fiveRoot, Metric.mem_closedBall, dist_eq_norm] using
        (exists_certified_fiveRoot i).choose_spec.1)
  have hj : ‖byprodFiveEigenvalue j - e8Fst (fiveCenter j)‖ ≤ 1 / 400 :=
    (norm_e8Fst_sub_le (fiveRoot j) (fiveCenter j)).trans (by
      simpa only [fiveRoot, Metric.mem_closedBall, dist_eq_norm] using
        (exists_certified_fiveRoot j).choose_spec.1)
  have hc : (3006 / 1000 : ℝ) < ‖e8Fst (fiveCenter i) - e8Fst (fiveCenter j)‖ := by
    refine lt_norm_quat_of_sq_lt (by norm_num) ?_
    fin_cases i <;> fin_cases j <;> simp_all [fiveCenter, fiveCenterInt, e8Fst] <;> norm_num
  have ht1 := norm_add_le (e8Fst (fiveCenter i) - byprodFiveEigenvalue i +
    (byprodFiveEigenvalue i - byprodFiveEigenvalue j))
    (byprodFiveEigenvalue j - e8Fst (fiveCenter j))
  have ht2 := norm_add_le (e8Fst (fiveCenter i) - byprodFiveEigenvalue i)
    (byprodFiveEigenvalue i - byprodFiveEigenvalue j)
  have hsum : e8Fst (fiveCenter i) - byprodFiveEigenvalue i +
      (byprodFiveEigenvalue i - byprodFiveEigenvalue j) +
      (byprodFiveEigenvalue j - e8Fst (fiveCenter j)) =
      e8Fst (fiveCenter i) - e8Fst (fiveCenter j) := by abel
  rw [hsum] at ht1; rw [norm_sub_rev (e8Fst (fiveCenter i)) (byprodFiveEigenvalue i)] at ht2
  linarith

/-- Topological isolation of each certified left eigenvalue `byprodFiveEigenvalue k` inside
`matByprodFive.quatLeftSpectrum`. -/
theorem isolated_byprodFiveEigenvalue (k : Fin 5) :
    ∃ δ > 0, Metric.ball (byprodFiveEigenvalue k) δ ∩ matByprodFive.quatLeftSpectrum =
      {byprodFiveEigenvalue k} :=
  (isSimpleGaugedLeftEigenpair_byprodFiveEigenpair k).isolated_in_quatLeftSpectrum

/-- Existence of five distinct, pairwise $> 3$-separated, isolated simple left eigenvalues in
the left spectrum of the $3 \times 3$ integer quaternion matrix `matByprodFive`. -/
theorem exists_five_isolated_leftEigenvalues_matByprodFive :
    ∃ S : Finset ℍ[ℝ], S.card = 5 ∧ (↑S : Set ℍ[ℝ]) ⊆ matByprodFive.quatLeftSpectrum ∧
      (∀ lam ∈ S, ∃ x, IsSimpleGaugedLeftEigenpair matByprodFive 0 lam x) ∧
      (∀ lam₁ ∈ S, ∀ lam₂ ∈ S, lam₁ ≠ lam₂ → 3 < ‖lam₁ - lam₂‖) := by
  classical
  let S : Finset ℍ[ℝ] := Finset.univ.image byprodFiveEigenvalue
  have hinj : Function.Injective byprodFiveEigenvalue := fun i j hij ↦ by_contra fun hne ↦ by
    have hlt := three_lt_norm_sub_byprodFiveEigenvalue hne
    rw [hij, sub_self, norm_zero] at hlt; linarith
  refine ⟨S, Finset.card_image_of_injective Finset.univ hinj |>.trans (Finset.card_fin 5),
    fun lam hlam ↦ ?_, fun lam hlam ↦ ?_, fun lam₁ h₁ lam₂ h₂ hne ↦ ?_⟩
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hlam
    exact byprodFiveEigenvalue_mem_quatLeftSpectrum k
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hlam
    exact exists_isSimpleGaugedLeftEigenpair_byprodFiveEigenvalue k
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
    exact three_lt_norm_sub_byprodFiveEigenvalue (fun hij ↦ hne (congr_arg _ hij))

/-! ### Example: $4 \times 4$ left-spectrum deficiency (`matByprodDeficient`) -/

/-- The $4 \times 4$ integer quaternion matrix exhibiting left-spectrum deficiency, with only
two left eigenvalues in $\mathbb{H}$. -/
def matByprodDeficient : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  Matrix.of ![
    ![⟨1, 3, 0, 1⟩, ⟨8, 1, 1, -4⟩, ⟨-8, 0, 0, 4⟩, ⟨-7, -2, 4, 1⟩],
    ![⟨0, -1, -1, 0⟩, ⟨1, 1, -2, 1⟩, 0, ⟨0, 1, 1, 0⟩],
    ![⟨0, -1, -1, 0⟩, ⟨-1, 0, -6, 3⟩, ⟨2, 1, 4, -2⟩, ⟨2, 1, 1, -1⟩],
    ![0, ⟨8, 0, 0, -4⟩, ⟨-8, 0, 0, 4⟩, ⟨-6, 1, 4, 2⟩]]

/-- Defining equation for `matByprodDeficient`. -/
theorem matByprodDeficient_def :
    matByprodDeficient = Matrix.of ![
      ![⟨1, 3, 0, 1⟩, ⟨8, 1, 1, -4⟩, ⟨-8, 0, 0, 4⟩, ⟨-7, -2, 4, 1⟩],
      ![⟨0, -1, -1, 0⟩, ⟨1, 1, -2, 1⟩, 0, ⟨0, 1, 1, 0⟩],
      ![⟨0, -1, -1, 0⟩, ⟨-1, 0, -6, 3⟩, ⟨2, 1, 4, -2⟩, ⟨2, 1, 1, -1⟩],
      ![0, ⟨8, 0, 0, -4⟩, ⟨-8, 0, 0, 4⟩, ⟨-6, 1, 4, 2⟩]] := (rfl)

/-- First exact left eigenvalue $\lambda_1 = 1 + 2\mathbf{i} - \mathbf{j} + \mathbf{k}$ of
`matByprodDeficient`. -/
def lamDef1 : ℍ[ℝ] := ⟨1, 2, -1, 1⟩
/-- Defining equation for `lamDef1`. -/
theorem lamDef1_def : lamDef1 = ⟨1, 2, -1, 1⟩ := (rfl)
/-- Second exact left eigenvalue $\lambda_2 = -2 + \mathbf{i} + 4\mathbf{j}$ of
`matByprodDeficient`. -/
def lamDef2 : ℍ[ℝ] := ⟨-2, 1, 4, 0⟩
/-- Defining equation for `lamDef2`. -/
theorem lamDef2_def : lamDef2 = ⟨-2, 1, 4, 0⟩ := (rfl)
/-- Distinctness of the two left eigenvalues of `matByprodDeficient`. -/
theorem lamDef1_ne_lamDef2 : lamDef1 ≠ lamDef2 := fun h ↦ by
  have hre := congr_arg QuaternionAlgebra.re h; norm_num [lamDef1, lamDef2] at hre

private def deficientSimMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-1, 0, -2, 1], ![1, 1, 0, 0], ![1, 1, 1, 0], ![0, 0, -2, -1]]
private def deficientSimInvMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-1, 4, -4, -1], ![1, -3, 4, 1], ![0, -1, 1, 0], ![0, 2, -2, -1]]
private def deficientSimUnits : (Matrix (Fin 4) (Fin 4) ℝ)ˣ where
  val := deficientSimMat; inv := deficientSimInvMat
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [deficientSimMat, deficientSimInvMat,
      Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [deficientSimMat, deficientSimInvMat,
      Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private def deficientUpperTriMat : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  Matrix.of ![![lamDef1, ⟨0, -1, -1, 0⟩, 0, ⟨-6, -4, 8, -2⟩], ![0, lamDef1, 0, ⟨6, 2, -10, 2⟩],
    ![0, 0, lamDef2, ⟨-2, 0, 0, 1⟩], ![0, 0, 0, lamDef2]]

private theorem conj_matByprodDeficient_eq :
    (deficientSimUnits⁻¹ : (Matrix (Fin 4) (Fin 4) ℝ)ˣ).1.map Quaternion.coe *
        matByprodDeficient * deficientSimUnits.1.map Quaternion.coe =
      deficientUpperTriMat := by
  have hap : matByprodDeficient * deficientSimUnits.1.map Quaternion.coe = Matrix.of ![
      ![⟨-1, -2, 1, -1⟩, ⟨0, 1, 1, 0⟩, ⟨4, -2, -8, 0⟩, ⟨8, 5, -4, 0⟩],
      ![⟨1, 2, -1, 1⟩, ⟨1, 1, -2, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, -2, -2, 0⟩],
      ![⟨1, 2, -1, 1⟩, ⟨1, 1, -2, 1⟩, ⟨-2, 1, 4, 0⟩, ⟨-2, -2, -2, 1⟩],
      ![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨4, -2, -8, 0⟩, ⟨6, -1, -4, -2⟩]] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, matByprodDeficient, deficientSimUnits,
        deficientSimMat] <;> norm_num
  rw [Matrix.mul_assoc, hap]; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, deficientSimUnits, deficientSimInvMat,
      deficientUpperTriMat, lamDef1, lamDef2] <;> norm_num

private theorem upperTriangular_deficientUpperTriMat :
    deficientUpperTriMat.BlockTriangular id := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [deficientUpperTriMat]

/-- Exact left spectrum of `matByprodDeficient`: only $\lambda_1$ and $\lambda_2$ occur. -/
theorem matByprodDeficient_quatLeftSpectrum :
    matByprodDeficient.quatLeftSpectrum = {lamDef1, lamDef2} := by
  rw [← Matrix.quatLeftSpectrum_conj_real_units matByprodDeficient deficientSimUnits,
    conj_matByprodDeficient_eq,
    Matrix.quatLeftSpectrum_eq_range_diag_of_upperTriangular
      upperTriangular_deficientUpperTriMat]
  ext μ; simp only [Set.mem_range, Matrix.diag_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [deficientUpperTriMat], ?_⟩
  rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨2, rfl⟩]

/-- Left-spectrum deficiency of `matByprodDeficient`: its spectrum has cardinality $2 < 4$. -/
theorem natCard_matByprodDeficient_quatLeftSpectrum :
    Nat.card matByprodDeficient.quatLeftSpectrum = 2 := by
  let f : Fin 2 → matByprodDeficient.quatLeftSpectrum := fun i ↦ ⟨![lamDef1, lamDef2] i, by
    rw [matByprodDeficient_quatLeftSpectrum]; fin_cases i <;> simp⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨μ, hμ⟩ ↦ ?_⟩
    · have h := Subtype.ext_iff.mp hij; fin_cases i <;> fin_cases j <;>
        simp [f, lamDef1_ne_lamDef2, lamDef1_ne_lamDef2.symm] at h ⊢
    · rw [matByprodDeficient_quatLeftSpectrum] at hμ
      rcases hμ with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  exact (Nat.card_eq_of_bijective f hbij).symm.trans (by simp)

/-! ### Example: $4 \times 4$ spherical component with isolated points (`matByprodSpherical`) -/

/-- The $4 \times 4$ integer quaternion matrix whose left spectrum consists of a two-dimensional
spherical component together with two isolated simple left eigenvalues. -/
def matByprodSpherical : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  Matrix.of ![
    ![⟨2, 5, -5, 6⟩, ⟨12, -3, -5, 4⟩, ⟨8, -1, -1, -2⟩, ⟨20, -4, 2, 2⟩],
    ![⟨0, 0, 4, 0⟩, ⟨10, 4, -2, 4⟩, ⟨0, 0, 4, 0⟩, ⟨0, 0, 8, 0⟩],
    ![⟨8, -1, 3, -2⟩, ⟨28, -5, -3, 0⟩, ⟨2, 5, -1, 6⟩, ⟨20, -4, 10, 2⟩],
    ![⟨0, 0, -4, 0⟩, ⟨-20, 4, -6, -2⟩, ⟨0, 0, -4, 0⟩, ⟨-10, 8, -16, 2⟩]]

/-- Defining equation for `matByprodSpherical`. -/
theorem matByprodSpherical_def :
    matByprodSpherical = Matrix.of ![
      ![⟨2, 5, -5, 6⟩, ⟨12, -3, -5, 4⟩, ⟨8, -1, -1, -2⟩, ⟨20, -4, 2, 2⟩],
      ![⟨0, 0, 4, 0⟩, ⟨10, 4, -2, 4⟩, ⟨0, 0, 4, 0⟩, ⟨0, 0, 8, 0⟩],
      ![⟨8, -1, 3, -2⟩, ⟨28, -5, -3, 0⟩, ⟨2, 5, -1, 6⟩, ⟨20, -4, 10, 2⟩],
      ![⟨0, 0, -4, 0⟩, ⟨-20, 4, -6, -2⟩, ⟨0, 0, -4, 0⟩, ⟨-10, 8, -16, 2⟩]] := (rfl)

/-- Center $c = 10 + 4\mathbf{i} - 6\mathbf{j} + 4\mathbf{k}$ of the spherical left-eigenvalue
component of `matByprodSpherical`. -/
def sphCenter : ℍ[ℝ] := ⟨10, 4, -6, 4⟩
/-- Defining equation for `sphCenter`. -/
theorem sphCenter_def : sphCenter = ⟨10, 4, -6, 4⟩ := (rfl)

/-- Spherical left-eigenvalue component
$\mathcal{S} = \{c + 8(u_0 + u_1\mathbf{i} + u_2\mathbf{k}) \mid u_0^2 + u_1^2 + u_2^2 = 1\}$
of `matByprodSpherical`. -/
def sphSphereSet : Set ℍ[ℝ] :=
  {lam | ∃ u0 u1 u2 : ℝ, u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 ∧
    lam = sphCenter + (8 : ℝ) • ⟨u0, u1, 0, u2⟩}
/-- Defining equation for `sphSphereSet`. -/
theorem sphSphereSet_def :
    sphSphereSet = {lam | ∃ u0 u1 u2 : ℝ, u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 ∧
      lam = sphCenter + (8 : ℝ) • ⟨u0, u1, 0, u2⟩} := (rfl)

@[simp, grind =]
theorem mem_sphSphereSet_iff {lam : ℍ[ℝ]} :
    lam ∈ sphSphereSet ↔ ∃ u0 u1 u2 : ℝ, u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 ∧
      lam = sphCenter + (8 : ℝ) • ⟨u0, u1, 0, u2⟩ := Iff.rfl

/-- First isolated left eigenvalue $-6 + 6\mathbf{i} - 4\mathbf{j} + 8\mathbf{k}$ of
`matByprodSpherical`. -/
def sphIso1 : ℍ[ℝ] := ⟨-6, 6, -4, 8⟩
/-- Defining equation for `sphIso1`. -/
theorem sphIso1_def : sphIso1 = ⟨-6, 6, -4, 8⟩ := (rfl)
/-- Second isolated left eigenvalue $-10 + 8\mathbf{i} - 8\mathbf{j} + 2\mathbf{k}$ of
`matByprodSpherical`. -/
def sphIso2 : ℍ[ℝ] := ⟨-10, 8, -8, 2⟩
/-- Defining equation for `sphIso2`. -/
theorem sphIso2_def : sphIso2 = ⟨-10, 8, -8, 2⟩ := (rfl)
/-- Distinctness of the two isolated left eigenvalues of `matByprodSpherical`. -/
theorem sphIso1_ne_sphIso2 : sphIso1 ≠ sphIso2 := fun h ↦ by
  have hj := congr_arg QuaternionAlgebra.imJ h; norm_num [sphIso1, sphIso2] at hj

private def sphericalSimMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -1, -1, -1], ![1, 1, 0, 0], ![2, 0, 1, -1], ![-1, -1, 0, 1]]
private noncomputable def sphericalSimInvMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1 / 4, 3 / 4, 1 / 4, 1 / 2], ![-1 / 4, 1 / 4, -1 / 4, -1 / 2],
    ![-1 / 2, -1 / 2, 1 / 2, 0], ![0, 1, 0, 1]]
private noncomputable def sphericalSimUnits : (Matrix (Fin 4) (Fin 4) ℝ)ˣ where
  val := sphericalSimMat; inv := sphericalSimInvMat
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sphericalSimMat, sphericalSimInvMat,
      Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sphericalSimMat, sphericalSimInvMat,
      Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private def sphTopBlock : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of ![![sphCenter, ⟨0, 0, -8, 0⟩], ![⟨0, 0, 8, 0⟩, sphCenter]]
private def sphBlockDiagMat : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  Matrix.of ![![sphCenter, ⟨0, 0, -8, 0⟩, 0, 0], ![⟨0, 0, 8, 0⟩, sphCenter, 0, 0],
    ![0, 0, sphIso1, 0], ![0, 0, 0, sphIso2]]

private theorem conj_matByprodSpherical_eq :
    (sphericalSimUnits⁻¹ : (Matrix (Fin 4) (Fin 4) ℝ)ˣ).1.map Quaternion.coe *
        matByprodSpherical * sphericalSimUnits.1.map Quaternion.coe =
      sphBlockDiagMat := by
  have hap : matByprodSpherical * sphericalSimUnits.1.map Quaternion.coe = Matrix.of ![
      ![⟨10, 4, -14, 4⟩, ⟨-10, -4, -2, -4⟩, ⟨6, -6, 4, -8⟩, ⟨10, -8, 8, -2⟩],
      ![⟨10, 4, 2, 4⟩, ⟨10, 4, -14, 4⟩, 0, 0],
      ![⟨20, 8, -12, 8⟩, ⟨0, 0, -16, 0⟩, ⟨-6, 6, -4, 8⟩, ⟨10, -8, 8, -2⟩],
      ![⟨-10, -4, -2, -4⟩, ⟨-10, -4, 14, -4⟩, 0, ⟨-10, 8, -8, 2⟩]] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, matByprodSpherical, sphericalSimUnits,
        sphericalSimMat] <;> norm_num
  rw [Matrix.mul_assoc, hap]; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [-Quaternion.coe_inv, -Quaternion.coe_div, Matrix.mul_apply, Fin.sum_univ_four,
      sphericalSimUnits, sphericalSimInvMat, sphBlockDiagMat, sphCenter, sphIso1, sphIso2] <;>
    norm_num

private theorem quat_sq_eq_neg_one_iff_re_zero_normSq_one {q : ℍ[ℝ]} :
    q * q = -1 ↔ q.re = 0 ∧ q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
  refine ⟨fun hsq ↦ ?_, fun ⟨hre, hsum⟩ ↦ ?_⟩
  · have hi : 2 * q.re * q.imI = 0 := by have h := congr_arg (·.imI) hsq; simp at h; linarith
    have hj : 2 * q.re * q.imJ = 0 := by have h := congr_arg (·.imJ) hsq; simp at h; linarith
    have hk : 2 * q.re * q.imK = 0 := by have h := congr_arg (·.imK) hsq; simp at h; linarith
    have hre_sq : q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 = -1 := by
      have h := congr_arg (·.re) hsq; simp [sq] at h ⊢; linarith
    have hre : q.re = 0 := by_contra fun hne ↦ by
      have h2 : 2 * q.re ≠ 0 := mul_ne_zero two_ne_zero hne
      have := (mul_eq_zero.mp hi).resolve_left h2; have := (mul_eq_zero.mp hj).resolve_left h2
      have := (mul_eq_zero.mp hk).resolve_left h2; nlinarith [sq_nonneg q.re]
    exact ⟨hre, by nlinarith⟩
  · ext <;> simp [hre] <;> nlinarith

private theorem sphTopBlock_quatLeftSpectrum : sphTopBlock.quatLeftSpectrum = sphSphereSet := by
  ext lam; simp only [Matrix.mem_quatLeftSpectrum_iff, Matrix.isQuatLeftEigenpair_iff,
    mem_sphSphereSet_iff]
  set μ : ℍ[ℝ] := lam - sphCenter; set q : ℍ[ℝ] := (1 / 8 : ℝ) • (⟨0, 0, 1, 0⟩ * μ)
  constructor
  · rintro ⟨x, hx0, hx⟩
    have h0 : ⟨0, 0, -8, 0⟩ * x 1 = μ * x 0 := by
      have h := congr_fun hx 0
      simp only [sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h
      calc ⟨0, 0, -8, 0⟩ * x 1
          = (sphCenter * x 0 + ⟨0, 0, -8, 0⟩ * x 1) - sphCenter * x 0 := by abel
        _ = μ * x 0 := by rw [h]; simp [μ, sub_mul]
    have hx1 : x 1 = q * x 0 := by
      have hmul := congr_arg (((1 / 8 : ℝ) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) * ·) h0
      have hj8 : ((1 / 8 : ℝ) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) * ⟨0, 0, -8, 0⟩ = 1 := by
        ext <;> norm_num
      rwa [← mul_assoc, hj8, one_mul, ← mul_assoc, Algebra.smul_mul_assoc] at hmul
    have hx0_ne : x 0 ≠ 0 := fun hz ↦ hx0 <| funext fun i ↦ by fin_cases i <;> simp [hx1, hz]
    have h1 : ⟨0, 0, 8, 0⟩ * x 0 = μ * x 1 := by
      have h := congr_fun hx 1
      simp only [sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h
      calc ⟨0, 0, 8, 0⟩ * x 0
          = (⟨0, 0, 8, 0⟩ * x 0 + sphCenter * x 1) - sphCenter * x 1 := by abel
        _ = μ * x 1 := by rw [h]; simp [μ, sub_mul]
    have hq_sq : q * q = -1 := by
      have hmul := congr_arg (((1 / 8 : ℝ) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) * ·) h1
      have hj8 : ((1 / 8 : ℝ) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) * ⟨0, 0, 8, 0⟩ = -1 := by
        ext <;> norm_num
      rw [hx1, ← mul_assoc, hj8] at hmul
      have hqq : ((1 / 8 : ℝ) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) * (μ * (q * x 0)) = (q * q) * x 0 := by
        rw [← mul_assoc, Algebra.smul_mul_assoc]; exact (mul_assoc _ _ _).symm
      rw [hqq] at hmul; exact (mul_right_cancel₀ hx0_ne hmul).symm
    obtain ⟨hq_re, hq_sum⟩ := quat_sq_eq_neg_one_iff_re_zero_normSq_one.mp hq_sq
    refine ⟨q.imJ, -q.imK, q.imI, by linarith, ?_⟩
    have hdef : q = ⟨-(1 / 8) * μ.imJ, (1 / 8) * μ.imK,
        (1 / 8) * μ.re, -(1 / 8) * μ.imI⟩ := by ext <;> simp [q]
    have hμ : μ = (8 : ℝ) • ⟨q.imJ, -q.imK, 0, q.imI⟩ := by
      have himJ : μ.imJ = 0 := by
        linarith [show -(1 / 8) * μ.imJ = 0 by simpa [hdef] using hq_re]
      rw [hdef]; ext <;> simp [himJ]
    calc lam = sphCenter + μ := by simp [μ]
      _ = sphCenter + (8 : ℝ) • ⟨q.imJ, -q.imK, 0, q.imI⟩ := by rw [hμ]
  · rintro ⟨u0, u1, u2, hnorm, rfl⟩
    have hμ : μ = (8 : ℝ) • ⟨u0, u1, 0, u2⟩ := add_sub_cancel_left _ _
    have hq_eq : q = ⟨0, u2, u0, -u1⟩ := by
      rw [show q = (1 / 8 : ℝ) • (⟨0, 0, 1, 0⟩ * μ) from rfl, hμ]; ext <;> simp
    have hq_sq : q * q = -1 := by
      rw [hq_eq]; exact quat_sq_eq_neg_one_iff_re_zero_normSq_one.mpr ⟨rfl, by simp; linarith⟩
    refine ⟨![1, q], fun h0 ↦ one_ne_zero (congr_fun h0 0), funext fun i ↦ ?_⟩
    fin_cases i
    · simp [sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq_eq]
    · simp only [sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_one]
      have hprod : (sphCenter + (8 : ℝ) • ⟨u0, u1, 0, u2⟩) * q =
          ⟨0, 0, 8, 0⟩ + sphCenter * q := by
        rw [add_mul, add_comm]; congr 1; rw [hq_eq]; ext <;> simp <;> nlinarith
      exact hprod.symm

/-- Exact left spectrum of `matByprodSpherical`: the sphere `sphSphereSet` together with the
two isolated points `sphIso1` and `sphIso2`. -/
theorem matByprodSpherical_quatLeftSpectrum :
    matByprodSpherical.quatLeftSpectrum = sphSphereSet ∪ {sphIso1, sphIso2} := by
  rw [← Matrix.quatLeftSpectrum_conj_real_units matByprodSpherical sphericalSimUnits,
    conj_matByprodSpherical_eq, ← sphTopBlock_quatLeftSpectrum]
  ext lam; simp only [Matrix.mem_quatLeftSpectrum_iff, Matrix.isQuatLeftEigenpair_iff,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx0, hx⟩
    by_cases htop : (![x 0, x 1] : Fin 2 → ℍ[ℝ]) ≠ 0
    · left; refine ⟨![x 0, x 1], htop, funext fun i ↦ ?_⟩
      fin_cases i
      · simpa [sphBlockDiagMat, sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two] using congr_fun hx 0
      · simpa [sphBlockDiagMat, sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two] using congr_fun hx 1
    · push Not at htop
      have hx00 : x 0 = 0 := congr_fun htop 0; have hx01 : x 1 = 0 := congr_fun htop 1
      right; by_cases hx2 : x 2 ≠ 0
      · left; have h2 := congr_fun hx 2
        simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hx00, hx01] at h2
        exact (h2.resolve_right hx2).symm
      · push Not at hx2
        have hx3 : x 3 ≠ 0 := fun hx3 ↦ hx0 <| funext fun i ↦ by fin_cases i <;> assumption
        right; have h3 := congr_fun hx 3
        simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          hx00, hx01, hx2] at h3
        exact (h3.resolve_right hx3).symm
  · rintro (⟨y, hy0, hy⟩ | rfl | rfl)
    · refine ⟨![y 0, y 1, 0, 0], fun h0 ↦ hy0 <| funext fun i ↦ by
        fin_cases i <;> [exact congr_fun h0 0; exact congr_fun h0 1], funext fun i ↦ ?_⟩
      fin_cases i
      · simpa [sphBlockDiagMat, sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two] using congr_fun hy 0
      · simpa [sphBlockDiagMat, sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two] using congr_fun hy 1
      · simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · refine ⟨![0, 0, 1, 0], fun h0 ↦ one_ne_zero (congr_fun h0 2), funext fun i ↦ ?_⟩
      fin_cases i <;> simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · refine ⟨![0, 0, 0, 1], fun h0 ↦ one_ne_zero (congr_fun h0 3), funext fun i ↦ ?_⟩
      fin_cases i <;> simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Every eigenvalue on `sphSphereSet` lies in the affine plane
$\{\lambda \in \mathbb{H} \mid \mathrm{imJ}(\lambda) = -6\}$. -/
theorem imJ_eq_neg_six_of_mem_sphSphereSet {lam : ℍ[ℝ]} (h : lam ∈ sphSphereSet) :
    lam.imJ = -6 := by obtain ⟨u0, u1, u2, _, rfl⟩ := h; simp [sphCenter]

/-- `sphIso1` does not belong to the spherical component `sphSphereSet`. -/
theorem sphIso1_notMem_sphSphereSet : sphIso1 ∉ sphSphereSet := fun h ↦ by
  have hj := imJ_eq_neg_six_of_mem_sphSphereSet h; norm_num [sphIso1] at hj

/-- `sphIso2` does not belong to the spherical component `sphSphereSet`. -/
theorem sphIso2_notMem_sphSphereSet : sphIso2 ∉ sphSphereSet := fun h ↦ by
  have hj := imJ_eq_neg_six_of_mem_sphSphereSet h; norm_num [sphIso2] at hj

private theorem abs_imJ_sub_le_norm (p q : ℍ[ℝ]) : |p.imJ - q.imJ| ≤ ‖p - q‖ := by
  have hsq : (p.imJ - q.imJ) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [sq ‖p - q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
    nlinarith [sq_nonneg (p.re - q.re), sq_nonneg (p.imI - q.imI), sq_nonneg (p.imK - q.imK)]
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

private theorem sphIso_isolated_of_imJ {lam₀ : ℍ[ℝ]}
    (hspec₀ : lam₀ = sphIso1 ∨ lam₀ = sphIso2)
    (hsep : ∀ μ ∈ sphSphereSet ∪ {sphIso1, sphIso2}, μ ≠ lam₀ → 2 ≤ |μ.imJ - lam₀.imJ|) :
    Metric.ball lam₀ 1 ∩ matByprodSpherical.quatLeftSpectrum = {lam₀} := by
  refine Set.Subset.antisymm (fun lam ⟨hball, hspec⟩ ↦ ?_) ?_
  · rw [Metric.mem_ball, dist_eq_norm] at hball
    rw [matByprodSpherical_quatLeftSpectrum] at hspec; by_contra hne
    have := (hsep lam hspec hne).trans_lt ((abs_imJ_sub_le_norm lam lam₀).trans_lt hball)
    norm_num at this
  · rintro _ rfl; rw [matByprodSpherical_quatLeftSpectrum]
    exact ⟨Metric.mem_ball_self zero_lt_one, Or.inr hspec₀⟩

/-- Explicit radius-$1$ isolation of `sphIso1` inside `matByprodSpherical.quatLeftSpectrum`. -/
theorem sphIso1_isolated_in_quatLeftSpectrum :
    Metric.ball sphIso1 1 ∩ matByprodSpherical.quatLeftSpectrum = {sphIso1} :=
  sphIso_isolated_of_imJ (Or.inl rfl) fun μ hμ hne ↦ by
    rcases hμ with hsph | rfl | rfl
    · rw [imJ_eq_neg_six_of_mem_sphSphereSet hsph, show sphIso1.imJ = -4 from rfl]; norm_num
    · exact absurd rfl hne
    · norm_num [sphIso1, sphIso2]

/-- Explicit radius-$1$ isolation of `sphIso2` inside `matByprodSpherical.quatLeftSpectrum`. -/
theorem sphIso2_isolated_in_quatLeftSpectrum :
    Metric.ball sphIso2 1 ∩ matByprodSpherical.quatLeftSpectrum = {sphIso2} :=
  sphIso_isolated_of_imJ (Or.inr rfl) fun μ hμ hne ↦ by
    rcases hμ with hsph | rfl | rfl
    · rw [imJ_eq_neg_six_of_mem_sphSphereSet hsph, show sphIso2.imJ = -8 from rfl]; norm_num
    · norm_num [sphIso1, sphIso2]
    · exact absurd rfl hne

private theorem sphTopBlock_shift_ker_trivial {lam : ℍ[ℝ]} (hnot : lam ∉ sphSphereSet)
    {v : Fin 2 → ℍ[ℝ]} (hv : (sphTopBlock - Matrix.diagonal (fun _ ↦ lam)) *ᵥ v = 0) :
    v = 0 := by_contra fun hne ↦
  hnot (sphTopBlock_quatLeftSpectrum ▸ Matrix.mem_quatLeftSpectrum_iff.mpr
    ⟨v, Matrix.isQuatLeftEigenpair_iff.mpr
      ⟨hne, by rwa [← eigenDefect_eq_zero_iff, eigenDefect_eq_sub_diagonal_mulVec]⟩⟩)

private theorem exists_isSimpleGaugedLeftEigenpair_sphBlockDiag_bottom
    {k : Fin 2} {lam : ℍ[ℝ]} (hnot : lam ∉ sphSphereSet)
    (hdiag : sphBlockDiagMat k.succ.succ k.succ.succ = lam)
    (hother : sphBlockDiagMat (Fin.rev k).succ.succ (Fin.rev k).succ.succ ≠ lam)
    {y : Fin 4 → ℍ[ℝ]} (hy_val : y = ![0, 0, if k = 0 then -1 else 0, if k = 0 then 0 else -1])
    (hpos : 0 < ((sphericalSimUnits.1.map Quaternion.coe *ᵥ y) 0).re) :
    ∃ x : Fin 4 → ℍ[ℝ], IsSimpleGaugedLeftEigenpair matByprodSpherical 0 lam x := by
  subst hy_val; have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  refine ⟨regauge 0 (sphericalSimUnits.1.map Quaternion.coe *ᵥ _),
    isSimpleGaugedLeftEigenpair_of_conj_real_units sphericalSimUnits ?_ ?_ ?_ ?_ hpos⟩
  · rw [conj_matByprodSpherical_eq]; rcases hk with rfl | rfl
    · have hlam : sphIso1 = lam := hdiag
      exact funext fun i ↦ by fin_cases i <;>
        simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hlam]
    · have hlam : sphIso2 = lam := hdiag
      exact funext fun i ↦ by fin_cases i <;>
        simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hlam]
  · rw [conj_matByprodSpherical_eq]; intro v; refine ⟨fun hv ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have htop : (sphTopBlock - Matrix.diagonal (fun _ ↦ lam)) *ᵥ ![v 0, v 1] = 0 := by
        funext i; fin_cases i
        · simpa [sphBlockDiagMat, sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Fin.sum_univ_two] using congr_fun hv 0
        · simpa [sphBlockDiagMat, sphTopBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Fin.sum_univ_two] using congr_fun hv 1
      have hv01 := sphTopBlock_shift_ker_trivial hnot htop
      have hv0 : v 0 = 0 := congr_fun hv01 0; have hv1 : v 1 = 0 := congr_fun hv01 1
      rcases hk with rfl | rfl
      · have hv3 : v 3 = 0 := (mul_eq_zero.mp (by simpa [sphBlockDiagMat, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four] using congr_fun hv 3)).resolve_left
          (sub_ne_zero.mpr hother)
        exact ⟨-v 2, funext fun i ↦ by
          fin_cases i <;> simp [hv0, hv1, hv3, MulOpposite.smul_eq_mul_unop]⟩
      · have hv2 : v 2 = 0 := (mul_eq_zero.mp (by simpa [sphBlockDiagMat, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four] using congr_fun hv 2)).resolve_left
          (sub_ne_zero.mpr hother)
        exact ⟨-v 3, funext fun i ↦ by
          fin_cases i <;> simp [hv0, hv1, hv2, MulOpposite.smul_eq_mul_unop]⟩
    · rw [hq]; rcases hk with rfl | rfl
      · have hlam : sphIso1 = lam := hdiag
        exact funext fun i ↦ by fin_cases i <;>
          simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            MulOpposite.smul_eq_mul_unop, hlam]
      · have hlam : sphIso2 = lam := hdiag
        exact funext fun i ↦ by fin_cases i <;>
          simp [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            MulOpposite.smul_eq_mul_unop, hlam]
  · rw [conj_matByprodSpherical_eq]; intro mu hmu hmem
    obtain ⟨w, hw⟩ := mem_rightRange_iff.mp hmem; rcases hk with rfl | rfl
    · have hw2 : (sphIso1 - lam) * w 2 = -mu := by
        simpa [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
          congr_fun hw 2
      have hlam : sphIso1 = lam := hdiag
      rw [hlam, sub_self, zero_mul] at hw2; exact hmu (by simpa using hw2.symm)
    · have hw3 : (sphIso2 - lam) * w 3 = -mu := by
        simpa [sphBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
          congr_fun hw 3
      have hlam : sphIso2 = lam := hdiag
      rw [hlam, sub_self, zero_mul] at hw3; exact hmu (by simpa using hw3.symm)
  · intro i; rcases hk with rfl | rfl <;> fin_cases i <;> simp

/-- `sphIso1` admits a simple gauged left eigenpair for `matByprodSpherical` at pivot $0$. -/
theorem exists_isSimpleGaugedLeftEigenpair_sphIso1 :
    ∃ x : Fin 4 → ℍ[ℝ], IsSimpleGaugedLeftEigenpair matByprodSpherical 0 sphIso1 x :=
  exists_isSimpleGaugedLeftEigenpair_sphBlockDiag_bottom (k := 0) sphIso1_notMem_sphSphereSet
    rfl sphIso1_ne_sphIso2.symm rfl (by
      simp [sphericalSimUnits, sphericalSimMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four])

/-- `sphIso2` admits a simple gauged left eigenpair for `matByprodSpherical` at pivot $0$. -/
theorem exists_isSimpleGaugedLeftEigenpair_sphIso2 :
    ∃ x : Fin 4 → ℍ[ℝ], IsSimpleGaugedLeftEigenpair matByprodSpherical 0 sphIso2 x :=
  exists_isSimpleGaugedLeftEigenpair_sphBlockDiag_bottom (k := 1) sphIso2_notMem_sphSphereSet
    rfl sphIso1_ne_sphIso2 rfl (by
      simp [sphericalSimUnits, sphericalSimMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four])

private theorem continuous_quat_mk {f₀ f₁ f₂ f₃ : ℝ → ℝ} (h₀ : Continuous f₀)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous fun t : ℝ ↦ (⟨f₀ t, f₁ t, f₂ t, f₃ t⟩ : ℍ[ℝ]) := by
  have heq : (fun t : ℝ ↦ (⟨f₀ t, f₁ t, f₂ t, f₃ t⟩ : ℍ[ℝ])) =
      quatToVec4.symm.toContinuousLinearEquiv ∘ fun t : ℝ ↦ ![f₀ t, f₁ t, f₂ t, f₃ t] := by
    funext t; simp
  rw [heq]; exact quatToVec4.symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> simp [h₀, h₁, h₂, h₃])

/-- Every point of the spherical component `sphSphereSet` is a non-isolated accumulation point
of `matByprodSpherical.quatLeftSpectrum`. -/
theorem accPt_quatLeftSpectrum_of_mem_sphSphereSet {lam : ℍ[ℝ]} (h : lam ∈ sphSphereSet) :
    AccPt lam (𝓟 matByprodSpherical.quatLeftSpectrum) := by
  obtain ⟨u0, u1, u2, hnorm, rfl⟩ := h
  have hsin_pos : ∀ {t : ℝ}, 0 < t → t ≤ 1 → 0 < Real.sin t := fun ht0 ht1 ↦
    Real.sin_pos_of_pos_of_lt_pi ht0 (lt_of_le_of_lt ht1 (by linarith [Real.two_le_pi]))
  have hex_curve : ∃ γ : ℝ → ℍ[ℝ], Continuous γ ∧
      γ 0 = sphCenter + (8 : ℝ) • ⟨u0, u1, 0, u2⟩ ∧
      (∀ t : ℝ, γ t ∈ sphSphereSet) ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → γ t ≠ γ 0 := by
    by_cases h01 : u0 ^ 2 + u1 ^ 2 = 0
    · have hu0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
      have hu1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
      have hu2 : u2 ≠ 0 := fun h2 ↦ by simp [hu0, hu1, h2] at hnorm
      refine ⟨fun t ↦ sphCenter + (8 : ℝ) • ⟨0, -u2 * Real.sin t, 0, u2 * Real.cos t⟩, ?_, ?_,
        fun t ↦ ⟨0, -u2 * Real.sin t, u2 * Real.cos t, ?_, rfl⟩, fun t ht0 ht1 heq ↦ ?_⟩
      · exact continuous_const.add <| Continuous.const_smul (continuous_quat_mk continuous_const
          (continuous_const.mul Real.continuous_sin) continuous_const
          (continuous_const.mul Real.continuous_cos)) (8 : ℝ)
      · simp [hu0, hu1]
      · nlinarith [Real.sin_sq_add_cos_sq t, hu0, hu1]
      · have himI := congr_arg QuaternionAlgebra.imI heq
        simp only [Quaternion.imI_add, Quaternion.imI_smul, smul_eq_mul, Real.sin_zero,
          mul_zero, add_zero] at himI
        have hsin0 : Real.sin t = 0 := by
          rcases mul_eq_zero.mp (show 8 * (-u2 * Real.sin t) = 0 by linarith) with h8 | hsub
          · norm_num at h8
          · exact (mul_eq_zero.mp hsub).resolve_left (neg_ne_zero.mpr hu2)
        linarith [hsin_pos ht0 ht1]
    · refine ⟨fun t ↦ sphCenter + (8 : ℝ) •
          ⟨u0 * Real.cos t - u1 * Real.sin t, u0 * Real.sin t + u1 * Real.cos t, 0, u2⟩, ?_, ?_,
        fun t ↦ ⟨u0 * Real.cos t - u1 * Real.sin t, u0 * Real.sin t + u1 * Real.cos t, u2, ?_,
          rfl⟩, fun t ht0 ht1 heq ↦ ?_⟩
      · exact continuous_const.add <| Continuous.const_smul (continuous_quat_mk
          ((continuous_const.mul Real.continuous_cos).sub
            (continuous_const.mul Real.continuous_sin))
          ((continuous_const.mul Real.continuous_sin).add
            (continuous_const.mul Real.continuous_cos))
          continuous_const continuous_const) (8 : ℝ)
      · simp
      · calc (u0 * Real.cos t - u1 * Real.sin t) ^ 2 +
              (u0 * Real.sin t + u1 * Real.cos t) ^ 2 + u2 ^ 2
            = (u0 ^ 2 + u1 ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) + u2 ^ 2 := by ring
          _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, hnorm]
      · have hre := congr_arg QuaternionAlgebra.re heq
        have himI := congr_arg QuaternionAlgebra.imI heq
        simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.imI_add,
          Quaternion.imI_smul, smul_eq_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
          sub_zero] at hre himI
        have hprod : (u0 ^ 2 + u1 ^ 2) * ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2) = 0 := by
          have hd0 : u0 * (Real.cos t - 1) - u1 * Real.sin t = 0 := by linarith
          have hd1 : u0 * Real.sin t + u1 * (Real.cos t - 1) = 0 := by linarith
          calc (u0 ^ 2 + u1 ^ 2) * ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2)
              = (u0 * (Real.cos t - 1) - u1 * Real.sin t) ^ 2 +
                (u0 * Real.sin t + u1 * (Real.cos t - 1)) ^ 2 := by ring
            _ = 0 := by rw [hd0, hd1]; ring
        nlinarith [sq_nonneg (Real.cos t - 1), sq_nonneg (Real.sin t), hsin_pos ht0 ht1,
          (mul_eq_zero.mp hprod).resolve_left h01]
  obtain ⟨γ, hγ_cont, hγ0, hγ_mem, hγ_ne⟩ := hex_curve
  rw [accPt_iff_nhds]; intro U hU
  have hinv_tend : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 2) : ℝ)) atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun m ↦ by dsimp; push_cast; ring
  rw [← hγ0] at hU
  obtain ⟨m, hmU⟩ := (((hγ_cont.tendsto 0).comp hinv_tend).eventually hU).exists
  have ht_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have ht_le : (1 / ((m : ℝ) + 2) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨γ (1 / ((m : ℝ) + 2)), ⟨hmU, ?_⟩, hγ0 ▸ hγ_ne _ ht_pos ht_le⟩
  rw [matByprodSpherical_quatLeftSpectrum]; exact Or.inl (hγ_mem _)

end Papers.arxiv_2603_00018
