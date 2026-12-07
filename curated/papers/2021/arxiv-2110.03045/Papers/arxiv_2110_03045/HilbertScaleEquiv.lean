module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix G. Jones, Gideon Simpson, "Iterate
   Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem", arXiv:2110.03045,
   https://arxiv.org/abs/2110.03045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.HilbertScale
public import Papers.arxiv_2110_03045.LownerHeinz

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Fractional Hilbert Scale Equivalence (`Proposition 2.3`)

Derivation of the two-sided fractional Hilbert scale norm equivalence and domain identification
between $\Sigma$ and $B^* B$ for $|\theta| \le 1$ from the $\theta = 1$ bridge condition
$C^{-1} \|x\|_{1+\nu} \le \|(B^* B)^{1/2} x\| \le C \|x\|_{1+\nu}$ (`Assumption 1`,
`\eqref{e:Hscale}`), combining Löwner--Heinz interpolation (`0 ≤ θ ≤ 1`) with finite-dimensional
Cauchy--Schwarz duality (`-1 ≤ θ < 0`).

## Main declarations

* `Papers.arxiv_2110_03045.pos_of_hilbertScale_one_equiv`: strict positivity of every
  eigenvalue of $B^* B$ when $B^* B$ dominates a positive power of $\Sigma$.
* `Papers.arxiv_2110_03045.hilbertScale_equiv_of_one`: Proposition 2.3, proving
  `bX.MemHilbertScale σ (θ * (1 + ν) / 2) x ↔ bB.MemHilbertScale μ (θ / 2) x` and
  $C^{-1} \|x\|_{\theta(1+\nu)} \le \|(B^* B)^{\theta/2} x\| \le C \|x\|_{\theta(1+\nu)}$
  for all $\theta \in [-1, 1]$.

## Source correspondence

Corresponds to Proposition 2.3 (`\label{p:hilbertscale}`, lines 524--537) of
`main.tex` (`arXiv:2110.03045`).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2110_03045

section HilbertScaleEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positivity of every eigenvalue of $B^* B$ when $B^* B$ dominates a strictly positive power of
$\Sigma$ (`Assumption 1`, `\eqref{e:Hscale}`). -/
theorem pos_of_hilbertScale_one_equiv {ιX ιB : Type*}
    (bX : HilbertBasis ιX ℝ H) {σ : ιX → ℝ} (hσ_pos : ∀ i, 0 < σ i)
    {Λ_σ : ℝ} (hσ_high : ∀ i, σ i ≤ Λ_σ)
    (bB : HilbertBasis ιB ℝ H) {μ : ιB → ℝ} (hμ_nonneg : ∀ j, 0 ≤ μ j)
    {C ν : ℝ} (hC : 1 < C) (hν : 0 < ν)
    (hlow : ∀ x : H,
      C⁻¹ * bX.hilbertScaleNorm σ ((1 + ν) / 2) x ≤ bB.hilbertScaleNorm μ (1 / 2) x) (j : ιB) :
    0 < μ j := by
  by_contra hle0
  have hμj : μ j = 0 := le_antisymm (not_lt.mp hle0) (hμ_nonneg j)
  have hbj := hlow (bB j)
  rw [bB.hilbertScaleNorm_basis (hμ_nonneg j) (1 / 2), hμj,
    Real.zero_rpow (by norm_num)] at hbj
  have hC_pos : 0 < C⁻¹ := inv_pos.mpr (zero_lt_one.trans hC)
  have hnorm0 : bX.hilbertScaleNorm σ ((1 + ν) / 2) (bB j) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hbj hC_pos) (bX.hilbertScaleNorm_nonneg _ _ _)
  have hsq0 : ∑' i, (σ i) ^ (2 * ((1 + ν) / 2)) * (bX.repr (bB j) i) ^ 2 = 0 := by
    rw [← bX.hilbertScaleNorm_sq (fun i ↦ (hσ_pos i).le), hnorm0, sq, mul_zero]
  have hsumm : Summable fun i ↦ (σ i) ^ (2 * ((1 + ν) / 2)) * (bX.repr (bB j) i) ^ 2 := by
    have h1ν : 0 ≤ 2 * ((1 + ν) / 2) := by linarith
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (Real.rpow_nonneg (hσ_pos i).le _) (sq_nonneg _))
      (fun i ↦ ?_) ((bX.summable_norm_sq_inner (bB j)).mul_left (Λ_σ ^ (2 * ((1 + ν) / 2))))
    have hpow : (σ i) ^ (2 * ((1 + ν) / 2)) ≤ Λ_σ ^ (2 * ((1 + ν) / 2)) :=
      Real.rpow_le_rpow (hσ_pos i).le (hσ_high i) h1ν
    have hrep : (bX.repr (bB j) i) ^ 2 = ‖⟪bX i, bB j⟫‖ ^ 2 := by
      rw [bX.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hrep]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hterm0 : ∀ i, (σ i) ^ (2 * ((1 + ν) / 2)) * (bX.repr (bB j) i) ^ 2 = 0 := fun i ↦ by
    have hnonneg : ∀ k, 0 ≤ (σ k) ^ (2 * ((1 + ν) / 2)) * (bX.repr (bB j) k) ^ 2 := fun k ↦
      mul_nonneg (Real.rpow_nonneg (hσ_pos k).le _) (sq_nonneg _)
    have hle0 : (σ i) ^ (2 * ((1 + ν) / 2)) * (bX.repr (bB j) i) ^ 2 ≤ 0 :=
      hsq0 ▸ hsumm.le_tsum i fun k _ ↦ hnonneg k
    exact le_antisymm hle0 (hnonneg i)
  have hrepr0 : ∀ i, bX.repr (bB j) i = 0 := fun i ↦ by
    have h1 := hterm0 i
    have hsp : (σ i) ^ (2 * ((1 + ν) / 2)) ≠ 0 :=
      (Real.rpow_pos_of_pos (hσ_pos i) _).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hsp)
  have hbj0 : bB j = 0 := bX.repr.injective (by ext i; simp [hrepr0 i])
  have hnorm1 : ‖bB j‖ = 1 := bB.orthonormal.norm_eq_one j
  rw [hbj0, norm_zero] at hnorm1
  norm_num at hnorm1

/-- **Proposition 2.3**: if $\Sigma$ and $B^* B$ satisfy the $\theta = 1$
Hilbert-scale norm equivalence $C^{-1} \|x\|_{1+\nu} \le \|(B^* B)^{1/2} x\| \le C \|x\|_{1+\nu}$
with $C > 1$ and $\nu > 0$, then for every $\theta \in [-1, 1]$ and $x \in H$:
1. $x \in \mathrm{Dom}(\Sigma^{-\theta(1+\nu)/2}) \iff x \in \mathrm{Dom}((B^* B)^{-\theta/2})$, and
2. $C^{-1} \|x\|_{\theta(1+\nu)} \le \|(B^* B)^{\theta/2} x\| \le C \|x\|_{\theta(1+\nu)}$. -/
theorem hilbertScale_equiv_of_one {ιX ιB : Type*}
    (bX : HilbertBasis ιX ℝ H) {σ : ιX → ℝ} (hσ_pos : ∀ i, 0 < σ i)
    {Λ_σ : ℝ} (hσ_high : ∀ i, σ i ≤ Λ_σ)
    (bB : HilbertBasis ιB ℝ H) {μ : ιB → ℝ} (hμ_nonneg : ∀ j, 0 ≤ μ j)
    {Λ_μ : ℝ} (hμ_high : ∀ j, μ j ≤ Λ_μ)
    {C ν : ℝ} (hC : 1 < C) (hν : 0 < ν)
    (hlow1 : ∀ x : H,
      C⁻¹ * bX.hilbertScaleNorm σ ((1 + ν) / 2) x ≤ bB.hilbertScaleNorm μ (1 / 2) x)
    (hhigh1 : ∀ x : H,
      bB.hilbertScaleNorm μ (1 / 2) x ≤ C * bX.hilbertScaleNorm σ ((1 + ν) / 2) x)
    {θ : ℝ} (hθ_lo : -1 ≤ θ) (hθ_hi : θ ≤ 1) :
    (∀ x : H, bX.MemHilbertScale σ (θ * (1 + ν) / 2) x ↔ bB.MemHilbertScale μ (θ / 2) x) ∧
    (∀ x : H,
      C⁻¹ * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x ≤ bB.hilbertScaleNorm μ (θ / 2) x) ∧
    (∀ x : H,
      bB.hilbertScaleNorm μ (θ / 2) x ≤ C * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x) := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hC_m2 : 0 ≤ C ^ (-2 : ℝ) := Real.rpow_nonneg hC_pos.le _
  have hC_p2 : 0 ≤ C ^ (2 : ℝ) := Real.rpow_nonneg hC_pos.le _
  have hμ_pos : ∀ j, 0 < μ j :=
    pos_of_hilbertScale_one_equiv bX hσ_pos hσ_high bB hμ_nonneg hC hν hlow1
  let Λσ : ℝ := max 0 Λ_σ
  let Λμ : ℝ := max 0 Λ_μ
  have hΛσ : 0 ≤ Λσ := le_max_left 0 Λ_σ
  have hΛμ : 0 ≤ Λμ := le_max_left 0 Λ_μ
  have hσ_le : ∀ i, σ i ≤ Λσ := fun i ↦ (hσ_high i).trans (le_max_right 0 Λ_σ)
  have hμ_le : ∀ j, μ j ≤ Λμ := fun j ↦ (hμ_high j).trans (le_max_right 0 Λ_μ)
  have hquad_low1 : ∀ x : H,
      ∑' i, (C ^ (-2 : ℝ) * (σ i) ^ (1 + ν)) * (bX.repr x i) ^ 2 ≤
        ∑' j, μ j * (bB.repr x j) ^ 2 := by
    intro x
    have h1 := hlow1 x
    have hsq : (C⁻¹ * bX.hilbertScaleNorm σ ((1 + ν) / 2) x) ^ 2 ≤
        (bB.hilbertScaleNorm μ (1 / 2) x) ^ 2 :=
      pow_le_pow_left₀
        (mul_nonneg (inv_nonneg.mpr hC_pos.le) (bX.hilbertScaleNorm_nonneg _ _ _)) h1 2
    rw [mul_pow, bX.hilbertScaleNorm_sq (fun i ↦ (hσ_pos i).le),
      bB.hilbertScaleNorm_sq hμ_nonneg, ← tsum_mul_left] at hsq
    have hL : (fun i ↦ C⁻¹ ^ 2 * ((σ i) ^ (2 * ((1 + ν) / 2)) * (bX.repr x i) ^ 2)) =
        fun i ↦ (C ^ (-2 : ℝ) * (σ i) ^ (1 + ν)) * (bX.repr x i) ^ 2 := by
      ext i
      have h2e : 2 * ((1 + ν) / 2) = 1 + ν := by ring
      rw [h2e, Real.rpow_neg hC_pos.le, Real.rpow_two, inv_pow, mul_assoc]
    have hR : (fun j ↦ (μ j) ^ (2 * ((1 : ℝ) / 2)) * (bB.repr x j) ^ 2) =
        fun j ↦ μ j * (bB.repr x j) ^ 2 := by
      ext j
      norm_num
    rwa [hL, hR] at hsq
  have hquad_high1 : ∀ x : H,
      ∑' j, μ j * (bB.repr x j) ^ 2 ≤
        ∑' i, (C ^ (2 : ℝ) * (σ i) ^ (1 + ν)) * (bX.repr x i) ^ 2 := by
    intro x
    have h1 := hhigh1 x
    have hsq : (bB.hilbertScaleNorm μ (1 / 2) x) ^ 2 ≤
        (C * bX.hilbertScaleNorm σ ((1 + ν) / 2) x) ^ 2 :=
      pow_le_pow_left₀ (bB.hilbertScaleNorm_nonneg _ _ _) h1 2
    rw [mul_pow, bX.hilbertScaleNorm_sq (fun i ↦ (hσ_pos i).le),
      bB.hilbertScaleNorm_sq hμ_nonneg, ← tsum_mul_left] at hsq
    have hL : (fun j ↦ (μ j) ^ (2 * ((1 : ℝ) / 2)) * (bB.repr x j) ^ 2) =
        fun j ↦ μ j * (bB.repr x j) ^ 2 := by
      ext j
      norm_num
    have hR : (fun i ↦ C ^ 2 * ((σ i) ^ (2 * ((1 + ν) / 2)) * (bX.repr x i) ^ 2)) =
        fun i ↦ (C ^ (2 : ℝ) * (σ i) ^ (1 + ν)) * (bX.repr x i) ^ 2 := by
      ext i
      have h2e : 2 * ((1 + ν) / 2) = 1 + ν := by ring
      rw [h2e, Real.rpow_two, mul_assoc]
    rwa [hL, hR] at hsq
  have hnonneg_case : ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 →
      (∀ x : H, bX.MemHilbertScale σ (η * (1 + ν) / 2) x ∧ bB.MemHilbertScale μ (η / 2) x) ∧
      (∀ x : H,
        C⁻¹ * bX.hilbertScaleNorm σ (η * (1 + ν) / 2) x ≤ bB.hilbertScaleNorm μ (η / 2) x) ∧
      (∀ x : H,
        bB.hilbertScaleNorm μ (η / 2) x ≤ C * bX.hilbertScaleNorm σ (η * (1 + ν) / 2) x) := by
    intro η hη0 hη1
    have hmemX : ∀ x : H, bX.MemHilbertScale σ (η * (1 + ν) / 2) x := fun x ↦ by
      rw [HilbertBasis.memHilbertScale_def]
      have hexp : 2 * (η * (1 + ν) / 2) = η * (1 + ν) := by ring
      have hexp0 : 0 ≤ η * (1 + ν) := by nlinarith
      refine Summable.of_nonneg_of_le
        (fun i ↦ mul_nonneg (Real.rpow_nonneg (hσ_pos i).le _) (sq_nonneg _))
        (fun i ↦ ?_) ((bX.summable_norm_sq_inner x).mul_left (Λσ ^ (η * (1 + ν))))
      rw [hexp]
      have hpow : (σ i) ^ (η * (1 + ν)) ≤ Λσ ^ (η * (1 + ν)) :=
        Real.rpow_le_rpow (hσ_pos i).le (hσ_le i) hexp0
      have hrep : (bX.repr x i) ^ 2 = ‖⟪bX i, x⟫‖ ^ 2 := by
        rw [bX.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      rw [hrep]
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hmemB : ∀ x : H, bB.MemHilbertScale μ (η / 2) x := fun x ↦ by
      rw [HilbertBasis.memHilbertScale_def]
      have hexp : 2 * (η / 2) = η := by ring
      refine Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (Real.rpow_nonneg (hμ_pos j).le _) (sq_nonneg _))
        (fun j ↦ ?_) ((bB.summable_norm_sq_inner x).mul_left (Λμ ^ η))
      rw [hexp]
      have hpow : (μ j) ^ η ≤ Λμ ^ η := Real.rpow_le_rpow (hμ_pos j).le (hμ_le j) hη0
      have hrep : (bB.repr x j) ^ 2 = ‖⟪bB j, x⟫‖ ^ 2 := by
        rw [bB.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      rw [hrep]
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hquad_low_η : ∀ x : H,
        ∑' i, (C ^ (-2 * η) * (σ i) ^ (η * (1 + ν))) * (bX.repr x i) ^ 2 ≤
          ∑' j, (μ j) ^ η * (bB.repr x j) ^ 2 := by
      intro x
      have hδ : ∀ δ : ℝ, 0 < δ →
          ∑' i, (C ^ (-2 * η) * (σ i) ^ (η * (1 + ν))) * (bX.repr x i) ^ 2 ≤
            ∑' j, (μ j + δ) ^ η * (bB.repr x j) ^ 2 := by
        intro δ hδ_pos
        have hlh := lowner_heinz_diagonal_pos
          bX (w₁ := fun i ↦ C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) + δ) (c₁ := δ)
          (M₁ := C ^ (-2 : ℝ) * Λσ ^ (1 + ν) + δ) hδ_pos
          (fun i ↦ by
            have h0 : 0 ≤ C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) :=
              mul_nonneg hC_m2 (Real.rpow_nonneg (hσ_pos i).le _)
            linarith)
          (fun i ↦ by
            have hp : (σ i) ^ (1 + ν) ≤ Λσ ^ (1 + ν) :=
              Real.rpow_le_rpow (hσ_pos i).le (hσ_le i) (by linarith)
            nlinarith)
          bB (w₂ := fun j ↦ μ j + δ) (c₂ := δ) (M₂ := Λμ + δ) hδ_pos
          (fun j ↦ by linarith [hμ_pos j])
          (fun j ↦ by linarith [hμ_le j])
          (fun y ↦ by
            have h1 := hquad_low1 y
            have hs1 : Summable fun i ↦ (C ^ (-2 : ℝ) * (σ i) ^ (1 + ν)) * (bX.repr y i) ^ 2 := by
              refine Summable.of_nonneg_of_le
                (fun i ↦ mul_nonneg (mul_nonneg hC_m2 (Real.rpow_nonneg (hσ_pos i).le _))
                  (sq_nonneg _))
                (fun i ↦ ?_) ((bX.summable_norm_sq_inner y).mul_left
                  (C ^ (-2 : ℝ) * Λσ ^ (1 + ν)))
              have hp : (σ i) ^ (1 + ν) ≤ Λσ ^ (1 + ν) :=
                Real.rpow_le_rpow (hσ_pos i).le (hσ_le i) (by linarith)
              have hrep : (bX.repr y i) ^ 2 = ‖⟪bX i, y⟫‖ ^ 2 := by
                rw [bX.repr_apply_apply, Real.norm_eq_abs, sq_abs]
              rw [hrep]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp hC_m2) (sq_nonneg _)
            have hs2 : Summable fun j ↦ μ j * (bB.repr y j) ^ 2 := by
              refine Summable.of_nonneg_of_le
                (fun j ↦ mul_nonneg (hμ_pos j).le (sq_nonneg _))
                (fun j ↦ ?_) ((bB.summable_norm_sq_inner y).mul_left Λμ)
              have hrep : (bB.repr y j) ^ 2 = ‖⟪bB j, y⟫‖ ^ 2 := by
                rw [bB.repr_apply_apply, Real.norm_eq_abs, sq_abs]
              rw [hrep]
              exact mul_le_mul_of_nonneg_right (hμ_le j) (sq_nonneg _)
            have hs3 : Summable fun i ↦ δ * (bX.repr y i) ^ 2 := by
              simpa [bX.repr_apply_apply] using (bX.summable_norm_sq_inner y).mul_left δ
            have hs4 : Summable fun j ↦ δ * (bB.repr y j) ^ 2 := by
              simpa [bB.repr_apply_apply] using (bB.summable_norm_sq_inner y).mul_left δ
            have hadd1 : (fun i ↦ (C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) + δ) * (bX.repr y i) ^ 2) =
                (fun i ↦ (C ^ (-2 : ℝ) * (σ i) ^ (1 + ν)) * (bX.repr y i) ^ 2 +
                  δ * (bX.repr y i) ^ 2) := by ext i; ring
            have hadd2 : (fun j ↦ (μ j + δ) * (bB.repr y j) ^ 2) =
                (fun j ↦ μ j * (bB.repr y j) ^ 2 + δ * (bB.repr y j) ^ 2) := by ext j; ring
            rw [hadd1, hadd2, hs1.tsum_add hs3, hs2.tsum_add hs4]
            have hparseval : ∑' i, δ * (bX.repr y i) ^ 2 = ∑' j, δ * (bB.repr y j) ^ 2 := by
              rw [tsum_mul_left, tsum_mul_left]
              congr 1
              simpa [bX.repr_apply_apply, bB.repr_apply_apply] using
                (bX.tsum_norm_sq_inner y).trans (bB.tsum_norm_sq_inner y).symm
            linarith)
          hη0 hη1 x
        refine le_trans ?_ hlh
        have hs_unshifted :
            Summable fun i ↦ (C ^ (-2 * η) * (σ i) ^ (η * (1 + ν))) * (bX.repr x i) ^ 2 := by
          have h2 : (fun i ↦ (C ^ (-2 * η) * (σ i) ^ (η * (1 + ν))) * (bX.repr x i) ^ 2) =
              fun i ↦ C ^ (-2 * η) * ((σ i) ^ (2 * (η * (1 + ν) / 2)) * (bX.repr x i) ^ 2) := by
            ext i
            have he2 : 2 * (η * (1 + ν) / 2) = η * (1 + ν) := by ring
            rw [he2]
            ring
          rw [h2]; exact (hmemX x).mul_left _
        have hs_shifted :
            Summable fun i ↦ (C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) + δ) ^ η * (bX.repr x i) ^ 2 := by
          refine Summable.of_nonneg_of_le
            (fun i ↦ mul_nonneg (Real.rpow_nonneg
              (add_nonneg (mul_nonneg hC_m2 (Real.rpow_nonneg (hσ_pos i).le _)) hδ_pos.le) _)
              (sq_nonneg _))
            (fun i ↦ ?_) ((bX.summable_norm_sq_inner x).mul_left
              ((C ^ (-2 : ℝ) * Λσ ^ (1 + ν) + δ) ^ η))
          have hp : (σ i) ^ (1 + ν) ≤ Λσ ^ (1 + ν) :=
            Real.rpow_le_rpow (hσ_pos i).le (hσ_le i) (by linarith)
          have hbase : C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) + δ ≤ C ^ (-2 : ℝ) * Λσ ^ (1 + ν) + δ := by
            nlinarith
          have hbase0 : 0 ≤ C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) + δ :=
            add_nonneg (mul_nonneg hC_m2 (Real.rpow_nonneg (hσ_pos i).le _)) hδ_pos.le
          have hrep : (bX.repr x i) ^ 2 = ‖⟪bX i, x⟫‖ ^ 2 := by
            rw [bX.repr_apply_apply, Real.norm_eq_abs, sq_abs]
          rw [hrep]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hbase0 hbase hη0) (sq_nonneg _)
        refine hs_unshifted.tsum_le_tsum (fun i ↦ ?_) hs_shifted
        have hbase0 : 0 ≤ C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) :=
          mul_nonneg hC_m2 (Real.rpow_nonneg (hσ_pos i).le _)
        have hbase_le : C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) ≤ C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) + δ := by
          linarith
        have hpow_le : (C ^ (-2 : ℝ) * (σ i) ^ (1 + ν)) ^ η ≤
            (C ^ (-2 : ℝ) * (σ i) ^ (1 + ν) + δ) ^ η :=
          Real.rpow_le_rpow hbase0 hbase_le hη0
        have hmul_rpow : (C ^ (-2 : ℝ) * (σ i) ^ (1 + ν)) ^ η =
            C ^ (-2 * η) * (σ i) ^ (η * (1 + ν)) := by
          rw [Real.mul_rpow hC_m2 (Real.rpow_nonneg (hσ_pos i).le _),
            ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul (hσ_pos i).le]
          congr 1; congr 1; ring
        rw [← hmul_rpow]
        exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
      have htend_rhs :
          Tendsto (fun m : ℕ ↦ ∑' j, (μ j + ((m : ℝ) + 1)⁻¹) ^ η * (bB.repr x j) ^ 2)
            atTop (𝓝 (∑' j, (μ j) ^ η * (bB.repr x j) ^ 2)) := by
        refine tendsto_tsum_of_nonneg_dominated
          ((bB.summable_norm_sq_inner x).mul_left ((Λμ + 1) ^ η))
          (fun m j ↦ mul_nonneg
            (Real.rpow_nonneg (add_nonneg (hμ_pos j).le (by positivity)) _) (sq_nonneg _))
          (fun j ↦ mul_nonneg (Real.rpow_nonneg (hμ_pos j).le _) (sq_nonneg _))
          (fun m j ↦ ?_) (fun j ↦ ?_)
        · have hinv1 : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
          have hpow : (μ j + ((m : ℝ) + 1)⁻¹) ^ η ≤ (Λμ + 1) ^ η :=
            Real.rpow_le_rpow (add_nonneg (hμ_pos j).le (by positivity))
              (by linarith [hμ_le j]) hη0
          have hrep : (bB.repr x j) ^ 2 = ‖⟪bB j, x⟫‖ ^ 2 := by
            rw [bB.repr_apply_apply, Real.norm_eq_abs, sq_abs]
          rw [hrep]
          exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        · have ht1 : Tendsto (fun m : ℕ ↦ μ j + ((m : ℝ) + 1)⁻¹) atTop (𝓝 (μ j)) := by
            simpa using (tendsto_const_nhds (x := μ j)).add
              (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          exact ((Real.continuous_rpow_const hη0).continuousAt.tendsto.comp ht1).mul
            tendsto_const_nhds
      exact ge_of_tendsto' htend_rhs fun (m : ℕ) ↦
        hδ (((m : ℝ) + 1)⁻¹)
          (inv_pos.mpr (by have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith))
    have hquad_high_η : ∀ x : H,
        ∑' j, (μ j) ^ η * (bB.repr x j) ^ 2 ≤
          ∑' i, (C ^ (2 * η) * (σ i) ^ (η * (1 + ν))) * (bX.repr x i) ^ 2 := by
      intro x
      have hδ : ∀ δ : ℝ, 0 < δ →
          ∑' j, (μ j) ^ η * (bB.repr x j) ^ 2 ≤
            ∑' i, (C ^ (2 : ℝ) * (σ i) ^ (1 + ν) + δ) ^ η * (bX.repr x i) ^ 2 := by
        intro δ hδ_pos
        have hlh := lowner_heinz_diagonal_pos
          bB (w₁ := fun j ↦ μ j + δ) (c₁ := δ) (M₁ := Λμ + δ) hδ_pos
          (fun j ↦ by linarith [hμ_pos j])
          (fun j ↦ by linarith [hμ_le j])
          bX (w₂ := fun i ↦ C ^ (2 : ℝ) * (σ i) ^ (1 + ν) + δ) (c₂ := δ)
          (M₂ := C ^ (2 : ℝ) * Λσ ^ (1 + ν) + δ) hδ_pos
          (fun i ↦ by
            have h0 : 0 ≤ C ^ (2 : ℝ) * (σ i) ^ (1 + ν) :=
              mul_nonneg hC_p2 (Real.rpow_nonneg (hσ_pos i).le _)
            linarith)
          (fun i ↦ by
            have hp : (σ i) ^ (1 + ν) ≤ Λσ ^ (1 + ν) :=
              Real.rpow_le_rpow (hσ_pos i).le (hσ_le i) (by linarith)
            linarith [mul_le_mul_of_nonneg_left hp hC_p2])
          (fun y ↦ by
            have h1 := hquad_high1 y
            have hs1 : Summable fun j ↦ μ j * (bB.repr y j) ^ 2 := by
              refine Summable.of_nonneg_of_le
                (fun j ↦ mul_nonneg (hμ_pos j).le (sq_nonneg _))
                (fun j ↦ ?_) ((bB.summable_norm_sq_inner y).mul_left Λμ)
              have hrep : (bB.repr y j) ^ 2 = ‖⟪bB j, y⟫‖ ^ 2 := by
                rw [bB.repr_apply_apply, Real.norm_eq_abs, sq_abs]
              rw [hrep]
              exact mul_le_mul_of_nonneg_right (hμ_le j) (sq_nonneg _)
            have hs2 : Summable fun i ↦ (C ^ (2 : ℝ) * (σ i) ^ (1 + ν)) * (bX.repr y i) ^ 2 := by
              refine Summable.of_nonneg_of_le
                (fun i ↦ mul_nonneg (mul_nonneg hC_p2 (Real.rpow_nonneg (hσ_pos i).le _))
                  (sq_nonneg _))
                (fun i ↦ ?_) ((bX.summable_norm_sq_inner y).mul_left
                  (C ^ (2 : ℝ) * Λσ ^ (1 + ν)))
              have hp : (σ i) ^ (1 + ν) ≤ Λσ ^ (1 + ν) :=
                Real.rpow_le_rpow (hσ_pos i).le (hσ_le i) (by linarith)
              have hrep : (bX.repr y i) ^ 2 = ‖⟪bX i, y⟫‖ ^ 2 := by
                rw [bX.repr_apply_apply, Real.norm_eq_abs, sq_abs]
              rw [hrep]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC_p2) (sq_nonneg _)
            have hs3 : Summable fun j ↦ δ * (bB.repr y j) ^ 2 := by
              simpa [bB.repr_apply_apply] using (bB.summable_norm_sq_inner y).mul_left δ
            have hs4 : Summable fun i ↦ δ * (bX.repr y i) ^ 2 := by
              simpa [bX.repr_apply_apply] using (bX.summable_norm_sq_inner y).mul_left δ
            have hadd1 : (fun j ↦ (μ j + δ) * (bB.repr y j) ^ 2) =
                (fun j ↦ μ j * (bB.repr y j) ^ 2 + δ * (bB.repr y j) ^ 2) := by ext j; ring
            have hadd2 : (fun i ↦ (C ^ (2 : ℝ) * (σ i) ^ (1 + ν) + δ) * (bX.repr y i) ^ 2) =
                (fun i ↦ (C ^ (2 : ℝ) * (σ i) ^ (1 + ν)) * (bX.repr y i) ^ 2 +
                  δ * (bX.repr y i) ^ 2) := by ext i; ring
            rw [hadd1, hadd2, hs1.tsum_add hs3, hs2.tsum_add hs4]
            have hparseval : ∑' j, δ * (bB.repr y j) ^ 2 = ∑' i, δ * (bX.repr y i) ^ 2 := by
              rw [tsum_mul_left, tsum_mul_left]
              congr 1
              simpa [bX.repr_apply_apply, bB.repr_apply_apply] using
                (bB.tsum_norm_sq_inner y).trans (bX.tsum_norm_sq_inner y).symm
            linarith)
          hη0 hη1 x
        refine le_trans ?_ hlh
        have hs_unshifted : Summable fun j ↦ (μ j) ^ η * (bB.repr x j) ^ 2 := by
          simpa [HilbertBasis.memHilbertScale_def, show 2 * (η / 2) = η by ring] using hmemB x
        have hs_shifted : Summable fun j ↦ (μ j + δ) ^ η * (bB.repr x j) ^ 2 := by
          refine Summable.of_nonneg_of_le
            (fun j ↦ mul_nonneg (Real.rpow_nonneg (add_nonneg (hμ_pos j).le hδ_pos.le) _)
              (sq_nonneg _))
            (fun j ↦ ?_) ((bB.summable_norm_sq_inner x).mul_left ((Λμ + δ) ^ η))
          have hrep : (bB.repr x j) ^ 2 = ‖⟪bB j, x⟫‖ ^ 2 := by
            rw [bB.repr_apply_apply, Real.norm_eq_abs, sq_abs]
          rw [hrep]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (add_nonneg (hμ_pos j).le hδ_pos.le)
              (by linarith [hμ_le j]) hη0) (sq_nonneg _)
        refine hs_unshifted.tsum_le_tsum (fun j ↦ ?_) hs_shifted
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hμ_pos j).le (by linarith) hη0) (sq_nonneg _)
      have htend_rhs :
          Tendsto (fun m : ℕ ↦ ∑' i, (C ^ (2 : ℝ) * (σ i) ^ (1 + ν) + ((m : ℝ) + 1)⁻¹) ^ η *
            (bX.repr x i) ^ 2)
            atTop (𝓝 (∑' i, (C ^ (2 * η) * (σ i) ^ (η * (1 + ν))) * (bX.repr x i) ^ 2)) := by
        refine tendsto_tsum_of_nonneg_dominated
          ((bX.summable_norm_sq_inner x).mul_left ((C ^ (2 : ℝ) * Λσ ^ (1 + ν) + 1) ^ η))
          (fun m i ↦ mul_nonneg (Real.rpow_nonneg
            (add_nonneg (mul_nonneg hC_p2 (Real.rpow_nonneg (hσ_pos i).le _)) (by positivity)) _)
            (sq_nonneg _))
          (fun i ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_pos.le (2 * η))
            (Real.rpow_nonneg (hσ_pos i).le _)) (sq_nonneg _))
          (fun m i ↦ ?_) (fun i ↦ ?_)
        · have hinv1 : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
          have hp : (σ i) ^ (1 + ν) ≤ Λσ ^ (1 + ν) :=
            Real.rpow_le_rpow (hσ_pos i).le (hσ_le i) (by linarith)
          have hbase : C ^ (2 : ℝ) * (σ i) ^ (1 + ν) + ((m : ℝ) + 1)⁻¹ ≤
              C ^ (2 : ℝ) * Λσ ^ (1 + ν) + 1 := by
            linarith [mul_le_mul_of_nonneg_left hp hC_p2]
          have hbase0 : 0 ≤ C ^ (2 : ℝ) * (σ i) ^ (1 + ν) + ((m : ℝ) + 1)⁻¹ :=
            add_nonneg (mul_nonneg hC_p2 (Real.rpow_nonneg (hσ_pos i).le _)) (by positivity)
          have hpow : (C ^ (2 : ℝ) * (σ i) ^ (1 + ν) + ((m : ℝ) + 1)⁻¹) ^ η ≤
              (C ^ (2 : ℝ) * Λσ ^ (1 + ν) + 1) ^ η :=
            Real.rpow_le_rpow hbase0 hbase hη0
          have hrep : (bX.repr x i) ^ 2 = ‖⟪bX i, x⟫‖ ^ 2 := by
            rw [bX.repr_apply_apply, Real.norm_eq_abs, sq_abs]
          rw [hrep]
          exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        · have ht1 : Tendsto (fun m : ℕ ↦ C ^ (2 : ℝ) * (σ i) ^ (1 + ν) + ((m : ℝ) + 1)⁻¹)
              atTop (𝓝 (C ^ (2 : ℝ) * (σ i) ^ (1 + ν))) := by
            simpa using (tendsto_const_nhds (x := C ^ (2 : ℝ) * (σ i) ^ (1 + ν))).add
              (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          have hlim : (C ^ (2 : ℝ) * (σ i) ^ (1 + ν)) ^ η =
              C ^ (2 * η) * (σ i) ^ (η * (1 + ν)) := by
            rw [Real.mul_rpow hC_p2 (Real.rpow_nonneg (hσ_pos i).le _),
              ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul (hσ_pos i).le]
            congr 1; congr 1; ring
          rw [← hlim]
          exact ((Real.continuous_rpow_const hη0).continuousAt.tendsto.comp ht1).mul
            tendsto_const_nhds
      exact ge_of_tendsto' htend_rhs fun (m : ℕ) ↦
        hδ (((m : ℝ) + 1)⁻¹)
          (inv_pos.mpr (by have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith))
    refine ⟨fun x ↦ ⟨hmemX x, hmemB x⟩, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hCη : C ^ (-2 : ℝ) ≤ C ^ (-2 * η) :=
        Real.rpow_le_rpow_of_exponent_le hC.le (by linarith)
      have hsq : (C⁻¹ * bX.hilbertScaleNorm σ (η * (1 + ν) / 2) x) ^ 2 ≤
          (bB.hilbertScaleNorm μ (η / 2) x) ^ 2 := by
        rw [mul_pow, bX.hilbertScaleNorm_sq (fun i ↦ (hσ_pos i).le),
          bB.hilbertScaleNorm_sq hμ_nonneg, ← tsum_mul_left,
          show (fun j ↦ (μ j) ^ (2 * (η / 2)) * (bB.repr x j) ^ 2) =
            fun j ↦ (μ j) ^ η * (bB.repr x j) ^ 2 from funext fun j ↦ by
              rw [show 2 * (η / 2) = η by ring]]
        refine le_trans ?_ (hquad_low_η x)
        refine ((hmemX x).mul_left (C⁻¹ ^ 2)).tsum_le_tsum (fun i ↦ ?_) ?_
        · have h2e : 2 * (η * (1 + ν) / 2) = η * (1 + ν) := by ring
          have hCinv2 : C⁻¹ ^ 2 = C ^ (-2 : ℝ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_natCast (C ^ (-1 : ℝ)) 2, Nat.cast_ofNat,
              ← Real.rpow_mul hC_pos.le]
            norm_num
          rw [h2e, hCinv2, mul_assoc (C ^ (-2 * η))]
          exact mul_le_mul_of_nonneg_right hCη
            (mul_nonneg (Real.rpow_nonneg (hσ_pos i).le _) (sq_nonneg _))
        · have h2 : (fun i ↦ (C ^ (-2 * η) * (σ i) ^ (η * (1 + ν))) * (bX.repr x i) ^ 2) =
              fun i ↦ C ^ (-2 * η) * ((σ i) ^ (2 * (η * (1 + ν) / 2)) * (bX.repr x i) ^ 2) := by
            ext i
            have he2 : 2 * (η * (1 + ν) / 2) = η * (1 + ν) := by ring
            rw [he2]
            ring
          rw [h2]; exact (hmemX x).mul_left _
      nlinarith
        [mul_nonneg (inv_nonneg.mpr hC_pos.le) (bX.hilbertScaleNorm_nonneg σ (η * (1 + ν) / 2) x),
        bB.hilbertScaleNorm_nonneg μ (η / 2) x]
    · have hCη : C ^ (2 * η) ≤ C ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hC.le (by linarith)
      have hsq : (bB.hilbertScaleNorm μ (η / 2) x) ^ 2 ≤
          (C * bX.hilbertScaleNorm σ (η * (1 + ν) / 2) x) ^ 2 := by
        rw [mul_pow, bX.hilbertScaleNorm_sq (fun i ↦ (hσ_pos i).le),
          bB.hilbertScaleNorm_sq hμ_nonneg, ← tsum_mul_left,
          show (fun j ↦ (μ j) ^ (2 * (η / 2)) * (bB.repr x j) ^ 2) =
            fun j ↦ (μ j) ^ η * (bB.repr x j) ^ 2 from funext fun j ↦ by
              rw [show 2 * (η / 2) = η by ring]]
        refine (hquad_high_η x).trans ?_
        refine Summable.tsum_le_tsum (fun i ↦ ?_) ?_ ((hmemX x).mul_left (C ^ 2))
        · have h2e : 2 * (η * (1 + ν) / 2) = η * (1 + ν) := by ring
          rw [h2e, ← Real.rpow_two C, mul_assoc (C ^ (2 * η))]
          exact mul_le_mul_of_nonneg_right hCη
            (mul_nonneg (Real.rpow_nonneg (hσ_pos i).le _) (sq_nonneg _))
        · have h2 : (fun i ↦ (C ^ (2 * η) * (σ i) ^ (η * (1 + ν))) * (bX.repr x i) ^ 2) =
              fun i ↦ C ^ (2 * η) * ((σ i) ^ (2 * (η * (1 + ν) / 2)) * (bX.repr x i) ^ 2) := by
            ext i
            have he2 : 2 * (η * (1 + ν) / 2) = η * (1 + ν) := by ring
            rw [he2]
            ring
          rw [h2]; exact (hmemX x).mul_left _
      nlinarith [mul_nonneg hC_pos.le (bX.hilbertScaleNorm_nonneg σ (η * (1 + ν) / 2) x),
        bB.hilbertScaleNorm_nonneg μ (η / 2) x]
  by_cases hθ0 : 0 ≤ θ
  · obtain ⟨hm, hl, hh⟩ := hnonneg_case hθ0 hθ_hi
    exact ⟨fun x ↦ ⟨fun _ ↦ (hm x).2, fun _ ↦ (hm x).1⟩, hl, hh⟩
  · push Not at hθ0
    classical
    set η : ℝ := -θ
    have hη0 : 0 ≤ η := by linarith
    have hη1 : η ≤ 1 := by linarith
    obtain ⟨_, hl_pos, hh_pos⟩ := hnonneg_case hη0 hη1
    have hdual_B_of_X : ∀ x : H, bX.MemHilbertScale σ (θ * (1 + ν) / 2) x →
        bB.MemHilbertScale μ (θ / 2) x ∧
          bB.hilbertScaleNorm μ (θ / 2) x ≤ C * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x := by
      intro x hx
      have hfin : ∀ F : Finset ιB,
          ∑ j ∈ F, (μ j) ^ (2 * (θ / 2)) * (bB.repr x j) ^ 2 ≤
            (C * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x) ^ 2 := by
        intro F
        set S := ∑ j ∈ F, (μ j) ^ (2 * (θ / 2)) * (bB.repr x j) ^ 2
        have hS_nonneg : 0 ≤ S :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (hμ_pos j).le _) (sq_nonneg _)
        by_cases hS0 : S = 0
        · rw [hS0]; exact sq_nonneg _
        have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
        set w : H := ∑ j ∈ F, ((μ j) ^ (2 * (θ / 2)) * bB.repr x j) • bB j
        have hw_repr : ∀ j : ιB, bB.repr w j =
            if j ∈ F then (μ j) ^ (2 * (θ / 2)) * bB.repr x j else 0 := by
          intro j
          simp only [w, map_sum, map_smul, bB.repr_self, lp.coeFn_sum, lp.coeFn_smul,
            Finset.sum_apply, Pi.smul_apply, lp.single_apply, smul_eq_mul]
          simp [Pi.single_apply]
        have hw_B_norm : bB.hilbertScaleNorm μ (η / 2) w = Real.sqrt S := by
          rw [HilbertBasis.hilbertScaleNorm_def]
          congr 1
          have hsum_F : ∑' j, (μ j) ^ (2 * (η / 2)) * (bB.repr w j) ^ 2 =
              ∑ j ∈ F, (μ j) ^ (2 * (η / 2)) * ((μ j) ^ (2 * (θ / 2)) * bB.repr x j) ^ 2 := by
            rw [tsum_eq_sum]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp [hw_repr j, hj]
            · intro j hj
              simp [hw_repr j, hj]
          rw [hsum_F]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hp : (μ j) ^ (2 * (η / 2)) * ((μ j) ^ (2 * (θ / 2))) ^ 2 =
              (μ j) ^ (2 * (θ / 2)) := by
            rw [← Real.rpow_natCast ((μ j) ^ (2 * (θ / 2))) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hμ_pos j).le, ← Real.rpow_add (hμ_pos j)]
            congr 1; simp [η]; ring
          calc
            (μ j) ^ (2 * (η / 2)) * ((μ j) ^ (2 * (θ / 2)) * bB.repr x j) ^ 2
                = ((μ j) ^ (2 * (η / 2)) * ((μ j) ^ (2 * (θ / 2))) ^ 2) *
                    (bB.repr x j) ^ 2 := by ring
            _ = (μ j) ^ (2 * (θ / 2)) * (bB.repr x j) ^ 2 := by rw [hp]
        have hinner_xw : ⟪x, w⟫ = S := by
          rw [← (bB.hasSum_inner_mul_inner x w).tsum_eq, tsum_eq_sum]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [real_inner_comm (bB j) x, ← bB.repr_apply_apply, ← bB.repr_apply_apply, hw_repr j]
            simp only [hj, ↓reduceIte]
            ring
          · intro j hj
            rw [← bB.repr_apply_apply, hw_repr j]
            simp only [hj, ↓reduceIte, mul_zero]
        have hinner_X : ⟪x, w⟫ ≤
            bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x *
              bX.hilbertScaleNorm σ (η * (1 + ν) / 2) w := by
          rw [← (bX.hasSum_inner_mul_inner x w).tsum_eq]
          have hterm_eq : (fun i ↦ ⟪x, bX i⟫ * ⟪bX i, w⟫) =
              fun i ↦ ((σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i) *
                ((σ i) ^ (η * (1 + ν) / 2) * bX.repr w i) := by
            ext i
            rw [real_inner_comm (bX i) x, ← bX.repr_apply_apply, ← bX.repr_apply_apply]
            have hp : (σ i) ^ (θ * (1 + ν) / 2) * (σ i) ^ (η * (1 + ν) / 2) = 1 := by
              rw [← Real.rpow_add (hσ_pos i)]
              have : θ * (1 + ν) / 2 + η * (1 + ν) / 2 = 0 := by simp [η]; ring
              rw [this, Real.rpow_zero]
            calc
              bX.repr x i * bX.repr w i
                  = ((σ i) ^ (θ * (1 + ν) / 2) * (σ i) ^ (η * (1 + ν) / 2)) *
                      (bX.repr x i * bX.repr w i) := by rw [hp, one_mul]
              _ = ((σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i) *
                    ((σ i) ^ (η * (1 + ν) / 2) * bX.repr w i) := by ring
          rw [hterm_eq]
          have hs_a : Summable fun i ↦ ((σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i) ^ 2 := by
            refine hx.congr fun i ↦ ?_
            rw [mul_pow, ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hσ_pos i).le]
            ring_nf
          have hs_b : Summable fun i ↦ ((σ i) ^ (η * (1 + ν) / 2) * bX.repr w i) ^ 2 := by
            refine ((hnonneg_case hη0 hη1).1 w).1.congr fun i ↦ ?_
            rw [mul_pow, ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hσ_pos i).le]
            ring_nf
          have hs_prod : Summable fun i ↦
              ((σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i) *
                ((σ i) ^ (η * (1 + ν) / 2) * bX.repr w i) := by
            refine Summable.of_norm_bounded ((hs_a.add hs_b).mul_left (1 / 2)) fun i ↦ ?_
            rw [Real.norm_eq_abs, abs_le]
            constructor <;>
              nlinarith [sq_nonneg ((σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i -
                (σ i) ^ (η * (1 + ν) / 2) * bX.repr w i),
                sq_nonneg ((σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i +
                (σ i) ^ (η * (1 + ν) / 2) * bX.repr w i)]
          refine le_of_tendsto' hs_prod.hasSum fun G ↦ ?_
          have hfin_cs := Real.sum_mul_le_sqrt_mul_sqrt G
            (fun i ↦ (σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i)
            (fun i ↦ (σ i) ^ (η * (1 + ν) / 2) * bX.repr w i)
          have ha_le : ∑ i ∈ G, ((σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i) ^ 2 ≤
              ∑' i, (σ i) ^ (2 * (θ * (1 + ν) / 2)) * (bX.repr x i) ^ 2 := by
            refine (hs_a.sum_le_tsum G (fun _ _ ↦ sq_nonneg _)).trans_eq (tsum_congr fun i ↦ ?_)
            rw [mul_pow, ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hσ_pos i).le]
            ring_nf
          have hb_le : ∑ i ∈ G, ((σ i) ^ (η * (1 + ν) / 2) * bX.repr w i) ^ 2 ≤
              ∑' i, (σ i) ^ (2 * (η * (1 + ν) / 2)) * (bX.repr w i) ^ 2 := by
            refine (hs_b.sum_le_tsum G (fun _ _ ↦ sq_nonneg _)).trans_eq (tsum_congr fun i ↦ ?_)
            rw [mul_pow, ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hσ_pos i).le]
            ring_nf
          calc
            ∑ i ∈ G, ((σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i) *
                ((σ i) ^ (η * (1 + ν) / 2) * bX.repr w i)
                ≤ Real.sqrt (∑ i ∈ G, ((σ i) ^ (θ * (1 + ν) / 2) * bX.repr x i) ^ 2) *
                    Real.sqrt (∑ i ∈ G, ((σ i) ^ (η * (1 + ν) / 2) * bX.repr w i) ^ 2) := hfin_cs
            _ ≤ bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x *
                  bX.hilbertScaleNorm σ (η * (1 + ν) / 2) w :=
                mul_le_mul (Real.sqrt_le_sqrt ha_le) (Real.sqrt_le_sqrt hb_le)
                  (Real.sqrt_nonneg _) (bX.hilbertScaleNorm_nonneg _ _ _)
        have hXw_le_Bw : bX.hilbertScaleNorm σ (η * (1 + ν) / 2) w ≤
            C * bB.hilbertScaleNorm μ (η / 2) w := by
          have h1 := hl_pos w
          rw [inv_mul_le_iff₀ hC_pos] at h1
          exact h1
        have hS_le : S ≤ (C * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x) * Real.sqrt S := by
          calc
            S = ⟪x, w⟫ := hinner_xw.symm
            _ ≤ bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x *
                  bX.hilbertScaleNorm σ (η * (1 + ν) / 2) w := hinner_X
            _ ≤ bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x *
                  (C * bB.hilbertScaleNorm μ (η / 2) w) :=
                mul_le_mul_of_nonneg_left hXw_le_Bw (bX.hilbertScaleNorm_nonneg _ _ _)
            _ = (C * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x) * Real.sqrt S := by
                rw [hw_B_norm]; ring
        have hsqrt_le : Real.sqrt S ≤ C * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x := by
          have hsq_s : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_nonneg
          have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
          nlinarith
        calc
          S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hS_nonneg).symm
          _ ≤ (C * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      have hsummB : bB.MemHilbertScale μ (θ / 2) x :=
        summable_of_sum_le
          (fun j ↦ mul_nonneg (Real.rpow_nonneg (hμ_pos j).le _) (sq_nonneg _)) hfin
      refine ⟨hsummB, ?_⟩
      have htsum_le : ∑' j, (μ j) ^ (2 * (θ / 2)) * (bB.repr x j) ^ 2 ≤
          (C * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x) ^ 2 :=
        le_of_tendsto' hsummB.hasSum hfin
      rw [HilbertBasis.hilbertScaleNorm_def]
      exact (Real.sqrt_le_sqrt htsum_le).trans_eq
        (Real.sqrt_sq (mul_nonneg hC_pos.le (bX.hilbertScaleNorm_nonneg _ _ _)))
    have hdual_X_of_B : ∀ x : H, bB.MemHilbertScale μ (θ / 2) x →
        bX.MemHilbertScale σ (θ * (1 + ν) / 2) x ∧
          C⁻¹ * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x ≤ bB.hilbertScaleNorm μ (θ / 2) x := by
      intro x hx
      have hfin : ∀ F : Finset ιX,
          ∑ i ∈ F, (σ i) ^ (2 * (θ * (1 + ν) / 2)) * (bX.repr x i) ^ 2 ≤
            (C * bB.hilbertScaleNorm μ (θ / 2) x) ^ 2 := by
        intro F
        set S := ∑ i ∈ F, (σ i) ^ (2 * (θ * (1 + ν) / 2)) * (bX.repr x i) ^ 2
        have hS_nonneg : 0 ≤ S :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hσ_pos i).le _) (sq_nonneg _)
        by_cases hS0 : S = 0
        · rw [hS0]; exact sq_nonneg _
        have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
        set w : H := ∑ i ∈ F, ((σ i) ^ (2 * (θ * (1 + ν) / 2)) * bX.repr x i) • bX i
        have hw_repr : ∀ i : ιX, bX.repr w i =
            if i ∈ F then (σ i) ^ (2 * (θ * (1 + ν) / 2)) * bX.repr x i else 0 := by
          intro i
          simp only [w, map_sum, map_smul, bX.repr_self, lp.coeFn_sum, lp.coeFn_smul,
            Finset.sum_apply, Pi.smul_apply, lp.single_apply, smul_eq_mul]
          simp [Pi.single_apply]
        have hw_X_norm : bX.hilbertScaleNorm σ (η * (1 + ν) / 2) w = Real.sqrt S := by
          rw [HilbertBasis.hilbertScaleNorm_def]
          congr 1
          have hsum_F : ∑' i, (σ i) ^ (2 * (η * (1 + ν) / 2)) * (bX.repr w i) ^ 2 =
              ∑ i ∈ F, (σ i) ^ (2 * (η * (1 + ν) / 2)) *
                ((σ i) ^ (2 * (θ * (1 + ν) / 2)) * bX.repr x i) ^ 2 := by
            rw [tsum_eq_sum]
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp [hw_repr i, hi]
            · intro i hi
              simp [hw_repr i, hi]
          rw [hsum_F]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hp : (σ i) ^ (2 * (η * (1 + ν) / 2)) * ((σ i) ^ (2 * (θ * (1 + ν) / 2))) ^ 2 =
              (σ i) ^ (2 * (θ * (1 + ν) / 2)) := by
            rw [← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hσ_pos i).le, ← Real.rpow_add (hσ_pos i)]
            congr 1; simp [η]; ring
          calc
            (σ i) ^ (2 * (η * (1 + ν) / 2)) * ((σ i) ^ (2 * (θ * (1 + ν) / 2)) * bX.repr x i) ^ 2
                = ((σ i) ^ (2 * (η * (1 + ν) / 2)) * ((σ i) ^ (2 * (θ * (1 + ν) / 2))) ^ 2) *
                    (bX.repr x i) ^ 2 := by ring
            _ = (σ i) ^ (2 * (θ * (1 + ν) / 2)) * (bX.repr x i) ^ 2 := by rw [hp]
        have hinner_xw : ⟪x, w⟫ = S := by
          rw [← (bX.hasSum_inner_mul_inner x w).tsum_eq, tsum_eq_sum]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [real_inner_comm (bX i) x, ← bX.repr_apply_apply, ← bX.repr_apply_apply, hw_repr i]
            simp only [hi, ↓reduceIte]
            ring
          · intro i hi
            rw [← bX.repr_apply_apply, hw_repr i]
            simp only [hi, ↓reduceIte, mul_zero]
        have hinner_B : ⟪x, w⟫ ≤
            bB.hilbertScaleNorm μ (θ / 2) x * bB.hilbertScaleNorm μ (η / 2) w := by
          rw [← (bB.hasSum_inner_mul_inner x w).tsum_eq]
          have hterm_eq : (fun j ↦ ⟪x, bB j⟫ * ⟪bB j, w⟫) =
              fun j ↦ ((μ j) ^ (θ / 2) * bB.repr x j) * ((μ j) ^ (η / 2) * bB.repr w j) := by
            ext j
            rw [real_inner_comm (bB j) x, ← bB.repr_apply_apply, ← bB.repr_apply_apply]
            have hp : (μ j) ^ (θ / 2) * (μ j) ^ (η / 2) = 1 := by
              rw [← Real.rpow_add (hμ_pos j)]
              have : θ / 2 + η / 2 = 0 := by simp [η]; ring
              rw [this, Real.rpow_zero]
            calc
              bB.repr x j * bB.repr w j
                  = ((μ j) ^ (θ / 2) * (μ j) ^ (η / 2)) * (bB.repr x j * bB.repr w j) := by
                    rw [hp, one_mul]
              _ = ((μ j) ^ (θ / 2) * bB.repr x j) * ((μ j) ^ (η / 2) * bB.repr w j) := by ring
          rw [hterm_eq]
          have hs_a : Summable fun j ↦ ((μ j) ^ (θ / 2) * bB.repr x j) ^ 2 := by
            refine hx.congr fun j ↦ ?_
            rw [mul_pow, ← Real.rpow_natCast ((μ j) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hμ_pos j).le]
            ring_nf
          have hs_b : Summable fun j ↦ ((μ j) ^ (η / 2) * bB.repr w j) ^ 2 := by
            refine ((hnonneg_case hη0 hη1).1 w).2.congr fun j ↦ ?_
            rw [mul_pow, ← Real.rpow_natCast ((μ j) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hμ_pos j).le]
            ring_nf
          have hs_prod : Summable fun j ↦
              ((μ j) ^ (θ / 2) * bB.repr x j) * ((μ j) ^ (η / 2) * bB.repr w j) := by
            refine Summable.of_norm_bounded ((hs_a.add hs_b).mul_left (1 / 2)) fun j ↦ ?_
            rw [Real.norm_eq_abs, abs_le]
            constructor <;>
              nlinarith [sq_nonneg ((μ j) ^ (θ / 2) * bB.repr x j -
                (μ j) ^ (η / 2) * bB.repr w j),
                sq_nonneg ((μ j) ^ (θ / 2) * bB.repr x j +
                (μ j) ^ (η / 2) * bB.repr w j)]
          refine le_of_tendsto' hs_prod.hasSum fun G ↦ ?_
          have hfin_cs := Real.sum_mul_le_sqrt_mul_sqrt G
            (fun j ↦ (μ j) ^ (θ / 2) * bB.repr x j)
            (fun j ↦ (μ j) ^ (η / 2) * bB.repr w j)
          have ha_le : ∑ j ∈ G, ((μ j) ^ (θ / 2) * bB.repr x j) ^ 2 ≤
              ∑' j, (μ j) ^ (2 * (θ / 2)) * (bB.repr x j) ^ 2 := by
            refine (hs_a.sum_le_tsum G (fun _ _ ↦ sq_nonneg _)).trans_eq (tsum_congr fun j ↦ ?_)
            rw [mul_pow, ← Real.rpow_natCast ((μ j) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hμ_pos j).le]
            ring_nf
          have hb_le : ∑ j ∈ G, ((μ j) ^ (η / 2) * bB.repr w j) ^ 2 ≤
              ∑' j, (μ j) ^ (2 * (η / 2)) * (bB.repr w j) ^ 2 := by
            refine (hs_b.sum_le_tsum G (fun _ _ ↦ sq_nonneg _)).trans_eq (tsum_congr fun j ↦ ?_)
            rw [mul_pow, ← Real.rpow_natCast ((μ j) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (hμ_pos j).le]
            ring_nf
          calc
            ∑ j ∈ G, ((μ j) ^ (θ / 2) * bB.repr x j) * ((μ j) ^ (η / 2) * bB.repr w j)
                ≤ Real.sqrt (∑ j ∈ G, ((μ j) ^ (θ / 2) * bB.repr x j) ^ 2) *
                    Real.sqrt (∑ j ∈ G, ((μ j) ^ (η / 2) * bB.repr w j) ^ 2) := hfin_cs
            _ ≤ bB.hilbertScaleNorm μ (θ / 2) x * bB.hilbertScaleNorm μ (η / 2) w :=
                mul_le_mul (Real.sqrt_le_sqrt ha_le) (Real.sqrt_le_sqrt hb_le)
                  (Real.sqrt_nonneg _) (bB.hilbertScaleNorm_nonneg _ _ _)
        have hS_le : S ≤ (C * bB.hilbertScaleNorm μ (θ / 2) x) * Real.sqrt S := by
          calc
            S = ⟪x, w⟫ := hinner_xw.symm
            _ ≤ bB.hilbertScaleNorm μ (θ / 2) x * bB.hilbertScaleNorm μ (η / 2) w := hinner_B
            _ ≤ bB.hilbertScaleNorm μ (θ / 2) x * (C * bX.hilbertScaleNorm σ (η * (1 + ν) / 2) w) :=
                mul_le_mul_of_nonneg_left (hh_pos w) (bB.hilbertScaleNorm_nonneg _ _ _)
            _ = (C * bB.hilbertScaleNorm μ (θ / 2) x) * Real.sqrt S := by
                rw [hw_X_norm]; ring
        have hsqrt_le : Real.sqrt S ≤ C * bB.hilbertScaleNorm μ (θ / 2) x := by
          have hsq_s : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_nonneg
          have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
          nlinarith
        calc
          S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hS_nonneg).symm
          _ ≤ (C * bB.hilbertScaleNorm μ (θ / 2) x) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      have hsummX : bX.MemHilbertScale σ (θ * (1 + ν) / 2) x :=
        summable_of_sum_le
          (fun i ↦ mul_nonneg (Real.rpow_nonneg (hσ_pos i).le _) (sq_nonneg _)) hfin
      refine ⟨hsummX, ?_⟩
      have htsum_le : ∑' i, (σ i) ^ (2 * (θ * (1 + ν) / 2)) * (bX.repr x i) ^ 2 ≤
          (C * bB.hilbertScaleNorm μ (θ / 2) x) ^ 2 :=
        le_of_tendsto' hsummX.hasSum hfin
      rw [inv_mul_le_iff₀ hC_pos, HilbertBasis.hilbertScaleNorm_def]
      exact (Real.sqrt_le_sqrt htsum_le).trans_eq
        (Real.sqrt_sq (mul_nonneg hC_pos.le (bB.hilbertScaleNorm_nonneg _ _ _)))
    refine ⟨fun x ↦ ⟨fun hx ↦ (hdual_B_of_X x hx).1, fun hx ↦ (hdual_X_of_B x hx).1⟩,
      fun x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : bB.MemHilbertScale μ (θ / 2) x
      · exact (hdual_X_of_B x hx).2
      · have hx' : ¬ bX.MemHilbertScale σ (θ * (1 + ν) / 2) x :=
          fun h ↦ hx (hdual_B_of_X x h).1
        rw [HilbertBasis.hilbertScaleNorm_def, tsum_eq_zero_of_not_summable hx', Real.sqrt_zero,
          mul_zero]
        exact bB.hilbertScaleNorm_nonneg _ _ _
    · by_cases hx : bX.MemHilbertScale σ (θ * (1 + ν) / 2) x
      · exact (hdual_B_of_X x hx).2
      · have hx' : ¬ bB.MemHilbertScale μ (θ / 2) x :=
          fun h ↦ hx (hdual_X_of_B x h).1
        rw [HilbertBasis.hilbertScaleNorm_def, tsum_eq_zero_of_not_summable hx', Real.sqrt_zero]
        exact mul_nonneg hC_pos.le (bX.hilbertScaleNorm_nonneg _ _ _)

end HilbertScaleEquivalence

end Papers.arxiv_2110_03045
