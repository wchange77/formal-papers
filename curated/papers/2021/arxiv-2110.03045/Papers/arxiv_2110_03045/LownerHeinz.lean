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

public import PaperLib.Analysis.Spectral.DiagonalFredholm

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Löwner--Heinz Operator Monotonicity on Diagonal Hilbert Spaces

Elementary midpoint proof of the Löwner--Heinz inequality
$0 < S \le T \implies S^\theta \le T^\theta$ for $\theta \in [0, 1]$ on pinched positive diagonal
operators relative to arbitrary Hilbert bases,
used to establish Proposition 2.3 in `HilbertScaleEquiv.lean`.

## Main declarations

* `Papers.arxiv_2110_03045.tendsto_tsum_of_nonneg_dominated`: dominated convergence for
  nonnegative series indexed by an arbitrary type `ι`.
* `Papers.arxiv_2110_03045.lowner_heinz_diagonal_pos`: if $0 < S \le T$ are pinched positive
  diagonal operators relative to Hilbert bases `b₁` and `b₂`, then $S^\theta \le T^\theta$ for all
  $\theta \in [0, 1]$.

## Source correspondence

Supports Proposition 2.3 (`\label{p:hilbertscale}`, lines 524--537) of
`main.tex` (`arXiv:2110.03045`).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2110_03045

section DominatedSeries

/-- Dominated convergence for nonnegative series over an arbitrary index type `ι`. -/
theorem tendsto_tsum_of_nonneg_dominated {ι : Type*} {f : ℕ → ι → ℝ} {g bound : ι → ℝ}
    (hbound : Summable bound)
    (hf_nonneg : ∀ m i, 0 ≤ f m i)
    (hg_nonneg : ∀ i, 0 ≤ g i)
    (hf_le : ∀ m i, f m i ≤ bound i)
    (hlim : ∀ i, Tendsto (fun m ↦ f m i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑' i, f m i) atTop (𝓝 (∑' i, g i)) := by
  have hg_le : ∀ i, g i ≤ bound i := fun i ↦
    le_of_tendsto' (hlim i) fun m ↦ hf_le m i
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nonneg hg_le hbound
  have hf_sum : ∀ m, Summable (f m) := fun m ↦
    Summable.of_nonneg_of_le (hf_nonneg m) (hf_le m) hbound
  have hfin_sum_lim : ∀ s : Finset ι,
      Tendsto (fun m ↦ ∑ i ∈ s, f m i) atTop (𝓝 (∑ i ∈ s, g i)) := by
    intro s
    classical
    refine Finset.induction_on s (by simp) fun a s' ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact (hlim a).add ih
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨s, hs⟩ := ((tendsto_order.mp hg_sum.hasSum).1 a ha).exists
    filter_upwards [(tendsto_order.mp (hfin_sum_lim s)).1 a hs] with m hm
    exact hm.trans_le ((hf_sum m).sum_le_tsum s fun i _ ↦ hf_nonneg m i)
  · set ε : ℝ := (b - ∑' i, g i) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have ha_lt : ∑' i, bound i - ε < ∑' i, bound i := by linarith
    obtain ⟨s, hs⟩ := ((tendsto_order.mp hbound.hasSum).1 (∑' i, bound i - ε) ha_lt).exists
    have hfin_gt : ∑ i ∈ s, g i < ∑ i ∈ s, g i + ε := by linarith
    filter_upwards [(tendsto_order.mp (hfin_sum_lim s)).2 (∑ i ∈ s, g i + ε) hfin_gt] with m hm
    have htail_f : ∑' i, f m i - ∑ i ∈ s, f m i ≤ ∑' i, bound i - ∑ i ∈ s, bound i := by
      rw [← (hf_sum m).sum_add_tsum_compl (s := s), ← hbound.sum_add_tsum_compl (s := s)]
      simp only [add_sub_cancel_left]
      exact ((hf_sum m).subtype _).tsum_le_tsum (fun i ↦ hf_le m i) (hbound.subtype _)
    have hg_fin_le : ∑ i ∈ s, g i ≤ ∑' i, g i := hg_sum.sum_le_tsum s fun i _ ↦ hg_nonneg i
    dsimp [ε] at hε hs hm
    linarith

end DominatedSeries

section LownerHeinz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem bddAbove_abs_rpow_of_pinched {ι : Type*} {w : ι → ℝ} {c M : ℝ}
    (hc : 0 < c) (hlow : ∀ i, c ≤ w i) (hhigh : ∀ i, w i ≤ M) (p : ℝ) :
    BddAbove (Set.range fun i ↦ |(w i) ^ p|) := by
  refine HilbertBasis.bddAbove_abs_of_forall_le (C := max (M ^ p) (c ^ p)) fun i ↦ ?_
  have hwi : 0 < w i := hc.trans_le (hlow i)
  rw [abs_of_nonneg (Real.rpow_nonneg hwi.le p)]
  by_cases hp : 0 ≤ p
  · exact (Real.rpow_le_rpow hwi.le (hhigh i) hp).trans (le_max_left _ _)
  · push Not at hp
    exact (Real.rpow_le_rpow_of_nonpos hc (hlow i) hp.le).trans (le_max_right _ _)

private noncomputable def pinchedPowOp {ι : Type*} (b : HilbertBasis ι ℝ H) {w : ι → ℝ} {c M : ℝ}
    (hc : 0 < c) (hlow : ∀ i, c ≤ w i) (hhigh : ∀ i, w i ≤ M) (p : ℝ) : H →L[ℝ] H :=
  b.diagonalCLM (fun i ↦ (w i) ^ p) (bddAbove_abs_rpow_of_pinched hc hlow hhigh p)

private theorem inner_pinchedPowOp_self {ι : Type*} (b : HilbertBasis ι ℝ H) {w : ι → ℝ} {c M : ℝ}
    (hc : 0 < c) (hlow : ∀ i, c ≤ w i) (hhigh : ∀ i, w i ≤ M) (p : ℝ) (x : H) :
    ⟪pinchedPowOp b hc hlow hhigh p x, x⟫ = ∑' i, (w i) ^ p * (b.repr x i) ^ 2 :=
  b.inner_diagonalCLM_self_eq_tsum _ _ x

private theorem norm_sq_pinchedPowOp {ι : Type*} (b : HilbertBasis ι ℝ H) {w : ι → ℝ} {c M : ℝ}
    (hc : 0 < c) (hlow : ∀ i, c ≤ w i) (hhigh : ∀ i, w i ≤ M) (p : ℝ) (x : H) :
    ‖pinchedPowOp b hc hlow hhigh p x‖ ^ 2 =
      ⟪pinchedPowOp b hc hlow hhigh (2 * p) x, x⟫ := by
  rw [pinchedPowOp, b.norm_sq_diagonalCLM_apply, inner_pinchedPowOp_self]
  refine tsum_congr fun i ↦ ?_
  have hwi : 0 < w i := hc.trans_le (hlow i)
  rw [← Real.rpow_natCast ((w i) ^ p) 2, Nat.cast_ofNat, ← Real.rpow_mul hwi.le, mul_comm p 2]

private theorem pinchedPowOp_comp {ι : Type*} (b : HilbertBasis ι ℝ H) {w : ι → ℝ} {c M : ℝ}
    (hc : 0 < c) (hlow : ∀ i, c ≤ w i) (hhigh : ∀ i, w i ≤ M) (p q : ℝ) :
    (pinchedPowOp b hc hlow hhigh p).comp (pinchedPowOp b hc hlow hhigh q) =
      pinchedPowOp b hc hlow hhigh (p + q) := by
  ext x
  apply b.repr.injective
  ext i
  have hwi : 0 < w i := hc.trans_le (hlow i)
  simp only [ContinuousLinearMap.comp_apply, pinchedPowOp, HilbertBasis.repr_diagonalCLM_apply]
  rw [← mul_assoc, ← Real.rpow_add hwi]

private theorem pinchedPowOp_zero {ι : Type*} (b : HilbertBasis ι ℝ H) {w : ι → ℝ} {c M : ℝ}
    (hc : 0 < c) (hlow : ∀ i, c ≤ w i) (hhigh : ∀ i, w i ≤ M) :
    pinchedPowOp b hc hlow hhigh 0 = ContinuousLinearMap.id ℝ H := by
  ext x
  apply b.repr.injective
  ext i
  simp [pinchedPowOp]

private theorem pinchedPowOp_symm {ι : Type*} (b : HilbertBasis ι ℝ H) {w : ι → ℝ} {c M : ℝ}
    (hc : 0 < c) (hlow : ∀ i, c ≤ w i) (hhigh : ∀ i, w i ≤ M) (p : ℝ) (x y : H) :
    ⟪pinchedPowOp b hc hlow hhigh p x, y⟫ = ⟪x, pinchedPowOp b hc hlow hhigh p y⟫ :=
  b.inner_diagonalCLM_symm _ _ x y

/-- Square-root monotonicity `0 < S ≤ T → S^{1/2} ≤ T^{1/2}` for pinched diagonal operators. -/
private theorem pinchedPowOp_half_le {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℝ H) {w₁ : ι₁ → ℝ} {c₁ M₁ : ℝ}
    (hc₁ : 0 < c₁) (hlow₁ : ∀ i, c₁ ≤ w₁ i) (hhigh₁ : ∀ i, w₁ i ≤ M₁)
    (b₂ : HilbertBasis ι₂ ℝ H) {w₂ : ι₂ → ℝ} {c₂ M₂ : ℝ}
    (hc₂ : 0 < c₂) (hlow₂ : ∀ j, c₂ ≤ w₂ j) (hhigh₂ : ∀ j, w₂ j ≤ M₂)
    (hle : ∀ x : H,
      ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ 1 x, x⟫ ≤
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ 1 x, x⟫) :
    ∀ x : H,
      ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (1 / 2) x, x⟫ ≤
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (1 / 2) x, x⟫ := by
  let S12 := pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (1 / 2)
  let T14 := pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (1 / 4)
  let Tm14 := pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-1 / 4)
  let Tm12 := pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-1 / 2)
  let A : H →L[ℝ] H := S12.comp Tm12
  let As : H →L[ℝ] H := Tm12.comp S12
  let M : H →L[ℝ] H := Tm14.comp (S12.comp Tm14)
  have hA : ∀ z : H, ‖A z‖ ≤ ‖z‖ := by
    intro z
    have hsq : ‖A z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      calc
        ‖S12 (Tm12 z)‖ ^ 2
            = ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ 1 (Tm12 z), Tm12 z⟫ := by
              convert norm_sq_pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (1 / 2) (Tm12 z) using 2
              norm_num
        _ ≤ ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ 1 (Tm12 z), Tm12 z⟫ := hle (Tm12 z)
        _ = ‖pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (1 / 2) (Tm12 z)‖ ^ 2 := by
              symm
              convert norm_sq_pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (1 / 2) (Tm12 z) using 2
              norm_num
        _ = ‖z‖ ^ 2 := by
              have hcomp := pinchedPowOp_comp b₂ hc₂ hlow₂ hhigh₂ (1 / 2) (-1 / 2)
              have hid : (1 / 2 : ℝ) + -1 / 2 = 0 := by norm_num
              rw [hid, pinchedPowOp_zero] at hcomp
              have happ := congrArg (fun L : H →L[ℝ] H ↦ L z) hcomp
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
              rw [happ]
    nlinarith [norm_nonneg (A z), norm_nonneg z]
  have hAs : ∀ z : H, ‖As z‖ ≤ ‖z‖ := by
    intro z
    by_cases h0 : ‖As z‖ = 0
    · rw [h0]; exact norm_nonneg z
    have hpos : 0 < ‖As z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hinner : ‖As z‖ ^ 2 = ⟪A (As z), z⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [As, A, ContinuousLinearMap.comp_apply]
      rw [pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-1 / 2),
        pinchedPowOp_symm b₁ hc₁ hlow₁ hhigh₁ (1 / 2), real_inner_comm]
    have hcs : ‖As z‖ ^ 2 ≤ ‖As z‖ * ‖z‖ := by
      calc
        ‖As z‖ ^ 2 = ⟪A (As z), z⟫ := hinner
        _ ≤ ‖A (As z)‖ * ‖z‖ := real_inner_le_norm _ _
        _ ≤ ‖As z‖ * ‖z‖ := mul_le_mul_of_nonneg_right (hA (As z)) (norm_nonneg z)
    nlinarith
  have hM_symm : ∀ u v : H, ⟪M u, v⟫ = ⟪u, M v⟫ := fun u v ↦ by
    simp only [M, ContinuousLinearMap.comp_apply]
    rw [pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-1 / 4),
      pinchedPowOp_symm b₁ hc₁ hlow₁ hhigh₁ (1 / 2),
      pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-1 / 4)]
  have hM_iter : ∀ m : ℕ, 1 ≤ m → (M ^ m) = T14.comp ((As ^ m).comp Tm14) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [zero_add, pow_one]
        ext u
        have hcomp : T14.comp Tm12 = Tm14 := by
          rw [pinchedPowOp_comp]
          congr 1
          norm_num
        have happ := congrArg (fun L : H →L[ℝ] H ↦ L (S12 (Tm14 u))) hcomp
        simpa only [M, As, ContinuousLinearMap.comp_apply] using happ.symm
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        rw [pow_succ, ih hk1]
        ext u
        have hcomp : Tm14.comp Tm14 = Tm12 := by
          rw [pinchedPowOp_comp]
          congr 1
          norm_num
        have happ := congrArg (fun L : H →L[ℝ] H ↦ L (S12 (Tm14 u))) hcomp
        simp only [ContinuousLinearMap.comp_apply] at happ
        simp only [M, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, pow_succ]
        rw [happ]
        rfl
  have hM_norm_le : ∀ x : H, ⟪M x, x⟫ ≤ ‖x‖ ^ 2 := by
    intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnonneg : 0 ≤ ⟪M x, x⟫ := by
      have hTm14_symm : ∀ u v : H, ⟪Tm14 u, v⟫ = ⟪u, Tm14 v⟫ :=
        pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-1 / 4)
      have heq : ⟪M x, x⟫ = ⟪S12 (Tm14 x), Tm14 x⟫ := by
        simp only [M, ContinuousLinearMap.comp_apply]
        rw [hTm14_symm]
      rw [heq, inner_pinchedPowOp_self]
      exact tsum_nonneg fun i ↦
        mul_nonneg (Real.rpow_nonneg (hc₁.trans_le (hlow₁ i)).le _) (sq_nonneg _)
    have hpow_le : ∀ k : ℕ, ⟪M x, x⟫ ^ (2 ^ k) ≤
        (‖T14‖ * ‖Tm14 x‖) * ‖x‖ ^ (2 * 2 ^ k - 1) := by
      intro k
      have step : ∀ m : ℕ, ⟪(M ^ (2 ^ m)) x, x⟫ ^ 2 ≤
          ⟪(M ^ (2 ^ (m + 1))) x, x⟫ * ‖x‖ ^ 2 := by
        intro m
        have hsym_pow : ∀ u v : H, ⟪(M ^ (2 ^ m)) u, v⟫ = ⟪u, (M ^ (2 ^ m)) v⟫ := by
          intro u v
          induction (2 ^ m) generalizing u v with
          | zero => simp
          | succ r ihr =>
            have hcomm : M * (M ^ r) = (M ^ r) * M := (Commute.self_pow M r).eq
            have hcomm_v : M ((M ^ r) v) = (M ^ r) (M v) :=
              congrArg (fun L : H →L[ℝ] H ↦ L v) hcomm
            simp only [pow_succ', mul_apply_eq_comp]
            rw [hM_symm, ihr, hcomm_v]
        have hsq : ⟪(M ^ (2 ^ m)) x, x⟫ ^ 2 ≤ ‖(M ^ (2 ^ m)) x‖ ^ 2 * ‖x‖ ^ 2 := by
          have hcs := abs_real_inner_le_norm ((M ^ (2 ^ m)) x) x
          rw [abs_le] at hcs
          nlinarith [norm_nonneg ((M ^ (2 ^ m)) x), norm_nonneg x]
        have hnorm_eq : ‖(M ^ (2 ^ m)) x‖ ^ 2 = ⟪(M ^ (2 ^ (m + 1))) x, x⟫ := by
          rw [← real_inner_self_eq_norm_sq, hsym_pow]
          have hpow2 : (M ^ (2 ^ m)) * (M ^ (2 ^ m)) = M ^ (2 ^ (m + 1)) := by
            rw [← pow_add, pow_succ, mul_two]
          have happ := congrArg (fun L : H →L[ℝ] H ↦ L x) hpow2
          simp only [mul_apply_eq_comp] at happ
          rw [happ, real_inner_comm]
        rwa [hnorm_eq] at hsq
      have hind : ∀ k : ℕ, ⟪M x, x⟫ ^ (2 ^ k) ≤
          ⟪(M ^ (2 ^ k)) x, x⟫ * ‖x‖ ^ (2 * 2 ^ k - 2) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          calc
            ⟪M x, x⟫ ^ (2 ^ (k + 1))
                = (⟪M x, x⟫ ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
            _ ≤ (⟪(M ^ (2 ^ k)) x, x⟫ * ‖x‖ ^ (2 * 2 ^ k - 2)) ^ 2 :=
                pow_le_pow_left₀ (pow_nonneg hnonneg _) ih 2
            _ = ⟪(M ^ (2 ^ k)) x, x⟫ ^ 2 * (‖x‖ ^ (2 * 2 ^ k - 2)) ^ 2 := by ring
            _ ≤ (⟪(M ^ (2 ^ (k + 1))) x, x⟫ * ‖x‖ ^ 2) * (‖x‖ ^ (2 * 2 ^ k - 2)) ^ 2 :=
                mul_le_mul_of_nonneg_right (step k) (sq_nonneg _)
            _ = ⟪(M ^ (2 ^ (k + 1))) x, x⟫ *
                  (‖x‖ ^ 2 * (‖x‖ ^ (2 * 2 ^ k - 2)) ^ 2) := by ring
            _ = ⟪(M ^ (2 ^ (k + 1))) x, x⟫ * ‖x‖ ^ (2 * 2 ^ (k + 1) - 2) := by
                congr 1
                rw [← pow_mul, ← pow_add]
                congr 1
                have hge : 2 ≤ 2 * 2 ^ k := by omega
                omega
      have h1_le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hAs_pow : ∀ m : ℕ, ∀ z : H, ‖(As ^ m) z‖ ≤ ‖z‖ := by
        intro m
        induction m with
        | zero => intro z; simp
        | succ m ihm =>
          intro z
          rw [pow_succ, mul_apply_eq_comp]
          exact (ihm _).trans (hAs z)
      have hMk_bound : ⟪(M ^ (2 ^ k)) x, x⟫ ≤ (‖T14‖ * ‖Tm14 x‖) * ‖x‖ := by
        calc
          ⟪(M ^ (2 ^ k)) x, x⟫
              ≤ ‖(M ^ (2 ^ k)) x‖ * ‖x‖ := real_inner_le_norm _ _
          _ = ‖T14 ((As ^ (2 ^ k)) (Tm14 x))‖ * ‖x‖ := by
              rw [hM_iter (2 ^ k) h1_le]; rfl
          _ ≤ (‖T14‖ * ‖(As ^ (2 ^ k)) (Tm14 x)‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (T14.le_opNorm _) (norm_nonneg x)
          _ ≤ (‖T14‖ * ‖Tm14 x‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hAs_pow (2 ^ k) (Tm14 x)) (norm_nonneg _))
                (norm_nonneg x)
      calc
        ⟪M x, x⟫ ^ (2 ^ k)
            ≤ ⟪(M ^ (2 ^ k)) x, x⟫ * ‖x‖ ^ (2 * 2 ^ k - 2) := hind k
        _ ≤ ((‖T14‖ * ‖Tm14 x‖) * ‖x‖) * ‖x‖ ^ (2 * 2 ^ k - 2) :=
            mul_le_mul_of_nonneg_right hMk_bound (pow_nonneg (norm_nonneg x) _)
        _ = (‖T14‖ * ‖Tm14 x‖) * (‖x‖ ^ 1 * ‖x‖ ^ (2 * 2 ^ k - 2)) := by ring
        _ = (‖T14‖ * ‖Tm14 x‖) * ‖x‖ ^ (2 * 2 ^ k - 1) := by
            congr 1
            rw [← pow_add]
            congr 1
            have hge : 2 ≤ 2 * 2 ^ k := by omega
            omega
    by_contra hgt
    push Not at hgt
    set r : ℝ := ⟪M x, x⟫ / ‖x‖ ^ 2
    have hr : 1 < r := (one_lt_div (sq_pos_of_pos hx_pos)).mpr hgt
    have hdiv : ∀ k : ℕ, r ^ (2 ^ k) ≤ (‖T14‖ * ‖Tm14 x‖) / ‖x‖ := by
      intro k
      have hk_bound := hpow_le k
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hge : 1 ≤ 2 * 2 ^ k := by omega
      have hsplit : ‖x‖ ^ (2 * 2 ^ k) = ‖x‖ * ‖x‖ ^ (2 * 2 ^ k - 1) := by
        conv_lhs => rw [show 2 * 2 ^ k = 1 + (2 * 2 ^ k - 1) by omega, pow_add, pow_one]
      have hpos_pow : 0 < ‖x‖ ^ (2 * 2 ^ k) := pow_pos hx_pos _
      rw [div_pow, ← pow_mul, div_le_div_iff₀ hpos_pow hx_pos]
      calc
        ⟪M x, x⟫ ^ (2 ^ k) * ‖x‖
            ≤ ((‖T14‖ * ‖Tm14 x‖) * ‖x‖ ^ (2 * 2 ^ k - 1)) * ‖x‖ :=
              mul_le_mul_of_nonneg_right hk_bound (norm_nonneg x)
        _ = (‖T14‖ * ‖Tm14 x‖) * (‖x‖ * ‖x‖ ^ (2 * 2 ^ k - 1)) := by ring
        _ = (‖T14‖ * ‖Tm14 x‖) * ‖x‖ ^ (2 * 2 ^ k) := by rw [← hsplit]
    have htend : Tendsto (fun k : ℕ ↦ r ^ (2 ^ k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp htend ((‖T14‖ * ‖Tm14 x‖) / ‖x‖ + 1)).exists
    linarith [hdiv k]
  intro z
  have h1 := hM_norm_le (T14 z)
  have hcomp : Tm14.comp T14 = ContinuousLinearMap.id ℝ H := by
    rw [pinchedPowOp_comp, show (-1 / 4 : ℝ) + 1 / 4 = 0 by norm_num, pinchedPowOp_zero]
  have happ : Tm14 (T14 z) = z := by
    have h := congrArg (fun L : H →L[ℝ] H ↦ L z) hcomp
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
  have hleft : ⟪M (T14 z), T14 z⟫ = ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (1 / 2) z, z⟫ := by
    simp only [M, ContinuousLinearMap.comp_apply, happ]
    rw [pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-1 / 4), happ]
  have hright : ‖T14 z‖ ^ 2 = ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (1 / 2) z, z⟫ := by
    convert norm_sq_pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (1 / 4) z using 2
    norm_num
  rwa [hleft, hright] at h1

/-- Inverse monotonicity `0 < S ≤ T → T⁻¹ ≤ S⁻¹` for pinched diagonal operators. -/
private theorem pinchedPowOp_neg_one_le {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℝ H) {w₁ : ι₁ → ℝ} {c₁ M₁ : ℝ}
    (hc₁ : 0 < c₁) (hlow₁ : ∀ i, c₁ ≤ w₁ i) (hhigh₁ : ∀ i, w₁ i ≤ M₁)
    (b₂ : HilbertBasis ι₂ ℝ H) {w₂ : ι₂ → ℝ} {c₂ M₂ : ℝ}
    (hc₂ : 0 < c₂) (hlow₂ : ∀ j, c₂ ≤ w₂ j) (hhigh₂ : ∀ j, w₂ j ≤ M₂)
    (hle : ∀ x : H,
      ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ 1 x, x⟫ ≤
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ 1 x, x⟫) :
    ∀ y : H,
      ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-1) y, y⟫ ≤
        ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (-1) y, y⟫ := by
  let S12 := pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (1 / 2)
  let Sm12 := pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (-1 / 2)
  let Tm12 := pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-1 / 2)
  intro y
  have hsq : ‖Tm12 y‖ ^ 2 ≤ ‖Sm12 y‖ ^ 2 := by
    have hcomp : S12.comp Sm12 = ContinuousLinearMap.id ℝ H := by
      rw [pinchedPowOp_comp, show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num, pinchedPowOp_zero]
    have happ : S12 (Sm12 y) = y := by
      have h := congrArg (fun L : H →L[ℝ] H ↦ L y) hcomp
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
    calc
      ‖Tm12 y‖ ^ 2
          = ‖Tm12 (S12 (Sm12 y))‖ ^ 2 := by rw [happ]
      _ ≤ ‖Sm12 y‖ ^ 2 := by
          by_cases h0 : ‖Tm12 (S12 (Sm12 y))‖ = 0
          · rw [h0]; norm_num
          have hpos : 0 < ‖Tm12 (S12 (Sm12 y))‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          have hinner :
              ‖Tm12 (S12 (Sm12 y))‖ ^ 2 =
                ⟪S12 (Tm12 (Tm12 (S12 (Sm12 y)))), Sm12 y⟫ := by
            rw [← real_inner_self_eq_norm_sq, pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-1 / 2),
              pinchedPowOp_symm b₁ hc₁ hlow₁ hhigh₁ (1 / 2), real_inner_comm]
          have hcs :
              ‖Tm12 (S12 (Sm12 y))‖ ^ 2 ≤
                ‖S12 (Tm12 (Tm12 (S12 (Sm12 y))))‖ * ‖Sm12 y‖ := by
            rw [hinner]
            exact real_inner_le_norm _ _
          have hST :
              ‖S12 (Tm12 (Tm12 (S12 (Sm12 y))))‖ ^ 2 ≤ ‖Tm12 (S12 (Sm12 y))‖ ^ 2 := by
            set z := Tm12 (S12 (Sm12 y))
            calc
              ‖S12 (Tm12 z)‖ ^ 2
                  = ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ 1 (Tm12 z), Tm12 z⟫ := by
                    convert norm_sq_pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (1 / 2) (Tm12 z) using 2
                    norm_num
              _ ≤ ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ 1 (Tm12 z), Tm12 z⟫ := hle (Tm12 z)
              _ = ‖pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (1 / 2) (Tm12 z)‖ ^ 2 := by
                    symm
                    convert norm_sq_pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (1 / 2) (Tm12 z) using 2
                    norm_num
              _ = ‖z‖ ^ 2 := by
                    have hc' := pinchedPowOp_comp b₂ hc₂ hlow₂ hhigh₂ (1 / 2) (-1 / 2)
                    have hid : (1 / 2 : ℝ) + -1 / 2 = 0 := by norm_num
                    rw [hid, pinchedPowOp_zero] at hc'
                    have ha' := congrArg (fun L : H →L[ℝ] H ↦ L z) hc'
                    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha'
                    rw [ha']
          have hST' : ‖S12 (Tm12 (Tm12 (S12 (Sm12 y))))‖ ≤ ‖Tm12 (S12 (Sm12 y))‖ := by
            nlinarith [norm_nonneg (S12 (Tm12 (Tm12 (S12 (Sm12 y))))), hST]
          nlinarith
  have hL : ‖Tm12 y‖ ^ 2 = ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-1) y, y⟫ := by
    convert norm_sq_pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-1 / 2) y using 2
    norm_num
  have hR : ‖Sm12 y‖ ^ 2 = ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (-1) y, y⟫ := by
    convert norm_sq_pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (-1 / 2) y using 2
    norm_num
  rwa [← hL, ← hR]

/-- Midpoint closure for Löwner--Heinz: if `S^{θ₁} ≤ T^{θ₁}` and `S^{θ₂} ≤ T^{θ₂}` for
`θ₁, θ₂ > 0`, then `S^{(θ₁ + θ₂)/2} ≤ T^{(θ₁ + θ₂)/2}`. -/
private theorem pinchedPowOp_midpoint_le {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℝ H) {w₁ : ι₁ → ℝ} {c₁ M₁ : ℝ}
    (hc₁ : 0 < c₁) (hlow₁ : ∀ i, c₁ ≤ w₁ i) (hhigh₁ : ∀ i, w₁ i ≤ M₁)
    (b₂ : HilbertBasis ι₂ ℝ H) {w₂ : ι₂ → ℝ} {c₂ M₂ : ℝ}
    (hc₂ : 0 < c₂) (hlow₂ : ∀ j, c₂ ≤ w₂ j) (hhigh₂ : ∀ j, w₂ j ≤ M₂)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hle₁ : ∀ x : H,
      ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ θ₁ x, x⟫ ≤
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ θ₁ x, x⟫)
    (hle₂ : ∀ x : H,
      ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ θ₂ x, x⟫ ≤
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ θ₂ x, x⟫) :
    ∀ x : H,
      ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ ((θ₁ + θ₂) / 2) x, x⟫ ≤
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ ((θ₁ + θ₂) / 2) x, x⟫ := by
  have hc₁_1 : 0 < c₁ ^ θ₁ := Real.rpow_pos_of_pos hc₁ θ₁
  have hlow₁_1 : ∀ i, c₁ ^ θ₁ ≤ (w₁ i) ^ θ₁ := fun i ↦
    Real.rpow_le_rpow hc₁.le (hlow₁ i) hθ₁.le
  have hhigh₁_1 : ∀ i, (w₁ i) ^ θ₁ ≤ M₁ ^ θ₁ := fun i ↦
    Real.rpow_le_rpow (hc₁.trans_le (hlow₁ i)).le (hhigh₁ i) hθ₁.le
  have hc₂_1 : 0 < c₂ ^ θ₁ := Real.rpow_pos_of_pos hc₂ θ₁
  have hlow₂_1 : ∀ j, c₂ ^ θ₁ ≤ (w₂ j) ^ θ₁ := fun j ↦
    Real.rpow_le_rpow hc₂.le (hlow₂ j) hθ₁.le
  have hhigh₂_1 : ∀ j, (w₂ j) ^ θ₁ ≤ M₂ ^ θ₁ := fun j ↦
    Real.rpow_le_rpow (hc₂.trans_le (hlow₂ j)).le (hhigh₂ j) hθ₁.le
  have hinv := pinchedPowOp_neg_one_le b₁ hc₁_1 hlow₁_1 hhigh₁_1 b₂ hc₂_1 hlow₂_1 hhigh₂_1
    (fun x ↦ by
      simpa only [pinchedPowOp, Real.rpow_one] using hle₁ x)
  let Smid := pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ ((θ₁ + θ₂) / 2)
  let Tq := pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (θ₁ / 2)
  let Tmq := pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-θ₁ / 2)
  have hSmid_symm : ∀ u v : H, ⟪Smid u, v⟫ = ⟪u, Smid v⟫ :=
    pinchedPowOp_symm b₁ hc₁ hlow₁ hhigh₁ ((θ₁ + θ₂) / 2)
  have hTmq_symm : ∀ u v : H, ⟪Tmq u, v⟫ = ⟪u, Tmq v⟫ :=
    pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-θ₁ / 2)
  let M : H →L[ℝ] H := Tmq.comp (Smid.comp Tmq)
  have hM_sq_le : ∀ y : H,
      ⟪M (M y), y⟫ ≤ ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (θ₂ - θ₁) y, y⟫ := by
    intro y
    have hleft :
        ⟪M (M y), y⟫ =
          ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-θ₁) (Smid (Tmq y)), Smid (Tmq y)⟫ := by
      have hc_m1 : Tmq.comp Tmq = pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-θ₁) := by
        rw [pinchedPowOp_comp]
        congr 1
        ring
      simp only [M, ContinuousLinearMap.comp_apply]
      rw [hTmq_symm, hSmid_symm, hTmq_symm]
      have happ := congrArg (fun L : H →L[ℝ] H ↦ L (Smid (Tmq y))) hc_m1
      simp only [ContinuousLinearMap.comp_apply] at happ
      rw [← hTmq_symm, happ]
    have hstep1 :
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-θ₁) (Smid (Tmq y)), Smid (Tmq y)⟫ ≤
          ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (-θ₁) (Smid (Tmq y)), Smid (Tmq y)⟫ := by
      have h1 := hinv (Smid (Tmq y))
      have heq2 :
          pinchedPowOp b₂ hc₂_1 hlow₂_1 hhigh₂_1 (-1) =
            pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-θ₁) := by
        ext u; apply b₂.repr.injective; ext j
        simp only [pinchedPowOp, HilbertBasis.repr_diagonalCLM_apply]
        have hj := hc₂.trans_le (hlow₂ j)
        rw [← Real.rpow_mul hj.le]
        ring_nf
      have heq1 :
          pinchedPowOp b₁ hc₁_1 hlow₁_1 hhigh₁_1 (-1) =
            pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (-θ₁) := by
        ext u; apply b₁.repr.injective; ext j
        simp only [pinchedPowOp, HilbertBasis.repr_diagonalCLM_apply]
        have hj := hc₁.trans_le (hlow₁ j)
        rw [← Real.rpow_mul hj.le]
        ring_nf
      rwa [heq2, heq1] at h1
    have hstep2 :
        ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (-θ₁) (Smid (Tmq y)), Smid (Tmq y)⟫ =
          ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ θ₂ (Tmq y), Tmq y⟫ := by
      rw [← hSmid_symm]
      have hc_s : Smid.comp ((pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ (-θ₁)).comp Smid) =
          pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ θ₂ := by
        rw [pinchedPowOp_comp, pinchedPowOp_comp]
        congr 1
        ring
      have happ := congrArg (fun L : H →L[ℝ] H ↦ L (Tmq y)) hc_s
      simp only [ContinuousLinearMap.comp_apply] at happ
      rw [happ]
    have hstep3 :
        ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ θ₂ (Tmq y), Tmq y⟫ ≤
          ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ θ₂ (Tmq y), Tmq y⟫ := hle₂ (Tmq y)
    have hstep4 :
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ θ₂ (Tmq y), Tmq y⟫ =
          ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (θ₂ - θ₁) y, y⟫ := by
      rw [← hTmq_symm]
      have hc_t : Tmq.comp ((pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ θ₂).comp Tmq) =
          pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (θ₂ - θ₁) := by
        rw [pinchedPowOp_comp, pinchedPowOp_comp]
        congr 1
        ring
      have happ := congrArg (fun L : H →L[ℝ] H ↦ L y) hc_t
      simp only [ContinuousLinearMap.comp_apply] at happ
      rw [happ]
    linarith
  let Tr := pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ ((θ₂ - θ₁) / 4)
  let Tmr := pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-(θ₂ - θ₁) / 4)
  let Tmh := pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (-(θ₂ - θ₁) / 2)
  have hTmr_symm : ∀ u v : H, ⟪Tmr u, v⟫ = ⟪u, Tmr v⟫ :=
    pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-(θ₂ - θ₁) / 4)
  have hTmh_symm : ∀ u v : H, ⟪Tmh u, v⟫ = ⟪u, Tmh v⟫ :=
    pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-(θ₂ - θ₁) / 2)
  let A' : H →L[ℝ] H := M.comp Tmh
  let As' : H →L[ℝ] H := Tmh.comp M
  let N : H →L[ℝ] H := Tmr.comp (M.comp Tmr)
  have hM_symm : ∀ u v : H, ⟪M u, v⟫ = ⟪u, M v⟫ := fun u v ↦ by
    simp only [M, ContinuousLinearMap.comp_apply]
    rw [hTmq_symm, hSmid_symm, hTmq_symm]
  have hA' : ∀ z : H, ‖A' z‖ ≤ ‖z‖ := by
    intro z
    have hsq : ‖A' z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      calc
        ‖M (Tmh z)‖ ^ 2 = ⟪M (M (Tmh z)), Tmh z⟫ := by
          rw [← real_inner_self_eq_norm_sq, hM_symm, real_inner_comm]
        _ ≤ ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (θ₂ - θ₁) (Tmh z), Tmh z⟫ := hM_sq_le (Tmh z)
        _ = ‖z‖ ^ 2 := by
          rw [← hTmh_symm]
          have hc_z : Tmh.comp ((pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ (θ₂ - θ₁)).comp Tmh) =
              ContinuousLinearMap.id ℝ H := by
            rw [pinchedPowOp_comp, pinchedPowOp_comp,
              show -(θ₂ - θ₁) / 2 + ((θ₂ - θ₁) + -(θ₂ - θ₁) / 2) = 0 by ring,
              pinchedPowOp_zero]
          have happ := congrArg (fun L : H →L[ℝ] H ↦ L z) hc_z
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
          rw [happ, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (A' z), norm_nonneg z]
  have hAs' : ∀ z : H, ‖As' z‖ ≤ ‖z‖ := by
    intro z
    by_cases h0 : ‖As' z‖ = 0
    · rw [h0]; exact norm_nonneg z
    have hpos : 0 < ‖As' z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hinner : ‖As' z‖ ^ 2 = ⟪A' (As' z), z⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [As', A', ContinuousLinearMap.comp_apply]
      rw [pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-(θ₂ - θ₁) / 2), hM_symm, real_inner_comm]
    have hcs : ‖As' z‖ ^ 2 ≤ ‖As' z‖ * ‖z‖ := by
      calc
        ‖As' z‖ ^ 2 = ⟪A' (As' z), z⟫ := hinner
        _ ≤ ‖A' (As' z)‖ * ‖z‖ := real_inner_le_norm _ _
        _ ≤ ‖As' z‖ * ‖z‖ := mul_le_mul_of_nonneg_right (hA' (As' z)) (norm_nonneg z)
    nlinarith
  have hN_symm : ∀ u v : H, ⟪N u, v⟫ = ⟪u, N v⟫ := fun u v ↦ by
    simp only [N, ContinuousLinearMap.comp_apply]
    rw [pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-(θ₂ - θ₁) / 4), hM_symm,
      pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-(θ₂ - θ₁) / 4)]
  have hN_iter : ∀ m : ℕ, 1 ≤ m → (N ^ m) = Tr.comp ((As' ^ m).comp Tmr) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [zero_add, pow_one]
        ext u
        have hcomp : Tr.comp Tmh = Tmr := by
          rw [pinchedPowOp_comp]
          congr 1
          ring
        have happ := congrArg (fun L : H →L[ℝ] H ↦ L (M (Tmr u))) hcomp
        simpa only [N, As', ContinuousLinearMap.comp_apply] using happ.symm
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        rw [pow_succ, ih hk1]
        ext u
        have hcomp : Tmr.comp Tmr = Tmh := by
          rw [pinchedPowOp_comp]
          congr 1
          ring
        have happ := congrArg (fun L : H →L[ℝ] H ↦ L (M (Tmr u))) hcomp
        simp only [ContinuousLinearMap.comp_apply] at happ
        simp only [N, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, pow_succ]
        rw [happ]
        rfl
  have hN_norm_le : ∀ u : H, ⟪N u, u⟫ ≤ ‖u‖ ^ 2 := by
    intro u
    by_cases hu0 : u = 0
    · simp [hu0]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hnonneg : 0 ≤ ⟪N u, u⟫ := by
      have heq : ⟪N u, u⟫ = ⟪Smid (Tmq (Tmr u)), Tmq (Tmr u)⟫ := by
        simp only [N, M, ContinuousLinearMap.comp_apply]
        rw [hTmr_symm, hTmq_symm]
      rw [heq, inner_pinchedPowOp_self]
      exact tsum_nonneg fun i ↦
        mul_nonneg (Real.rpow_nonneg (hc₁.trans_le (hlow₁ i)).le _) (sq_nonneg _)
    have hpow_le : ∀ k : ℕ, ⟪N u, u⟫ ^ (2 ^ k) ≤
        (‖Tr‖ * ‖Tmr u‖) * ‖u‖ ^ (2 * 2 ^ k - 1) := by
      intro k
      have step : ∀ m : ℕ, ⟪(N ^ (2 ^ m)) u, u⟫ ^ 2 ≤
          ⟪(N ^ (2 ^ (m + 1))) u, u⟫ * ‖u‖ ^ 2 := by
        intro m
        have hsym_pow : ∀ a b : H, ⟪(N ^ (2 ^ m)) a, b⟫ = ⟪a, (N ^ (2 ^ m)) b⟫ := by
          intro a b
          induction (2 ^ m) generalizing a b with
          | zero => simp
          | succ r ihr =>
            have hcomm : N * (N ^ r) = (N ^ r) * N := (Commute.self_pow N r).eq
            have hcomm_b : N ((N ^ r) b) = (N ^ r) (N b) :=
              congrArg (fun L : H →L[ℝ] H ↦ L b) hcomm
            simp only [pow_succ', mul_apply_eq_comp]
            rw [hN_symm, ihr, hcomm_b]
        have hsq : ⟪(N ^ (2 ^ m)) u, u⟫ ^ 2 ≤ ‖(N ^ (2 ^ m)) u‖ ^ 2 * ‖u‖ ^ 2 := by
          have hcs := abs_real_inner_le_norm ((N ^ (2 ^ m)) u) u
          rw [abs_le] at hcs
          nlinarith [norm_nonneg ((N ^ (2 ^ m)) u), norm_nonneg u]
        have hnorm_eq : ‖(N ^ (2 ^ m)) u‖ ^ 2 = ⟪(N ^ (2 ^ (m + 1))) u, u⟫ := by
          rw [← real_inner_self_eq_norm_sq, hsym_pow]
          have hpow2 : (N ^ (2 ^ m)) * (N ^ (2 ^ m)) = N ^ (2 ^ (m + 1)) := by
            rw [← pow_add, pow_succ, mul_two]
          have happ := congrArg (fun L : H →L[ℝ] H ↦ L u) hpow2
          simp only [mul_apply_eq_comp] at happ
          rw [happ, real_inner_comm]
        rwa [hnorm_eq] at hsq
      have hind : ∀ k : ℕ, ⟪N u, u⟫ ^ (2 ^ k) ≤
          ⟪(N ^ (2 ^ k)) u, u⟫ * ‖u‖ ^ (2 * 2 ^ k - 2) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          calc
            ⟪N u, u⟫ ^ (2 ^ (k + 1))
                = (⟪N u, u⟫ ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
            _ ≤ (⟪(N ^ (2 ^ k)) u, u⟫ * ‖u‖ ^ (2 * 2 ^ k - 2)) ^ 2 :=
                pow_le_pow_left₀ (pow_nonneg hnonneg _) ih 2
            _ = ⟪(N ^ (2 ^ k)) u, u⟫ ^ 2 * (‖u‖ ^ (2 * 2 ^ k - 2)) ^ 2 := by ring
            _ ≤ (⟪(N ^ (2 ^ (k + 1))) u, u⟫ * ‖u‖ ^ 2) * (‖u‖ ^ (2 * 2 ^ k - 2)) ^ 2 :=
                mul_le_mul_of_nonneg_right (step k) (sq_nonneg _)
            _ = ⟪(N ^ (2 ^ (k + 1))) u, u⟫ *
                  (‖u‖ ^ 2 * (‖u‖ ^ (2 * 2 ^ k - 2)) ^ 2) := by ring
            _ = ⟪(N ^ (2 ^ (k + 1))) u, u⟫ * ‖u‖ ^ (2 * 2 ^ (k + 1) - 2) := by
                congr 1
                rw [← pow_mul, ← pow_add]
                congr 1
                have hge : 2 ≤ 2 * 2 ^ k := by omega
                omega
      have h1_le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hAs'_pow : ∀ m : ℕ, ∀ z : H, ‖(As' ^ m) z‖ ≤ ‖z‖ := by
        intro m
        induction m with
        | zero => intro z; simp
        | succ m ihm =>
          intro z
          rw [pow_succ, mul_apply_eq_comp]
          exact (ihm _).trans (hAs' z)
      have hNk_bound : ⟪(N ^ (2 ^ k)) u, u⟫ ≤ (‖Tr‖ * ‖Tmr u‖) * ‖u‖ := by
        calc
          ⟪(N ^ (2 ^ k)) u, u⟫
              ≤ ‖(N ^ (2 ^ k)) u‖ * ‖u‖ := real_inner_le_norm _ _
          _ = ‖Tr ((As' ^ (2 ^ k)) (Tmr u))‖ * ‖u‖ := by
              rw [hN_iter (2 ^ k) h1_le]; rfl
          _ ≤ (‖Tr‖ * ‖(As' ^ (2 ^ k)) (Tmr u)‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (Tr.le_opNorm _) (norm_nonneg u)
          _ ≤ (‖Tr‖ * ‖Tmr u‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hAs'_pow (2 ^ k) (Tmr u)) (norm_nonneg _))
                (norm_nonneg u)
      calc
        ⟪N u, u⟫ ^ (2 ^ k)
            ≤ ⟪(N ^ (2 ^ k)) u, u⟫ * ‖u‖ ^ (2 * 2 ^ k - 2) := hind k
        _ ≤ ((‖Tr‖ * ‖Tmr u‖) * ‖u‖) * ‖u‖ ^ (2 * 2 ^ k - 2) :=
            mul_le_mul_of_nonneg_right hNk_bound (pow_nonneg (norm_nonneg u) _)
        _ = (‖Tr‖ * ‖Tmr u‖) * (‖u‖ ^ 1 * ‖u‖ ^ (2 * 2 ^ k - 2)) := by ring
        _ = (‖Tr‖ * ‖Tmr u‖) * ‖u‖ ^ (2 * 2 ^ k - 1) := by
            congr 1
            rw [← pow_add]
            congr 1
            have hge : 2 ≤ 2 * 2 ^ k := by omega
            omega
    by_contra hgt
    push Not at hgt
    set r : ℝ := ⟪N u, u⟫ / ‖u‖ ^ 2
    have hr : 1 < r := (one_lt_div (sq_pos_of_pos hu_pos)).mpr hgt
    have hdiv : ∀ k : ℕ, r ^ (2 ^ k) ≤ (‖Tr‖ * ‖Tmr u‖) / ‖u‖ := by
      intro k
      have hk_bound := hpow_le k
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hge : 1 ≤ 2 * 2 ^ k := by omega
      have hsplit : ‖u‖ ^ (2 * 2 ^ k) = ‖u‖ * ‖u‖ ^ (2 * 2 ^ k - 1) := by
        conv_lhs => rw [show 2 * 2 ^ k = 1 + (2 * 2 ^ k - 1) by omega, pow_add, pow_one]
      have hpos_pow : 0 < ‖u‖ ^ (2 * 2 ^ k) := pow_pos hu_pos _
      rw [div_pow, ← pow_mul, div_le_div_iff₀ hpos_pow hu_pos]
      calc
        ⟪N u, u⟫ ^ (2 ^ k) * ‖u‖
            ≤ ((‖Tr‖ * ‖Tmr u‖) * ‖u‖ ^ (2 * 2 ^ k - 1)) * ‖u‖ :=
              mul_le_mul_of_nonneg_right hk_bound (norm_nonneg u)
        _ = (‖Tr‖ * ‖Tmr u‖) * (‖u‖ * ‖u‖ ^ (2 * 2 ^ k - 1)) := by ring
        _ = (‖Tr‖ * ‖Tmr u‖) * ‖u‖ ^ (2 * 2 ^ k) := by rw [← hsplit]
    have htend : Tendsto (fun k : ℕ ↦ r ^ (2 ^ k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp htend ((‖Tr‖ * ‖Tmr u‖) / ‖u‖ + 1)).exists
    linarith [hdiv k]
  intro x
  have hNu := hN_norm_le (Tr (Tq x))
  have hc_id1 : Tmr.comp Tr = ContinuousLinearMap.id ℝ H := by
    rw [pinchedPowOp_comp, show -(θ₂ - θ₁) / 4 + (θ₂ - θ₁) / 4 = 0 by ring, pinchedPowOp_zero]
  have hc_id2 : Tmq.comp Tq = ContinuousLinearMap.id ℝ H := by
    rw [pinchedPowOp_comp, show -θ₁ / 2 + θ₁ / 2 = 0 by ring, pinchedPowOp_zero]
  have ha1 : Tmr (Tr (Tq x)) = Tq x := by
    have h := congrArg (fun L : H →L[ℝ] H ↦ L (Tq x)) hc_id1
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
  have ha2 : Tmq (Tq x) = x := by
    have h := congrArg (fun L : H →L[ℝ] H ↦ L x) hc_id2
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
  have hL : ⟪N (Tr (Tq x)), Tr (Tq x)⟫ = ⟪Smid x, x⟫ := by
    simp only [N, M, ContinuousLinearMap.comp_apply, ha1, ha2]
    rw [pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-(θ₂ - θ₁) / 4), ha1,
      pinchedPowOp_symm b₂ hc₂ hlow₂ hhigh₂ (-θ₁ / 2), ha2]
  have hR : ‖Tr (Tq x)‖ ^ 2 = ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ ((θ₁ + θ₂) / 2) x, x⟫ := by
    have hc_tq : Tr.comp Tq = pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ ((θ₁ + θ₂) / 4) := by
      rw [pinchedPowOp_comp]
      congr 1
      ring
    have happ := congrArg (fun L : H →L[ℝ] H ↦ L x) hc_tq
    simp only [ContinuousLinearMap.comp_apply] at happ
    rw [happ, norm_sq_pinchedPowOp,
      show 2 * ((θ₁ + θ₂) / 4) = (θ₁ + θ₂) / 2 by ring]
  rwa [hL, hR] at hNu

/-- **Löwner--Heinz operator monotonicity on diagonal Hilbert spaces**: if $0 < S \le T$ are
pinched positive diagonal operators with respect to Hilbert bases `b₁` and `b₂`, then
$S^\theta \le T^\theta$ for every $\theta \in [0, 1]$. -/
theorem lowner_heinz_diagonal_pos {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℝ H) {w₁ : ι₁ → ℝ} {c₁ M₁ : ℝ}
    (hc₁ : 0 < c₁) (hlow₁ : ∀ i, c₁ ≤ w₁ i) (hhigh₁ : ∀ i, w₁ i ≤ M₁)
    (b₂ : HilbertBasis ι₂ ℝ H) {w₂ : ι₂ → ℝ} {c₂ M₂ : ℝ}
    (hc₂ : 0 < c₂) (hlow₂ : ∀ j, c₂ ≤ w₂ j) (hhigh₂ : ∀ j, w₂ j ≤ M₂)
    (hle : ∀ x : H,
      ∑' i, w₁ i * (b₁.repr x i) ^ 2 ≤ ∑' j, w₂ j * (b₂.repr x j) ^ 2)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : H) :
    ∑' i, (w₁ i) ^ θ * (b₁.repr x i) ^ 2 ≤ ∑' j, (w₂ j) ^ θ * (b₂.repr x j) ^ 2 := by
  have h0 : ∀ y : H,
      ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ 0 y, y⟫ ≤
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ 0 y, y⟫ := fun y ↦ by
    rw [pinchedPowOp_zero, pinchedPowOp_zero, ContinuousLinearMap.id_apply]
  have h1 : ∀ y : H,
      ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ 1 y, y⟫ ≤
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ 1 y, y⟫ := fun y ↦ by
    rw [inner_pinchedPowOp_self, inner_pinchedPowOp_self]
    simpa only [Real.rpow_one] using hle y
  have hdyadic : ∀ (m k : ℕ), k ≤ 2 ^ m → ∀ y : H,
      ⟪pinchedPowOp b₁ hc₁ hlow₁ hhigh₁ ((k : ℝ) / (2 : ℝ) ^ m) y, y⟫ ≤
        ⟪pinchedPowOp b₂ hc₂ hlow₂ hhigh₂ ((k : ℝ) / (2 : ℝ) ^ m) y, y⟫ := by
    intro m
    induction m with
    | zero =>
      intro k hk y
      interval_cases k
      · simpa using h0 y
      · simpa using h1 y
    | succ m ih =>
      intro k hk y
      by_cases hk0 : k = 0
      · subst hk0; simpa using h0 y
      by_cases hkmax : k = 2 ^ (m + 1)
      · subst hkmax
        have heq1 : ((2 ^ (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = 1 := by
          push_cast; exact div_self (pow_ne_zero _ two_ne_zero)
        rw [heq1]; exact h1 y
      by_cases heven : Even k
      · obtain ⟨r, rfl⟩ := heven
        have hr : r ≤ 2 ^ m := by rw [pow_succ'] at hk; omega
        have heq : ((r + r : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (r : ℝ) / (2 : ℝ) ^ m := by
          push_cast; rw [pow_succ]; ring
        rw [heq]; exact ih r hr y
      · rw [Nat.not_even_iff_odd] at heven
        obtain ⟨r, rfl⟩ := heven
        have hr1 : r + 1 ≤ 2 ^ m := by rw [pow_succ'] at hk; omega
        rcases eq_or_ne r 0 with rfl | hr0
        · have h1m := ih 1 Nat.one_le_two_pow
          have hc₁' : 0 < c₁ ^ ((1 : ℝ) / (2 : ℝ) ^ m) := Real.rpow_pos_of_pos hc₁ _
          have hlow₁' : ∀ i, c₁ ^ ((1 : ℝ) / (2 : ℝ) ^ m) ≤ (w₁ i) ^ ((1 : ℝ) / (2 : ℝ) ^ m) :=
            fun i ↦ Real.rpow_le_rpow hc₁.le (hlow₁ i) (by positivity)
          have hhigh₁' : ∀ i, (w₁ i) ^ ((1 : ℝ) / (2 : ℝ) ^ m) ≤ M₁ ^ ((1 : ℝ) / (2 : ℝ) ^ m) :=
            fun i ↦ Real.rpow_le_rpow (hc₁.trans_le (hlow₁ i)).le (hhigh₁ i) (by positivity)
          have hc₂' : 0 < c₂ ^ ((1 : ℝ) / (2 : ℝ) ^ m) := Real.rpow_pos_of_pos hc₂ _
          have hlow₂' : ∀ j, c₂ ^ ((1 : ℝ) / (2 : ℝ) ^ m) ≤ (w₂ j) ^ ((1 : ℝ) / (2 : ℝ) ^ m) :=
            fun j ↦ Real.rpow_le_rpow hc₂.le (hlow₂ j) (by positivity)
          have hhigh₂' : ∀ j, (w₂ j) ^ ((1 : ℝ) / (2 : ℝ) ^ m) ≤ M₂ ^ ((1 : ℝ) / (2 : ℝ) ^ m) :=
            fun j ↦ Real.rpow_le_rpow (hc₂.trans_le (hlow₂ j)).le (hhigh₂ j) (by positivity)
          have hhalf := pinchedPowOp_half_le b₁ hc₁' hlow₁' hhigh₁' b₂ hc₂' hlow₂' hhigh₂'
            (fun z ↦ by
              have hz := h1m z
              rw [inner_pinchedPowOp_self, inner_pinchedPowOp_self] at hz ⊢
              simpa only [Real.rpow_one, Nat.cast_one] using hz) y
          rw [inner_pinchedPowOp_self, inner_pinchedPowOp_self] at hhalf
          rw [inner_pinchedPowOp_self, inner_pinchedPowOp_self]
          refine le_trans (le_of_eq (tsum_congr fun i ↦ ?_))
            (hhalf.trans (le_of_eq (tsum_congr fun j ↦ ?_)))
          · congr 1
            rw [← Real.rpow_mul (hc₁.trans_le (hlow₁ i)).le]
            congr 1; push_cast; rw [pow_succ]; ring
          · congr 1
            rw [← Real.rpow_mul (hc₂.trans_le (hlow₂ j)).le]
            congr 1; push_cast; rw [pow_succ]; ring
        · have hr_pos : 0 < (r : ℝ) / (2 : ℝ) ^ m :=
            div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)) (by positivity)
          have hmid := pinchedPowOp_midpoint_le b₁ hc₁ hlow₁ hhigh₁ b₂ hc₂ hlow₂ hhigh₂
            hr_pos (ih r (by omega)) (ih (r + 1) hr1) y
          have heq : ((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) =
              ((r : ℝ) / (2 : ℝ) ^ m + ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) / 2 := by
            push_cast; rw [pow_succ]; ring
          rwa [heq]
  let k : ℕ → ℕ := fun m ↦ min (2 ^ m) ⌊θ * (2 : ℝ) ^ m⌋₊
  have hk_le : ∀ m : ℕ, k m ≤ 2 ^ m := fun m ↦ min_le_left _ _
  have htend_d : Tendsto (fun m : ℕ ↦ (k m : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 θ) := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hlow_d : ∀ m : ℕ, θ - ((2 : ℝ) ^ m)⁻¹ ≤ (k m : ℝ) / (2 : ℝ) ^ m := by
      intro m
      have h2m : 0 < (2 : ℝ) ^ m := by positivity
      have hmin : ((k m : ℝ)) = min ((2 : ℝ) ^ m) (⌊θ * (2 : ℝ) ^ m⌋₊ : ℝ) := by
        simp only [k, Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat]
      have hfl := Nat.sub_one_lt_floor (θ * (2 : ℝ) ^ m)
      have hmul1 : θ * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m + 1 := by nlinarith [hθ1]
      have hmul2 : θ * (2 : ℝ) ^ m ≤ (⌊θ * (2 : ℝ) ^ m⌋₊ : ℝ) + 1 := by linarith
      have hmin_le : θ * (2 : ℝ) ^ m ≤ (k m : ℝ) + 1 := by
        have hle := le_min hmul1 hmul2
        rw [min_add_add_right, ← hmin] at hle
        exact hle
      rw [sub_le_iff_le_add]
      calc
        θ = (θ * (2 : ℝ) ^ m) / (2 : ℝ) ^ m := by field_simp [h2m.ne']
        _ ≤ ((k m : ℝ) + 1) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hmin_le h2m.le
        _ = (k m : ℝ) / (2 : ℝ) ^ m + ((2 : ℝ) ^ m)⁻¹ := by
          rw [add_div, one_div]
    have hhigh_d : ∀ m : ℕ, (k m : ℝ) / (2 : ℝ) ^ m ≤ θ := by
      intro m
      have h2m : 0 < (2 : ℝ) ^ m := by positivity
      rw [div_le_iff₀ h2m]
      have hmin : ((k m : ℝ)) = min ((2 : ℝ) ^ m) (⌊θ * (2 : ℝ) ^ m⌋₊ : ℝ) := by
        simp only [k, Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat]
      rw [hmin]
      exact (min_le_right _ _).trans (Nat.floor_le (mul_nonneg hθ0 h2m.le))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hpow))
      tendsto_const_nhds hlow_d hhigh_d
  have hsum1 : Tendsto (fun m : ℕ ↦ ∑' i, (w₁ i) ^ ((k m : ℝ) / (2 : ℝ) ^ m) * (b₁.repr x i) ^ 2)
      atTop (𝓝 (∑' i, (w₁ i) ^ θ * (b₁.repr x i) ^ 2)) := by
    refine tendsto_tsum_of_nonneg_dominated
      ((b₁.summable_norm_sq_inner x).mul_left (max 1 M₁))
      (fun m i ↦ mul_nonneg (Real.rpow_nonneg (hc₁.trans_le (hlow₁ i)).le _) (sq_nonneg _))
      (fun i ↦ mul_nonneg (Real.rpow_nonneg (hc₁.trans_le (hlow₁ i)).le _) (sq_nonneg _))
      (fun m i ↦ ?_) (fun i ↦ ?_)
    · have hwi : 0 < w₁ i := hc₁.trans_le (hlow₁ i)
      have hpow_le : (w₁ i) ^ ((k m : ℝ) / (2 : ℝ) ^ m) ≤ max 1 M₁ := by
        by_cases h1 : w₁ i ≤ 1
        · exact (Real.rpow_le_one hwi.le h1 (by positivity)).trans (le_max_left _ _)
        · push Not at h1
          have hm1 : 1 ≤ max 1 M₁ := le_max_left _ _
          exact (Real.rpow_le_rpow hwi.le ((hhigh₁ i).trans (le_max_right _ _))
            (by positivity)).trans
            (Real.rpow_le_self_of_one_le hm1
              ((div_le_one (by positivity)).mpr (by exact_mod_cast hk_le m)))
      have hrep : (b₁.repr x i) ^ 2 = ‖⟪b₁ i, x⟫‖ ^ 2 := by
        rw [b₁.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      rw [hrep]
      exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    · exact ((Real.continuousAt_const_rpow (hc₁.trans_le (hlow₁ i)).ne').tendsto.comp
        htend_d).mul tendsto_const_nhds
  have hsum2 : Tendsto (fun m : ℕ ↦ ∑' j, (w₂ j) ^ ((k m : ℝ) / (2 : ℝ) ^ m) * (b₂.repr x j) ^ 2)
      atTop (𝓝 (∑' j, (w₂ j) ^ θ * (b₂.repr x j) ^ 2)) := by
    refine tendsto_tsum_of_nonneg_dominated
      ((b₂.summable_norm_sq_inner x).mul_left (max 1 M₂))
      (fun m j ↦ mul_nonneg (Real.rpow_nonneg (hc₂.trans_le (hlow₂ j)).le _) (sq_nonneg _))
      (fun j ↦ mul_nonneg (Real.rpow_nonneg (hc₂.trans_le (hlow₂ j)).le _) (sq_nonneg _))
      (fun m j ↦ ?_) (fun j ↦ ?_)
    · have hwj : 0 < w₂ j := hc₂.trans_le (hlow₂ j)
      have hpow_le : (w₂ j) ^ ((k m : ℝ) / (2 : ℝ) ^ m) ≤ max 1 M₂ := by
        by_cases h1 : w₂ j ≤ 1
        · exact (Real.rpow_le_one hwj.le h1 (by positivity)).trans (le_max_left _ _)
        · push Not at h1
          have hm1 : 1 ≤ max 1 M₂ := le_max_left _ _
          exact (Real.rpow_le_rpow hwj.le ((hhigh₂ j).trans (le_max_right _ _))
            (by positivity)).trans
            (Real.rpow_le_self_of_one_le hm1
              ((div_le_one (by positivity)).mpr (by exact_mod_cast hk_le m)))
      have hrep : (b₂.repr x j) ^ 2 = ‖⟪b₂ j, x⟫‖ ^ 2 := by
        rw [b₂.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      rw [hrep]
      exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    · exact ((Real.continuousAt_const_rpow (hc₂.trans_le (hlow₂ j)).ne').tendsto.comp
        htend_d).mul tendsto_const_nhds
  refine le_of_tendsto_of_tendsto' hsum1 hsum2 fun m ↦ ?_
  have hd := hdyadic m (k m) (hk_le m) x
  rwa [inner_pinchedPowOp_self, inner_pinchedPowOp_self] at hd

end LownerHeinz

end Papers.arxiv_2110_03045
