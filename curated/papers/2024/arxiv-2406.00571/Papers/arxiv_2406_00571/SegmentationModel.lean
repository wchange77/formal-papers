module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisha Dayag, Kevin Bui, Fredrick Park,
   Jack Xin, "An Image Segmentation Model with Transformed Total Variation", arXiv:2406.00571
   (v1), https://arxiv.org/abs/2406.00571v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00571.Penalty
public import Papers.arxiv_2406_00571.SimplexProjection

/-!
# Transformed Total Variation Image Segmentation Model

Formalizes the Section 2 discrete TV and Transformed Total Variation (TTV) image segmentation
models, the closed-form phase-intensity `c_k` update, and existence of global minimizers from
Elisha Dayag, Kevin Bui, Fredrick Park, and Jack Xin, *An Image Segmentation Model with
Transformed Total Variation*, `arXiv:2406.00571v1` (`https://arxiv.org/abs/2406.00571v1`).

## Main declarations

* `fidelityInner`, `fidelityInner_def`, `isotropicTVNorm`, `isotropicTVNorm_def`,
  `tvSegmentationEnergy`, `tvSegmentationEnergy_def`
* `ttvGradNorm`, `ttvGradNorm_def`, `ttvSegmentationEnergy`, `ttvSegmentationEnergy_def`,
  `ttvSegmentationEnergy_nonneg`, `continuous_ttvSegmentationEnergy`
* `cUpdate`, `cUpdate_def`, `cUpdate_of_sum_ne_zero`, `cUpdate_of_sum_eq_zero`,
  `fidelityInner_cUpdate_le`, `fidelityInner_cUpdate_lt`,
  `fidelityInner_const_of_sum_eq_zero`, `fidelityInner_cUpdate_le_of_nonneg`
* `exists_isMinOn_ttvSegmentationEnergy`

## Source correspondence

`arXiv:2406.00571v1` (`conference_101719.tex`), Section 2:

* Discrete TV and TTV segmentation models  (lines 127–142):
  `fidelityInner`, `isotropicTVNorm`, `tvSegmentationEnergy`, `ttvGradNorm`,
  `ttvSegmentationEnergy`, `exists_isMinOn_ttvSegmentationEnergy`.
* `c_k`-subproblem update (lines 155, 217–220, Algorithm  line 237): `cUpdate`,
  `cUpdate_of_sum_ne_zero`, `cUpdate_of_sum_eq_zero`, `fidelityInner_cUpdate_le`,
  `fidelityInner_cUpdate_le_of_nonneg`.

## Formalization Notes

None (note: the display for the `c_k`-subproblem on line 155 writes `\sum_{j=1}^N (f - c_k)^2
u_k^{t+1}` without pixel subscripts; as specified by the Augmented Lagrangian inner product on line
146 and the closed-form pixel-sum update on lines 218–220 and line 237, the objective sums over all
grid pixels `(i, j)`, formalized by `fidelityInner` and `cUpdate`).
-/

@[expose] public section

namespace Papers.arxiv_2406_00571

open scoped Topology

section SegmentationModels

/-- Discrete quadratic data-fidelity inner product `⟨(f - c)^2, u⟩` for phase `u` and mean `c`. -/
def fidelityInner {m n : ℕ} (f u : ImageSpace m n) (c : ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (f (i, j) - c) ^ 2 * u (i, j)

/-- Unfolding identity for `fidelityInner`. -/
theorem fidelityInner_def {m n : ℕ} (f u : ImageSpace m n) (c : ℝ) :
    fidelityInner f u c = ∑ i : Fin m, ∑ j : Fin n, (f (i, j) - c) ^ 2 * u (i, j) :=
  rfl

/-- Discrete isotropic total variation norm
`‖p‖_{2,1} = ∑_{i,j} √((p_1)_{i,j}^2 + (p_2)_{i,j}^2)`. -/
noncomputable def isotropicTVNorm {m n : ℕ} (p : GradSpace m n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, Real.sqrt (p.fst (i, j) ^ 2 + p.snd (i, j) ^ 2)

/-- Unfolding identity for `isotropicTVNorm`. -/
theorem isotropicTVNorm_def {m n : ℕ} (p : GradSpace m n) :
    isotropicTVNorm p =
      ∑ i : Fin m, ∑ j : Fin n, Real.sqrt (p.fst (i, j) ^ 2 + p.snd (i, j) ^ 2) :=
  rfl

/-- Discrete isotropic TV multi-phase fuzzy segmentation energy. -/
noncomputable def tvSegmentationEnergy {m n N : ℕ} [NeZero m] [NeZero n]
    (f : ImageSpace m n) (lam : ℝ) (U : Fin N → ImageSpace m n) (c : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, (fidelityInner f (U k) (c k) + lam * isotropicTVNorm (discreteGrad (U k)))

/-- Unfolding identity for `tvSegmentationEnergy`. -/
theorem tvSegmentationEnergy_def {m n N : ℕ} [NeZero m] [NeZero n]
    (f : ImageSpace m n) (lam : ℝ) (U : Fin N → ImageSpace m n) (c : Fin N → ℝ) :
    tvSegmentationEnergy f lam U c =
      ∑ k : Fin N, (fidelityInner f (U k) (c k) + lam * isotropicTVNorm (discreteGrad (U k))) :=
  rfl

/-- Discrete Transformed Total Variation (TTV) gradient penalty
`‖p‖_{\mathrm{TL1}(a)} = ‖p_1‖_{\mathrm{TL1}(a)} + ‖p_2‖_{\mathrm{TL1}(a)}`. -/
noncomputable def ttvGradNorm {m n : ℕ} (a : ℝ) (p : GradSpace m n) : ℝ :=
  tl1Norm a (fun ij ↦ p.fst ij) + tl1Norm a (fun ij ↦ p.snd ij)

/-- Unfolding identity for `ttvGradNorm`. -/
theorem ttvGradNorm_def {m n : ℕ} (a : ℝ) (p : GradSpace m n) :
    ttvGradNorm a p = tl1Norm a (fun ij ↦ p.fst ij) + tl1Norm a (fun ij ↦ p.snd ij) :=
  rfl

/-- Discrete Transformed Total Variation (TTV) multi-phase fuzzy segmentation energy. -/
noncomputable def ttvSegmentationEnergy {m n N : ℕ} [NeZero m] [NeZero n]
    (f : ImageSpace m n) (lam a : ℝ) (U : Fin N → ImageSpace m n) (c : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, (fidelityInner f (U k) (c k) + lam * ttvGradNorm a (discreteGrad (U k)))

/-- Unfolding identity for `ttvSegmentationEnergy`. -/
theorem ttvSegmentationEnergy_def {m n N : ℕ} [NeZero m] [NeZero n]
    (f : ImageSpace m n) (lam a : ℝ) (U : Fin N → ImageSpace m n) (c : Fin N → ℝ) :
    ttvSegmentationEnergy f lam a U c =
      ∑ k : Fin N, (fidelityInner f (U k) (c k) + lam * ttvGradNorm a (discreteGrad (U k))) :=
  rfl

/-- Nonnegativity of `ttvSegmentationEnergy` when `0 ≤ lam`, `0 ≤ a`, and
`U ∈ fuzzySimplex N m n`. -/
theorem ttvSegmentationEnergy_nonneg {m n N : ℕ} [NeZero m] [NeZero n]
    {f : ImageSpace m n} {lam a : ℝ} {U : Fin N → ImageSpace m n} {c : Fin N → ℝ}
    (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hU : U ∈ fuzzySimplex N m n) :
    0 ≤ ttvSegmentationEnergy f lam a U c := by
  rw [ttvSegmentationEnergy_def]
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · rw [fidelityInner_def]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (fuzzySimplex_nonneg hU k i j)
  · rw [ttvGradNorm_def]
    exact mul_nonneg hlam (add_nonneg (tl1Norm_nonneg ha) (tl1Norm_nonneg ha))

/-- Joint continuity of `(U, c) ↦ ttvSegmentationEnergy f lam a U c` when `0 < a`. -/
theorem continuous_ttvSegmentationEnergy {m n N : ℕ} [NeZero m] [NeZero n]
    (f : ImageSpace m n) (lam : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous (fun Uc : (Fin N → ImageSpace m n) × (Fin N → ℝ) ↦
      ttvSegmentationEnergy f lam a Uc.1 Uc.2) := by
  have heq : (fun Uc : (Fin N → ImageSpace m n) × (Fin N → ℝ) ↦
      ttvSegmentationEnergy f lam a Uc.1 Uc.2) =
      fun Uc ↦ ∑ k : Fin N,
        ((∑ i : Fin m, ∑ j : Fin n, (f (i, j) - Uc.2 k) ^ 2 * Uc.1 k (i, j)) +
          lam * (tl1Norm a (fun ij : Fin m × Fin n ↦ Uc.1 k (ij.1 + 1, ij.2) - Uc.1 k ij) +
            tl1Norm a (fun ij : Fin m × Fin n ↦ Uc.1 k (ij.1, ij.2 + 1) - Uc.1 k ij))) := by
    ext ⟨U, c⟩
    rw [ttvSegmentationEnergy_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fidelityInner_def, ttvGradNorm_def, discreteGrad_fst, discreteGrad_snd]
    have hx : (fun ij : Fin m × Fin n ↦ diffX (U k) ij) =
        fun ij : Fin m × Fin n ↦ U k (ij.1 + 1, ij.2) - U k ij := by
      ext ⟨i, j⟩
      exact diffX_apply (U k) i j
    have hy : (fun ij : Fin m × Fin n ↦ diffY (U k) ij) =
        fun ij : Fin m × Fin n ↦ U k (ij.1, ij.2 + 1) - U k ij := by
      ext ⟨i, j⟩
      exact diffY_apply (U k) i j
    rw [hx, hy]
  rw [heq]
  have heval : ∀ (k : Fin N) (p : Fin m × Fin n),
      Continuous fun Uc : (Fin N → ImageSpace m n) × (Fin N → ℝ) ↦ Uc.1 k p := fun k p ↦
    (PiLp.continuous_apply 2 (fun _ : Fin m × Fin n ↦ ℝ) p).comp
      ((continuous_apply k).comp continuous_fst)
  have hc : ∀ k : Fin N,
      Continuous fun Uc : (Fin N → ImageSpace m n) × (Fin N → ℝ) ↦ Uc.2 k := fun k ↦
    (continuous_apply k).comp continuous_snd
  have htl1 := continuous_tl1Norm (ι := Fin m × Fin n) ha
  fun_prop

/-- Closed-form update for the phase intensity constant `c_k`: weighted pixel average
`(∑_{i,j} f_{i,j} u_{i,j}) / (∑_{i,j} u_{i,j})`, falling back to `cPrev` when the phase mass
`∑_{i,j} u_{i,j}` vanishes. -/
noncomputable def cUpdate {m n : ℕ} (f u : ImageSpace m n) (cPrev : ℝ) : ℝ :=
  if ∑ ij : Fin m × Fin n, u ij = 0 then cPrev
  else (∑ ij : Fin m × Fin n, f ij * u ij) / (∑ ij : Fin m × Fin n, u ij)

/-- Unfolding identity for `cUpdate`. -/
theorem cUpdate_def {m n : ℕ} (f u : ImageSpace m n) (cPrev : ℝ) :
    cUpdate f u cPrev =
      if ∑ ij : Fin m × Fin n, u ij = 0 then cPrev
      else (∑ ij : Fin m × Fin n, f ij * u ij) / (∑ ij : Fin m × Fin n, u ij) :=
  rfl

/-- Closed-form weighted pixel average formula for `cUpdate` when `∑ ij, u ij ≠ 0`. -/
theorem cUpdate_of_sum_ne_zero {m n : ℕ} (f u : ImageSpace m n) (cPrev : ℝ)
    (hu : ∑ ij : Fin m × Fin n, u ij ≠ 0) :
    cUpdate f u cPrev = (∑ ij : Fin m × Fin n, f ij * u ij) / (∑ ij : Fin m × Fin n, u ij) := by
  rw [cUpdate_def, ite_eq_right hu]

/-- Fallback value of `cUpdate` when the phase mass vanishes (`∑ ij, u ij = 0`). -/
theorem cUpdate_of_sum_eq_zero {m n : ℕ} (f u : ImageSpace m n) (cPrev : ℝ)
    (hu : ∑ ij : Fin m × Fin n, u ij = 0) :
    cUpdate f u cPrev = cPrev := by
  rw [cUpdate_def, ite_eq_left hu]

private lemma fidelityInner_sub_cUpdate_eq {m n : ℕ} (f u : ImageSpace m n) (cPrev : ℝ)
    (hu : 0 < ∑ ij : Fin m × Fin n, u ij) (c : ℝ) :
    fidelityInner f u c - fidelityInner f u (cUpdate f u cPrev) =
      (∑ ij : Fin m × Fin n, u ij) * (c - cUpdate f u cPrev) ^ 2 := by
  let M : ℝ := ∑ ij : Fin m × Fin n, u ij
  let B : ℝ := ∑ ij : Fin m × Fin n, f ij * u ij
  have hM_ne : M ≠ 0 := hu.ne'
  have hc_eq : cUpdate f u cPrev = B / M := cUpdate_of_sum_ne_zero f u cPrev hM_ne
  have hB_eq : B = M * cUpdate f u cPrev := by
    rw [hc_eq]
    exact (mul_div_cancel₀ B hM_ne).symm
  have hquad : ∀ x : ℝ, fidelityInner f u x =
      (∑ ij : Fin m × Fin n, f ij ^ 2 * u ij) - 2 * x * B + M * x ^ 2 := by
    intro x
    rw [fidelityInner_def]
    trans ∑ ij : Fin m × Fin n, (f ij - x) ^ 2 * u ij
    · exact (Fintype.sum_prod_type fun ij : Fin m × Fin n ↦ (f ij - x) ^ 2 * u ij).symm
    · have hterm : ∀ ij : Fin m × Fin n,
          (f ij - x) ^ 2 * u ij = f ij ^ 2 * u ij - 2 * x * (f ij * u ij) + x ^ 2 * u ij := by
        intro ij; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
  rw [hquad c, hquad (cUpdate f u cPrev), hB_eq]
  ring

/-- Global optimality of `cUpdate f u cPrev` for `fidelityInner f u` when `0 < ∑ ij, u ij`. -/
theorem fidelityInner_cUpdate_le {m n : ℕ} (f u : ImageSpace m n) (cPrev : ℝ)
    (hu : 0 < ∑ ij : Fin m × Fin n, u ij) (c : ℝ) :
    fidelityInner f u (cUpdate f u cPrev) ≤ fidelityInner f u c := by
  have hdiff := fidelityInner_sub_cUpdate_eq f u cPrev hu c
  have hnn : 0 ≤ (∑ ij : Fin m × Fin n, u ij) * (c - cUpdate f u cPrev) ^ 2 :=
    mul_nonneg hu.le (sq_nonneg _)
  linarith

/-- Strict global optimality of `cUpdate f u cPrev` for `fidelityInner f u` when `0 < ∑ ij, u ij`
and `c ≠ cUpdate f u cPrev`. -/
theorem fidelityInner_cUpdate_lt {m n : ℕ} (f u : ImageSpace m n) (cPrev : ℝ)
    (hu : 0 < ∑ ij : Fin m × Fin n, u ij) {c : ℝ} (hc : c ≠ cUpdate f u cPrev) :
    fidelityInner f u (cUpdate f u cPrev) < fidelityInner f u c := by
  have hdiff := fidelityInner_sub_cUpdate_eq f u cPrev hu c
  have hpos : 0 < (∑ ij : Fin m × Fin n, u ij) * (c - cUpdate f u cPrev) ^ 2 :=
    mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr hc))
  linarith

/-- When a nonnegative phase `u` has zero total mass `∑ ij, u ij = 0`, `fidelityInner f u c`
is independent of `c`. -/
theorem fidelityInner_const_of_sum_eq_zero {m n : ℕ} (f u : ImageSpace m n)
    (hu_nonneg : ∀ ij : Fin m × Fin n, 0 ≤ u ij)
    (hu_sum : ∑ ij : Fin m × Fin n, u ij = 0) (c₁ c₂ : ℝ) :
    fidelityInner f u c₁ = fidelityInner f u c₂ := by
  have hu_zero : ∀ ij : Fin m × Fin n, u ij = 0 := fun ij ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun ij' _ ↦ hu_nonneg ij')).mp hu_sum ij (Finset.mem_univ ij)
  rw [fidelityInner_def, fidelityInner_def]
  simp [hu_zero]

/-- Unconditional global optimality of `cUpdate f u cPrev` for any nonnegative phase `u`. -/
theorem fidelityInner_cUpdate_le_of_nonneg {m n : ℕ} (f u : ImageSpace m n) (cPrev : ℝ)
    (hu_nonneg : ∀ ij : Fin m × Fin n, 0 ≤ u ij) (c : ℝ) :
    fidelityInner f u (cUpdate f u cPrev) ≤ fidelityInner f u c := by
  by_cases hsum0 : ∑ ij : Fin m × Fin n, u ij = 0
  · exact (fidelityInner_const_of_sum_eq_zero f u hu_nonneg hsum0 _ c).le
  · exact fidelityInner_cUpdate_le f u cPrev
      (lt_of_le_of_ne (Finset.sum_nonneg fun ij _ ↦ hu_nonneg ij) (Ne.symm hsum0)) c

private lemma abs_cUpdate_le_sum_abs {m n : ℕ} (f u : ImageSpace m n)
    (hu_nonneg : ∀ ij : Fin m × Fin n, 0 ≤ u ij)
    (hu_pos : 0 < ∑ ij : Fin m × Fin n, u ij) :
    |cUpdate f u 0| ≤ ∑ ij : Fin m × Fin n, |f ij| := by
  let s : ℝ := ∑ ij : Fin m × Fin n, u ij
  rw [cUpdate_of_sum_ne_zero f u 0 hu_pos.ne']
  rw [abs_div, abs_of_pos hu_pos, div_le_iff₀ hu_pos]
  calc
    |∑ ij : Fin m × Fin n, f ij * u ij|
      ≤ ∑ ij : Fin m × Fin n, |f ij * u ij| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ij : Fin m × Fin n, |f ij| * u ij := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hu_nonneg ij)]
    _ ≤ ∑ ij : Fin m × Fin n, |f ij| * s := by
        refine Finset.sum_le_sum fun ij _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun ij' _ ↦ hu_nonneg ij') (Finset.mem_univ ij))
          (abs_nonneg (f ij))
    _ = (∑ ij : Fin m × Fin n, |f ij|) * s := (Finset.sum_mul _ _ _).symm

/-- Existence of a global minimizer `(U, c) ∈ fuzzySimplex N m n × ℝ^N` for
`ttvSegmentationEnergy f lam a` when `0 < N` and `0 < a`. -/
theorem exists_isMinOn_ttvSegmentationEnergy {m n N : ℕ} [NeZero m] [NeZero n]
    (hN : 0 < N) (f : ImageSpace m n) (lam : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ U ∈ fuzzySimplex N m n, ∃ c : Fin N → ℝ,
      ∀ U' ∈ fuzzySimplex N m n, ∀ c' : Fin N → ℝ,
        ttvSegmentationEnergy f lam a U c ≤ ttvSegmentationEnergy f lam a U' c' := by
  let M : ℝ := ∑ ij : Fin m × Fin n, |f ij|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K : Set (Fin N → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-M) M
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨neg_nonpos.mpr hM_nn, hM_nn⟩⟩
  let P : Set ((Fin N → ImageSpace m n) × (Fin N → ℝ)) := fuzzySimplex N m n ×ˢ K
  have hP_compact : IsCompact P := (isCompact_fuzzySimplex N m n).prod hK_compact
  have hP_nonempty : P.Nonempty := (nonempty_fuzzySimplex hN m n).prod hK_nonempty
  obtain ⟨⟨U, c⟩, hUC_mem, hUC_min⟩ :=
    hP_compact.exists_isMinOn hP_nonempty (continuous_ttvSegmentationEnergy f lam ha).continuousOn
  refine ⟨U, hUC_mem.1, c, fun U' hU' c' ↦ ?_⟩
  let c'' : Fin N → ℝ := fun k ↦
    if ∑ ij : Fin m × Fin n, U' k ij = 0 then 0 else cUpdate f (U' k) 0
  have hc''_mem : c'' ∈ K := by
    intro k _
    have hu_nn : ∀ ij : Fin m × Fin n, 0 ≤ U' k ij := fun ⟨i, j⟩ ↦ fuzzySimplex_nonneg hU' k i j
    by_cases hsum0 : ∑ ij : Fin m × Fin n, U' k ij = 0
    · simp only [c'', hsum0, ↓reduceIte]
      exact ⟨neg_nonpos.mpr hM_nn, hM_nn⟩
    · simp only [c'', hsum0, ↓reduceIte]
      have hsum_pos : 0 < ∑ ij : Fin m × Fin n, U' k ij :=
        lt_of_le_of_ne (Finset.sum_nonneg fun ij _ ↦ hu_nn ij) (Ne.symm hsum0)
      exact abs_le.mp (abs_cUpdate_le_sum_abs f (U' k) hu_nn hsum_pos)
  have hle_c'' : ttvSegmentationEnergy f lam a U' c'' ≤ ttvSegmentationEnergy f lam a U' c' := by
    rw [ttvSegmentationEnergy_def, ttvSegmentationEnergy_def]
    refine Finset.sum_le_sum fun k _ ↦ add_le_add ?_ le_rfl
    have hu_nn : ∀ ij : Fin m × Fin n, 0 ≤ U' k ij := fun ⟨i, j⟩ ↦ fuzzySimplex_nonneg hU' k i j
    by_cases hsum0 : ∑ ij : Fin m × Fin n, U' k ij = 0
    · simp only [c'', hsum0, ↓reduceIte]
      exact (fidelityInner_const_of_sum_eq_zero f (U' k) hu_nn hsum0 0 (c' k)).le
    · simp only [c'', hsum0, ↓reduceIte]
      have hsum_pos : 0 < ∑ ij : Fin m × Fin n, U' k ij :=
        lt_of_le_of_ne (Finset.sum_nonneg fun ij _ ↦ hu_nn ij) (Ne.symm hsum0)
      exact fidelityInner_cUpdate_le f (U' k) 0 hsum_pos (c' k)
  have hmem_P : ((U', c'') : (Fin N → ImageSpace m n) × (Fin N → ℝ)) ∈ P := ⟨hU', hc''_mem⟩
  exact le_trans (hUC_min hmem_P) hle_c''

end SegmentationModels

end Papers.arxiv_2406_00571
