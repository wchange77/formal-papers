module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2606_12833.FilteredCalculus
public import Papers.arxiv_2606_12833.FormalBch

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NoncommRing

/-!
# Formal Degree-Saving Calculus, BCH Closure, and Neville Order Raising

Formalizes the formal power-series part of Section 6 (`\label{sec:recursive_order_raising}`) of
Shingyu Leung, *A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation*
(`arXiv:2606.12833`), under standard Lean axioms:
- Degree-saving calculus (`HasDegreeSaving`) and filtered BCH closure
  (`hasFilteredDividedErrorForm_formalBchSlerpRem`, Lemma `\label{lem:filtered_bch_closure}`).
- Formal Neville finite-difference cancellation (`affine_sider_step_eq_neville`,
  Equation `\label{eq:finite_difference_factor}`) and formal recursive order raising
  (`hasFilteredDividedErrorForm_sider_step`, Lemma `\label{lem:order_raising}`).
-/

@[expose] public section

open scoped Nat Quaternion

namespace Papers.arxiv_2606_12833

/-! ### 1. Formal Degree-Saving Calculus and Filtered BCH Closure -/

section FormalDegreeSaving

/-- A formal series $\Delta(\xi, h) = \sum_{r=0}^\infty h^r \Delta_r(\xi)$ has degree saving at
order $m \in \mathbb{N}$ if $\Delta_r = 0$ for all $r < m$ and $\deg_\xi \Delta_r \le r - 1$ for
all $r \ge m$. -/
def HasDegreeSaving (m : ℕ) (Δ : QSeries) : Prop :=
  (∀ r < m, PowerSeries.coeff r Δ = 0) ∧
    (∀ r, m ≤ r → qPolyDegLe (PowerSeries.coeff r Δ) (r - 1))

theorem hasDegreeSaving_def (m : ℕ) (Δ : QSeries) :
    HasDegreeSaving m Δ ↔ (∀ r < m, PowerSeries.coeff r Δ = 0) ∧
      (∀ r, m ≤ r → qPolyDegLe (PowerSeries.coeff r Δ) (r - 1)) := Iff.rfl

theorem isDegreeFiltered_of_hasDegreeSaving {m : ℕ} {Δ : QSeries}
    (hΔ : HasDegreeSaving m Δ) : IsDegreeFiltered Δ := fun r ↦ by
  by_cases hr : r < m
  · rw [hΔ.1 r hr]; exact qPolyDegLe_zero r
  · exact qPolyDegLe_mono (hΔ.2 r (Nat.le_of_not_lt hr)) (Nat.sub_le r 1)

theorem hasDegreeSaving_zero (m : ℕ) : HasDegreeSaving m 0 :=
  ⟨fun _ _ ↦ map_zero _, fun r _ ↦ by simpa using qPolyDegLe_zero (r - 1)⟩

theorem hasDegreeSaving_add {m : ℕ} {Δ₁ Δ₂ : QSeries}
    (h₁ : HasDegreeSaving m Δ₁) (h₂ : HasDegreeSaving m Δ₂) : HasDegreeSaving m (Δ₁ + Δ₂) :=
  ⟨fun r hr ↦ by rw [map_add, h₁.1 r hr, h₂.1 r hr, add_zero],
   fun r hr ↦ by rw [map_add]; exact qPolyDegLe_add (h₁.2 r hr) (h₂.2 r hr)⟩

theorem hasDegreeSaving_neg {m : ℕ} {Δ : QSeries} (h : HasDegreeSaving m Δ) :
    HasDegreeSaving m (-Δ) :=
  ⟨fun r hr ↦ by rw [map_neg, h.1 r hr, neg_zero],
   fun r hr ↦ by rw [map_neg]; exact qPolyDegLe_neg (h.2 r hr)⟩

private lemma qPolyDegLe_rat_smul (c : ℚ) {q : QPoly} {d : ℕ} (hq : qPolyDegLe q d) :
    qPolyDegLe (c • q) d := by
  rw [show c • q = Polynomial.C (c : ℝ) • q by
    apply QuaternionAlgebra.ext <;> (ext n; simp [Rat.smul_def, mul_comm])]
  simpa using qPolyDegLe_smul (by simp : (Polynomial.C (c : ℝ)).natDegree ≤ 0) hq

/-- Right multiplication by any degree-filtered series preserves `HasDegreeSaving m` for `m ≥ 1`. -/
theorem hasDegreeSaving_mul_isDegreeFiltered_right {m : ℕ} (hm : 1 ≤ m) {Δ F : QSeries}
    (hΔ : HasDegreeSaving m Δ) (hF : IsDegreeFiltered F) : HasDegreeSaving m (Δ * F) :=
  ⟨(fun r hr ↦ by
      rw [PowerSeries.coeff_mul]; exact Finset.sum_eq_zero fun x hx ↦ by
        have := Finset.mem_antidiagonal.mp hx; rw [hΔ.1 x.1 (by omega), zero_mul]),
   (fun r _ ↦ by
      rw [PowerSeries.coeff_mul]; refine qPolyDegLe_finset_sum _ _ (r - 1) fun x hx ↦ ?_
      have := Finset.mem_antidiagonal.mp hx; by_cases hx1 : x.1 < m
      · rw [hΔ.1 x.1 hx1, zero_mul]; exact qPolyDegLe_zero (r - 1)
      · have hdeg := qPolyDegLe_mul (hΔ.2 x.1 (Nat.le_of_not_lt hx1)) (hF x.2)
        rwa [show x.1 - 1 + x.2 = r - 1 by omega] at hdeg)⟩

/-- Left multiplication by any degree-filtered series preserves `HasDegreeSaving m` for `m ≥ 1`. -/
theorem hasDegreeSaving_mul_isDegreeFiltered_left {m : ℕ} (hm : 1 ≤ m) {F Δ : QSeries}
    (hF : IsDegreeFiltered F) (hΔ : HasDegreeSaving m Δ) : HasDegreeSaving m (F * Δ) :=
  ⟨(fun r hr ↦ by
      rw [PowerSeries.coeff_mul]; exact Finset.sum_eq_zero fun x hx ↦ by
        have := Finset.mem_antidiagonal.mp hx; rw [hΔ.1 x.2 (by omega), mul_zero]),
   (fun r _ ↦ by
      rw [PowerSeries.coeff_mul]; refine qPolyDegLe_finset_sum _ _ (r - 1) fun x hx ↦ ?_
      have := Finset.mem_antidiagonal.mp hx; by_cases hx2 : x.2 < m
      · rw [hΔ.1 x.2 hx2, mul_zero]; exact qPolyDegLe_zero (r - 1)
      · have hdeg := qPolyDegLe_mul (hF x.1) (hΔ.2 x.2 (Nat.le_of_not_lt hx2))
        rwa [show x.1 + (x.2 - 1) = r - 1 by omega] at hdeg)⟩

/-- Multiplying a series with `HasDegreeSaving m` (`m ≥ 1`) by a polynomial of degree `≤ 1` yields a
degree-filtered series vanishing below order `m`. -/
theorem hasDegreeSaving_polySmul_of_deg_le_one {p : Polynomial ℝ} (hp : p.natDegree ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {Δ : QSeries} (hΔ : HasDegreeSaving m Δ) :
    IsDegreeFiltered (polySmulQSeries p Δ) ∧
      ∀ r < m, PowerSeries.coeff r (polySmulQSeries p Δ) = 0 :=
  ⟨fun r ↦ by
    by_cases hr : r < m
    · rw [coeff_polySmulQSeries, hΔ.1 r hr, smul_zero]; exact qPolyDegLe_zero r
    · rw [coeff_polySmulQSeries]; have hdeg := qPolyDegLe_smul hp (hΔ.2 r (Nat.le_of_not_lt hr))
      rwa [show 1 + (r - 1) = r by omega] at hdeg,
   fun r hr ↦ by rw [coeff_polySmulQSeries, hΔ.1 r hr, smul_zero]⟩

/-- Multiplying `PowerSeries.X ^ k` by `polySmulQSeries p C` is degree-filtered whenever
`p.natDegree ≤ k` and `IsDegreeFiltered C`. -/
theorem isDegreeFiltered_X_pow_mul_polySmul {k : ℕ} {p : Polynomial ℝ} {C : QSeries}
    (hp : p.natDegree ≤ k) (hC : IsDegreeFiltered C) :
    IsDegreeFiltered (PowerSeries.X ^ k * polySmulQSeries p C) := fun r ↦ by
  rw [PowerSeries.coeff_X_pow_mul']; split_ifs with hr
  · rw [coeff_polySmulQSeries]; have hdeg := qPolyDegLe_smul hp (hC (r - k))
    rwa [Nat.add_sub_of_le hr] at hdeg
  · exact qPolyDegLe_zero r

/-- **Diagonal difference degree saving**: for `k ≥ 1` and degree-filtered `C`, the diagonal
difference $\Delta = Y - X$ between adjacent divided errors $X = h^k \Pi_{k-1}(\xi) C(\xi, h)$ and
$Y = \mathrm{shift}(X)$ satisfies `HasDegreeSaving k (Y - X)`. -/
theorem hasDegreeSaving_shift_diff {k : ℕ} (hk : 1 ≤ k) {C : QSeries} (hC : IsDegreeFiltered C) :
    HasDegreeSaving k
      (shiftQSeries (PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C) -
        PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C) := by
  set P : Polynomial ℝ := nodalPoly (k - 1)
  set D : QSeries := polySmulQSeries (shiftPoly P) (shiftQSeries C) - polySmulQSeries P C
  have hPdeg : P.natDegree ≤ (k - 1) + 1 := by
    rw [show P = nodalPoly (k - 1) from rfl, nodalPoly_natDegree]
  have hdiffP : (shiftPoly P - P).natDegree ≤ k - 1 := by
    rw [show shiftPoly P - P = -(P - shiftPoly P) by abel, Polynomial.natDegree_neg]
    exact natDegree_sub_shiftPoly_le (k - 1) hPdeg
  have hD : ∀ j : ℕ, qPolyDegLe (PowerSeries.coeff j D) (k - 1 + j) := fun j ↦ by
    dsimp only [D]; rw [map_sub, coeff_polySmulQSeries, coeff_polySmulQSeries, coeff_shiftQSeries]
    set c : QPoly := PowerSeries.coeff j C; rcases j with _ | j
    · rw [(sub_eq_zero.mp (sub_shiftQPoly_eq_zero_of_deg_zero (hC 0))).symm, ← sub_smul]
      exact qPolyDegLe_smul hdiffP (hC 0)
    · rw [show shiftPoly P • shiftQPoly c - P • c =
        (shiftPoly P - P) • shiftQPoly c + P • (shiftQPoly c - c) by rw [sub_smul, smul_sub]; abel]
      have hmul := qPolyDegLe_smul hPdeg (show qPolyDegLe (shiftQPoly c - c) j by
        rw [show shiftQPoly c - c = -(c - shiftQPoly c) by abel]
        exact qPolyDegLe_neg (qPolyDegLe_sub_shiftQPoly (hC (j + 1))))
      rw [show (k - 1) + 1 + j = k - 1 + (j + 1) by omega] at hmul
      exact qPolyDegLe_add (qPolyDegLe_smul hdiffP (isDegreeFiltered_shiftQSeries hC (j + 1))) hmul
  rw [show shiftQSeries (PowerSeries.X ^ k * polySmulQSeries P C) -
      PowerSeries.X ^ k * polySmulQSeries P C = PowerSeries.X ^ k * D by
    rw [map_mul, map_pow, show shiftQSeries PowerSeries.X = PowerSeries.X from
      PowerSeries.map_X shiftQPoly, shiftQSeries_polySmulQSeries, ← mul_sub]]
  exact ⟨(fun r hr ↦ by
      rw [PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le.mpr hr)]),
    (fun r hr ↦ by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot]
      have hdeg := hD (r - k); rwa [show k - 1 + (r - k) = r - 1 by omega] at hdeg)⟩

theorem isDegreeFiltered_formalExp {F : QSeries} (hF : IsDegreeFiltered F) :
    IsDegreeFiltered (formalExp F) := fun r ↦ by
  rw [coeff_formalExp]
  exact qPolyDegLe_finset_sum _ _ r fun n _ ↦ qPolyDegLe_rat_smul _ (isDegreeFiltered_pow hF n r)

theorem isDegreeFiltered_formalLogOneAdd {U : QSeries} (hU : IsDegreeFiltered U) :
    IsDegreeFiltered (formalLogOneAdd U) := fun r ↦ by
  rw [coeff_formalLogOneAdd]
  exact qPolyDegLe_finset_sum _ _ r fun n _ ↦ qPolyDegLe_rat_smul _ (isDegreeFiltered_pow hU n r)

/-- Closure of `IsDegreeFiltered` under the formal Baker--Campbell--Hausdorff series. -/
theorem isDegreeFiltered_formalBch_of_isDegreeFiltered {F G : QSeries}
    (hF : IsDegreeFiltered F) (hG : IsDegreeFiltered G) : IsDegreeFiltered (formalBch F G) :=
  isDegreeFiltered_formalLogOneAdd (isDegreeFiltered_sub
    (isDegreeFiltered_mul (isDegreeFiltered_formalExp hF) (isDegreeFiltered_formalExp hG))
    isDegreeFiltered_one)

private lemma hasDegreeSaving_pow_sub_pow {X Δ : QSeries} {m : ℕ} (hm : 1 ≤ m)
    (hX : IsDegreeFiltered X) (hΔ : HasDegreeSaving m Δ) :
    ∀ n : ℕ, HasDegreeSaving m ((X + Δ) ^ n - X ^ n)
  | 0 => by simpa using hasDegreeSaving_zero m
  | n + 1 => by
    rw [show (X + Δ) ^ (n + 1) - X ^ (n + 1) = ((X + Δ) ^ n - X ^ n) * (X + Δ) + X ^ n * Δ by
      rw [pow_succ, pow_succ, sub_mul, mul_add, mul_add]; abel]
    exact hasDegreeSaving_add
      (hasDegreeSaving_mul_isDegreeFiltered_right hm (hasDegreeSaving_pow_sub_pow hm hX hΔ n)
        (isDegreeFiltered_add hX (isDegreeFiltered_of_hasDegreeSaving hΔ)))
      (hasDegreeSaving_mul_isDegreeFiltered_left hm (isDegreeFiltered_pow hX n) hΔ)

private lemma hasDegreeSaving_pow_of_ge_one {U : QSeries} {m : ℕ} (hm : 1 ≤ m)
    (hU : HasDegreeSaving m U) : ∀ n : ℕ, 1 ≤ n → HasDegreeSaving m (U ^ n)
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simpa using hU
  | n + 2, _ => by
    rw [pow_succ]; exact hasDegreeSaving_mul_isDegreeFiltered_left hm
      (isDegreeFiltered_pow (isDegreeFiltered_of_hasDegreeSaving hU) (n + 1)) hU

/-- If `X` is degree-filtered with zero constant coefficient and `HasDegreeSaving m Δ` (`m ≥ 1`),
then `formalBch (-X) (X + Δ)` also satisfies `HasDegreeSaving m`. -/
theorem hasDegreeSaving_formalBch_neg_add {X Δ : QSeries} {m : ℕ} (hm : 1 ≤ m)
    (hX : IsDegreeFiltered X) (hX0 : PowerSeries.constantCoeff X = 0)
    (hΔ : HasDegreeSaving m Δ) : HasDegreeSaving m (formalBch (-X) (X + Δ)) := by
  have hexp_diff : HasDegreeSaving m (formalExp (X + Δ) - formalExp X) := ⟨fun r hr ↦ by
    rw [map_sub, coeff_formalExp, coeff_formalExp, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [← smul_sub, ← map_sub, (hasDegreeSaving_pow_sub_pow hm hX hΔ n).1 r hr, smul_zero],
    fun r hr ↦ by
    rw [map_sub, coeff_formalExp, coeff_formalExp, ← Finset.sum_sub_distrib]
    refine qPolyDegLe_finset_sum _ _ (r - 1) fun n _ ↦ ?_
    rw [← smul_sub, ← map_sub]
    exact qPolyDegLe_rat_smul _ ((hasDegreeSaving_pow_sub_pow hm hX hΔ n).2 r hr)⟩
  set U : QSeries := formalExp (-X) * formalExp (X + Δ) - 1
  have hU : HasDegreeSaving m U := by
    rw [show U = formalExp (-X) * (formalExp (X + Δ) - formalExp X) by
      dsimp only [U]; rw [mul_sub, formalExp_neg_mul_formalExp hX0]]
    exact hasDegreeSaving_mul_isDegreeFiltered_left hm
      (isDegreeFiltered_formalExp (isDegreeFiltered_neg hX)) hexp_diff
  rw [formalBch_def]; refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [coeff_formalLogOneAdd]; exact Finset.sum_eq_zero fun n _ ↦ by
      rcases n with _ | n; · simp
      · rw [(hasDegreeSaving_pow_of_ge_one hm hU (n + 1) (by omega)).1 r hr, smul_zero]
  · rw [coeff_formalLogOneAdd]; refine qPolyDegLe_finset_sum _ _ (r - 1) fun n _ ↦ ?_
    rcases n with _ | n; · simp [qPolyDegLe_zero]
    · exact qPolyDegLe_rat_smul _ ((hasDegreeSaving_pow_of_ge_one hm hU (n + 1) (by omega)).2 r hr)

/-- Degree-filtration and $O(h^{3m})$ vanishing of the nonlinear SLERP--BCH remainder on
diagonal perturbations `Y = X + Δ` with `HasDegreeSaving m Δ` (`m ≥ 1`). -/
theorem hasDegreeSaving_formalBchSlerpRem_diag {lam : Polynomial ℝ} (hlam : lam.natDegree ≤ 1)
    {X Δ : QSeries} {m : ℕ} (hm : 1 ≤ m) (hX : IsDegreeFiltered X)
    (hX0 : ∀ r < m, PowerSeries.coeff r X = 0) (hΔ : HasDegreeSaving m Δ) :
    IsDegreeFiltered (formalBchSlerpRem lam X (X + Δ)) ∧
      ∀ r < 3 * m, PowerSeries.coeff r (formalBchSlerpRem lam X (X + Δ)) = 0 := by
  have hX_const : PowerSeries.constantCoeff X = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hX0 0 (by omega)
  have hW := hasDegreeSaving_polySmul_of_deg_le_one hlam hm
    (hasDegreeSaving_formalBch_neg_add hm hX hX_const hΔ)
  have hW_rem := hasDegreeSaving_polySmul_of_deg_le_one hlam hm hΔ
  refine ⟨?_, fun r hr ↦ coeff_formalBchSlerpRem_eq_zero_of_lt lam hX0
    (fun j hj ↦ by rw [map_add, hX0 j hj, hΔ.1 j hj, add_zero]) hr⟩
  rw [formalBchSlerpRem_def, show polySmulQSeries (1 - lam) X + polySmulQSeries lam (X + Δ) =
      X + polySmulQSeries lam Δ from (by
        apply PowerSeries.ext; intro r
        simp only [map_add, coeff_polySmulQSeries, sub_smul, one_smul, smul_add]; abel)]
  exact isDegreeFiltered_sub
    (by rw [formalBchSlerp_def]; exact isDegreeFiltered_formalBch_of_isDegreeFiltered hX hW.1)
    (isDegreeFiltered_add hX hW_rem.1)

/-- Order-$3k$ vanishing of the nonlinear SLERP--BCH remainder on adjacent divided-error inputs. -/
theorem coeff_formalBchSlerpRem_sider_eq_zero_of_lt (k : ℕ) (C : QSeries) {r : ℕ} (hr : r < 3 * k) :
    PowerSeries.coeff r
        (formalBchSlerpRem (Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X)
          (PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C)
          (shiftQSeries (PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C))) = 0 := by
  set X : QSeries := PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C
  have hX_lt : ∀ j < k, PowerSeries.coeff j X = 0 := fun j hj ↦ by
    dsimp only [X]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le.mpr hj)]
  exact coeff_formalBchSlerpRem_eq_zero_of_lt _ hX_lt
    (fun j hj ↦ by rw [coeff_shiftQSeries, hX_lt j hj, map_zero]) hr

/-- **Lemma `\label{lem:filtered_bch_closure}` (formal)**: for `k ≥ 3` and degree-filtered `C`,
the nonlinear SLERP--BCH remainder $R_{\xi/k}(X, Y)$ on adjacent divided-error inputs
$X = h^k \Pi_{k-1}(\xi) C(\xi, h)$ and $Y = X(\xi - 1, h)$ has the filtered divided-error form
$h^{k+1} \Pi_k(\xi) \mathcal{R}_k(\xi, h)$. -/
theorem hasFilteredDividedErrorForm_formalBchSlerpRem {k : ℕ} (hk : 3 ≤ k) {C : QSeries}
    (hC : IsDegreeFiltered C) :
    HasFilteredDividedErrorForm k
      (formalBchSlerpRem (Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X)
        (PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C)
        (shiftQSeries (PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C))) := by
  set X : QSeries := PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C
  set Y : QSeries := shiftQSeries X
  set lam : Polynomial ℝ := Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X
  have hk1 : 1 ≤ k := by omega
  have hX_filt : IsDegreeFiltered X :=
    isDegreeFiltered_X_pow_mul_polySmul (by rw [nodalPoly_natDegree]; omega) hC
  have hX_lt : ∀ j < k, PowerSeries.coeff j X = 0 := fun j hj ↦ by
    dsimp only [X]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le.mpr hj)]
  have hrem_filt : IsDegreeFiltered (formalBchSlerpRem lam X Y) := by
    have h := (hasDegreeSaving_formalBchSlerpRem_diag
      ((Polynomial.natDegree_mul_le (p := Polynomial.C ((k : ℝ)⁻¹)) (q := Polynomial.X)).trans (by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X])) hk1 hX_filt hX_lt
      (hasDegreeSaving_shift_diff hk1 hC)).1
    rwa [add_sub_cancel] at h
  have hX_const : PowerSeries.constantCoeff X = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hX_lt 0 (by omega)
  refine hasFilteredDividedErrorForm_of_isDegreeFiltered_of_eval_zero hrem_filt fun m hm ↦ ?_
  rw [evalQSeries_formalBchSlerpRem]
  have hevX0 : PowerSeries.constantCoeff (evalQSeries (m : ℝ) X) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalQSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hX_const, map_zero]
  have hevY0 : PowerSeries.constantCoeff (evalQSeries (m : ℝ) Y) = 0 := by
    dsimp only [Y]; rw [evalQSeries_shiftQSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_evalQSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, hX_const, map_zero]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero] at hevX0 ⊢
    rw [show lam.eval (0 : ℝ) = 0 by simp [lam], formalBchSlerpScalar_zero_lam hevX0]; simp
  · rcases eq_or_ne m k with rfl | hmk
    · rw [show lam.eval (m : ℝ) = 1 by
          simp [lam, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm0 : (m : ℝ) ≠ 0)],
        formalBchSlerpScalar_one_lam hevX0 hevY0]; simp
    · have hevX_zero : evalQSeries (m : ℝ) X = 0 := by
        dsimp only [X]; rw [map_mul, evalQSeries_polySmulQSeries,
          nodalPoly_eval_nat_eq_zero (by omega : m ≤ k - 1), zero_smul, mul_zero]
      have hevY_zero : evalQSeries (m : ℝ) Y = 0 := by
        dsimp only [Y, X]; rw [evalQSeries_shiftQSeries, map_mul, evalQSeries_polySmulQSeries,
          show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one],
          nodalPoly_eval_nat_eq_zero (by omega : m - 1 ≤ k - 1), zero_smul, mul_zero]
      rw [hevX_zero, hevY_zero, formalBchSlerpScalar_self (by simp)]; simp

end FormalDegreeSaving

/-! ### 2. Formal Neville Cancellation and Order Raising -/

section FormalOrderRaising

/-- **Equation `\label{eq:finite_difference_factor}` (formal)**: Neville-type affine cancellation
combining adjacent level-`(k - 1)` divided errors into the level-`k` nodal product $\Pi_k(\xi)$
times the divided finite difference $(C(\xi, h) - C(\xi - 1, h)) / h$. -/
theorem affine_sider_step_eq_neville {k : ℕ} (hk : 1 ≤ k) {C : QSeries}
    (hC : IsDegreeFiltered C) :
    polySmulQSeries (1 - Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X)
        (PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C) +
      polySmulQSeries (Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X)
        (shiftQSeries (PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C)) =
      PowerSeries.X ^ (k + 1) * polySmulQSeries (nodalPoly k)
        (polySmulQSeries (-Polynomial.C ((k : ℝ)⁻¹)) (shiftDiffDivX C)) := by
  set lam : Polynomial ℝ := Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X
  rw [polySmulQSeries_C_mul_X_pow, ← polySmulQSeries_mul_assoc, nodalPoly_neville_left hk,
    map_mul, map_pow, show shiftQSeries PowerSeries.X = PowerSeries.X from
      PowerSeries.map_X shiftQPoly, shiftQSeries_polySmulQSeries,
    polySmulQSeries_C_mul_X_pow, ← polySmulQSeries_mul_assoc, shiftPoly_def,
    nodalPoly_neville_right hk, ← mul_add,
    show polySmulQSeries (-Polynomial.C ((k : ℝ)⁻¹) * nodalPoly k) C +
        polySmulQSeries (Polynomial.C ((k : ℝ)⁻¹) * nodalPoly k) (shiftQSeries C) =
        polySmulQSeries (nodalPoly k)
          (polySmulQSeries (-Polynomial.C ((k : ℝ)⁻¹)) (C - shiftQSeries C)) from (by
      apply PowerSeries.ext; intro r
      simp only [map_add, map_sub, coeff_polySmulQSeries, ← mul_smul, smul_sub]
      rw [show -Polynomial.C ((k : ℝ)⁻¹) * nodalPoly k =
          nodalPoly k * (-Polynomial.C ((k : ℝ)⁻¹)) by ring,
        show Polynomial.C ((k : ℝ)⁻¹) * nodalPoly k =
          -(nodalPoly k * (-Polynomial.C ((k : ℝ)⁻¹))) by ring, neg_smul]; abel),
    ← X_mul_shiftDiffDivX hC,
    show PowerSeries.X * shiftDiffDivX C = PowerSeries.X ^ 1 * shiftDiffDivX C by simp,
    polySmulQSeries_C_mul_X_pow, polySmulQSeries_C_mul_X_pow, ← mul_assoc, ← pow_add]

/-- **Lemma `\label{lem:order_raising}` (formal)**: for `k ≥ 3`, applying the recursive SIDER
step $\mathcal{S}_{\xi/k}(E_{\mathrm{left}}, E_{\mathrm{right}})$ to two adjacent filtered
divided-error series of level `k - 1` produces a filtered divided-error series of level `k`. -/
theorem hasFilteredDividedErrorForm_sider_step {k : ℕ} (hk : 3 ≤ k) {C : QSeries}
    (hC : IsDegreeFiltered C) :
    HasFilteredDividedErrorForm k
      (formalBchSlerp (Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X)
        (PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C)
        (shiftQSeries (PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C))) := by
  set X : QSeries := PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C
  set Y : QSeries := shiftQSeries X
  set lam : Polynomial ℝ := Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X
  obtain ⟨R, hR_filt, hR_eq⟩ := hasFilteredDividedErrorForm_formalBchSlerpRem hk hC
  let Ctilde : QSeries := polySmulQSeries (-Polynomial.C ((k : ℝ)⁻¹)) (shiftDiffDivX C)
  have hCtilde_filt : IsDegreeFiltered Ctilde := by
    dsimp only [Ctilde]; rw [show -Polynomial.C ((k : ℝ)⁻¹) = Polynomial.C (-(k : ℝ)⁻¹) by simp]
    exact isDegreeFiltered_C_smul _ (isDegreeFiltered_shiftDiffDivX hC)
  refine ⟨Ctilde + R, isDegreeFiltered_add hCtilde_filt hR_filt, ?_⟩
  rw [show formalBchSlerp lam X Y = (polySmulQSeries (1 - lam) X + polySmulQSeries lam Y) +
        formalBchSlerpRem lam X Y by rw [formalBchSlerpRem_def, add_sub_cancel],
    affine_sider_step_eq_neville (by omega : 1 ≤ k) hC, hR_eq, polySmulQSeries_add, mul_add]

end FormalOrderRaising

end Papers.arxiv_2606_12833
