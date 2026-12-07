module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, Paweł Przybyłowicz,
   "Convergence and stability of randomized implicit two-stage Runge-Kutta schemes",
   arXiv:2404.19059, https://arxiv.org/abs/2404.19059v1, DOI:
   https://doi.org/10.1007/s10543-024-01050-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Papers.arxiv_2404_19059.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global ODE Well-Posedness and Regularity Bounds

Global existence and uniqueness, Grönwall a priori bounds, Lipschitz continuity, derivative
Hölder continuity, integral representation, and quadrature defect estimates for initial value
problems `(η, f) ∈ F^ϱ(a, b, d, K, L)`, all proved under standard Lean axioms.

## Main declarations

- `odeBound`, `odeDerivBound`, `odeDerivHolderConst`: explicit problem-independent constants
  depending only on `(a, b, K, L, ϱ)`.
- `norm_le_odeBound`, `norm_f_le_odeDerivBound`: Grönwall a priori bounds on `‖z t‖` and
  `‖f t (z t)‖`.
- `odeSolution_unique_on_Icc`, `exists_isODESolution`, `existsUnique_isODESolution`,
  `odeSolution`, `isODESolution_odeSolution`, `odeSolution_eq_of_isODESolution`: global existence
  and uniqueness of solutions to `IsODESolution a b d η f` on `[a, b]`.
- `integral_f_odeSolution`, `norm_odeSolution_sub_le`, `norm_f_odeSolution_sub_le`: integral
  representation, Lipschitz bound for `z`, and `ϱ`-Hölder bound for `t ↦ f t (z t)` from
  Bochacik–Przybyłowicz (`\cite{randEuler}`, Lemma 2(ii) / (43)).
- `norm_integral_sub_mul_deriv_le`, `norm_z_randGridPoint_sub_convex_le`: deterministic
  quadrature-defect bounds used in the `L^p`-error analysis of `(S1)` and `(S2)`.

## Source correspondence

- `main.tex` (`arXiv:2404.19059v1`):
  - Section 2.1 (`\label{itm:A0}`–`\label{itm:A4}`): class `F^ϱ(a, b, d, K, L)`.
  - Section 2.3: exact solution `z(η, f)`,
    `\cite{randEuler}` Lemma 2(ii) / (43) (`norm_f_odeSolution_sub_le`), and quadrature defect
    bounds in `eq:theorem-error-1` and `eq:bound_S2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2404_19059

section Constants

/-- Explicit Grönwall a priori bound `‖z t‖ ≤ odeBound a b K` on `[a, b]` for solutions of an IVP
in class `F^ϱ(a, b, d, K, L)`. -/
noncomputable def odeBound (a b K : ℝ) : ℝ :=
  gronwallBound K K K (b - a)

/-- Definitional unfolding of `odeBound`. -/
lemma odeBound_def (a b K : ℝ) : odeBound a b K = gronwallBound K K K (b - a) := by rfl

/-- Lower bound `K ≤ odeBound a b K` when `a ≤ b` and `0 ≤ K`. -/
lemma le_odeBound {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) : K ≤ odeBound a b K := by
  rw [odeBound_def]
  calc K = gronwallBound K K K 0 := (gronwallBound_x0 K K K).symm
    _ ≤ gronwallBound K K K (b - a) := gronwallBound_mono hK hK hK (sub_nonneg.mpr hab)

/-- Nonnegativity of `odeBound a b K` when `a ≤ b` and `0 ≤ K`. -/
lemma odeBound_nonneg {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) : 0 ≤ odeBound a b K :=
  hK.trans (le_odeBound hab hK)

/-- Positivity of `odeBound a b K` when `a ≤ b` and `0 < K`. -/
lemma odeBound_pos {a b K : ℝ} (hab : a ≤ b) (hK : 0 < K) : 0 < odeBound a b K :=
  hK.trans_le (le_odeBound hab hK.le)

/-- Explicit uniform derivative bound `‖f t (z t)‖ ≤ odeDerivBound a b K` on `[a, b]`. -/
noncomputable def odeDerivBound (a b K : ℝ) : ℝ := K * (1 + odeBound a b K)

/-- Definitional unfolding of `odeDerivBound`. -/
lemma odeDerivBound_def (a b K : ℝ) : odeDerivBound a b K = K * (1 + odeBound a b K) := by rfl

/-- Nonnegativity of `odeDerivBound a b K` when `a ≤ b` and `0 ≤ K`. -/
lemma odeDerivBound_nonneg {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) : 0 ≤ odeDerivBound a b K := by
  rw [odeDerivBound_def]; have := odeBound_nonneg hab hK; positivity

/-- Positivity of `odeDerivBound a b K` when `a ≤ b` and `0 < K`. -/
lemma odeDerivBound_pos {a b K : ℝ} (hab : a ≤ b) (hK : 0 < K) : 0 < odeDerivBound a b K := by
  rw [odeDerivBound_def]; have := odeBound_nonneg hab hK.le; positivity

/-- Explicit Hölder constant `L + L * odeDerivBound a b K * (b - a) ^ (1 - ϱ)` for the
derivative `t ↦ f t (z t)` along an IVP solution. -/
noncomputable def odeDerivHolderConst (a b K L ϱ : ℝ) : ℝ :=
  L + L * odeDerivBound a b K * (b - a) ^ (1 - ϱ)

/-- Definitional unfolding of `odeDerivHolderConst`. -/
lemma odeDerivHolderConst_def (a b K L ϱ : ℝ) :
    odeDerivHolderConst a b K L ϱ =
      L + L * odeDerivBound a b K * (b - a) ^ (1 - ϱ) := by rfl

/-- Nonnegativity of `odeDerivHolderConst a b K L ϱ` when `a ≤ b`, `0 ≤ K`, and `0 ≤ L`. -/
lemma odeDerivHolderConst_nonneg {a b K L : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ϱ : ℝ) : 0 ≤ odeDerivHolderConst a b K L ϱ := by
  rw [odeDerivHolderConst_def]
  have h1 := odeDerivBound_nonneg hab hK
  have h2 : 0 ≤ (b - a) ^ (1 - ϱ) := Real.rpow_nonneg (sub_nonneg.mpr hab) (1 - ϱ)
  positivity

/-- Positivity of `odeDerivHolderConst a b K L ϱ` when `a ≤ b`, `0 ≤ K`, and `0 < L`. -/
lemma odeDerivHolderConst_pos {a b K L : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hL : 0 < L)
    (ϱ : ℝ) : 0 < odeDerivHolderConst a b K L ϱ := by
  rw [odeDerivHolderConst_def]
  have h1 := odeDerivBound_nonneg hab hK
  have h2 : 0 ≤ (b - a) ^ (1 - ϱ) := Real.rpow_nonneg (sub_nonneg.mpr hab) (1 - ϱ)
  linarith [mul_nonneg (mul_nonneg hL.le h1) h2]

end Constants

section GronwallAndUniqueness

private lemma hasDerivWithinAt_Ici_of_Icc {a b : ℝ} {d : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ t ∈ Set.Icc a b, HasDerivWithinAt z (f t (z t)) (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt z (f t (z t)) (Set.Ici t) t := by
  have hIoo : HasDerivWithinAt z (f t (z t)) (Set.Ioo t b) t :=
    (hz t ⟨ht.1, ht.2.le⟩).mono fun _ hx ↦ ⟨ht.1.trans hx.1.le, hx.2.le⟩
  exact (hIoo.Ioi_of_Ioo ht.2).Ici_of_Ioi

/-- Grönwall a priori bound `‖z t‖ ≤ odeBound a b K` for any solution `z` of an IVP in
class `F^ϱ(a, b, d, K, L)`. -/
theorem norm_le_odeBound {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖z t‖ ≤ odeBound a b K := by
  rw [isODESolution_iff] at hz; rw [inClassF_iff] at hF
  have hK : 0 ≤ K := (norm_nonneg η).trans hF.1
  have hgronwall := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := z) (f' := fun s ↦ f s (z s)) (δ := K) (K := K) (ε := K) (a := a) (b := b)
    hz.2.1 (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hz.2.2 hs) (by simpa [hz.1] using hF.1)
    (fun s hs ↦ by linarith [hF.2.2.1 s (Set.Ico_subset_Icc_self hs) (z s)]) t ht
  refine hgronwall.trans ?_
  rw [odeBound_def]; exact gronwallBound_mono hK hK hK (by linarith [ht.2])

/-- Uniform bound `‖f t (z t)‖ ≤ odeDerivBound a b K` along any IVP solution in
class `F^ϱ(a, b, d, K, L)`. -/
theorem norm_f_le_odeDerivBound {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t (z t)‖ ≤ odeDerivBound a b K := by
  have hK : 0 ≤ K := (norm_nonneg η).trans (inClassF_iff _ _ _ _ _ _ _ _ |>.mp hF).1
  have hA2 := (inClassF_iff _ _ _ _ _ _ _ _ |>.mp hF).2.2.1 t ht (z t)
  have hz_le := norm_le_odeBound hF hz ht
  rw [odeDerivBound_def]
  exact hA2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hz_le 1) hK)

/-- Uniqueness on `[a, b]` of IVP solutions for `(η, f) ∈ F^ϱ(a, b, d, K, L)`. -/
theorem odeSolution_unique_on_Icc {a b : ℝ} {d : ℕ} {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz₁ : IsODESolution a b d η f z₁) (hz₂ : IsODESolution a b d η f z₂) :
    Set.EqOn z₁ z₂ (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · rw [isODESolution_iff] at hz₁ hz₂; rw [inClassF_iff] at hF
    let fTrunc (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
      f (Set.projIcc a b hab t) x
    have hv : ∀ t, LipschitzWith ⟨L, hL⟩ (fTrunc t) := fun t ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hF.2.2.2.2 _ (Set.projIcc a b hab t).2 x y
    have hderiv₁ : ∀ t ∈ Set.Ico a b,
        HasDerivWithinAt z₁ (fTrunc t (z₁ t)) (Set.Ici t) t := by
      intro t ht
      have hproj : (Set.projIcc a b hab t : ℝ) = t :=
        congrArg Subtype.val (Set.projIcc_of_mem hab (Set.Ico_subset_Icc_self ht))
      simpa [fTrunc, hproj] using hasDerivWithinAt_Ici_of_Icc hz₁.2.2 ht
    have hderiv₂ : ∀ t ∈ Set.Ico a b,
        HasDerivWithinAt z₂ (fTrunc t (z₂ t)) (Set.Ici t) t := by
      intro t ht
      have hproj : (Set.projIcc a b hab t : ℝ) = t :=
        congrArg Subtype.val (Set.projIcc_of_mem hab (Set.Ico_subset_Icc_self ht))
      simpa [fTrunc, hproj] using hasDerivWithinAt_Ici_of_Icc hz₂.2.2 ht
    exact ODE_solution_unique hv hz₁.2.1 hderiv₁ hz₂.2.1 hderiv₂ (by rw [hz₁.1, hz₂.1])
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le_of_gt (lt_of_not_ge hab))

end GronwallAndUniqueness

section GlobalExistence

private lemma inClassF_mono_right {a b b' : ℝ} (hb' : b' ≤ b) {d : ℕ} {K L ϱ : ℝ}
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) :
    InClassF a b' d K L ϱ η f := by
  rw [inClassF_iff] at hF ⊢
  have hsub : Set.Icc a b' ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hb'
  exact ⟨hF.1, hF.2.1.mono (Set.prod_mono_left hsub), fun t ht x ↦ hF.2.2.1 t (hsub ht) x,
    fun t ht s hs x ↦ hF.2.2.2.1 t (hsub ht) s (hsub hs) x,
    fun t ht x y ↦ hF.2.2.2.2 t (hsub ht) x y⟩

private lemma isODESolution_self (a : ℝ) {d : ℕ} (η : EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsODESolution a a d η f (fun _ ↦ η) := by
  refine (isODESolution_iff _ _ _ _ _ _).mpr ⟨rfl, continuousOn_const, fun t ht ↦ ?_⟩
  have hset : Set.Icc a a = {t} := by rw [le_antisymm ht.2 ht.1, Set.Icc_self]
  rw [hset, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  simp [Filter.EventuallyEq]

private lemma isODESolution_step {a b : ℝ} (hab : a ≤ b) {d : ℕ} {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {N : ℕ} (hN : 0 < N)
    (hstep : K * (1 + (odeBound a b K + 1)) * gridStep a b N ≤ 1)
    {k : ℕ} (hk : k + 1 ≤ N)
    {zPrev : ℝ → EuclideanSpace ℝ (Fin d)}
    (hzPrev : IsODESolution a (gridPoint a b N k) d η f zPrev) :
    ∃ zNext : ℝ → EuclideanSpace ℝ (Fin d),
      IsODESolution a (gridPoint a b N (k + 1)) d η f zNext := by
  set tk := gridPoint a b N k
  set tk1 := gridPoint a b N (k + 1)
  have ha_tk : a ≤ tk := (gridPoint_mem_Icc hab hN (Nat.le_of_succ_le hk)).1
  have htk_tk1 : tk ≤ tk1 := gridPoint_le_of_le hab (Nat.le_succ k)
  have htk1_b : tk1 ≤ b := (gridPoint_mem_Icc hab hN hk).2
  have htk_b : tk ≤ b := htk_tk1.trans htk1_b
  have hK : 0 ≤ K := (norm_nonneg η).trans (inClassF_iff _ _ _ _ _ _ _ _ |>.mp hF).1
  have hx₀_bound : ‖zPrev tk‖ ≤ odeBound a b K := by
    have hle := norm_le_odeBound (inClassF_mono_right htk_b hF) hzPrev (right_mem_Icc.mpr ha_tk)
    refine hle.trans ?_
    rw [odeBound_def, odeBound_def]; exact gronwallBound_mono hK hK hK (by linarith)
  set M : ℝ := K * (1 + (odeBound a b K + 1))
  have hM : 0 ≤ M := by have := odeBound_nonneg hab hK; positivity
  have hF' := (inClassF_iff _ _ _ _ _ _ _ _).mp hF
  have hPL : IsPicardLindelof f (tmin := tk) (tmax := tk1) ⟨tk, left_mem_Icc.mpr htk_tk1⟩
      (zPrev tk) 1 0 ⟨M, hM⟩ ⟨L, hL⟩ := by
    refine
      { lipschitzOnWith := fun s hs ↦ ?_
        continuousOn := fun x _ ↦ ?_
        norm_le := fun s hs x hx ↦ ?_
        mul_max_le := ?_ }
    · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact hF'.2.2.2.2 s ⟨ha_tk.trans hs.1, hs.2.trans htk1_b⟩ x y
    · exact hF'.2.1.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨⟨ha_tk.trans hs.1, hs.2.trans htk1_b⟩, trivial⟩
    · have hs' : s ∈ Set.Icc a b := ⟨ha_tk.trans hs.1, hs.2.trans htk1_b⟩
      have hx_norm : ‖x‖ ≤ odeBound a b K + 1 := by
        have h1 : ‖x - zPrev tk‖ ≤ 1 := mem_closedBall_iff_norm.mp hx
        calc ‖x‖ = ‖(x - zPrev tk) + zPrev tk‖ := by simp
          _ ≤ ‖x - zPrev tk‖ + ‖zPrev tk‖ := norm_add_le _ _
          _ ≤ 1 + odeBound a b K := add_le_add h1 hx₀_bound
          _ = odeBound a b K + 1 := add_comm _ _
      calc ‖f s x‖ ≤ K * (1 + ‖x‖) := hF'.2.2.1 s hs' x
        _ ≤ K * (1 + (odeBound a b K + 1)) := by gcongr
    · have hmax : max (tk1 - tk) (tk - tk) = gridStep a b N := by
        rw [sub_self, max_eq_left (sub_nonneg.mpr htk_tk1)]; simp [tk, tk1, gridPoint_succ]
      change M * max (tk1 - tk) (tk - tk) ≤ 1 - 0
      rw [sub_zero, hmax]; exact hstep
  obtain ⟨α, hα₀, hα_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hzPrev' := (isODESolution_iff _ _ _ _ _ _).mp hzPrev
  let zNext (s : ℝ) : EuclideanSpace ℝ (Fin d) := if s ≤ tk then zPrev s else α s
  have hzNext_left : ∀ s ∈ Set.Icc a tk, zNext s = zPrev s :=
    fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
  have hzNext_right : ∀ s ∈ Set.Icc tk tk1, zNext s = α s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simp [zNext, hα₀]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)
  refine ⟨zNext, (isODESolution_iff _ _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · simpa [zNext, ha_tk] using hzPrev'.1
  · rw [← Set.Icc_union_Icc_eq_Icc ha_tk htk_tk1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hzPrev'.2.1.congr hzNext_left
    · exact (HasDerivWithinAt.continuousOn hα_deriv).congr hzNext_right
  · intro s hs
    rcases lt_trichotomy s tk with hlt | heq | hgt
    · have hsub : Set.Icc a tk1 ∩ Set.Iio tk ⊆ Set.Icc a tk := fun _ hu ↦ ⟨hu.1.1, hu.2.le⟩
      have hderiv_sub : HasDerivWithinAt zPrev (f s (zPrev s)) (Set.Icc a tk1 ∩ Set.Iio tk) s :=
        (hzPrev'.2.2 s ⟨hs.1, hlt.le⟩).mono hsub
      have hcongr : HasDerivWithinAt zNext (f s (zPrev s)) (Set.Icc a tk1 ∩ Set.Iio tk) s :=
        hderiv_sub.congr (fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu.2.le h)
          (ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h)
      rw [hzNext_left s ⟨hs.1, hlt.le⟩]
      exact (hasDerivWithinAt_inter (Iio_mem_nhds hlt)).mp hcongr
    · rw [heq]
      have hLeft : HasDerivWithinAt zNext (f tk (zNext tk)) (Set.Icc a tk) tk := by
        have h := hzPrev'.2.2 tk (right_mem_Icc.mpr ha_tk)
        rw [← hzNext_left tk (right_mem_Icc.mpr ha_tk)] at h
        exact h.congr_of_mem hzNext_left (right_mem_Icc.mpr ha_tk)
      have hRight : HasDerivWithinAt zNext (f tk (zNext tk)) (Set.Icc tk tk1) tk := by
        have h := hα_deriv tk (left_mem_Icc.mpr htk_tk1)
        rw [← hzNext_right tk (left_mem_Icc.mpr htk_tk1)] at h
        exact h.congr_of_mem hzNext_right (left_mem_Icc.mpr htk_tk1)
      rw [← Set.Icc_union_Icc_eq_Icc ha_tk htk_tk1]
      exact hLeft.union hRight
    · have hsub : Set.Icc a tk1 ∩ Set.Ioi tk ⊆ Set.Icc tk tk1 := fun _ hu ↦ ⟨hu.2.le, hu.1.2⟩
      have hderiv_sub : HasDerivWithinAt α (f s (α s)) (Set.Icc a tk1 ∩ Set.Ioi tk) s :=
        (hα_deriv s ⟨hgt.le, hs.2⟩).mono hsub
      have hcongr : HasDerivWithinAt zNext (f s (α s)) (Set.Icc a tk1 ∩ Set.Ioi tk) s :=
        hderiv_sub.congr (fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hu.2))
          (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt))
      rw [hzNext_right s ⟨hgt.le, hs.2⟩]
      exact (hasDerivWithinAt_inter (Ioi_mem_nhds hgt)).mp hcongr

/-- Global existence of a solution `z` to the IVP `z'(t) = f(t, z(t))` on `[a, b]` with
`z(a) = η` whenever `(η, f) ∈ F^ϱ(a, b, d, K, L)`. -/
theorem exists_isODESolution {a b : ℝ} (hab : a ≤ b) {d : ℕ} {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) :
    ∃ z, IsODESolution a b d η f z := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact ⟨fun _ ↦ η, isODESolution_self a η f⟩
  · have hK : 0 ≤ K := (norm_nonneg η).trans (inClassF_iff _ _ _ _ _ _ _ _ |>.mp hF).1
    set M : ℝ := K * (1 + (odeBound a b K + 1))
    have hM : 0 ≤ M := by have := odeBound_nonneg hab hK; positivity
    set N : ℕ := ⌊M * (b - a)⌋₊ + 1
    have hN : 0 < N := Nat.succ_pos _
    have hstep : M * gridStep a b N ≤ 1 := by
      rw [gridStep_def, ← mul_div_assoc]
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg N)
      have hlt : M * (b - a) < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (M * (b - a))
      exact hlt.le
    have h_ind : ∀ k, k ≤ N → ∃ z, IsODESolution a (gridPoint a b N k) d η f z := by
      intro k
      induction k with
      | zero => intro _; rw [gridPoint_zero]; exact ⟨fun _ ↦ η, isODESolution_self a η f⟩
      | succ k ih =>
        intro hk
        obtain ⟨zPrev, hzPrev⟩ := ih (Nat.le_of_succ_le hk)
        exact isODESolution_step hab hL hF hN hstep hk hzPrev
    obtain ⟨z, hz⟩ := h_ind N le_rfl
    rw [gridPoint_self a b hN] at hz
    exact ⟨z, hz⟩

/-- Global existence and uniqueness on `[a, b]` for `(η, f) ∈ F^ϱ(a, b, d, K, L)`. -/
theorem existsUnique_isODESolution {a b : ℝ} (hab : a ≤ b) {d : ℕ} {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin d), IsODESolution a b d η f z ∧
      ∀ z', IsODESolution a b d η f z' → Set.EqOn z' z (Set.Icc a b) := by
  obtain ⟨z, hz⟩ := exists_isODESolution hab hL hF
  exact ⟨z, hz, fun z' hz' ↦ odeSolution_unique_on_Icc hL hF hz' hz⟩

/-- Canonical global IVP solution on `[a, b]` for `(η, f) ∈ F^ϱ(a, b, d, K, L)`. -/
noncomputable def odeSolution {a b : ℝ} (hab : a ≤ b) {d : ℕ} {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) : ℝ → EuclideanSpace ℝ (Fin d) :=
  Classical.choose (exists_isODESolution hab hL hF)

/-- `odeSolution` satisfies `IsODESolution a b d η f`. -/
lemma isODESolution_odeSolution {a b : ℝ} (hab : a ≤ b) {d : ℕ} {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) :
    IsODESolution a b d η f (odeSolution hab hL hF) :=
  Classical.choose_spec (exists_isODESolution hab hL hF)

/-- Any IVP solution agrees with `odeSolution` on `[a, b]`. -/
lemma odeSolution_eq_of_isODESolution {a b : ℝ} (hab : a ≤ b) {d : ℕ} {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) :
    Set.EqOn z (odeSolution hab hL hF) (Set.Icc a b) :=
  odeSolution_unique_on_Icc hL hF hz (isODESolution_odeSolution hab hL hF)

end GlobalExistence

section IntegralAndHolderBounds

/-- Continuity of `t ↦ f t (z t)` on `[a, b]` for any IVP solution `z`. -/
lemma continuousOn_f_odeSolution {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) :
    ContinuousOn (fun t ↦ f t (z t)) (Set.Icc a b) := by
  rw [inClassF_iff] at hF
  rw [isODESolution_iff] at hz
  exact hF.2.1.comp (continuousOn_id.prodMk hz.2.1) fun t ht ↦ ⟨ht, trivial⟩

/-- Interval integrability of `u ↦ f u (z u)` on any subinterval of `[a, b]`. -/
lemma intervalIntegrable_f_odeSolution {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    IntervalIntegrable (fun u ↦ f u (z u)) volume s t :=
  ((continuousOn_f_odeSolution hF hz).mono (Set.uIcc_subset_Icc hs ht)).intervalIntegrable

private lemma integral_f_odeSolution_of_le {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hst : s ≤ t) :
    ∫ u in s..t, f u (z u) = z t - z s := by
  have hz' := (isODESolution_iff _ _ _ _ _ _).mp hz
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (hz'.2.1.mono (Set.Icc_subset_Icc hs.1 ht.2)) (fun u hu ↦ ?_)
    (intervalIntegrable_f_odeSolution hF hz hs ht)
  have huIcc : u ∈ Set.Icc a b := ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩
  exact (hz'.2.2 u huIcc).hasDerivAt (Icc_mem_nhds (hs.1.trans_lt hu.1) (hu.2.trans_le ht.2))

/-- Integral representation `∫ u in s..t, f u (z u) = z t - z s` for `s, t ∈ [a, b]`. -/
theorem integral_f_odeSolution {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ∫ u in s..t, f u (z u) = z t - z s := by
  rcases le_total s t with hst | hts
  · exact integral_f_odeSolution_of_le hF hz hs ht hst
  · rw [intervalIntegral.integral_symm, integral_f_odeSolution_of_le hF hz ht hs hts, neg_sub]

/-- Lipschitz bound `‖z t - z s‖ ≤ odeDerivBound a b K * |t - s|` for `s, t ∈ [a, b]`. -/
theorem norm_odeSolution_sub_le {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ‖z t - z s‖ ≤ odeDerivBound a b K * |t - s| := by
  rw [← integral_f_odeSolution hF hz hs ht]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
  have huIcc : u ∈ Set.Icc a b :=
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hs ht)) hu
  exact norm_f_le_odeDerivBound hF hz huIcc

/-- Derivative Hölder bound `‖f t (z t) - f s (z s)‖ ≤ odeDerivHolderConst a b K L ϱ * |t - s| ^ ϱ`
for exact IVP solutions `z` under `InClassF`. -/
theorem norm_f_odeSolution_sub_le {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ‖f t (z t) - f s (z s)‖ ≤ odeDerivHolderConst a b K L ϱ * |t - s| ^ ϱ := by
  by_cases hts : t = s
  · subst hts
    simp [Real.zero_rpow hϱ.1.ne']
  · have hF' := (inClassF_iff _ _ _ _ _ _ _ _).mp hF
    have hK : 0 ≤ K := (norm_nonneg η).trans hF'.1
    have hA3 : ‖f t (z t) - f s (z t)‖ ≤ L * |t - s| ^ ϱ := hF'.2.2.2.1 t ht s hs (z t)
    have hA4 : ‖f s (z t) - f s (z s)‖ ≤ L * ‖z t - z s‖ := hF'.2.2.2.2 s hs (z t) (z s)
    have hz_lip := norm_odeSolution_sub_le hF hz hs ht
    have hderiv_nn : 0 ≤ odeDerivBound a b K := odeDerivBound_nonneg (hs.1.trans hs.2) hK
    have habs_pos : 0 < |t - s| := abs_sub_pos.mpr hts
    have habs_le : |t - s| ≤ b - a :=
      abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    have hrpow_le : |t - s| ^ (1 - ϱ) ≤ (b - a) ^ (1 - ϱ) :=
      Real.rpow_le_rpow habs_pos.le habs_le (sub_nonneg.mpr hϱ.2)
    have hsplit : |t - s| = |t - s| ^ (1 - ϱ) * |t - s| ^ ϱ := by
      rw [← Real.rpow_add habs_pos, sub_add_cancel, Real.rpow_one]
    calc ‖f t (z t) - f s (z s)‖
        ≤ ‖f t (z t) - f s (z t)‖ + ‖f s (z t) - f s (z s)‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ L * |t - s| ^ ϱ + L * (odeDerivBound a b K * |t - s|) := by
          gcongr; exact hA4.trans (mul_le_mul_of_nonneg_left hz_lip hL)
      _ = L * |t - s| ^ ϱ + L * odeDerivBound a b K * |t - s| ^ (1 - ϱ) * |t - s| ^ ϱ := by
          nth_rw 2 [hsplit]; ring
      _ ≤ L * |t - s| ^ ϱ + L * odeDerivBound a b K * (b - a) ^ (1 - ϱ) * |t - s| ^ ϱ := by
          gcongr
      _ = odeDerivHolderConst a b K L ϱ * |t - s| ^ ϱ := by rw [odeDerivHolderConst_def]; ring

end IntegralAndHolderBounds

section QuadratureDefects

private lemma integral_rpow_sub_left_exact {t₀ θ ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∫ s in t₀..θ, (θ - s) ^ ϱ = (θ - t₀) ^ (ϱ + 1) / (ϱ + 1) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ ϱ) θ (a := t₀) (b := θ)
  rw [sub_self] at hsub
  rw [hsub, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]

private lemma integral_rpow_sub_right_exact {θ t₁ ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∫ s in θ..t₁, (s - θ) ^ ϱ = (t₁ - θ) ^ (ϱ + 1) / (ϱ + 1) := by
  have hsub := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ ϱ) θ (a := θ) (b := t₁)
  rw [sub_self] at hsub
  rw [hsub, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]

private lemma norm_integral_f_sub_left_le {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {t₀ θ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc a b) (ht₀θ : t₀ ≤ θ) :
    ‖∫ s in t₀..θ, (f s (z s) - f θ (z θ))‖ ≤
      (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) * (θ - t₀) ^ (ϱ + 1) := by
  set C := odeDerivHolderConst a b K L ϱ
  have hint_lhs : IntervalIntegrable (fun s ↦ ‖f s (z s) - f θ (z θ)‖) volume t₀ θ :=
    ((((continuousOn_f_odeSolution hF hz).mono
      (Set.Icc_subset_Icc ht₀.1 hθ.2)).sub continuousOn_const).norm).intervalIntegrable_of_Icc ht₀θ
  have hint_rhs : IntervalIntegrable (fun s ↦ C * (θ - s) ^ ϱ) volume t₀ θ :=
    (continuousOn_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr hϱ.1.le).continuousOn).intervalIntegrable_of_Icc ht₀θ
  calc ‖∫ s in t₀..θ, (f s (z s) - f θ (z θ))‖
      ≤ ∫ s in t₀..θ, ‖f s (z s) - f θ (z θ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht₀θ
    _ ≤ ∫ s in t₀..θ, C * (θ - s) ^ ϱ := by
        refine intervalIntegral.integral_mono_on ht₀θ hint_lhs hint_rhs fun s hs ↦ ?_
        have hsIcc : s ∈ Set.Icc a b := ⟨ht₀.1.trans hs.1, hs.2.trans hθ.2⟩
        have hbound := norm_f_odeSolution_sub_le hL hϱ hF hz hθ hsIcc
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hbound
    _ = C * ∫ s in t₀..θ, (θ - s) ^ ϱ := intervalIntegral.integral_const_mul _ _
    _ = (C / (ϱ + 1)) * (θ - t₀) ^ (ϱ + 1) := by rw [integral_rpow_sub_left_exact hϱ.1]; ring

private lemma norm_integral_f_sub_right_le {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {θ t₁ : ℝ}
    (hθ : θ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) (hθt₁ : θ ≤ t₁) :
    ‖∫ s in θ..t₁, (f s (z s) - f θ (z θ))‖ ≤
      (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) * (t₁ - θ) ^ (ϱ + 1) := by
  set C := odeDerivHolderConst a b K L ϱ
  have hint_lhs : IntervalIntegrable (fun s ↦ ‖f s (z s) - f θ (z θ)‖) volume θ t₁ :=
    ((((continuousOn_f_odeSolution hF hz).mono
      (Set.Icc_subset_Icc hθ.1 ht₁.2)).sub continuousOn_const).norm).intervalIntegrable_of_Icc hθt₁
  have hint_rhs : IntervalIntegrable (fun s ↦ C * (s - θ) ^ ϱ) volume θ t₁ :=
    (continuousOn_const.mul ((continuous_id.sub continuous_const).rpow_const
      fun _ ↦ Or.inr hϱ.1.le).continuousOn).intervalIntegrable_of_Icc hθt₁
  calc ‖∫ s in θ..t₁, (f s (z s) - f θ (z θ))‖
      ≤ ∫ s in θ..t₁, ‖f s (z s) - f θ (z θ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hθt₁
    _ ≤ ∫ s in θ..t₁, C * (s - θ) ^ ϱ := by
        refine intervalIntegral.integral_mono_on hθt₁ hint_lhs hint_rhs fun s hs ↦ ?_
        have hsIcc : s ∈ Set.Icc a b := ⟨hθ.1.trans hs.1, hs.2.trans ht₁.2⟩
        have hbound := norm_f_odeSolution_sub_le hL hϱ hF hz hθ hsIcc
        rwa [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hbound
    _ = C * ∫ s in θ..t₁, (s - θ) ^ ϱ := intervalIntegral.integral_const_mul _ _
    _ = (C / (ϱ + 1)) * (t₁ - θ) ^ (ϱ + 1) := by rw [integral_rpow_sub_right_exact hϱ.1]; ring

/-- Left quadrature-defect estimate for `(S1)`:
`‖∫ s in t₀..θ, (f s (z s) - f θ (z θ))‖ ≤ (C / (ϱ + 1)) * (t₁ - t₀) ^ (ϱ + 1)`. -/
theorem norm_integral_sub_mul_deriv_le {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {t₀ θ t₁ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc a b) (ht₀θ : t₀ ≤ θ) (hθt₁ : θ ≤ t₁) :
    ‖∫ s in t₀..θ, (f s (z s) - f θ (z θ))‖ ≤
      (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) * (t₁ - t₀) ^ (ϱ + 1) := by
  have hK : 0 ≤ K := (norm_nonneg η).trans (inClassF_iff _ _ _ _ _ _ _ _ |>.mp hF).1
  have hC : 0 ≤ odeDerivHolderConst a b K L ϱ :=
    odeDerivHolderConst_nonneg (ht₀.1.trans ht₀.2) hK hL ϱ
  have h_pos : 0 ≤ ϱ + 1 := by linarith [hϱ.1]
  refine (norm_integral_f_sub_left_le hL hϱ hF hz ht₀ hθ ht₀θ).trans ?_; gcongr

/-- Equivalent algebraic form of `norm_integral_sub_mul_deriv_le` on `[t₀, θ]`. -/
theorem norm_z_sub_sub_smul_deriv_le {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {t₀ θ t₁ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc a b) (ht₀θ : t₀ ≤ θ) (hθt₁ : θ ≤ t₁) :
    ‖z θ - z t₀ - (θ - t₀) • f θ (z θ)‖ ≤
      (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) * (t₁ - t₀) ^ (ϱ + 1) := by
  have heq : z θ - z t₀ - (θ - t₀) • f θ (z θ) = ∫ s in t₀..θ, (f s (z s) - f θ (z θ)) := by
    rw [← integral_f_odeSolution hF hz ht₀ hθ, ← intervalIntegral.integral_const (f θ (z θ)),
      ← intervalIntegral.integral_sub (intervalIntegrable_f_odeSolution hF hz ht₀ hθ)
        intervalIntegrable_const]
  rw [heq]
  exact norm_integral_sub_mul_deriv_le hL hϱ hF hz ht₀ hθ ht₀θ hθt₁

/-- Convex-combination quadrature-defect estimate for `(S2)`:
`‖z θ - ((1 - τ) • z t₀ + τ • z t₁)‖ ≤ (C / (ϱ + 1)) * (t₁ - t₀) ^ (ϱ + 1)`. -/
theorem norm_z_randGridPoint_sub_convex_le {a b : ℝ} {d : ℕ} {K L ϱ : ℝ}
    (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {t₀ θ t₁ τ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) (ht₀₁ : t₀ ≤ t₁)
    (hτ : τ ∈ Set.Icc 0 1) (hθ : θ = t₀ + τ * (t₁ - t₀)) :
    ‖z θ - ((1 - τ) • z t₀ + τ • z t₁)‖ ≤
      (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) * (t₁ - t₀) ^ (ϱ + 1) := by
  have ht₀θ : t₀ ≤ θ := by rw [hθ]; linarith [mul_nonneg hτ.1 (sub_nonneg.mpr ht₀₁)]
  have hθt₁ : θ ≤ t₁ := by rw [hθ]; linarith [mul_le_of_le_one_left (sub_nonneg.mpr ht₀₁) hτ.2]
  have hθIcc : θ ∈ Set.Icc a b := ⟨ht₀.1.trans ht₀θ, hθt₁.trans ht₁.2⟩
  have hL_int : (∫ s in t₀..θ, (f s (z s) - f θ (z θ))) =
      z θ - z t₀ - (τ * (t₁ - t₀)) • f θ (z θ) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_f_odeSolution hF hz ht₀ hθIcc)
      intervalIntegrable_const, intervalIntegral.integral_const,
      integral_f_odeSolution hF hz ht₀ hθIcc, show θ - t₀ = τ * (t₁ - t₀) by rw [hθ]; ring]
  have hR_int : (∫ s in θ..t₁, (f s (z s) - f θ (z θ))) =
      z t₁ - z θ - ((1 - τ) * (t₁ - t₀)) • f θ (z θ) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_f_odeSolution hF hz hθIcc ht₁)
      intervalIntegrable_const, intervalIntegral.integral_const,
      integral_f_odeSolution hF hz hθIcc ht₁, show t₁ - θ = (1 - τ) * (t₁ - t₀) by rw [hθ]; ring]
  have hid : z θ - ((1 - τ) • z t₀ + τ • z t₁) =
      (1 - τ) • (∫ s in t₀..θ, (f s (z s) - f θ (z θ))) -
        τ • (∫ s in θ..t₁, (f s (z s) - f θ (z θ))) := by
    rw [hL_int, hR_int]
    have hsmul : (1 - τ) • (τ * (t₁ - t₀)) • f θ (z θ) =
        τ • ((1 - τ) * (t₁ - t₀)) • f θ (z θ) := by simp only [smul_smul]; congr 1; ring
    have hcomb : (1 - τ) • z θ + τ • z θ = z θ := by rw [← add_smul, sub_add_cancel, one_smul]
    calc z θ - ((1 - τ) • z t₀ + τ • z t₁)
        = ((1 - τ) • z θ + τ • z θ) - ((1 - τ) • z t₀ + τ • z t₁) := by rw [hcomb]
      _ = (1 - τ) • (z θ - z t₀) - τ • (z t₁ - z θ) := by simp only [smul_sub]; abel
      _ = ((1 - τ) • (z θ - z t₀) - (1 - τ) • (τ * (t₁ - t₀)) • f θ (z θ)) -
            (τ • (z t₁ - z θ) - τ • ((1 - τ) * (t₁ - t₀)) • f θ (z θ)) := by
          rw [sub_sub_sub_comm, hsmul, sub_self, sub_zero]
      _ = (1 - τ) • (z θ - z t₀ - (τ * (t₁ - t₀)) • f θ (z θ)) -
            τ • (z t₁ - z θ - ((1 - τ) * (t₁ - t₀)) • f θ (z θ)) := by simp only [smul_sub]
  set C := odeDerivHolderConst a b K L ϱ
  have hK : 0 ≤ K := (norm_nonneg η).trans (inClassF_iff _ _ _ _ _ _ _ _ |>.mp hF).1
  have hC : 0 ≤ C := odeDerivHolderConst_nonneg (ht₀.1.trans ht₀.2) hK hL ϱ
  have h_pos : 0 ≤ ϱ + 1 := by linarith [hϱ.1]
  have hleft := norm_integral_sub_mul_deriv_le hL hϱ hF hz ht₀ hθIcc ht₀θ hθt₁
  have hright : ‖∫ s in θ..t₁, (f s (z s) - f θ (z θ))‖ ≤
      (C / (ϱ + 1)) * (t₁ - t₀) ^ (ϱ + 1) := by
    refine (norm_integral_f_sub_right_le hL hϱ hF hz hθIcc ht₁ hθt₁).trans ?_; gcongr
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  rw [hid]
  calc ‖(1 - τ) • (∫ s in t₀..θ, (f s (z s) - f θ (z θ))) -
          τ • (∫ s in θ..t₁, (f s (z s) - f θ (z θ)))‖
      ≤ ‖(1 - τ) • (∫ s in t₀..θ, (f s (z s) - f θ (z θ)))‖ +
          ‖τ • (∫ s in θ..t₁, (f s (z s) - f θ (z θ)))‖ := norm_sub_le _ _
    _ = (1 - τ) * ‖∫ s in t₀..θ, (f s (z s) - f θ (z θ))‖ +
          τ * ‖∫ s in θ..t₁, (f s (z s) - f θ (z θ))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1τ, Real.norm_of_nonneg hτ.1]
    _ ≤ (1 - τ) * ((C / (ϱ + 1)) * (t₁ - t₀) ^ (ϱ + 1)) +
          τ * ((C / (ϱ + 1)) * (t₁ - t₀) ^ (ϱ + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hleft h1τ) (mul_le_mul_of_nonneg_left hright hτ.1)
    _ = (C / (ϱ + 1)) * (t₁ - t₀) ^ (ϱ + 1) := by ring

end QuadratureDefects

end Papers.arxiv_2404_19059
