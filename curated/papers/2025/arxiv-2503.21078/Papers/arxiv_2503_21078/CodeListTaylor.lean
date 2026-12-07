module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.TaylorRecurrence
public import Papers.arxiv_2503_21078.CodeListDAE
public import Papers.arxiv_2503_21078.SubODEInsertion

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Standard Solution Scheme and Taylor Recurrence Equivalence for Sub-ODE Code-Lists

Formalization of Section 4.2 (`TaylorSeries.tex` lines 1520–1574, Algorithms 4.1 & 4.2) of
Nedialkov and Pryce (`arXiv:2503.21078v1`): proves that stage `k = -1` and stages `k ≥ 0` of the
Standard Solution Scheme (`sssStageEquation`) for `codeListSubDAE C` with `(codeListOffsetsC C,
codeListOffsetsD)` coincide identically with order-`0` evaluation (`evalCodeList`) and higher-order
Taylor coefficient recurrences (`taylorCoeff`, `taylorDdotStep`), and connects `codeListSubDAE` to
the vector sub-ODE insertion operator `insertSubODEDAE` and `IsDefiniteSubODE`.

## Main declarations

* Stage `k = -1` initial-value & ordinary-row equations:
  `Papers.arxiv_2503_21078.sssStageEquation_neg_one_of_lt_or_mem`,
  `Papers.arxiv_2503_21078.sssStageEquation_neg_one_ordinary_iff`,
  `Papers.arxiv_2503_21078.codeListBaseDAE_subRow_zero_iff_taylorCoeff_zero`.
* Stage `k ≥ 0` Taylor-coefficient recurrences:
  `Papers.arxiv_2503_21078.sssStageEquation_nat_ode_iff`,
  `Papers.arxiv_2503_21078.sssStageEquation_nat_ordinary_iff`,
  `Papers.arxiv_2503_21078.sssStageEquation_nat_subRow_iff`,
  `Papers.arxiv_2503_21078.taylorCoeff_succ_of_isJetDAESolutionNear_codeListSubDAE`.
* Bridge to Section 2 (`IsDefiniteSubODE`) and Section 3.4 (`insertSubODEDAE`):
  `Papers.arxiv_2503_21078.codeListSubDAE_eq_insertSubODEDAE`,
  `Papers.arxiv_2503_21078.isDefiniteSubODE_blockOf_isJetDAESolutionNear_codeListSubDAE`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* Lines 1370–1422, 1520–1574 (Section 4.1–4.2, Algorithms 4.1 & 4.2):
  `sssStageEquation_neg_one_of_lt_or_mem`, `sssStageEquation_neg_one_ordinary_iff`,
  `codeListBaseDAE_subRow_zero_iff_taylorCoeff_zero`, `sssStageEquation_nat_ode_iff`,
  `sssStageEquation_nat_ordinary_iff`, `sssStageEquation_nat_subRow_iff`,
  `taylorCoeff_succ_of_isJetDAESolutionNear_codeListSubDAE`,
  `codeListSubDAE_eq_insertSubODEDAE`,
  `isDefiniteSubODE_blockOf_isJetDAESolutionNear_codeListSubDAE`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology ContDiff

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

section Helper
variable {𝕜 : Type*}
private lemma updateJet_ord_eq_of_ne {ι : Type*} [DecidableEq ι] (X : ι → ℕ → 𝕜) (k : ι)
    {d e : ℕ} (hd : d ≠ e) (w : 𝕜) (m : ι) : updateJet X k d w m e = X m e := by
  by_cases hm : m = k <;>
    [exact hm ▸ updateJet_ne_ord hd.symm X k w; exact updateJet_ne_var hm X d e w]
end Helper

/-! ### Stage `k = -1` and `k ≥ 0` SSS–Taylor recurrence equivalence -/

section SSSTaylorEquivalence

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n N : ℕ}

/-- Stage `k = -1`: `sssStageEquation` vanishes identically on every ODE and sub-ODE row (`c_i = 0`,
so `-1 + c_i = -1 < 0`), reflecting user-supplied state initial values and sub-ODE built-in initial
values. -/
@[simp] theorem sssStageEquation_neg_one_of_lt_or_mem (C : ODECodeList 𝕜 n N) {i : Fin N}
    (hi : i.1 < n ∨ i ∈ C.subRows) :
    sssStageEquation (codeListSubDAE C) (codeListOffsetsC C) (-1) i = fun _ _ ↦ 0 :=
  sssStageEquation_of_neg (by simp [hi])

/-- Stage `k = -1`: on an ordinary row `i` (`n ≤ i`, `i ∉ subRows`), solving
`sssStageEquation (codeListSubDAE C) (codeListOffsetsC C) (-1) i t₀ (jetProlong x t₀) = 0` is
equivalent to the order-`0` Taylor coefficient assignment `(x_i)_0 = φ_i(t₀, ((x_r)_0)_r)`. -/
theorem sssStageEquation_neg_one_ordinary_iff (C : ODECodeList 𝕜 n N) {i : Fin N}
    (hi : n ≤ i.1) (hsub : i ∉ C.subRows) (x : 𝕜 → Fin N → 𝕜) (t₀ : 𝕜) :
    sssStageEquation (codeListSubDAE C) (codeListOffsetsC C) (-1) i t₀ (jetProlong x t₀) = 0 ↔
      taylorCoeff 0 (fun t ↦ x t i) t₀ =
        C.phi i t₀ (fun r ↦ taylorCoeff 0 (fun t ↦ x t r) t₀) := by
  have hci : (0 : ℤ) ≤ -1 + codeListOffsetsC C i := by simp [not_lt.mpr hi, hsub]
  have hnat : (-1 + codeListOffsetsC C i).toNat = 0 := by simp [not_lt.mpr hi, hsub]
  rw [sssStageEquation_of_nonneg hci, hnat, Function.iterate_zero_apply,
    codeListSubDAE_of_ordinary C hi hsub, sub_eq_zero]
  simp only [jetProlong_zero, taylorCoeff_zero]

/-- Sub-ODE order-`0` built-in initial value (BIV) characterization from the base DAE `G = 0`:
for `j ∈ C.subRows`, `codeListBaseDAE C j t₀ (jetProlong x t₀) = 0` iff
`(x_j)_0 = baseG j ((x_{uIdx j})_0)`. -/
theorem codeListBaseDAE_subRow_zero_iff_taylorCoeff_zero {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) {j : Fin N} (hj : j ∈ C.subRows) (x : 𝕜 → Fin N → 𝕜) (t₀ : 𝕜) :
    codeListBaseDAE C j t₀ (jetProlong x t₀) = 0 ↔
      taylorCoeff 0 (fun t ↦ x t j) t₀ =
        C.baseG j (taylorCoeff 0 (fun t ↦ x t (C.uIdx j)) t₀) := by
  rw [codeListBaseDAE_of_subRow hC hj, sub_eq_zero]; simp only [jetProlong_zero, taylorCoeff_zero]

private lemma differentiableAt_updateJet_coord {ι : Type*} [DecidableEq ι]
    (X : ι → ℕ → 𝕜) (j a : ι) (k b : ℕ) :
    DifferentiableAt 𝕜 (fun w ↦ updateJet X j k w a b) (X j k) := by
  by_cases hja : a = j
  · subst hja; by_cases hkb : b = k
    · subst hkb; simpa only [updateJet_apply_self] using differentiableAt_fun_id
    · simpa only [updateJet_ne_ord hkb] using differentiableAt_const (X a b)
  · simpa only [updateJet_ne_var hja] using differentiableAt_const (X a b)

private lemma totalJetDeriv_coord_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r s : ι) (d e : ℕ) :
    totalJetDeriv (fun (_ : 𝕜) (X : ι → ℕ → 𝕜) ↦ X r d - X s e) =
      fun _ X ↦ X r (d + 1) - X s (e + 1) := by
  ext t X
  have hord : HasOrderBound (fun (_ : 𝕜) (Y : ι → ℕ → 𝕜) ↦ Y r d - Y s e) (max d e) := by
    rw [hasOrderBound_iff]; intro j k hk _ Y w
    rw [updateJet_ord_eq_of_ne Y j (by omega) w, updateJet_ord_eq_of_ne Y j (by omega) w]
  rw [totalJetDeriv_eq_sum_range hord, deriv_const, zero_add]
  have hp : ∀ j k, partialJet (fun (_ : 𝕜) (Y : ι → ℕ → 𝕜) ↦ Y r d - Y s e) j k t X =
      partialJet (fun _ Y ↦ Y r d) j k t X - partialJet (fun _ Y ↦ Y s e) j k t X :=
    fun j k ↦ partialJet_sub (differentiableAt_updateJet_coord X j r k d)
      (differentiableAt_updateJet_coord X j s k e)
  have hcoord : ∀ (a : ι) (b : ℕ), b ≤ max d e →
      (∑ j : ι, ∑ k ∈ Finset.range (max d e + 1),
        partialJet (fun _ Y ↦ Y a b) j k t X * X j (k + 1)) = X a (b + 1) := fun a b hle ↦ by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [partialJet_coord_self, one_mul]
      · intro k _ hkb; rw [partialJet_coord_of_ne (Or.inr hkb.symm), zero_mul]
      · exact fun hb_mem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hb_mem
    · exact fun j _ hja ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [partialJet_coord_of_ne (Or.inl hja.symm), zero_mul]
    · exact fun ha_mem ↦ absurd (Finset.mem_univ a) ha_mem
  simp_rw [hp, sub_mul, Finset.sum_sub_distrib]
  rw [hcoord r d (le_max_left d e), hcoord s e (le_max_right d e)]

private lemma iterate_totalJetDeriv_coord_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (r s : ι) (d e : ℕ) :
    (totalJetDeriv^[m] (fun (_ : 𝕜) (X : ι → ℕ → 𝕜) ↦ X r d - X s e)) =
      fun _ X ↦ X r (d + m) - X s (e + m) := by
  induction m generalizing d e with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, totalJetDeriv_coord_sub, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 m]

private lemma totalJetDeriv_eq_fderiv_of_nhds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} (hord : HasOrderBound g M)
    {G : 𝕜 × (ι → Fin (M + 1) → 𝕜) → 𝕜} {W : Set (𝕜 × (ι → Fin (M + 1) → 𝕜))} (hW : IsOpen W)
    (hgW : ∀ p ∈ W, ∀ X : ι → ℕ → 𝕜, (fun j (k : Fin (M + 1)) ↦ X j k.1) = p.2 → g p.1 X = G p)
    {s : 𝕜} {X : ι → ℕ → 𝕜} (hsW : (s, fun j (k : Fin (M + 1)) ↦ X j k.1) ∈ W)
    (hdiff : DifferentiableAt 𝕜 G (s, fun j (k : Fin (M + 1)) ↦ X j k.1)) :
    totalJetDeriv g s X = (fderiv 𝕜 G (s, fun j k ↦ X j k.1)) (1, fun j k ↦ X j (k.1 + 1)) := by
  let Y₀ : ι → Fin (M + 1) → 𝕜 := fun j k ↦ X j k.1
  let V : ι → Fin (M + 1) → 𝕜 := fun j k ↦ X j (k.1 + 1)
  let L := fderiv 𝕜 G (s, Y₀)
  have hfderiv : HasFDerivAt G L (s, Y₀) := hdiff.hasFDerivAt
  have hev_t : (fun τ ↦ g τ X) =ᶠ[𝓝 s] fun τ ↦ G (τ, Y₀) :=
    Filter.eventually_of_mem ((hW.preimage (continuous_id.prodMk continuous_const)).mem_nhds hsW)
      fun τ hτ ↦ hgW (τ, Y₀) hτ X rfl
  have htime : deriv (fun τ ↦ g τ X) s = L (1, 0) := by
    rw [hev_t.deriv_eq]
    exact (hfderiv.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s Y₀))).deriv
  have hpart : ∀ j (k : Fin (M + 1)),
      partialJet g j k.1 s X = L (0, Pi.single j (Pi.single k 1)) := fun j k ↦ by
    let e : ι → Fin (M + 1) → 𝕜 := Pi.single j (Pi.single k 1)
    have hproj : ∀ w, (fun j' (k' : Fin (M + 1)) ↦ updateJet X j k.1 w j' k'.1) =
        Y₀ + (w - Y₀ j k) • e := fun w ↦ by
      ext j' k'; by_cases hj : j' = j
      · subst hj; by_cases hk : k' = k
        · subst hk; simp [Y₀, e]
        · simp [Y₀, e, hk, show k'.1 ≠ k.1 from fun h ↦ hk (Fin.ext h)]
      · simp [Y₀, e, hj]
    have hlin : HasDerivAt (fun w ↦ Y₀ + (w - Y₀ j k) • e) e (Y₀ j k) := by
      have hd := (hasDerivAt_const (Y₀ j k) Y₀).add
        (((hasDerivAt_id (Y₀ j k)).sub_const (Y₀ j k)).smul_const e)
      rwa [one_smul, zero_add] at hd
    have hw_nhds : {w : 𝕜 | (s, Y₀ + (w - Y₀ j k) • e) ∈ W} ∈ 𝓝 (Y₀ j k) :=
      (continuousAt_const.prodMk hlin.continuousAt).preimage_mem_nhds
        (hW.mem_nhds (by simpa using hsW))
    have hev_w : (fun w ↦ g s (updateJet X j k.1 w)) =ᶠ[𝓝 (Y₀ j k)]
        fun w ↦ G (s, Y₀ + (w - Y₀ j k) • e) :=
      Filter.eventually_of_mem hw_nhds fun w hw ↦ hgW _ hw _ (hproj w)
    have hf₀ : HasFDerivAt G L (s, Y₀ + (Y₀ j k - Y₀ j k) • e) := by simpa using hfderiv
    rw [partialJet_def, show X j k.1 = Y₀ j k from rfl, hev_w.deriv_eq]
    exact (hf₀.comp_hasDerivAt (Y₀ j k) ((hasDerivAt_const (Y₀ j k) s).prodMk hlin)).deriv
  have hdecomp : (1, V) = (1, 0) +
      ∑ j : ι, ∑ k : Fin (M + 1), V j k • ((0 : 𝕜), Pi.single j (Pi.single k (1 : 𝕜))) := by
    ext <;> [simp [Prod.fst_sum]; simp [Prod.snd_sum, Pi.single_apply]]
  rw [totalJetDeriv_eq_sum_range hord, htime]
  conv_rhs => rw [hdecomp, map_add, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  change partialJet g j k.1 s X * V j k = L (V j k • ((0 : 𝕜), Pi.single j (Pi.single k (1 : 𝕜))))
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, hpart j k, mul_comm]

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {u : 𝕜 → 𝕜} {s : 𝕜} :
    ∀ {m r : ℕ}, ContDiffAt 𝕜 (r : ℕ) u s → m < r → DifferentiableAt 𝕜 (iteratedDeriv m u) s
  | 0, _, hu, hmr => by
    rw [iteratedDeriv_zero]; exact hu.differentiableAt (by exact_mod_cast hmr.ne')
  | _ + 1, r, hu, hmr => by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hmr)
    rw [iteratedDeriv_succ']
    exact differentiableAt_iteratedDeriv_of_contDiffAt
      (hu.derivWithin (m := r') (by norm_cast)) (by omega)

private lemma contDiff_jetCoord {ι : Type*} [Fintype ι] {K : ℕ} (n : WithTop ℕ∞)
    (j : ι) (k : Fin K) : ContDiff 𝕜 n (fun p : 𝕜 × (ι → Fin K → 𝕜) ↦ p.2 j k) :=
  (contDiff_apply 𝕜 _ k).comp ((contDiff_apply 𝕜 _ j).comp contDiff_snd)

private lemma iterate_totalJetDeriv_jetProlong_eq_iteratedDeriv {ι : Type*} [Fintype ι]
    [DecidableEq ι] (q : ℕ) :
    ∀ {M : ℕ} {g : 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {G : 𝕜 × (ι → Fin (M + 1) → 𝕜) → 𝕜}
      {x : 𝕜 → ι → 𝕜} {t₀ : 𝕜},
    HasOrderBound g M →
    (∀ᶠ p : 𝕜 × (ι → Fin (M + 1) → 𝕜) in 𝓝 (t₀, fun j k ↦ jetProlong x t₀ j k.1),
      ∀ X : ι → ℕ → 𝕜, (fun j (k : Fin (M + 1)) ↦ X j k.1) = p.2 → g p.1 X = G p) →
    ContDiffAt 𝕜 (q : ℕ) G (t₀, fun j k ↦ jetProlong x t₀ j k.1) →
    (∀ j, ContDiffAt 𝕜 (M + q : ℕ) (fun s ↦ x s j) t₀) →
    (totalJetDeriv^[q] g) t₀ (jetProlong x t₀) =
      iteratedDeriv q (fun s ↦ g s (jetProlong x s)) t₀ := by
  induction q with
  | zero => intro _ _ _ _ _ _ _ _ _; simp
  | succ q ih =>
    intro M g G x t₀ hord hg_ev hG hx
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp (hg_ev.and (hG.eventually (by simp)))
    let proj0 : 𝕜 × (ι → Fin (M + 2) → 𝕜) → 𝕜 × (ι → Fin (M + 1) → 𝕜) :=
      fun p ↦ (p.1, fun j k ↦ p.2 j k.castSucc)
    let dir1 : 𝕜 × (ι → Fin (M + 2) → 𝕜) → 𝕜 × (ι → Fin (M + 1) → 𝕜) :=
      fun p ↦ (1, fun j k ↦ p.2 j k.succ)
    let G₁ : 𝕜 × (ι → Fin (M + 2) → 𝕜) → 𝕜 := fun p ↦ (fderiv 𝕜 G (proj0 p)) (dir1 p)
    have hproj_pt : proj0 (t₀, fun j (k : Fin (M + 2)) ↦ jetProlong x t₀ j k.1) =
        (t₀, fun j (k : Fin (M + 1)) ↦ jetProlong x t₀ j k.1) := by
      ext <;> simp [proj0, Fin.val_castSucc]
    have hcd_proj0 : ContDiff 𝕜 (q : ℕ) proj0 :=
      contDiff_fst.prodMk (contDiff_pi.mpr fun j ↦
        contDiff_pi.mpr fun k ↦ contDiff_jetCoord _ j k.castSucc)
    have hcd_dir1 : ContDiff 𝕜 (q : ℕ) dir1 :=
      contDiff_const.prodMk (contDiff_pi.mpr fun j ↦
        contDiff_pi.mpr fun k ↦ contDiff_jetCoord _ j k.succ)
    have hG₁ : ContDiffAt 𝕜 (q : ℕ) G₁
        (t₀, fun j (k : Fin (M + 2)) ↦ jetProlong x t₀ j k.1) := by
      have hGf : ContDiffAt 𝕜 (q : ℕ) (fderiv 𝕜 G)
          (proj0 (t₀, fun j (k : Fin (M + 2)) ↦ jetProlong x t₀ j k.1)) := by
        rw [hproj_pt]; exact hG.fderiv_right (by norm_cast)
      exact (hGf.comp _ hcd_proj0.contDiffAt).clm_apply hcd_dir1.contDiffAt
    have hW₁_nhds : proj0 ⁻¹' W ∈ 𝓝 (t₀, fun j (k : Fin (M + 2)) ↦ jetProlong x t₀ j k.1) :=
      (hW_open.preimage hcd_proj0.continuous).mem_nhds (by simpa only [Set.mem_preimage, hproj_pt])
    have hg₁_ev : ∀ᶠ p₁ : 𝕜 × (ι → Fin (M + 2) → 𝕜) in
        𝓝 (t₀, fun j k ↦ jetProlong x t₀ j k.1),
        ∀ X : ι → ℕ → 𝕜, (fun j (k : Fin (M + 2)) ↦ X j k.1) = p₁.2 →
          totalJetDeriv g p₁.1 X = G₁ p₁ := by
      refine Filter.eventually_of_mem hW₁_nhds fun p₁ hp₁ X hX ↦ ?_
      have hp0 : (p₁.1, fun j (k : Fin (M + 1)) ↦ X j k.1) = proj0 p₁ := by
        ext <;> [rfl; simp [proj0, ← hX, Fin.val_castSucc]]
      have hp1 : ((1 : 𝕜), fun j (k : Fin (M + 1)) ↦ X j (k.1 + 1)) = dir1 p₁ := by
        ext <;> [rfl; simp [dir1, ← hX]]
      have hp0W : (p₁.1, fun j (k : Fin (M + 1)) ↦ X j k.1) ∈ W := hp0 ▸ hp₁
      rw [totalJetDeriv_eq_fderiv_of_nhds hord hW_open (fun p hp ↦ (hW_sub hp).1) hp0W
        ((hW_sub hp0W).2.differentiableAt (by simp)), hp0, hp1]
    have hx' : ∀ j, ContDiffAt 𝕜 ((M + 1) + q : ℕ) (fun s ↦ x s j) t₀ := fun j ↦ by
      rw [show M + 1 + q = M + (q + 1) by omega]; exact hx j
    rw [Function.iterate_succ_apply, ih hord.totalJetDeriv hg₁_ev hG₁ hx', iteratedDeriv_succ']
    let Ψ : 𝕜 → 𝕜 × (ι → Fin (M + 1) → 𝕜) := fun s ↦ (s, fun j k ↦ jetProlong x s j k.1)
    have hΨ_cont : ContinuousAt Ψ t₀ := continuousAt_id.prodMk
      (continuousAt_pi.mpr fun j ↦ continuousAt_pi.mpr fun k ↦
        (differentiableAt_iteratedDeriv_of_contDiffAt (hx j) (by omega)).continuousAt)
    have hΨ_nhds : Ψ ⁻¹' W ∈ 𝓝 t₀ := hΨ_cont.preimage_mem_nhds (hW_open.mem_nhds hW_mem)
    have hgx_eq : (fun s ↦ g s (jetProlong x s)) =ᶠ[𝓝 t₀] fun s ↦ G (Ψ s) :=
      Filter.eventually_of_mem hΨ_nhds fun s hs ↦ (hW_sub hs).1 (jetProlong x s) rfl
    have hne_top : ((M + (q + 1) : ℕ) : WithTop ℕ∞) ≠ (⊤ : ℕ∞) := by
      exact_mod_cast ENat.natCast_ne_top (M + (q + 1))
    have hx_nhds : ∀ᶠ s in 𝓝 t₀, ∀ j, ContDiffAt 𝕜 (M + (q + 1) : ℕ) (fun τ ↦ x τ j) s :=
      Filter.eventually_all.mpr fun j ↦ (hx j).eventually hne_top
    have hev_der : (fun s ↦ totalJetDeriv g s (jetProlong x s)) =ᶠ[𝓝 t₀]
        deriv (fun s ↦ g s (jetProlong x s)) := by
      filter_upwards [hΨ_nhds, hx_nhds, hgx_eq.deriv] with s hsW hsx hs_der
      have hdiffG : DifferentiableAt 𝕜 G (Ψ s) := (hW_sub hsW).2.differentiableAt (by simp)
      have hΨ_der : HasDerivAt (fun τ ↦ fun j (k : Fin (M + 1)) ↦ jetProlong x τ j k.1)
          (fun j k ↦ jetProlong x s j (k.1 + 1)) s :=
        hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mpr fun k ↦ by
          have hd :=
            (differentiableAt_iteratedDeriv_of_contDiffAt (m := k.1) (hsx j) (by omega)).hasDerivAt
          rwa [← iteratedDeriv_succ] at hd
      rw [totalJetDeriv_eq_fderiv_of_nhds hord hW_open (fun p hp ↦ (hW_sub hp).1) hsW hdiffG,
        hs_der]
      exact (hdiffG.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hΨ_der)).deriv.symm
    exact hev_der.iteratedDeriv_eq q

end SSSTaylorEquivalence

section SSSTaylorCharZero

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {n N : ℕ}

/-- Stage `k = m ≥ 0` on an ODE row `i < n`: `sssStageEquation` at `t₀` vanishes if and only if
`(x_i)_{m + 1} = (m + 1)⁻¹ * (x_{out(i)})_m`. -/
theorem sssStageEquation_nat_ode_iff {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C)
    {i : Fin N} (hi : i.1 < n) (m : ℕ) (x : 𝕜 → Fin N → 𝕜) (t₀ : 𝕜) :
    sssStageEquation (codeListSubDAE C) (codeListOffsetsC C) (m : ℤ) i t₀ (jetProlong x t₀) = 0 ↔
      taylorCoeff (m + 1) (fun t ↦ x t i) t₀ =
        ((m + 1 : 𝕜)⁻¹) * taylorCoeff m (fun t ↦ x t (C.outIdx ⟨i.1, hi⟩)) t₀ := by
  have hci : (0 : ℤ) ≤ (m : ℤ) + codeListOffsetsC C i := by simp [hi]
  have hnat : ((m : ℤ) + codeListOffsetsC C i).toNat = m := by simp [hi]
  have hrow : codeListSubDAE C i = fun _ X ↦ X i 1 - X (C.outIdx ⟨i.1, hi⟩) 0 :=
    funext fun s ↦ funext fun X ↦ codeListSubDAE_of_lt hC hi s X
  rw [sssStageEquation_of_nonneg hci, hnat, hrow, iterate_totalJetDeriv_coord_sub,
    Nat.add_comm 1 m, zero_add, sub_eq_zero, jetProlong_def, jetProlong_def,
    ← factorial_mul_taylorCoeff (m + 1), ← factorial_mul_taylorCoeff m]
  have hm_fac : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_comm (m + 1 : 𝕜), mul_assoc,
    mul_right_inj' hm_fac, eq_inv_mul_iff_mul_eq₀ hm1]

/-- Stage `k = m ≥ 0` on an ordinary row `i` (`n ≤ i`, `i ∉ subRows`): for `C^{m + 1}` `φ_i` and
trajectory `x`, `sssStageEquation` at `t₀` vanishes if and only if
`(x_i)_{m + 1} = (t ↦ φ_i(t, x(t)))_{m + 1}`. -/
theorem sssStageEquation_nat_ordinary_iff (C : ODECodeList 𝕜 n N) {i : Fin N}
    (hi : n ≤ i.1) (hsub : i ∉ C.subRows) (m : ℕ) {x : 𝕜 → Fin N → 𝕜} {t₀ : 𝕜}
    (hphi : ContDiffAt 𝕜 (m + 1 : ℕ) (fun p : 𝕜 × (Fin N → 𝕜) ↦ C.phi i p.1 p.2) (t₀, x t₀))
    (hx : ∀ r, ContDiffAt 𝕜 (m + 1 : ℕ) (fun t ↦ x t r) t₀) :
    sssStageEquation (codeListSubDAE C) (codeListOffsetsC C) (m : ℤ) i t₀ (jetProlong x t₀) = 0 ↔
      taylorCoeff (m + 1) (fun t ↦ x t i) t₀ =
        taylorCoeff (m + 1) (fun t ↦ C.phi i t (fun r ↦ x t r)) t₀ := by
  have hci : (0 : ℤ) ≤ (m : ℤ) + codeListOffsetsC C i := by
    simp only [codeListOffsetsC_apply, not_lt.mpr hi, hsub, or_self, ↓reduceIte]; omega
  have hnat : ((m : ℤ) + codeListOffsetsC C i).toNat = m + 1 := by
    simp only [codeListOffsetsC_apply, not_lt.mpr hi, hsub, or_self, ↓reduceIte]; omega
  let G : 𝕜 × (Fin N → Fin 1 → 𝕜) → 𝕜 := fun p ↦ p.2 i 0 - C.phi i p.1 (fun r ↦ p.2 r 0)
  have hord : HasOrderBound (codeListSubDAE C i) 0 := by
    rw [hasOrderBound_iff]; intro j d hd t X w
    have hd0 : d ≠ 0 := by omega
    simp only [codeListSubDAE_of_ordinary C hi hsub, updateJet_ord_eq_of_ne X j hd0 w]
  have hG : ContDiffAt 𝕜 (m + 1 : ℕ) G (t₀, fun j (k : Fin 1) ↦ jetProlong x t₀ j k.1) := by
    have harg : ContDiff 𝕜 (m + 1 : ℕ)
        (fun p : 𝕜 × (Fin N → Fin 1 → 𝕜) ↦ (p.1, fun r ↦ p.2 r 0)) :=
      contDiff_fst.prodMk (contDiff_pi.mpr fun r ↦ contDiff_jetCoord _ r 0)
    have h2 := ContDiffAt.comp (t₀, fun j (k : Fin 1) ↦ jetProlong x t₀ j k.1)
      (by simpa only [Fin.val_zero, jetProlong_zero] using hphi) harg.contDiffAt
    exact (contDiff_jetCoord (m + 1 : ℕ) i (0 : Fin 1)).contDiffAt.sub h2
  have hiter := iterate_totalJetDeriv_jetProlong_eq_iteratedDeriv (M := 0) (m + 1) hord
    (Filter.Eventually.of_forall fun p X hX ↦ by
      rw [codeListSubDAE_of_ordinary C hi hsub]; simp only [G, ← hX, Fin.val_zero])
    hG (fun r ↦ by simpa only [zero_add] using hx r)
  have hcomp_cd : ContDiffAt 𝕜 (m + 1 : ℕ) (fun t ↦ C.phi i t (fun r ↦ x t r)) t₀ :=
    ContDiffAt.comp (f := fun t ↦ (t, fun r ↦ x t r))
      (g := fun p : 𝕜 × (Fin N → 𝕜) ↦ C.phi i p.1 p.2) t₀ hphi
      (contDiffAt_fun_id.prodMk (contDiffAt_pi.mpr hx))
  rw [sssStageEquation_of_nonneg hci, hnat, hiter,
    show (fun s ↦ codeListSubDAE C i s (jetProlong x s)) =
      fun t ↦ x t i - C.phi i t (fun r ↦ x t r) from funext fun t ↦ by
        simp [codeListSubDAE_of_ordinary C hi hsub],
    ← factorial_mul_taylorCoeff (m + 1),
    mul_eq_zero_iff_left (Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero),
    taylorCoeff_fun_sub (hx i) hcomp_cd, sub_eq_zero]

/-- Stage `k = m ≥ 0` on a sub-ODE row `j ∈ subRows`: for `C^m` `χ_j` and `C^{m + 1}` trajectory
`x`, `sssStageEquation` at `t₀` vanishes if and only if `(x_j)_{m + 1}` is given by Moore's
differential convolution `taylorDdotStep` of `(x_{uIdx j})_•` and `(χ_j(x_{uIdx j}, x))_•`. -/
theorem sssStageEquation_nat_subRow_iff (C : ODECodeList 𝕜 n N) {j : Fin N}
    (hj : j ∈ C.subRows) (m : ℕ) {x : 𝕜 → Fin N → 𝕜} {t₀ : 𝕜}
    (hchi : ContDiffAt 𝕜 (m : ℕ) (fun p : 𝕜 × (Fin N → 𝕜) ↦ C.chi j p.1 p.2)
      (x t₀ (C.uIdx j), x t₀))
    (hx : ∀ r, ContDiffAt 𝕜 (m + 1 : ℕ) (fun t ↦ x t r) t₀) :
    sssStageEquation (codeListSubDAE C) (codeListOffsetsC C) (m : ℤ) j t₀ (jetProlong x t₀) = 0 ↔
      taylorCoeff (m + 1) (fun t ↦ x t j) t₀ =
        taylorDdotStep (fun l ↦ taylorCoeff l (fun t ↦ x t (C.uIdx j)) t₀)
          (fun l ↦ taylorCoeff l (fun t ↦ C.chi j (x t (C.uIdx j)) (fun r ↦ x t r)) t₀) m := by
  have hcj : (0 : ℤ) ≤ (m : ℤ) + codeListOffsetsC C j := by simp [hj]
  have hnat : ((m : ℤ) + codeListOffsetsC C j).toNat = m := by simp [hj]
  let G : 𝕜 × (Fin N → Fin 2 → 𝕜) → 𝕜 :=
    fun p ↦ p.2 j 1 - C.chi j (p.2 (C.uIdx j) 0) (fun r ↦ p.2 r 0) * p.2 (C.uIdx j) 1
  have hord : HasOrderBound (codeListSubDAE C j) 1 := by
    rw [hasOrderBound_iff]; intro k d hd t X w
    have hd1 : d ≠ 1 := by omega
    have hd0 : d ≠ 0 := by omega
    simp only [codeListSubDAE_of_subRow C hj, updateJet_ord_eq_of_ne X k hd1 w,
      updateJet_ord_eq_of_ne X k hd0 w]
  have hG : ContDiffAt 𝕜 (m : ℕ) G (t₀, fun r (k : Fin 2) ↦ jetProlong x t₀ r k.1) := by
    have harg : ContDiff 𝕜 (m : ℕ)
        (fun p : 𝕜 × (Fin N → Fin 2 → 𝕜) ↦ (p.2 (C.uIdx j) 0, fun r ↦ p.2 r 0)) :=
      (contDiff_jetCoord _ (C.uIdx j) 0).prodMk (contDiff_pi.mpr fun r ↦ contDiff_jetCoord _ r 0)
    have h3 := ContDiffAt.comp (t₀, fun r (k : Fin 2) ↦ jetProlong x t₀ r k.1)
      (by simpa only [Fin.val_zero, jetProlong_zero] using hchi) harg.contDiffAt
    exact (contDiff_jetCoord (m : ℕ) j 1).contDiffAt.sub
      (h3.mul (contDiff_jetCoord (m : ℕ) (C.uIdx j) 1).contDiffAt)
  have hiter := iterate_totalJetDeriv_jetProlong_eq_iteratedDeriv (M := 1) m hord
    (Filter.Eventually.of_forall fun p X hX ↦ by
      rw [codeListSubDAE_of_subRow C hj]; simp only [G, ← hX, Fin.val_zero, Fin.val_one])
    hG (fun r ↦ by simpa only [Nat.add_comm 1 m] using hx r)
  have hxj' : ContDiffAt 𝕜 (m : ℕ) (deriv (fun t ↦ x t j)) t₀ :=
    (hx j).derivWithin (m := m) (by norm_cast)
  have hxu' : ContDiffAt 𝕜 (m : ℕ) (deriv (fun t ↦ x t (C.uIdx j))) t₀ :=
    (hx (C.uIdx j)).derivWithin (m := m) (by norm_cast)
  have hxm : ∀ r, ContDiffAt 𝕜 (m : ℕ) (fun t ↦ x t r) t₀ :=
    fun r ↦ (hx r).of_le (by norm_cast; omega)
  have hchi_t : ContDiffAt 𝕜 (m : ℕ) (fun t ↦ C.chi j (x t (C.uIdx j)) (fun r ↦ x t r)) t₀ :=
    ContDiffAt.comp (f := fun t ↦ (x t (C.uIdx j), fun r ↦ x t r))
      (g := fun p : 𝕜 × (Fin N → 𝕜) ↦ C.chi j p.1 p.2) t₀ hchi
      ((hxm (C.uIdx j)).prodMk (contDiffAt_pi.mpr hxm))
  have hm1 : (m + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hsum_eq : ∑ l ∈ Finset.range (m + 1),
      taylorCoeff l (deriv fun s ↦ x s (C.uIdx j)) t₀ *
        taylorCoeff (m - l) (fun t ↦ C.chi j (x t (C.uIdx j)) (fun r ↦ x t r)) t₀ =
      ∑ l ∈ Finset.range (m + 1),
        (l + 1 : 𝕜) * taylorCoeff (l + 1) (fun t ↦ x t (C.uIdx j)) t₀ *
          taylorCoeff (m - l) (fun t ↦ C.chi j (x t (C.uIdx j)) (fun r ↦ x t r)) t₀ :=
    Finset.sum_congr rfl fun l _ ↦ by rw [taylorCoeff_deriv_field]
  rw [sssStageEquation_of_nonneg hcj, hnat, hiter,
    show (fun s ↦ codeListSubDAE C j s (jetProlong x s)) =
      fun t ↦ deriv (fun s ↦ x s j) t -
        deriv (fun s ↦ x s (C.uIdx j)) t * C.chi j (x t (C.uIdx j)) (fun r ↦ x t r) from
      funext fun t ↦ by simp [codeListSubDAE_of_subRow C hj, jetProlong_succ, mul_comm],
    ← factorial_mul_taylorCoeff m,
    mul_eq_zero_iff_left (Nat.cast_ne_zero.mpr m.factorial_ne_zero),
    taylorCoeff_fun_sub hxj' (hxu'.mul hchi_t), sub_eq_zero,
    taylorCoeff_deriv_field, taylorCoeff_fun_mul hxu' hchi_t, hsum_eq, taylorDdotStep_field,
    eq_inv_mul_iff_mul_eq₀ hm1]

/-- **Sequential Taylor Coefficient Recurrence along Local Solutions of `H = 0`**:
for any trajectory `x : 𝕜 → Fin N → 𝕜` solving `codeListSubDAE C` near `t₀` and every order
`m : ℕ`:
- on ODE rows `i < n`, `(x_i)_{m + 1} = (m + 1)⁻¹ * (x_{out(i)})_m`;
- on ordinary rows `i` (`n ≤ i`, `i ∉ subRows`), `(x_i)_{m + 1} = (φ_i(t, x(t)))_{m + 1}`;
- on sub-ODE rows `j ∈ subRows` (with `C^{m + 1}` input `x_{uIdx j}` and `C^m` multiplier `χ_j`),
  `(x_j)_{m + 1} = taylorDdotStep (x_{uIdx j})_• (χ_j(x_{uIdx j}, x))_• m`. -/
theorem taylorCoeff_succ_of_isJetDAESolutionNear_codeListSubDAE
    {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C) {x : 𝕜 → Fin N → 𝕜} {t₀ : 𝕜}
    (hsol : IsJetDAESolutionNear (codeListSubDAE C) x t₀) (m : ℕ) :
    (∀ (i : Fin N) (hi : i.1 < n),
      taylorCoeff (m + 1) (fun t ↦ x t i) t₀ =
        ((m + 1 : 𝕜)⁻¹) * taylorCoeff m (fun t ↦ x t (C.outIdx ⟨i.1, hi⟩)) t₀) ∧
    (∀ i : Fin N, n ≤ i.1 → i ∉ C.subRows →
      taylorCoeff (m + 1) (fun t ↦ x t i) t₀ =
        taylorCoeff (m + 1) (fun t ↦ C.phi i t (fun r ↦ x t r)) t₀) ∧
    (∀ j ∈ C.subRows,
      ContDiffAt 𝕜 (m + 1 : ℕ) (fun t ↦ x t (C.uIdx j)) t₀ →
      ContDiffAt 𝕜 (m : ℕ) (fun t ↦ C.chi j (x t (C.uIdx j)) (fun r ↦ x t r)) t₀ →
      taylorCoeff (m + 1) (fun t ↦ x t j) t₀ =
        taylorDdotStep (fun l ↦ taylorCoeff l (fun t ↦ x t (C.uIdx j)) t₀)
          (fun l ↦ taylorCoeff l (fun t ↦ C.chi j (x t (C.uIdx j)) (fun r ↦ x t r)) t₀) m) := by
  rw [isJetDAESolutionNear_iff] at hsol
  refine ⟨fun i hi ↦ ?_, fun i hi hsub ↦ ?_, fun j hj hu hchi ↦ ?_⟩
  · have hev : deriv (fun t ↦ x t i) =ᶠ[𝓝 t₀] fun t ↦ x t (C.outIdx ⟨i.1, hi⟩) :=
      hsol.mono fun t ht ↦ sub_eq_zero.mp (by
        simpa [codeListSubDAE_of_lt hC hi, jetProlong_succ] using ht i)
    rw [taylorCoeff_succ_eq_inv_mul_deriv, taylorCoeff_congr_nhds hev]
  · have hev : (fun t ↦ x t i) =ᶠ[𝓝 t₀] fun t ↦ C.phi i t (fun r ↦ x t r) :=
      hsol.mono fun t ht ↦ sub_eq_zero.mp (by
        simpa [codeListSubDAE_of_ordinary C hi hsub] using ht i)
    exact taylorCoeff_congr_nhds hev
  · refine taylorCoeff_succ_of_deriv_eq_mul' hu hchi (hsol.mono fun t ht ↦ ?_)
    have hjt := ht j
    rw [codeListSubDAE_of_subRow C hj, jetProlong_succ, jetProlong_succ, sub_eq_zero] at hjt
    simpa only [jetProlong_zero, mul_comm] using hjt

end SSSTaylorCharZero

/-! ### Bridge to Section 2 (`IsDefiniteSubODE`) and Section 3.4 (`insertSubODEDAE`) -/

section SubODEBridge

variable {𝕜 : Type*} {n N : ℕ}

/-- For a sound `ODECodeList` whose `subRows` forms a single sub-ODE block with scalar input `u₀`,
`codeListSubDAE C` coincides identically with `insertSubODEDAE` applied to `codeListBaseDAE C` on
`C.subRows`. -/
theorem codeListSubDAE_eq_insertSubODEDAE [Ring 𝕜] {C : ODECodeList 𝕜 n N}
    (hC : IsSoundODECodeList C) {u₀ : Fin N} (hu : ∀ j ∈ C.subRows, C.uIdx j = u₀) :
    codeListSubDAE C =
      insertSubODEDAE (codeListBaseDAE C) (Subtype.val : C.subRows → Fin N) u₀ Subtype.val
        (fun j u v ↦ C.chi j.1 u (fun k ↦ if hk : k ∈ C.subRows then v ⟨k, hk⟩ else 0)) := by
  ext i t X
  by_cases hi : i ∈ C.subRows
  · let j : C.subRows := ⟨i, hi⟩
    change codeListSubDAE C j.1 t X =
      insertSubODEDAE (codeListBaseDAE C) (Subtype.val : C.subRows → Fin N) u₀ Subtype.val
        (fun a u v ↦ C.chi a.1 u (fun k ↦ if hk : k ∈ C.subRows then v ⟨k, hk⟩ else 0)) j.1 t X
    rw [codeListSubDAE_of_subRow C hi, insertSubODEDAE_subEq _ Subtype.val_injective, hu i hi]
    congr 2
    exact hC.chi_congr_of_mem_blockOf hi (X u₀ 0) fun k hk ↦ by
      simp [hC.blockOf_subset hi hk]
  · have hnot : i ∉ Set.range (Subtype.val : C.subRows → Fin N) := by
      rintro ⟨⟨k, hk⟩, rfl⟩; exact hi hk
    rw [codeListSubDAE_of_notMem_subRows C hi,
      insertSubODEDAE_of_notMem_range (codeListBaseDAE C) u₀ Subtype.val _ hnot]

/-- Along any local solution `x` of `codeListSubDAE C` near `t₀` whose block components
`j ∈ C.blockOf j₀` (`j₀ ∈ C.subRows`) are differentiable near `t₀` and satisfy the built-in initial
value equations `codeListBaseDAE C j t₀ (jetProlong x t₀) = 0`, the block trajectory satisfies
`IsDefiniteSubODE` (`SubODE.lean`) driven by `t ↦ x t (C.uIdx j₀)`. -/
theorem isDefiniteSubODE_blockOf_isJetDAESolutionNear_codeListSubDAE [NontriviallyNormedField 𝕜]
    {C : ODECodeList 𝕜 n N} (hC : IsSoundODECodeList C) {j₀ : Fin N} (hj₀ : j₀ ∈ C.subRows)
    {x : 𝕜 → Fin N → 𝕜} {t₀ : 𝕜}
    (hsol : IsJetDAESolutionNear (codeListSubDAE C) x t₀)
    (hdiff : ∀ᶠ t in 𝓝 t₀, ∀ j : C.blockOf j₀, DifferentiableAt 𝕜 (fun s ↦ x s j.1) t)
    (hbiv : ∀ j : C.blockOf j₀, codeListBaseDAE C j.1 t₀ (jetProlong x t₀) = 0) :
    IsDefiniteSubODE
      (fun u (v : C.blockOf j₀ → 𝕜) (j : C.blockOf j₀) ↦
        C.chi j.1 u (fun k ↦ if hk : k ∈ C.blockOf j₀ then v ⟨k, hk⟩ else 0))
      (fun u (j : C.blockOf j₀) ↦ C.baseG j.1 u)
      (fun t ↦ x t (C.uIdx j₀))
      (fun t (j : C.blockOf j₀) ↦ x t j.1) t₀ := by
  refine ⟨?_, funext fun j ↦ ?_⟩
  · filter_upwards [hsol, hdiff] with t ht hdt
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    have hj_sub : j.1 ∈ C.subRows := hC.blockOf_subset hj₀ j.2
    have hu_eq : C.uIdx j.1 = C.uIdx j₀ := hC.uIdx_eq_of_mem_blockOf hj₀ j.2
    have hrow := ht j.1
    simp only [codeListSubDAE_of_subRow C hj_sub, hu_eq, jetProlong_succ,
      jetProlong_zero, sub_eq_zero] at hrow
    have hchi_eq : C.chi j.1 (x t (C.uIdx j₀)) (fun k ↦ x t k) =
        C.chi j.1 (x t (C.uIdx j₀))
          (fun k ↦ if hk : k ∈ C.blockOf j₀ then x t k else 0) :=
      hC.chi_congr_of_mem_blockOf hj_sub (x t (C.uIdx j₀)) fun k hk ↦ by
        rw [hC.blockOf_eq hj₀ j.2] at hk; simp [hk]
    exact (hdt j).hasDerivAt.congr_deriv (by
      rw [Pi.smul_apply, smul_eq_mul, ← hchi_eq]; linear_combination hrow)
  · have hj_sub : j.1 ∈ C.subRows := hC.blockOf_subset hj₀ j.2
    have hu_eq : C.uIdx j.1 = C.uIdx j₀ := hC.uIdx_eq_of_mem_blockOf hj₀ j.2
    have h0 := hbiv j
    rw [codeListBaseDAE_of_subRow hC hj_sub, hu_eq, jetProlong_zero, jetProlong_zero,
      sub_eq_zero] at h0
    exact h0

end SubODEBridge

end Papers.arxiv_2503_21078
