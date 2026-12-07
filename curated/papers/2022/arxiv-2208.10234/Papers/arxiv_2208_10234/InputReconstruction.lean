module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari, "Time
   Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation",
   arXiv:2208.10234 (v1), https://arxiv.org/abs/2208.10234, DOI:
   https://doi.org/10.1109/TSP.2022.3210748. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10234.SequentialRecovery

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# MEDS Reconstruction Algorithm, Global Error Bound, and Joint Witness (`arXiv:2208.10234v1`)

This module formalizes Algorithm 1 (`alg:1`), the estimated fold residual `estFoldResidual`,
reconstructed local-integral sequence `estDeltaG`, iterative local-average sinc reconstruction
`medsReconstructIter`, Proposition 3 (`prop:final_error_bound`, `eq:final_error_bound`),
backwards compatibility for inputs within `(-λ, λ)`, and a joint non-vacuity witness with
genuine modulo folding, from Dorian Florescu and Ayush Bhandari, *Time Encoding via Unlimited
Sampling: Theory, Algorithms and Hardware Validation* (`arXiv:2208.10234v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Algorithm 1 (`alg:1`, `eq:Eps_tilde`, `eq:local_av_rec`)**:
  `Papers.arxiv_2208_10234.estFoldsFromSeq`,
  `Papers.arxiv_2208_10234.estFoldResidual`,
  `Papers.arxiv_2208_10234.medsClusters`,
  `Papers.arxiv_2208_10234.estDeltaG`,
  `Papers.arxiv_2208_10234.estDeltaG_eq_fwdDiff_add`,
  `Papers.arxiv_2208_10234.medsReconstructIter`.
- **Perturbation bounds (`eq:Gtk_err`) and `ℓ²` stability**:
  `Papers.arxiv_2208_10234.estDeltaG_sub_localAverageSeq_eq`,
  `Papers.arxiv_2208_10234.abs_estDeltaG_sub_localAverageSeq_le`,
  `Papers.arxiv_2208_10234.memℓp_estDeltaG`,
  `Papers.arxiv_2208_10234.memℓp_medsEstDeltaG`,
  `Papers.arxiv_2208_10234.isRealBandLimited_medsReconstructIter`,
  `Papers.arxiv_2208_10234.continuous_medsReconstructIter`.
- **Proposition 3 (`prop:final_error_bound`, `eq:final_error_bound`) & backwards compatibility**:
  `Papers.arxiv_2208_10234.MedsL2ErrorBound`,
  `Papers.arxiv_2208_10234.medsL2ErrorBound_def`,
  `Papers.arxiv_2208_10234.medsL2ErrorBound_iff`,
  `Papers.arxiv_2208_10234.prop_final_error_bound`,
  `Papers.arxiv_2208_10234.prop_final_error_bound_of_folds_nonempty`,
  `Papers.arxiv_2208_10234.prop_final_error_bound_of_item2`,
  `Papers.arxiv_2208_10234.meds_backwards_compatible_of_abs_lt`.
- **Intended-domain non-vacuity witness**:
  `Papers.arxiv_2208_10234.exists_meds_recovery_witness`.

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section III-C (`subsect:new_encoder`, line 377): backwards compatibility when `λ ≤ b - 2δΩ / π`
  and `|g(t)| < λ`.
- Section IV-D (`subsect:InputRec`, `eq:Eps_tilde`, `eq:local_av_rec`, `alg:1`,
  `prop:final_error_bound`, `eq:final_error_bound`) and Section VI (`sect:Proofs`,
  `eq:ideal_local_av_rec`–`eq:bound_ep`, `eq:Gtk_err`, lines 995–1069): Algorithm 1 pipeline,
  difference perturbation estimate, and `L²(ℝ)` reconstruction error bound.

## Formalization Notes

- Consistent with `SequentialRecovery.lean` and `SufficientConditions.lean`,
  `prop_final_error_bound` and `prop_final_error_bound_of_item2` use the strengthened
  `(N + 1)`-interval separation condition `S2PlusOneCond`; moreover,
  `prop_final_error_bound_of_item2` discharges the
  `N = 2 ∨ lambdaH lam h ≤ Real.exp 1 * N * supNorm g` regularity condition automatically from the
  nonempty fold-list hypothesis `moduloFoldList lam h g τ₀ ≠ []`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### Section 1: Algorithm 1 Definitions and Basic API -/

/-- Estimated `(τ̃_r, s̃_r)` fold-parameter pairs extracted from sequential cluster endpoint pairs
`(km, kM) ∈ clusters` (`alg:1`, Step 3). -/
def estFoldsFromSeq (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) (clusters : List (ℤ × ℤ)) :
    List (ℝ × ℝ) :=
  clusters.map fun c ↦ (estFoldTime t N c.1 c.2, estFoldSign t N X c.1)

/-- Definitional unfolding of `estFoldsFromSeq`. -/
theorem estFoldsFromSeq_def (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) (clusters : List (ℤ × ℤ)) :
    estFoldsFromSeq t N X clusters =
      clusters.map fun c ↦ (estFoldTime t N c.1 c.2, estFoldSign t N X c.1) := by rfl

/-- Evaluation formula for `estFoldsFromSeq`. -/
@[simp, grind =]
theorem estFoldsFromSeq_apply (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) (clusters : List (ℤ × ℤ)) :
    estFoldsFromSeq t N X clusters =
      clusters.map fun c ↦ (estFoldTime t N c.1 c.2, estFoldSign t N X c.1) := by rfl

/-- Empty-cluster evaluation for `estFoldsFromSeq`. -/
theorem estFoldsFromSeq_nil (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) :
    estFoldsFromSeq t N X [] = [] := by simp

/-- Length preservation for `estFoldsFromSeq`. -/
theorem estFoldsFromSeq_length (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) (clusters : List (ℤ × ℤ)) :
    (estFoldsFromSeq t N X clusters).length = clusters.length := by simp

/-- Reconstructed integrated fold residual `Ẽ_g` (`eq:Eps_tilde`, `alg:1` Step 4). -/
def estFoldResidual (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ)
    (clusters : List (ℤ × ℤ)) : ℝ → ℝ :=
  primFoldResidual lam h (estFoldsFromSeq t N X clusters)

/-- Definitional unfolding of `estFoldResidual`. -/
theorem estFoldResidual_def (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ)
    (clusters : List (ℤ × ℤ)) (u : ℝ) :
    estFoldResidual lam h t N X clusters u =
      primFoldResidual lam h (estFoldsFromSeq t N X clusters) u := by rfl

/-- Pointwise evaluation formula for `estFoldResidual`. -/
@[simp, grind =]
theorem estFoldResidual_apply (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ)
    (clusters : List (ℤ × ℤ)) (u : ℝ) :
    estFoldResidual lam h t N X clusters u =
      primFoldResidual lam h (estFoldsFromSeq t N X clusters) u := by rfl

/-- Greedy exceedance clusters `sequentialClusters N (exceedanceFinset lam h t N (asdmSampleX δ b
t))` computed by Algorithm 1 (`alg:1`, Steps 1–2). -/
def medsClusters (lam h δ b : ℝ) (t : ℤ → ℝ) (N : ℕ) : List (ℤ × ℤ) :=
  sequentialClusters N (exceedanceFinset lam h t N (asdmSampleX δ b t))

/-- Definitional unfolding of `medsClusters`. -/
theorem medsClusters_def (lam h δ b : ℝ) (t : ℤ → ℝ) (N : ℕ) :
    medsClusters lam h δ b t N =
      sequentialClusters N (exceedanceFinset lam h t N (asdmSampleX δ b t)) := by rfl

/-- Evaluation formula for `medsClusters`. -/
@[simp, grind =]
theorem medsClusters_apply (lam h δ b : ℝ) (t : ℤ → ℝ) (N : ℕ) :
    medsClusters lam h δ b t N =
      sequentialClusters N (exceedanceFinset lam h t N (asdmSampleX δ b t)) := by rfl

/-- Estimated local-average primitive increments `Δ G̃[k] = q_k + Δ¹ Ẽ_g(t_k)` (`alg:1`, Step 4,
corresponding to `G̃(t_{k+1}) - G̃(t_k)` for `G̃ = X + Ẽ_g`). -/
def estDeltaG (lam h δ b : ℝ) (t : ℤ → ℝ) (N : ℕ) (clusters : List (ℤ × ℤ)) (k : ℤ) : ℝ :=
  asdmCharge δ b t k +
    fwdDiff 1 (fun m ↦ estFoldResidual lam h t N (asdmSampleX δ b t) clusters (t m)) k

/-- Definitional unfolding of `estDeltaG`. -/
theorem estDeltaG_def (lam h δ b : ℝ) (t : ℤ → ℝ) (N : ℕ) (clusters : List (ℤ × ℤ)) (k : ℤ) :
    estDeltaG lam h δ b t N clusters k =
      asdmCharge δ b t k +
        fwdDiff 1 (fun m ↦ estFoldResidual lam h t N (asdmSampleX δ b t) clusters (t m)) k := by
  rfl

/-- Evaluation formula for `estDeltaG`. -/
@[simp, grind =]
theorem estDeltaG_apply (lam h δ b : ℝ) (t : ℤ → ℝ) (N : ℕ) (clusters : List (ℤ × ℤ)) (k : ℤ) :
    estDeltaG lam h δ b t N clusters k =
      asdmCharge δ b t k +
        fwdDiff 1 (fun m ↦ estFoldResidual lam h t N (asdmSampleX δ b t) clusters (t m)) k := by
  rfl

/-- Exact consistency with `G̃(t_k) = X(t_k) + Ẽ_g(t_k)`:
`estDeltaG lam h δ b t N clusters k = fwdDiff 1 (fun m ↦ asdmSampleX δ b t m + estFoldResidual ...
(t m)) k`. -/
theorem estDeltaG_eq_fwdDiff_add (lam h δ b : ℝ) (t : ℤ → ℝ) (N : ℕ)
    (clusters : List (ℤ × ℤ)) (k : ℤ) :
    estDeltaG lam h δ b t N clusters k =
      fwdDiff 1
        (fun m ↦ asdmSampleX δ b t m +
          estFoldResidual lam h t N (asdmSampleX δ b t) clusters (t m)) k := by
  rw [estDeltaG_def, ← asdmSampleX_add_one_sub δ b t k, ← fwdDiff_one (asdmSampleX δ b t) k,
    ← fwdDiff_add]

/-- Iterative local-average sinc reconstruction `g̃_n` (`eq:local_av_rec`, `alg:1` Step 5). -/
def medsReconstructIter (Ω lam h δ b : ℝ) (t : ℤ → ℝ) (N n : ℕ) : ℝ → ℝ :=
  MeasureTheory.localAverageIter Ω t
    (estDeltaG lam h δ b t N (medsClusters lam h δ b t N)) n

/-- Definitional unfolding of `medsReconstructIter`. -/
theorem medsReconstructIter_def (Ω lam h δ b : ℝ) (t : ℤ → ℝ) (N n : ℕ) (u : ℝ) :
    medsReconstructIter Ω lam h δ b t N n u =
      MeasureTheory.localAverageIter Ω t
        (estDeltaG lam h δ b t N (medsClusters lam h δ b t N)) n u := by rfl

/-- Evaluation formula for `medsReconstructIter`. -/
@[simp, grind =]
theorem medsReconstructIter_apply (Ω lam h δ b : ℝ) (t : ℤ → ℝ) (N n : ℕ) (u : ℝ) :
    medsReconstructIter Ω lam h δ b t N n u =
      MeasureTheory.localAverageIter Ω t
        (estDeltaG lam h δ b t N (medsClusters lam h δ b t N)) n u := by rfl

/-! ### Section 2: Perturbation Bound `|Δ G̃(t_k) - Δ G(t_k)|` (`eq:Gtk_err`) -/

/-- Residual difference formula for `estDeltaG ... k - localAverageSeq t g k`: for arbitrary
`τ₀ : ℝ`, `estDeltaG ... k - localAverageSeq t g k = Δ¹ Ẽ_g(t_k) - Δ¹ E_g(t_k)`. -/
theorem estDeltaG_sub_localAverageSeq_eq {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (N : ℕ) (clusters : List (ℤ × ℤ)) (k : ℤ) :
    let folds := moduloFoldList lam h g τ₀
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    estDeltaG lam h δ b t N clusters k - localAverageSeq t g k =
      fwdDiff 1 (fun m ↦ primFoldResidual lam h
          (estFoldsFromSeq t N (asdmSampleX δ b t) clusters) (t m)) k -
        fwdDiff 1 (fun m ↦ primFoldResidual lam h folds (t m)) k := by
  intro folds t
  have h1 := fwdDiff_one_asdmSampleX_moduloHysteresisOut_eq hΩ hlam hh hh_lt hδ hlamb
    hg_cont hg hτ₀ hpre k
  dsimp only at h1
  rw [fwdDiff_one, asdmSampleX_add_one_sub] at h1
  have hloc : fwdDiff 1 (fun m ↦ primG g (t m)) k = localAverageSeq t g k := by
    rw [fwdDiff_one, primG_sub_primG hg_cont, localAverageSeq_def]
  rw [hloc] at h1
  rw [estDeltaG_def, estFoldResidual, h1]
  ring

private lemma fwdDiff_one_primFoldResidual_singleton_eq {t : ℤ → ℝ} (ht : StrictMono t)
    {K : ℤ} {τ : ℝ} (hτ : τ ∈ Set.Icc (t K) (t (K + 1))) (s lam h : ℝ) (k : ℤ) :
    fwdDiff 1 (fun m ↦ primFoldResidual lam h [(τ, s)] (t m)) k =
      2 * lambdaH lam h * s *
        (if k = K then t (K + 1) - τ else if K + 1 ≤ k then t (k + 1) - t k else 0) := by
  have hfun : (fun m : ℤ ↦ primFoldResidual lam h [(τ, s)] (t m)) =
      fun m : ℤ ↦ (2 * lambdaH lam h * s) * max (t m - τ) 0 := by
    ext m
    rw [primFoldResidual_cons, primFoldResidual_nil, add_zero, indicator_Ici_sub_eq_max]
    ring
  rw [hfun, fwdDiff_smul, fwdDiff_one]
  congr 1
  rcases eq_or_ne k K with rfl | hne
  · have h1 : max (t (k + 1) - τ) 0 = t (k + 1) - τ := max_eq_left (sub_nonneg.mpr hτ.2)
    have h0 : max (t k - τ) 0 = 0 := max_eq_right (sub_nonpos.mpr hτ.1)
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, h1, h0, sub_zero]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
    by_cases hge : K + 1 ≤ k
    · have h1 : max (t (k + 1) - τ) 0 = t (k + 1) - τ :=
        max_eq_left (by linarith [ht.monotone (by omega : K + 1 ≤ k + 1), hτ.2])
      have h0 : max (t k - τ) 0 = t k - τ :=
        max_eq_left (by linarith [ht.monotone hge, hτ.2])
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hge hc, h1, h0]
      ring
    · have h1 : max (t (k + 1) - τ) 0 = 0 :=
        max_eq_right (by linarith [ht.monotone (by omega : k + 1 ≤ K), hτ.1])
      have h0 : max (t k - τ) 0 = 0 :=
        max_eq_right (by linarith [ht.monotone (by omega : k ≤ K), hτ.1])
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hge, h1, h0, sub_self]

private lemma fwdDiff_one_primFoldResidual_singleton_sub {t : ℤ → ℝ} (ht : StrictMono t)
    {K : ℤ} {τ τTilde : ℝ} (hτ : τ ∈ Set.Icc (t K) (t (K + 1)))
    (hτTilde : τTilde ∈ Set.Icc (t K) (t (K + 1))) (s lam h : ℝ) (k : ℤ) :
    fwdDiff 1 (fun m ↦ primFoldResidual lam h [(τTilde, s)] (t m)) k -
      fwdDiff 1 (fun m ↦ primFoldResidual lam h [(τ, s)] (t m)) k =
      if k = K then 2 * lambdaH lam h * s * (τ - τTilde) else 0 := by
  rw [fwdDiff_one_primFoldResidual_singleton_eq ht hτTilde,
    fwdDiff_one_primFoldResidual_singleton_eq ht hτ]
  split_ifs <;> ring

private lemma fwdDiff_one_primFoldResidual_eq_sum (t : ℤ → ℝ) (lam h : ℝ)
    (folds : List (ℝ × ℝ)) (k : ℤ) :
    fwdDiff 1 (fun m ↦ primFoldResidual lam h folds (t m)) k =
      (folds.map fun q ↦ fwdDiff 1 (fun m ↦ primFoldResidual lam h [q] (t m)) k).sum := by
  induction folds with
  | nil =>
    have h0 : (fun m : ℤ ↦ primFoldResidual lam h [] (t m)) = fun _ ↦ 0 :=
      funext fun m ↦ primFoldResidual_nil lam h (t m)
    rw [h0, fwdDiff_const_eq_zero le_rfl, List.map_nil, List.sum_nil]
  | cons q fs ih =>
    have hsplit : (fun m : ℤ ↦ primFoldResidual lam h (q :: fs) (t m)) =
        fun m : ℤ ↦ primFoldResidual lam h [q] (t m) + primFoldResidual lam h fs (t m) :=
      funext fun m ↦ primFoldResidual_append lam h [q] fs (t m)
    rw [hsplit, fwdDiff_add, ih, List.map_cons, List.sum_cons]

private lemma estDeltaG_sub_localAverageSeq_eq_sum {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (N : ℕ) (clusters : List (ℤ × ℤ)) (ks : List ℤ)
    (hlen_c : clusters.length = (moduloFoldList lam h g τ₀).length)
    (hlen_k : (moduloFoldList lam h g τ₀).length = ks.length)
    (halign : ∀ (r : ℕ) (hr : r < (moduloFoldList lam h g τ₀).length),
      let folds := moduloFoldList lam h g τ₀
      let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
      let X := asdmSampleX δ b t
      let km := (clusters[r]'(hlen_c.symm ▸ hr)).1
      let kM := (clusters[r]'(hlen_c.symm ▸ hr)).2
      let K := ks[r]'(hlen_k ▸ hr)
      estFoldSign t N X km = (folds[r]).2 ∧
        (folds[r]).1 ∈ Set.Icc (t K) (t (K + 1)) ∧
        estFoldTime t N km kM ∈ Set.Icc (t K) (t (K + 1))) (k : ℤ) :
    let folds := moduloFoldList lam h g τ₀
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    estDeltaG lam h δ b t N clusters k - localAverageSeq t g k =
      ∑ r : Fin folds.length,
        (if k = ks[r.1]'(hlen_k ▸ r.2) then
          2 * lambdaH lam h * (folds[r.1]).2 *
            ((folds[r.1]).1 -
              estFoldTime t N (clusters[r.1]'(hlen_c.symm ▸ r.2)).1
                (clusters[r.1]'(hlen_c.symm ▸ r.2)).2)
        else 0) := by
  intro folds t
  set estFolds := estFoldsFromSeq t N (asdmSampleX δ b t) clusters
  have hmod_le := abs_moduloHysteresisOut_le hΩ hlam hh hh_lt hg_cont hg hτ₀ hpre
  have ht_asdm := isASDMTriggerSeq_asdmTriggerSeq hδ hlamb
    (intervalIntegrable_moduloHysteresisOut lam h hg_cont τ₀) hmod_le
  have ht := ht_asdm.strictMono
  rw [estDeltaG_sub_localAverageSeq_eq hΩ hlam hh hh_lt hδ hlamb hg_cont hg hτ₀ hpre,
    fwdDiff_one_primFoldResidual_eq_sum, fwdDiff_one_primFoldResidual_eq_sum]
  have hsum1 :
      (estFolds.map fun q ↦ fwdDiff 1 (fun m ↦ primFoldResidual lam h [q] (t m)) k).sum =
        ∑ r : Fin folds.length,
          fwdDiff 1 (fun m ↦ primFoldResidual lam h
            [(estFoldTime t N (clusters[r.1]'(hlen_c.symm ▸ r.2)).1
                (clusters[r.1]'(hlen_c.symm ▸ r.2)).2,
              estFoldSign t N (asdmSampleX δ b t)
                (clusters[r.1]'(hlen_c.symm ▸ r.2)).1)] (t m)) k := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp [estFolds, hlen_c, folds]) fun i hi1 hi2 ↦ by
      simp [estFolds]
  have hsum2 :
      (folds.map fun q ↦ fwdDiff 1 (fun m ↦ primFoldResidual lam h [q] (t m)) k).sum =
        ∑ r : Fin folds.length,
          fwdDiff 1 (fun m ↦ primFoldResidual lam h [folds[r.1]] (t m)) k := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  obtain ⟨hs_eq, hmem1, hmem2⟩ := halign r.1 r.2
  have hpair : folds[r.1] = ((folds[r.1]).1, (folds[r.1]).2) := rfl
  rw [hs_eq]
  conv_lhs => arg 2; rw [hpair]
  exact fwdDiff_one_primFoldResidual_singleton_sub ht hmem1 hmem2 (folds[r.1]).2 lam h k

/-- Uniform difference perturbation bound (`eq:Gtk_err`): under aligned bin containment and exact
sign recovery across `R` folds with `Nodup` bins `ks` and `0 ≤ Tmax`,
`estDeltaG ... k - localAverageSeq t g k` vanishes outside `ks.toFinset` and has magnitude at most
`2 * lambdaH lam h * Tmax`. -/
theorem abs_estDeltaG_sub_localAverageSeq_le {Ω lam h δ b Tmax : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hTmax : 0 ≤ Tmax)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (N : ℕ) (clusters : List (ℤ × ℤ)) (ks : List ℤ)
    (hks_nodup : ks.Nodup)
    (hlen_c : clusters.length = (moduloFoldList lam h g τ₀).length)
    (hlen_k : (moduloFoldList lam h g τ₀).length = ks.length)
    (halign : ∀ (r : ℕ) (hr : r < (moduloFoldList lam h g τ₀).length),
      let folds := moduloFoldList lam h g τ₀
      let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
      let X := asdmSampleX δ b t
      let km := (clusters[r]'(hlen_c.symm ▸ hr)).1
      let kM := (clusters[r]'(hlen_c.symm ▸ hr)).2
      let K := ks[r]'(hlen_k ▸ hr)
      estFoldSign t N X km = (folds[r]).2 ∧
        (folds[r]).1 ∈ Set.Icc (t K) (t (K + 1)) ∧
        estFoldTime t N km kM ∈ Set.Icc (t K) (t (K + 1)) ∧
        |(folds[r]).1 - estFoldTime t N km kM| ≤ Tmax) (k : ℤ) :
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    (k ∉ ks.toFinset → estDeltaG lam h δ b t N clusters k - localAverageSeq t g k = 0) ∧
      |estDeltaG lam h δ b t N clusters k - localAverageSeq t g k| ≤ 2 * lambdaH lam h * Tmax := by
  intro t
  set folds := moduloFoldList lam h g τ₀
  have hlamh_nn : 0 ≤ lambdaH lam h := (lambdaH_pos hh.le hh_lt).le
  have hsigns := moduloFoldList_sign_mem hΩ hlam hh hh_lt hg_cont hg hτ₀
  have hdiff_eq := estDeltaG_sub_localAverageSeq_eq_sum hΩ hlam hh hh_lt hδ hlamb hg_cont hg hτ₀
    hpre N clusters ks hlen_c hlen_k
    (fun r hr ↦ let a := halign r hr; ⟨a.1, a.2.1, a.2.2.1⟩) k
  dsimp only at hdiff_eq
  constructor
  · intro hnot
    rw [hdiff_eq]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hmem_ks : ks[r.1]'(hlen_k ▸ r.2) ∈ ks.toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    have hne : k ≠ ks[r.1]'(hlen_k ▸ r.2) := fun heq ↦ hnot (heq ▸ hmem_ks)
    simp [hne]
  · rw [hdiff_eq]
    by_cases hex : ∃ r : Fin folds.length, k = ks[r.1]'(hlen_k ▸ r.2)
    · obtain ⟨r₀, hr₀⟩ := hex
      have huniq : ∀ r : Fin folds.length, r ≠ r₀ → k ≠ ks[r.1]'(hlen_k ▸ r.2) := by
        intro r hne heq
        have heq_ks : ks[r.1]'(hlen_k ▸ r.2) = ks[r₀.1]'(hlen_k ▸ r₀.2) := heq.symm.trans hr₀
        have hinj := (List.nodup_iff_injective_getElem.mp hks_nodup)
          (a₁ := ⟨r.1, hlen_k ▸ r.2⟩) (a₂ := ⟨r₀.1, hlen_k ▸ r₀.2⟩) heq_ks
        exact hne (Fin.ext (by simpa using congrArg Fin.val hinj))
      rw [Finset.sum_eq_single r₀
        (fun r _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (huniq r hne))
        (fun hnot ↦ absurd (Finset.mem_univ r₀) hnot),
        ite_eq_left_iff.mpr fun h ↦ absurd hr₀ h]
      obtain ⟨_, _, _, herr⟩ := halign r₀.1 r₀.2
      have hs_abs : |(folds[r₀.1]).2| = 1 := by
        rcases hsigns _ (List.getElem_mem r₀.2) with hs1 | hs1 <;> rw [hs1] <;> norm_num
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), hs_abs, mul_one]
      exact mul_le_mul_of_nonneg_left herr (by linarith)
    · push Not at hex
      have h0 : ∑ r : Fin folds.length,
          (if k = ks[r.1]'(hlen_k ▸ r.2) then
            2 * lambdaH lam h * (folds[r.1]).2 *
              ((folds[r.1]).1 -
                estFoldTime t N (clusters[r.1]'(hlen_c.symm ▸ r.2)).1
                  (clusters[r.1]'(hlen_c.symm ▸ r.2)).2)
          else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex r)
      rw [h0, abs_zero]
      exact mul_nonneg (by linarith) hTmax

/-- `ℓ²(ℤ)` membership of the reconstructed local-integral sequence `estDeltaG` under aligned bin
containment and exact sign recovery. -/
theorem memℓp_estDeltaG {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (N : ℕ) (clusters : List (ℤ × ℤ)) (ks : List ℤ)
    (hlen_c : clusters.length = (moduloFoldList lam h g τ₀).length)
    (hlen_k : (moduloFoldList lam h g τ₀).length = ks.length)
    (halign : ∀ (r : ℕ) (hr : r < (moduloFoldList lam h g τ₀).length),
      let folds := moduloFoldList lam h g τ₀
      let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
      let X := asdmSampleX δ b t
      let km := (clusters[r]'(hlen_c.symm ▸ hr)).1
      let kM := (clusters[r]'(hlen_c.symm ▸ hr)).2
      let K := ks[r]'(hlen_k ▸ hr)
      estFoldSign t N X km = (folds[r]).2 ∧
        (folds[r]).1 ∈ Set.Icc (t K) (t (K + 1)) ∧
        estFoldTime t N km kM ∈ Set.Icc (t K) (t (K + 1))) :
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    Memℓp (estDeltaG lam h δ b t N clusters) 2 := by
  intro t
  have hmod_le := abs_moduloHysteresisOut_le hΩ hlam hh hh_lt hg_cont hg hτ₀ hpre
  have ht_asdm := isASDMTriggerSeq_asdmTriggerSeq hδ hlamb
    (intervalIntegrable_moduloHysteresisOut lam h hg_cont τ₀) hmod_le
  have ht_grid := ht_asdm.isSeparatedSamplingGrid hδ hlamb hmod_le
  let d : ℤ → ℝ := fun k ↦ estDeltaG lam h δ b t N clusters k - localAverageSeq t g k
  have hzero : ∀ k ∉ ks.toFinset, d k = 0 := fun k hk ↦ by
    have hdiff := estDeltaG_sub_localAverageSeq_eq_sum hΩ hlam hh hh_lt hδ hlamb hg_cont hg hτ₀
      hpre N clusters ks hlen_c hlen_k halign k
    dsimp only [d]
    rw [hdiff]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hmem_ks : ks[r.1]'(hlen_k ▸ r.2) ∈ ks.toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    have hne : k ≠ ks[r.1]'(hlen_k ▸ r.2) := fun heq ↦ hk (heq ▸ hmem_ks)
    simp [hne]
  have hd_sum : Summable (fun k : ℤ ↦ ‖d k‖ ^ 2) :=
    summable_of_ne_finset_zero (s := ks.toFinset) fun k hk ↦ by simp [hzero k hk]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hd_mem : Memℓp d 2 := memℓp_gen (by simpa [h2, Real.rpow_two] using hd_sum)
  have ha : Memℓp (localAverageSeq t g) 2 := memℓp_localAverageSeq ht_grid hg.memLp_two
  have heq : estDeltaG lam h δ b t N clusters = d + localAverageSeq t g := by
    ext k; simp [d]
  rw [heq]
  exact hd_mem.add ha

/-! ### Section 3: Algorithm 1 `L²` Well-Posedness, Proposition 3, and Backwards Compatibility -/

/-- Under `S₁` and `S₂⁺` (`2 ≤ N`), the MEDS Algorithm 1 difference sequence
`estDeltaG lam h δ b t N (medsClusters lam h δ b t N)` belongs to `ℓ²(ℤ)`. -/
theorem memℓp_medsEstDeltaG {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hs1 : S1Cond lam h δ b Ω N (supNorm g))
    (hs2 : S2PlusOneCond lam h δ b Ω N (supNorm g)) :
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    Memℓp (estDeltaG lam h δ b t N (medsClusters lam h δ b t N)) 2 := by
  intro t
  set folds := moduloFoldList lam h g τ₀
  have hmod_le := abs_moduloHysteresisOut_le hΩ hlam hh hh_lt hg_cont hg hτ₀ hpre
  have ht_asdm := isASDMTriggerSeq_asdmTriggerSeq hδ hlamb
    (intervalIntegrable_moduloHysteresisOut lam h hg_cont τ₀) hmod_le
  have ht_grid := ht_asdm.isSeparatedSamplingGrid hδ hlamb hmod_le
  obtain ⟨hlen_c, hrec⟩ := meds_sequential_fold_recovery hΩ hlam hh hh_lt hδ hlamb hN
    hg_cont hg hτ₀ hpre hs1 hs2
  let ks : List ℤ := folds.map (fun p ↦ foldBin t p.1)
  have hlen_k : folds.length = ks.length := by simp [ks]
  refine memℓp_estDeltaG hΩ hlam hh hh_lt hδ hlamb hg_cont hg hτ₀ hpre N
    (medsClusters lam h δ b t N) ks hlen_c hlen_k fun r hr ↦ ?_
  have hr_rec := hrec r hr
  have hkr : ks[r]'(hlen_k ▸ hr) = foldBin t (folds[r]).1 := by simp [ks]
  rw [hkr]
  exact ⟨hr_rec.estFoldSign_eq, Set.Ico_subset_Icc_self (foldBin_mem_Ico ht_grid (folds[r]).1),
    hr_rec.estFoldTime_mem⟩

private lemma meds_grid_and_memℓp {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hs1 : S1Cond lam h δ b Ω N (supNorm g))
    (hs2 : S2PlusOneCond lam h δ b Ω N (supNorm g)) :
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    IsSeparatedSamplingGrid (2 * δ / (b + lam)) (2 * δ / (b - lam)) t ∧
      Memℓp (estDeltaG lam h δ b t N (medsClusters lam h δ b t N)) 2 := by
  have hmod_le := abs_moduloHysteresisOut_le hΩ hlam hh hh_lt hg_cont hg hτ₀ hpre
  have ht_asdm := isASDMTriggerSeq_asdmTriggerSeq hδ hlamb
    (intervalIntegrable_moduloHysteresisOut lam h hg_cont τ₀) hmod_le
  have ht_grid := ht_asdm.isSeparatedSamplingGrid hδ hlamb hmod_le
  have haTilde := memℓp_medsEstDeltaG hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg hτ₀ hpre hs1 hs2
  exact ⟨ht_grid, haTilde⟩

/-- Every Algorithm 1 iterate `medsReconstructIter Ω lam h δ b t N n` is real `Ω`-band-limited
under `S₁` and `S₂⁺`. -/
theorem isRealBandLimited_medsReconstructIter {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hs1 : S1Cond lam h δ b Ω N (supNorm g))
    (hs2 : S2PlusOneCond lam h δ b Ω N (supNorm g)) (n : ℕ) :
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    IsRealBandLimited Ω (medsReconstructIter Ω lam h δ b t N n) := by
  intro t
  obtain ⟨ht_grid, haTilde⟩ := meds_grid_and_memℓp hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg
    hτ₀ hpre hs1 hs2
  exact isRealBandLimited_localAverageIter hΩ ht_grid haTilde n

/-- Every Algorithm 1 iterate `medsReconstructIter Ω lam h δ b t N n` is continuous on `ℝ` under
`S₁` and `S₂⁺`. -/
theorem continuous_medsReconstructIter {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hs1 : S1Cond lam h δ b Ω N (supNorm g))
    (hs2 : S2PlusOneCond lam h δ b Ω N (supNorm g)) (n : ℕ) :
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    Continuous (medsReconstructIter Ω lam h δ b t N n) := by
  intro t
  obtain ⟨ht_grid, haTilde⟩ := meds_grid_and_memℓp hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg
    hτ₀ hpre hs1 hs2
  exact continuous_localAverageIter hΩ ht_grid haTilde n

/-- Global `L²(ℝ)` reconstruction error bound (`prop:final_error_bound`, `eq:final_error_bound`)
for the `n`-th MEDS Algorithm 1 iterate `g̃_n`: `g̃_n ∈ B_Ω(ℝ) ∩ C⁰(ℝ)` and
`‖g - g̃_n‖_{L²} ≤ 4 λ_h (2δ) R √(Ω π) / (π (b - λ) - 2δΩ) + (2δΩ / (π (b - λ)))^(n+1) ‖g‖_{L²}`,
where `R = (moduloFoldList lam h g τ₀).length`. -/
def MedsL2ErrorBound (Ω lam h δ b τ₀ : ℝ) (N n : ℕ) (g : ℝ → ℝ)
    (hg : IsRealBandLimited Ω g) : Prop :=
  ∃ hbl : IsRealBandLimited Ω
      (medsReconstructIter Ω lam h δ b
        (asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)) N n),
    Continuous
      (medsReconstructIter Ω lam h δ b
        (asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)) N n) ∧
      ‖hg.memLp_two.toLp g -
          hbl.memLp_two.toLp
            (medsReconstructIter Ω lam h δ b
              (asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)) N n)‖ ≤
        4 * lambdaH lam h * (2 * δ) * ((moduloFoldList lam h g τ₀).length : ℝ) *
            Real.sqrt (Ω * Real.pi) /
            (Real.pi * (b - lam) - 2 * δ * Ω) +
          (2 * δ * Ω / (Real.pi * (b - lam))) ^ (n + 1) * ‖hg.memLp_two.toLp g‖

/-- Definitional unfolding of `MedsL2ErrorBound`. -/
theorem medsL2ErrorBound_def (Ω lam h δ b τ₀ : ℝ) (N n : ℕ) (g : ℝ → ℝ)
    (hg : IsRealBandLimited Ω g) :
    MedsL2ErrorBound Ω lam h δ b τ₀ N n g hg =
      (∃ hbl : IsRealBandLimited Ω
          (medsReconstructIter Ω lam h δ b
            (asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)) N n),
        Continuous
          (medsReconstructIter Ω lam h δ b
            (asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)) N n) ∧
          ‖hg.memLp_two.toLp g -
              hbl.memLp_two.toLp
                (medsReconstructIter Ω lam h δ b
                  (asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)) N n)‖ ≤
            4 * lambdaH lam h * (2 * δ) * ((moduloFoldList lam h g τ₀).length : ℝ) *
                Real.sqrt (Ω * Real.pi) /
                (Real.pi * (b - lam) - 2 * δ * Ω) +
              (2 * δ * Ω / (Real.pi * (b - lam))) ^ (n + 1) * ‖hg.memLp_two.toLp g‖) := by
  rfl

/-- Logical characterization of `MedsL2ErrorBound`. -/
@[simp, grind =]
theorem medsL2ErrorBound_iff {Ω lam h δ b τ₀ : ℝ} {N n : ℕ} {g : ℝ → ℝ}
    {hg : IsRealBandLimited Ω g} :
    MedsL2ErrorBound Ω lam h δ b τ₀ N n g hg ↔
      ∃ hbl : IsRealBandLimited Ω
          (medsReconstructIter Ω lam h δ b
            (asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)) N n),
        Continuous
          (medsReconstructIter Ω lam h δ b
            (asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)) N n) ∧
          ‖hg.memLp_two.toLp g -
              hbl.memLp_two.toLp
                (medsReconstructIter Ω lam h δ b
                  (asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)) N n)‖ ≤
            4 * lambdaH lam h * (2 * δ) * ((moduloFoldList lam h g τ₀).length : ℝ) *
                Real.sqrt (Ω * Real.pi) /
                (Real.pi * (b - lam) - 2 * δ * Ω) +
              (2 * δ * Ω / (Real.pi * (b - lam))) ^ (n + 1) * ‖hg.memLp_two.toLp g‖ := by
  rfl

/-- **Proposition 3 (`prop:final_error_bound`, `eq:final_error_bound`)**: under `S₁`, `S₂⁺`
(`2 ≤ N`), and the sub-Nyquist contraction bound `2 * δ * Ω < π * (b - lam)`, the `n`-th iterate
`g̃_n = medsReconstructIter Ω lam h δ b t N n` satisfies `MedsL2ErrorBound`, i.e.,
`g̃_n ∈ B_Ω(ℝ) ∩ C⁰(ℝ)` and
`‖g - g̃_n‖_{L²} ≤ 4 λ_h (2δ) R √(Ω π) / (π(b - λ) - 2δΩ) + (2δΩ / (π(b - λ)))^(n+1) ‖g‖_{L²}`,
where `R = (moduloFoldList lam h g τ₀).length`. -/
theorem prop_final_error_bound {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hs1 : S1Cond lam h δ b Ω N (supNorm g))
    (hs2 : S2PlusOneCond lam h δ b Ω N (supNorm g))
    (hnyq : 2 * δ * Ω < Real.pi * (b - lam)) (n : ℕ) :
    MedsL2ErrorBound Ω lam h δ b τ₀ N n g hg := by
  rw [medsL2ErrorBound_iff]
  let folds := moduloFoldList lam h g τ₀
  let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
  let gTilde := medsReconstructIter Ω lam h δ b t N n
  let Tmax : ℝ := 2 * δ / (b - lam)
  have hbc_pos : 0 < b - lam := sub_pos.mpr hlamb
  have hTmax_nn : 0 ≤ Tmax := by dsimp only [Tmax]; positivity
  have hgap : Tmax * Ω < Real.pi := by
    dsimp only [Tmax]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hbc_pos]
    linarith [hnyq]
  obtain ⟨ht_grid, haTilde⟩ := meds_grid_and_memℓp hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg
    hτ₀ hpre hs1 hs2
  have hbl : IsRealBandLimited Ω gTilde :=
    isRealBandLimited_medsReconstructIter hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg hτ₀ hpre
      hs1 hs2 n
  have hcont : Continuous gTilde :=
    continuous_medsReconstructIter hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg hτ₀ hpre hs1 hs2 n
  refine ⟨hbl, hcont, ?_⟩
  obtain ⟨hlen_c, hrec⟩ := meds_sequential_fold_recovery hΩ hlam hh hh_lt hδ hlamb hN
    hg_cont hg hτ₀ hpre hs1 hs2
  let ks : List ℤ := folds.map (fun p ↦ foldBin t p.1)
  have hlen_k : folds.length = ks.length := by simp [ks]
  have hsep_idx : ∀ (i : ℕ) (hi : i + 1 < ks.length), ks[i] + ((N : ℤ) + 1) ≤ ks[i + 1] := by
    intro i hi
    have hi1 : i + 1 < folds.length := hlen_k ▸ hi
    have hki : ks[i]'(by omega) = foldBin t (folds[i]).1 := by simp [ks]
    have hki1 : ks[i + 1] = foldBin t (folds[i + 1]).1 := by simp [ks]
    rw [hki, hki1]
    have hsep_real := S2PlusOneCond_implies_fold_separation hΩ hlam hh hh_lt hδ hlamb hN
      hg_cont hg hτ₀ hs2 hi1
    have hbin := foldBin_sub_ge_of_sub_ge ht_grid
      (foldBin_mem_Ico ht_grid (folds[i]).1) (foldBin_mem_Ico ht_grid (folds[i + 1]).1)
      (M := N + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using hsep_real)
    simpa only [Nat.cast_add, Nat.cast_one] using hbin
  have hks_nodup : ks.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    have hks_mono : ∀ {a b : ℕ} (hab : a < b) (hb : b < ks.length),
        ks[a]'(by omega) < ks[b]'hb := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ m ih =>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hm | rfl
        · have hs := hsep_idx m hb
          exact (ih hm (Nat.lt_of_succ_lt hb)).trans (by omega)
        · have hs := hsep_idx a hb
          omega
    intro i j _ hj hij
    exact (hks_mono hij hj).ne
  have halign : ∀ (r : ℕ) (hr : r < folds.length),
      let clusters := medsClusters lam h δ b t N
      let km := (clusters[r]'(hlen_c.symm ▸ hr)).1
      let kM := (clusters[r]'(hlen_c.symm ▸ hr)).2
      let K := ks[r]'(hlen_k ▸ hr)
      estFoldSign t N (asdmSampleX δ b t) km = (folds[r]).2 ∧
        (folds[r]).1 ∈ Set.Icc (t K) (t (K + 1)) ∧
        estFoldTime t N km kM ∈ Set.Icc (t K) (t (K + 1)) ∧
        |(folds[r]).1 - estFoldTime t N km kM| ≤ Tmax := by
    intro r hr
    have hr_rec := hrec r hr
    have hkr : ks[r]'(hlen_k ▸ hr) = foldBin t (folds[r]).1 := by simp [ks]
    dsimp only
    rw [hkr]
    exact ⟨hr_rec.estFoldSign_eq, Set.Ico_subset_Icc_self (foldBin_mem_Ico ht_grid (folds[r]).1),
      hr_rec.estFoldTime_mem, hr_rec.abs_sub_estFoldTime_le⟩
  have hpt := fun k : ℤ ↦ abs_estDeltaG_sub_localAverageSeq_le hΩ hlam hh hh_lt hδ hlamb
    hTmax_nn hg_cont hg hτ₀ hpre N (medsClusters lam h δ b t N) ks hks_nodup hlen_c hlen_k
    halign k
  have hpert := norm_sub_localAverageIter_of_perturbed_le hΩ ht_grid hgap hg_cont hg haTilde n
  have ha : Memℓp (localAverageSeq t g) 2 := memℓp_localAverageSeq ht_grid hg.memLp_two
  let diffSeq := estDeltaG lam h δ b t N (medsClusters lam h δ b t N) - localAverageSeq t g
  have hsupp : ∀ k ∉ ks.toFinset, diffSeq k = 0 := fun k hk ↦ (hpt k).1 hk
  have hbd : ∀ k ∈ ks.toFinset, |diffSeq k| ≤ 2 * lambdaH lam h * Tmax := fun k _ ↦ (hpt k).2
  have hsynth := norm_sincMidpointSynthesis_toLp_le_of_finset_support hΩ ht_grid (haTilde.sub ha)
    ks.toFinset hsupp hbd
  have hcard : (ks.toFinset.card : ℝ) ≤ (folds.length : ℝ) := by
    exact_mod_cast (List.toFinset_card_le ks).trans hlen_k.symm.le
  have hlamh_nn : 0 ≤ lambdaH lam h := (lambdaH_pos hh.le hh_lt).le
  have hsynth_R :
      ‖(isRealBandLimited_sincMidpointSynthesis hΩ ht_grid (haTilde.sub ha)).memLp_two.toLp
          (sincMidpointSynthesis Ω t diffSeq)‖ ≤
        (folds.length : ℝ) * (2 * lambdaH lam h * Tmax) * Real.sqrt (Ω / Real.pi) :=
    hsynth.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (by positivity)) (Real.sqrt_nonneg _))
  have h1q_pos : 0 < 1 - Tmax * Ω / Real.pi := by
    rw [sub_pos, div_lt_one Real.pi_pos]
    exact hgap
  have hden_pos : 0 < Real.pi * (b - lam) - 2 * δ * Ω := sub_pos.mpr hnyq
  have hdiv1 :
      ‖(isRealBandLimited_sincMidpointSynthesis hΩ ht_grid (haTilde.sub ha)).memLp_two.toLp
          (sincMidpointSynthesis Ω t diffSeq)‖ / (1 - Tmax * Ω / Real.pi) ≤
        (folds.length : ℝ) * (2 * lambdaH lam h * Tmax) * Real.sqrt (Ω / Real.pi) /
          (1 - Tmax * Ω / Real.pi) :=
    div_le_div_of_nonneg_right hsynth_R h1q_pos.le
  have hsqrt_id : Real.sqrt (Ω / Real.pi) * Real.pi = Real.sqrt (Ω * Real.pi) := by
    rw [Real.sqrt_div hΩ.le, Real.sqrt_mul hΩ.le, div_mul_eq_mul_div,
      div_eq_iff (Real.sqrt_pos.mpr Real.pi_pos).ne']
    calc Real.sqrt Ω * Real.pi
        = Real.sqrt Ω * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
          rw [Real.mul_self_sqrt Real.pi_pos.le]
      _ = Real.sqrt Ω * Real.sqrt Real.pi * Real.sqrt Real.pi := by ring
  have hfrac_eq :
      (folds.length : ℝ) * (2 * lambdaH lam h * Tmax) * Real.sqrt (Ω / Real.pi) /
          (1 - Tmax * Ω / Real.pi) =
        2 * lambdaH lam h * (2 * δ) * (folds.length : ℝ) * Real.sqrt (Ω * Real.pi) /
          (Real.pi * (b - lam) - 2 * δ * Ω) := by
    rw [← hsqrt_id]
    dsimp only [Tmax]
    field_simp [hbc_pos.ne', Real.pi_pos.ne', hden_pos.ne']
  have hdouble :
      2 * lambdaH lam h * (2 * δ) * (folds.length : ℝ) * Real.sqrt (Ω * Real.pi) /
          (Real.pi * (b - lam) - 2 * δ * Ω) ≤
        4 * lambdaH lam h * (2 * δ) * (folds.length : ℝ) * Real.sqrt (Ω * Real.pi) /
          (Real.pi * (b - lam) - 2 * δ * Ω) := by
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hprod_nn : 0 ≤ lambdaH lam h * (2 * δ) * (folds.length : ℝ) * Real.sqrt (Ω * Real.pi) := by
      positivity
    nlinarith
  have hq_eq : Tmax * Ω / Real.pi = 2 * δ * Ω / (Real.pi * (b - lam)) := by
    dsimp only [Tmax]
    field_simp [hbc_pos.ne', Real.pi_pos.ne']
  have htoLp_eq : hbl.memLp_two.toLp gTilde =
      (isRealBandLimited_localAverageIter hΩ ht_grid haTilde n).memLp_two.toLp
        (localAverageIter Ω t (estDeltaG lam h δ b t N (medsClusters lam h δ b t N)) n) := rfl
  rw [htoLp_eq]
  refine hpert.trans (add_le_add (hdiv1.trans (hfrac_eq ▸ hdouble)) ?_)
  rw [hq_eq]

/-- **Proposition 3 (`prop:final_error_bound`) when at least one fold occurs**: drops the separate
sub-Nyquist hypothesis `2 * δ * Ω < π * (b - lam)`, deriving it directly from `S2PlusOneCond` via
`S2Cond_implies_nyquist_of_folds_ne_nil`. -/
theorem prop_final_error_bound_of_folds_nonempty {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hne : moduloFoldList lam h g τ₀ ≠ [])
    (hs1 : S1Cond lam h δ b Ω N (supNorm g))
    (hs2 : S2PlusOneCond lam h δ b Ω N (supNorm g)) (n : ℕ) :
    MedsL2ErrorBound Ω lam h δ b τ₀ N n g hg := by
  have hs2' : S2Cond lam h δ b Ω N (supNorm g) := by
    rw [S2Cond_iff]
    rw [S2PlusOneCond_iff] at hs2
    have hsup_nn : 0 ≤ supNorm g := supNorm_nonneg g
    have hbc_pos : 0 < b - lam := sub_pos.mpr hlamb
    have hterm_nn : 0 ≤ 2 * δ * Ω * supNorm g / (b - lam) := by positivity
    nlinarith
  have hnyq := S2Cond_implies_nyquist_of_folds_ne_nil hΩ hlam hh hh_lt hlamb hN hg_cont hg hτ₀
    hne hs2'
  exact prop_final_error_bound hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg hτ₀ hpre hs1 hs2 hnyq n

/-- **Item 2 corollary of Proposition 3 (`prop:final_error_bound`)**: when at least one fold occurs
(`moduloFoldList lam h g τ₀ ≠ []`) and
`δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * (N + 1) * Ω * supNorm g)`, the full
Algorithm 1 error bound (`eq:final_error_bound`) holds unconditionally of separate `S₁`, `S₂⁺`, or
Nyquist hypotheses (since `moduloFoldList ≠ []` automatically entails `lam ≤ supNorm g`, hence
`lambdaH lam h ≤ Real.exp 1 * N * supNorm g`). -/
theorem prop_final_error_bound_of_item2 {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hδ : 0 < δ) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hne : moduloFoldList lam h g τ₀ ≠ [])
    (hδ_lt :
      δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * ((N : ℝ) + 1) * Ω * supNorm g))
    (n : ℕ) :
    MedsL2ErrorBound Ω lam h δ b τ₀ N n g hg := by
  have hsup_ge : lam ≤ supNorm g :=
    supNorm_ge_lam_of_moduloFoldList_ne_nil hΩ hlam hh.le hh_lt hg_cont hg hτ₀ hne
  have hsup_pos : 0 < supNorm g := hlam.trans_le hsup_ge
  have hreg : N = 2 ∨ lambdaH lam h ≤ Real.exp 1 * (N : ℝ) * supNorm g := by
    right
    have hlamh_le : lambdaH lam h ≤ lam := by rw [lambdaH_def]; linarith
    have he_ge : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hmul : supNorm g ≤ Real.exp 1 * (N : ℝ) * supNorm g := by
      nlinarith [mul_le_mul he_ge hN_ge zero_le_one (Real.exp_pos 1).le]
    exact (hlamh_le.trans hsup_ge).trans hmul
  obtain ⟨hs1, hs2⟩ := sufficient_conditions_item2_plusOne hΩ hlam hh hh_lt hlamb hδ hN hsup_pos
    hreg hδ_lt
  exact prop_final_error_bound_of_folds_nonempty hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg hτ₀ hpre
    hne hs1 hs2 n

private lemma supNorm_lt_of_forall_abs_lt {Ω lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hsub : ∀ u : ℝ, |g u| < lam) :
    supNorm g < lam := by
  by_cases h0 : ∀ u : ℝ, g u = 0
  · rwa [(supNorm_eq_zero_iff hg_cont hg).mpr h0]
  push Not at h0
  obtain ⟨x₀, hx₀⟩ := h0
  have hr : 0 < |g x₀| := abs_pos.mpr hx₀
  have hcocomp : Tendsto g (cocompact ℝ) (𝓝 0) := hg.tendsto_cocompact_of_continuous hg_cont
  have hmem : g ⁻¹' Set.Ioo (-|g x₀| / 2) (|g x₀| / 2) ∈ cocompact ℝ :=
    hcocomp (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨K, hK, hK_out⟩ := Filter.mem_cocompact.mp hmem
  have hx₀_mem : x₀ ∈ K := by
    by_contra hnot
    have hmem := hK_out hnot
    simp only [Set.mem_preimage, Set.mem_Ioo] at hmem
    have h1 : |g x₀| < |g x₀| / 2 := abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩
    linarith
  obtain ⟨u₀, _, hu₀_max⟩ := hK.exists_isMaxOn ⟨x₀, hx₀_mem⟩
    (continuous_abs.comp hg_cont).continuousOn
  have hbd : ∀ u : ℝ, |g u| ≤ |g u₀| := fun u ↦ by
    by_cases hu : u ∈ K
    · exact hu₀_max hu
    · have hmem := hK_out hu
      simp only [Set.mem_preimage, Set.mem_Ioo] at hmem
      have h1 : |g u| < |g x₀| / 2 := abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩
      have hx_le : |g x₀| ≤ |g u₀| := hu₀_max hx₀_mem
      linarith
  exact ((supNorm_le_iff hg_cont hg).mpr hbd).trans_lt (hsub u₀)

/-- **Backwards compatibility (`subsect:new_encoder`, line 377)**: when
`lam ≤ b - 2 * δ * Ω / π` and `∀ u, |g u| < lam`, `g` satisfies the standalone ASDM dynamic range
condition (`supNorm g < b - 2 * δ * Ω / π`), produces no folds (`moduloFoldList = []`), passes
through modulo-hysteresis unchanged (`moduloHysteresisOut = g`), produces the exact standalone
ASDM trigger sequence `t := asdmTriggerSeq δ b g`, and (whenever `2 ≤ N` and `S1Cond`) yields
empty `exceedanceFinset` / `medsClusters = []` so `medsReconstructIter` coincides identically with
`localAverageIter` and converges to `g` in `L²(ℝ)`. -/
theorem meds_backwards_compatible_of_abs_lt {Ω lam h δ b : ℝ} {g : ℝ → ℝ} (τ₀ : ℝ) {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hδ : 0 < δ)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hlamb_range : lam ≤ b - 2 * δ * Ω / Real.pi)
    (hsub : ∀ u : ℝ, |g u| < lam) :
    let t := asdmTriggerSeq δ b g
    supNorm g < lam ∧
      supNorm g < b - 2 * δ * Ω / Real.pi ∧
      moduloFoldList lam h g τ₀ = [] ∧
      moduloHysteresisOut lam h g τ₀ = g ∧
      asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀) = t ∧
      (2 ≤ N → S1Cond lam h δ b Ω N (supNorm g) →
        exceedanceFinset lam h t N (asdmSampleX δ b t) = ∅ ∧
        medsClusters lam h δ b t N = [] ∧
        estDeltaG lam h δ b t N [] = asdmCharge δ b t ∧
        (∀ n : ℕ, medsReconstructIter Ω lam h δ b t N n =
          MeasureTheory.localAverageIter Ω t (asdmCharge δ b t) n) ∧
        ∃ u : ℕ → Lp ℝ 2 volume,
          (∀ n : ℕ, (u n : ℝ → ℝ) =ᵐ[volume] medsReconstructIter Ω lam h δ b t N n) ∧
          Tendsto u atTop (𝓝 (hg.memLp_two.toLp g))) := by
  intro t
  have hsup_lt : supNorm g < lam := supNorm_lt_of_forall_abs_lt hlam hg_cont hg hsub
  have hrange : supNorm g < b - 2 * δ * Ω / Real.pi := hsup_lt.trans_le hlamb_range
  have hnil : moduloFoldList lam h g τ₀ = [] :=
    moduloFoldList_eq_nil_of_abs_lt hΩ hlam hh.le hh_lt hg_cont hg fun u _ ↦ hsub u
  have hout : moduloHysteresisOut lam h g τ₀ = g :=
    moduloHysteresisOut_eq_self_of_abs_lt hΩ hlam hh.le hh_lt hg_cont hg fun u _ ↦ hsub u
  have ht_eq : asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀) = t := by rw [hout]
  refine ⟨hsup_lt, hrange, hnil, hout, ht_eq, fun hN hs1 ↦ ?_⟩
  have hlamb : lam < b := by
    have hpos : 0 < 2 * δ * Ω / Real.pi := by positivity
    linarith [hlamb_range]
  have hτ₀ : |g τ₀| < lam := hsub τ₀
  have hpre : ∀ u ≤ τ₀, |g u| ≤ lam := fun u _ ↦ (hsub u).le
  have hG_bd : ∀ k : ℤ,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k := by
    intro k
    have hbd := S1Cond_implies_abs_nonuniformDiff_primG_lt hΩ hlam hh hh_lt hδ hlamb hN
      hg_cont hg hτ₀ hpre hs1 k
    dsimp only at hbd
    rwa [ht_eq] at hbd
  have hX : ∀ k : ℤ,
      nonuniformDiff t N (asdmSampleX δ b t) k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k := by
    intro k
    have hdiff := nonuniformDiff_asdmSampleX_moduloHysteresisOut_eq hΩ hlam hh hh_lt hδ hlamb
      (by omega : 1 ≤ N) hg_cont hg hτ₀ hpre k
    dsimp only at hdiff
    rw [ht_eq, hnil] at hdiff
    have h0 : (fun m : ℤ ↦ primFoldResidual lam h [] (t m)) = fun _ ↦ 0 :=
      funext fun m ↦ primFoldResidual_nil lam h (t m)
    rw [hdiff, h0, nonuniformDiff_zero_fun, sub_zero]
  have hexc_set_empty : exceedanceSet lam h t N (asdmSampleX δ b t) = ∅ := by
    ext k
    simp only [mem_exceedanceSet_iff, Set.mem_empty_iff_false, iff_false, not_le, hX k]
    exact hG_bd k
  have hexc_fin_empty : exceedanceFinset lam h t N (asdmSampleX δ b t) = ∅ := by
    have hfin : (exceedanceSet lam h t N (asdmSampleX δ b t)).Finite := by
      rw [hexc_set_empty]; exact Set.finite_empty
    ext k
    rw [mem_exceedanceFinset_iff hfin, hexc_set_empty]
    simp
  have hclust_empty : medsClusters lam h δ b t N = [] := by
    rw [medsClusters_def, hexc_fin_empty, sequentialClusters_empty]
  have hest_eq : estDeltaG lam h δ b t N [] = asdmCharge δ b t := by
    ext k
    rw [estDeltaG_def, estFoldResidual, estFoldsFromSeq_nil]
    have h0 : (fun m : ℤ ↦ primFoldResidual lam h [] (t m)) = fun _ ↦ 0 :=
      funext fun m ↦ primFoldResidual_nil lam h (t m)
    rw [h0, fwdDiff_const_eq_zero le_rfl, add_zero]
  have hiter_eq : ∀ n : ℕ, medsReconstructIter Ω lam h δ b t N n =
      MeasureTheory.localAverageIter Ω t (asdmCharge δ b t) n := fun n ↦ by
    ext u
    rw [medsReconstructIter_def, hclust_empty, hest_eq]
  obtain ⟨_, _, _, u, hu, htend⟩ := tendsto_asdm_localAverageIter hΩ hδ hg_cont hg hrange
  refine ⟨hexc_fin_empty, hclust_empty, hest_eq, hiter_eq, u, fun n ↦ ?_, htend⟩
  rw [hiter_eq n]
  exact (hu n).1

/-! ### Section 4: Intended-Domain Non-Vacuity Witness -/

private lemma abs_sinc_sub_ten_le_fifth {u : ℝ} (hu : u ≤ 0) :
    |2 * Real.pi * bandlimitedSinc 1 (u - 10)| ≤ 1 / 5 := by
  have hne : u - 10 ≠ 0 := by linarith
  have h10 : (10 : ℝ) ≤ |u - 10| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hdiv : |Real.sin (u - 10) / (u - 10)| ≤ 1 / 10 := by
    rw [abs_div]
    calc |Real.sin (u - 10)| / |u - 10|
        ≤ 1 / |u - 10| := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      _ ≤ 1 / 10 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h10
  have heq : 2 * Real.pi * bandlimitedSinc 1 (u - 10) =
      2 * (Real.sin (u - 10) / (u - 10)) := by
    rw [bandlimitedSinc_eq_sin_div hne, one_mul]
    field_simp [Real.pi_pos.ne', hne]
  rw [heq, abs_mul, abs_of_pos two_pos]
  linarith

/-- **Intended-domain non-vacuity witness**: exhibits concrete parameters
`Ω = 1, lam = 1, h = 1/2, b = 2, δ = 1/10000, τ₀ = 0, N = 2` and a continuous `1`-band-limited
signal `g x = 2 * π * bandlimitedSinc 1 (x - 10)` (`supNorm g = 2 > lam`, nonzero `L²` norm,
nonempty `moduloFoldList lam h g τ₀`) jointly satisfying all hypotheses of
`meds_sequential_fold_recovery` and `prop_final_error_bound_of_item2`, guaranteeing exact
cluster/sign/time recovery and geometric input error convergence
`2 * δ * Ω / (π * (b - lam)) < 1`. -/
theorem exists_meds_recovery_witness :
    ∃ (Ω lam h δ b τ₀ : ℝ) (N : ℕ) (g : ℝ → ℝ) (hg : IsRealBandLimited Ω g),
      Continuous g ∧ 0 < Ω ∧ 0 < lam ∧ 0 < h ∧ h < lam ∧ 0 < δ ∧ lam < b ∧ 2 ≤ N ∧
        supNorm g = 2 ∧ lam < supNorm g ∧
        |g τ₀| < lam ∧ (∀ u ≤ τ₀, |g u| ≤ lam) ∧
        1 ≤ (moduloFoldList lam h g τ₀).length ∧
        S1Cond lam h δ b Ω N (supNorm g) ∧
        S2PlusOneCond lam h δ b Ω N (supNorm g) ∧
        2 * δ * Ω < Real.pi * (b - lam) ∧
        0 < ‖hg.memLp_two.toLp g‖ ∧
        ∀ n : ℕ, MedsL2ErrorBound Ω lam h δ b τ₀ N n g hg := by
  let Ω : ℝ := 1
  let lam : ℝ := 1
  let h : ℝ := 1 / 2
  let δ : ℝ := 1 / 10000
  let b : ℝ := 2
  let τ₀ : ℝ := 0
  let N : ℕ := 2
  let g : ℝ → ℝ := fun x ↦ 2 * Real.pi * bandlimitedSinc 1 (x - 10)
  have hΩ : 0 < Ω := zero_lt_one
  have hlam : 0 < lam := zero_lt_one
  have hh : 0 < h := by dsimp only [h]; norm_num
  have hh_lt : h < lam := by dsimp only [h, lam]; norm_num
  have hδ : 0 < δ := by dsimp only [δ]; norm_num
  have hlamb : lam < b := by dsimp only [lam, b]; norm_num
  have hN : 2 ≤ N := le_rfl
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_bandlimitedSinc 1).comp (continuous_id.sub continuous_const))
  have hg_bl : IsRealBandLimited Ω g :=
    (isRealBandLimited_bandlimitedSinc_sub zero_le_one 10).smul (2 * Real.pi)
  have hsup : supNorm g = 2 := by
    refine le_antisymm ?_ ?_
    · rw [supNorm_le_iff hg_cont hg_bl]
      intro x
      dsimp only [g]
      rw [bandlimitedSinc_apply, one_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_pos (div_pos one_pos Real.pi_pos)]
      have h1 : 2 * Real.pi * (1 / Real.pi * |Real.sinc (x - 10)|) = 2 * |Real.sinc (x - 10)| := by
        field_simp [Real.pi_pos.ne']
      rw [h1]
      linarith [Real.abs_sinc_le_one (x - 10)]
    · have hg10 : g 10 = 2 := by
        dsimp only [g]
        rw [bandlimitedSinc_apply, sub_self, mul_zero, Real.sinc_zero]
        field_simp [Real.pi_pos.ne']
      have habs10 : |g 10| = 2 := by rw [hg10]; norm_num
      exact habs10 ▸ abs_le_supNorm hg_cont hg_bl 10
  have hpre : ∀ u ≤ τ₀, |g u| ≤ lam := fun u hu ↦
    (abs_sinc_sub_ten_le_fifth hu).trans (by dsimp only [lam]; norm_num)
  have hτ₀ : |g τ₀| < lam :=
    (abs_sinc_sub_ten_le_fifth (le_rfl : τ₀ ≤ 0)).trans_lt (by dsimp only [lam]; norm_num)
  have hne : moduloFoldList lam h g τ₀ ≠ [] := by
    intro hnil
    have hres10 : moduloResidual lam h g τ₀ 10 = 0 := by
      rw [moduloResidual_def, hnil, foldResidual_nil]
    have hout10 : moduloHysteresisOut lam h g τ₀ 10 = g 10 := by
      rw [moduloHysteresisOut_def, hres10, sub_zero]
    have hle10 := abs_moduloHysteresisOut_le_of_ge hΩ hlam hh hh_lt hg_cont hg_bl hτ₀
      (by dsimp only [τ₀]; norm_num : τ₀ ≤ 10)
    have hg10 : g 10 = 2 := by
      dsimp only [g]
      rw [bandlimitedSinc_apply, sub_self, mul_zero, Real.sinc_zero]
      field_simp [Real.pi_pos.ne']
    rw [hout10, hg10] at hle10
    dsimp only [lam] at hle10
    norm_num at hle10
  have hfold_pos : 1 ≤ (moduloFoldList lam h g τ₀).length :=
    Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
  have hC : asdmRatioC lam b = 3 := by
    rw [asdmRatioC_def]
    dsimp only [lam, b]
    norm_num
  have hlamh : lambdaH lam h = 3 / 4 := by
    rw [lambdaH_def]
    dsimp only [lam, h]
    norm_num
  have hhstar : hStar lam h = 1 / 2 := hStar_eq_left hh_lt.le
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hkap_eq : kappaFactor lam h b N = 1 / (18 * (Real.exp 1) ^ 2) := by
    rw [kappaFactor_def, hlamh, hhstar, hC]
    dsimp only [N]
    simp only [Nat.cast_ofNat]
    have hexp : (2 : ℝ) + 1 / ((2 : ℝ) - 1) = 3 := by norm_num
    rw [hexp, show (3 : ℝ) ^ (3 : ℝ) = 27 by norm_num]
    have hdiv_eq : (3 / 4 : ℝ) / ((Real.exp 1) ^ 2 * (1 / 2) * 27) =
        1 / (18 * (Real.exp 1) ^ 2) := by ring
    rw [hdiv_eq]
    have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact min_eq_right (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hδ_lt : δ < (b - lam) * hStar lam h * kappaFactor lam h b N /
      (2 * ((N : ℝ) + 1) * Ω * supNorm g) := by
    rw [hhstar, hkap_eq, hsup]
    dsimp only [δ, b, lam, N, Ω]
    simp only [Nat.cast_ofNat]
    have hrhs : (2 - 1) * (1 / 2) * (1 / (18 * (Real.exp 1) ^ 2)) / (2 * ((2 : ℝ) + 1) * 1 * 2) =
        1 / (432 * (Real.exp 1) ^ 2) := by ring
    rw [hrhs, lt_div_iff₀ (by positivity)]
    have hexp2 : (Real.exp 1) ^ 2 < 9 := by nlinarith
    linarith
  obtain ⟨hs1, hs2⟩ := sufficient_conditions_item2_plusOne hΩ hlam hh hh_lt hlamb hδ hN
    (by rw [hsup]; norm_num) (Or.inl rfl) hδ_lt
  have hnyq : 2 * δ * Ω < Real.pi * (b - lam) := by
    dsimp only [δ, Ω, b, lam]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    linarith
  have hlp_pos : 0 < ‖hg_bl.memLp_two.toLp g‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hae0 : g =ᵐ[volume] 0 := by
      filter_upwards [hg_bl.memLp_two.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)]
        with x h1 h2
      change (hg_bl.memLp_two.toLp g) x = g x at h1
      rw [← h1, hzero, h2]
    have hg0 : g 10 = 0 :=
      congrFun ((hg_cont.ae_eq_iff_eq volume continuous_const).mp hae0) 10
    have hg10 : g 10 = 2 := by
      dsimp only [g]
      rw [bandlimitedSinc_apply, sub_self, mul_zero, Real.sinc_zero]
      field_simp [Real.pi_pos.ne']
    linarith
  refine ⟨Ω, lam, h, δ, b, τ₀, N, g, hg_bl, hg_cont, hΩ, hlam, hh, hh_lt, hδ, hlamb, hN,
    hsup, by rw [hsup]; dsimp only [lam]; norm_num, hτ₀, hpre, hfold_pos, hs1, hs2, hnyq,
    hlp_pos, fun n ↦ ?_⟩
  exact prop_final_error_bound_of_item2 hΩ hlam hh hh_lt hδ hlamb hN hg_cont hg_bl hτ₀ hpre hne
    hδ_lt n

end Papers.arxiv_2208_10234
