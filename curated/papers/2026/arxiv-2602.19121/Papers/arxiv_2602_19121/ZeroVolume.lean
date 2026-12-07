module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Függer, Thomas Nowak, "Asymptotic
   Subspace Consensus in Dynamic Networks", arXiv:2602.19121, https://arxiv.org/abs/2602.19121.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19121.HalfspaceDistance
public import Papers.arxiv_2602_19121.RootedToBroadcastable
public import Papers.arxiv_2602_19121.Symmetrization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Convergence to Zero Volume and Dimension Reduction by One

Formalization of the volume-contraction and dimension-reduction results of Section 5.2
(`lem:contract`, `lem:convex:zero:hyperplane`, `thm:poss`, and `cor:bound`, `main.tex:891-1100`)
of Függer and Nowak, "Asymptotic Subspace Consensus in Dynamic Networks" (`arXiv:2602.19121`).

## Main results

* `Papers.arxiv_2602_19121.volume_poly_contract` and
  `Papers.arxiv_2602_19121.volume_poly_div_contract`: Lemma (`lem:contract`,
  `main.tex:899-1036`), proved via Steiner-type symmetrization and the Brunn–Minkowski
  inequality from `TauCeti`.
* `Papers.arxiv_2602_19121.convex_volume_zero_iff_subset_hyperplane`: Lemma
  (`lem:convex:zero:hyperplane`, `main.tex:1041-1072`).
* `Papers.arxiv_2602_19121.solves_codim_one_of_broadcastable` and
  `Papers.arxiv_2602_19121.volume_poly_le_of_log_bound`: Theorem 6 (`thm:poss`,
  `main.tex:687-691`).
* `Papers.arxiv_2602_19121.cor_bound_alphaSafe_rooted`,
  `Papers.arxiv_2602_19121.cor_bound_relayAlgorithm_rooted`,
  `Papers.arxiv_2602_19121.cor_bound_relayAlgorithm_volume_rate_macro`, and
  `Papers.arxiv_2602_19121.cor_bound_relayAlgorithm_volume_rate`: Corollary 12 (`cor:bound`,
  `main.tex:1093-1098`), together with `cor_bound_unrounded_counterexample` witnessing the
  macro-round rounding boundary documented in `README.md`.
-/

namespace Papers.arxiv_2602_19121

open MeasureTheory
open scoped Pointwise

public section

/-! ### Lemma `lem:contract` (`main.tex:899-1036`): Volume Contraction in One Round -/

/-- Existence of a unit normal vector `u₀` orthogonal to all differences `E.val t j - a₀`
for `j ∈ M`, whenever `0 < M.card ≤ d`. -/
private theorem exists_unit_normal_of_card_le {n d : ℕ} (E : AveragingExec n d)
    (t : ℕ) {M : Finset (Fin n)} (hMne : M.Nonempty) (hMcard : M.card ≤ d) :
    ∃ (a₀ u₀ : Vec d), a₀ ∈ E.poly t ∧ ‖u₀‖ = 1 ∧
      ∀ j ∈ M, inner ℝ (E.val t j - a₀) u₀ = 0 := by
  classical
  obtain ⟨p₀, hp₀⟩ := hMne
  let a₀ : Vec d := E.val t p₀
  let S : Finset (Vec d) := (M.erase p₀).image fun j ↦ E.val t j - a₀
  let W : Submodule ℝ (Vec d) := Submodule.span ℝ (S : Set (Vec d))
  have hScard : S.card < d := by
    calc
      S.card ≤ (M.erase p₀).card := Finset.card_image_le
      _ = M.card - 1 := Finset.card_erase_of_mem hp₀
      _ < d := by
        have hpos : 0 < M.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
        omega
  have hWfin : Module.finrank ℝ W < Module.finrank ℝ (Vec d) := by
    calc
      Module.finrank ℝ W ≤ S.card :=
        (finrank_span_le_card (R := ℝ) (S : Set (Vec d))).trans_eq (by simp)
      _ < d := hScard
      _ = Module.finrank ℝ (Vec d) := by simp
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hWfin
    exact lt_irrefl _ hWfin
  have hWperp_ne_bot : Wᗮ ≠ ⊥ := by
    intro hbot
    apply hW_ne_top
    have := congrArg Submodule.orthogonal hbot
    simpa using this
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWperp_ne_bot
  let u₀ : Vec d := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  refine ⟨a₀, u₀, E.val_mem_poly t p₀, hu₀_norm, fun j hj ↦ ?_⟩
  by_cases hjp : j = p₀
  · subst hjp
    simp [a₀]
  · have hmemW : E.val t j - a₀ ∈ W :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨j, Finset.mem_erase.mpr ⟨hjp, hj⟩, rfl⟩))
    have hinner : inner ℝ (E.val t j - a₀) v = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmemW hvW
    rw [show u₀ = ‖v‖⁻¹ • v from rfl, inner_smul_right, hinner, mul_zero]

private theorem inner_eq_zero_on_subsetPoly {n d : ℕ} (E : AveragingExec n d) (t : ℕ)
    {M : Finset (Fin n)} {a₀ u₀ : Vec d}
    (hMorth : ∀ j ∈ M, inner ℝ (E.val t j - a₀) u₀ = 0) :
    ∀ p ∈ E.subsetPoly M t, inner ℝ (p - a₀) u₀ = 0 := by
  have hconv : Convex ℝ {x : Vec d | inner ℝ (x - a₀) u₀ = 0} := by
    intro x hx y hy a b _ _ hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hcomb : a • x + b • y - a₀ = a • (x - a₀) + b • (y - a₀) := by
      calc
        a • x + b • y - a₀ = a • x + b • y - (a + b) • a₀ := by rw [hab, one_smul]
        _ = a • (x - a₀) + b • (y - a₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, hx, hy]
    ring
  refine convexHull_min ?_ hconv
  rintro _ ⟨j, hj, rfl⟩
  exact hMorth j hj

private theorem inner_le_on_poly {n d : ℕ} (E : AveragingExec n d) (t : ℕ)
    {a₀ u₀ : Vec d} {h : ℝ} (hbd : ∀ j : Fin n, inner ℝ (E.val t j - a₀) u₀ ≤ h) :
    ∀ x ∈ E.poly t, inner ℝ (x - a₀) u₀ ≤ h := by
  have hconv : Convex ℝ {x : Vec d | inner ℝ (x - a₀) u₀ ≤ h} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hcomb : a • x + b • y - a₀ = a • (x - a₀) + b • (y - a₀) := by
      calc
        a • x + b • y - a₀ = a • x + b • y - (a + b) • a₀ := by rw [hab, one_smul]
        _ = a • (x - a₀) + b • (y - a₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    calc
      a * inner ℝ (x - a₀) u₀ + b * inner ℝ (y - a₀) u₀
          ≤ a * h + b * h := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
      _ = h := by rw [← add_mul, hab, one_mul]
  refine convexHull_min ?_ hconv
  rintro _ ⟨j, rfl⟩
  exact hbd j

private lemma nonempty_of_pos_le_weight_sum {n d : ℕ} (hn : 0 < n) (E : AveragingExec n d)
    (t : ℕ) {M : Finset (Fin n)} {α : ℝ} (hα : 0 < α)
    (hMwt : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j) : M.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have h0 := hMwt ⟨0, hn⟩
  rw [hempty, Finset.sum_empty] at h0
  linarith

private theorem inner_le_one_sub_alpha_on_poly_succ {n d : ℕ} (hn : 0 < n) (E : AveragingExec n d)
    (t : ℕ) (M : Finset (Fin n)) {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h)
    (hMwt : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j)
    {a₀ u₀ : Vec d} (hu₀ : ‖u₀‖ = 1)
    (hMorth : ∀ j ∈ M, inner ℝ (E.val t j - a₀) u₀ = 0)
    (hbd : ∀ j : Fin n, inner ℝ (E.val t j - a₀) u₀ ≤ h) :
    ∀ x ∈ E.poly (t + 1), inner ℝ (x - a₀) u₀ ≤ (1 - α) * h := by
  have hv_ne : -u₀ ≠ 0 := by
    intro heq
    have : u₀ = 0 := neg_eq_zero.mp heq
    rw [this, norm_zero] at hu₀
    norm_num at hu₀
  have hnorm_neg : ‖-u₀‖ = 1 := by rw [norm_neg, hu₀]
  have hMne : M.Nonempty := nonempty_of_pos_le_weight_sum hn E t hα hMwt
  let q : Vec d := a₀ + h • u₀
  let H : Set (Vec d) := openHalfspace q (-u₀)
  have hHne : H.Nonempty := openHalfspace_nonempty q hv_ne
  have hinner_H : ∀ x : Vec d, inner ℝ (x - q) (-u₀) = h - inner ℝ (x - a₀) u₀ := by
    intro x
    have hsub : x - q = (x - a₀) - h • u₀ := by dsimp only [q]; abel
    rw [hsub, inner_neg_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu₀]
    ring
  have hdisj : Disjoint (E.valSet t) H := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ hjH
    rw [mem_openHalfspace_iff, hinner_H] at hjH
    linarith [hbd j]
  have hdist_PM : h ≤ setDist (E.subsetPoly M t) H := by
    refine le_setDist_of_forall_singleton (E.subsetPoly_nonempty hMne t) hHne fun p hp ↦ ?_
    have hp0 : inner ℝ (p - a₀) u₀ = 0 := inner_eq_zero_on_subsetPoly E t hMorth p hp
    have hp_notH : p ∉ H := by
      rw [mem_openHalfspace_iff, hinner_H, hp0]
      linarith
    rw [setDist_singleton_openHalfspace hv_ne hp_notH, hinner_H, hp0, hnorm_neg]
    linarith
  have hzone := halfspace_zone_of_subset hn E t M hα hMwt hv_ne hdisj
  have hbound_succ : ∀ i : Fin n, inner ℝ (E.val (t + 1) i - a₀) u₀ ≤ (1 - α) * h := by
    intro i
    have hi_le_h : inner ℝ (E.val (t + 1) i - a₀) u₀ ≤ h :=
      inner_le_on_poly E t hbd (E.val (t + 1) i) (E.val_succ_mem_poly t i)
    have hi_notH : E.val (t + 1) i ∉ H := by
      rw [mem_openHalfspace_iff, hinner_H]
      linarith
    have hdist_i : setDist {E.val (t + 1) i} H = h - inner ℝ (E.val (t + 1) i - a₀) u₀ := by
      rw [setDist_singleton_openHalfspace hv_ne hi_notH, hinner_H, hnorm_neg, div_one]
    have hle : α * h ≤ h - inner ℝ (E.val (t + 1) i - a₀) u₀ := by
      calc
        α * h ≤ α * setDist (E.subsetPoly M t) H :=
          mul_le_mul_of_nonneg_left hdist_PM hα.le
        _ ≤ setDist (E.valSet (t + 1)) H := hzone
        _ ≤ setDist {E.val (t + 1) i} H :=
          setDist_le_singleton_left (E.val_mem_valSet (t + 1) i) hHne
        _ = h - inner ℝ (E.val (t + 1) i - a₀) u₀ := hdist_i
    linarith
  exact inner_le_on_poly E (t + 1) hbound_succ

/-- Positive half-space volume contraction for `d = m + 1 ≥ 2` (`m ≥ 1`) along any unit normal `u₀`
orthogonal to `P_M(t)`. -/
private theorem volume_pos_halfspace_contract_succ {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : AveragingExec n (m + 1)) (t : ℕ) (M : Finset (Fin n)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hMwt : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j)
    {a₀ u₀ : Vec (m + 1)} (hu₀ : ‖u₀‖ = 1)
    (hMorth : ∀ j ∈ M, inner ℝ (E.val t j - a₀) u₀ = 0)
    (ha₀_mem : a₀ ∈ E.poly t) :
    volume.real (E.poly (t + 1) ∩ {x : Vec (m + 1) | 0 < inner ℝ (x - a₀) u₀}) ≤
      (1 - α ^ (m + 1)) *
        volume.real (E.poly t ∩ {x : Vec (m + 1) | 0 < inner ℝ (x - a₀) u₀}) := by
  let Apos : Set (Vec (m + 1)) := {x | 0 < inner ℝ (x - a₀) u₀}
  change volume.real (E.poly (t + 1) ∩ Apos) ≤ (1 - α ^ (m + 1)) * volume.real (E.poly t ∩ Apos)
  -- Extend `u₀` to an orthonormal basis `b` with `b 0 = u₀`.
  have hfin : Module.finrank ℝ (Vec (m + 1)) = Fintype.card (Fin (m + 1)) := by simp
  have horth : Orthonormal ℝ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict
      (fun _ ↦ u₀)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    have hij : (⟨i, hi⟩ : ({(0 : Fin (m + 1))} : Set (Fin (m + 1)))) = ⟨j, hj⟩ :=
      Subtype.ext (hi.trans hj.symm)
    simp only [hij, ↓reduceIte, Set.domRestrict_apply, real_inner_self_eq_norm_sq, hu₀, one_pow]
  obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hfin horth
  have hb_zero : b 0 = u₀ := hb0 0 (Set.mem_singleton 0)
  -- Affine isometry `Φ(x) = b.repr (x - a₀)` preserving Lebesgue volume.
  let eΦ : Vec (m + 1) ≃ₜ Vec (m + 1) := (Homeomorph.subRight a₀).trans b.repr.toHomeomorph
  let Φ : Vec (m + 1) → Vec (m + 1) := eΦ
  have hΦ_apply : ∀ x, Φ x = b.repr (x - a₀) := fun _ ↦ rfl
  have hΦ_fst : ∀ x : Vec (m + 1), (Φ x) 0 = inner ℝ (x - a₀) u₀ := by
    intro x
    simp only [hΦ_apply, OrthonormalBasis.repr_apply_apply, hb_zero, real_inner_comm]
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    have htr : MeasurePreserving (fun x : Vec (m + 1) ↦ x + (-a₀)) volume volume :=
      measurePreserving_add_right volume (-a₀)
    have heq : Φ = b.repr ∘ fun x ↦ x + (-a₀) := by
      funext x
      simp [hΦ_apply, sub_eq_add_neg]
    rw [heq]
    exact b.measurePreserving_repr.comp htr
  have hΦ_vol : ∀ S : Set (Vec (m + 1)), MeasurableSet S →
      volume.real (Φ '' S) = volume.real S := by
    intro S hS
    have himg : Φ '' S = eΦ.symm ⁻¹' S := eΦ.image_eq_preimage_symm S
    have hSm : MeasurableSet (Φ '' S) := himg ▸ eΦ.symm.continuous.measurable hS
    rw [measureReal_def, measureReal_def, ← hΦ_mp.measure_preimage hSm.nullMeasurableSet,
      Set.preimage_image_eq S eΦ.injective]
  let Q : Set (Vec (m + 1)) := Φ '' E.poly t
  let Q' : Set (Vec (m + 1)) := Φ '' E.poly (t + 1)
  let Hpos : Set (Vec (m + 1)) := {z | 0 < z 0}
  have hApos_meas : MeasurableSet Apos :=
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner
      continuous_const)).measurableSet
  have hQ_compact : IsCompact Q := (E.poly_isCompact t).image eΦ.continuous
  have hQ_meas : MeasurableSet Q := hQ_compact.isClosed.measurableSet
  have hQ_fin : volume Q ≠ ⊤ := hQ_compact.measure_lt_top.ne
  have hQ_conv : Convex ℝ Q := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, (E.poly_convex t) hx hy ha hb hab, ?_⟩
    simp only [hΦ_apply, ← map_smul, ← map_add]
    congr 1
    calc
      a • x + b • y - a₀ = a • x + b • y - (a + b) • a₀ := by rw [hab, one_smul]
      _ = a • (x - a₀) + b • (y - a₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hQ'_sub : Q' ⊆ Q := Set.image_mono (E.poly_succ_subset t)
  have hvol_eq : volume.real (E.poly t ∩ Apos) = volume.real (Q ∩ Hpos) := by
    have himg : Φ '' (E.poly t ∩ Apos) = Q ∩ Hpos := by
      ext z
      constructor
      · rintro ⟨x, ⟨hxP, hxA⟩, rfl⟩
        refine ⟨⟨x, hxP, rfl⟩, ?_⟩
        change 0 < (Φ x) 0
        rw [hΦ_fst]
        exact hxA
      · rintro ⟨⟨x, hxP, rfl⟩, hzH⟩
        refine ⟨x, ⟨hxP, ?_⟩, rfl⟩
        change 0 < inner ℝ (x - a₀) u₀
        rw [← hΦ_fst]
        exact hzH
    rw [← himg, hΦ_vol _ ((E.poly_isCompact t).isClosed.measurableSet.inter hApos_meas)]
  have hvol'_eq : volume.real (E.poly (t + 1) ∩ Apos) = volume.real (Q' ∩ Hpos) := by
    have himg : Φ '' (E.poly (t + 1) ∩ Apos) = Q' ∩ Hpos := by
      ext z
      constructor
      · rintro ⟨x, ⟨hxP, hxA⟩, rfl⟩
        refine ⟨⟨x, hxP, rfl⟩, ?_⟩
        change 0 < (Φ x) 0
        rw [hΦ_fst]
        exact hxA
      · rintro ⟨⟨x, hxP, rfl⟩, hzH⟩
        refine ⟨x, ⟨hxP, ?_⟩, rfl⟩
        change 0 < inner ℝ (x - a₀) u₀
        rw [← hΦ_fst]
        exact hzH
    rw [← himg, hΦ_vol _ ((E.poly_isCompact (t + 1)).isClosed.measurableSet.inter hApos_meas)]
  rw [hvol_eq, hvol'_eq]
  -- Maximum first coordinate `h = max_{j} ⟪x_j(t) - a₀, u₀⟫ ≥ 0`.
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  let vals : Finset ℝ := Finset.univ.image fun j : Fin n ↦ inner ℝ (E.val t j - a₀) u₀
  let h : ℝ := vals.max' (Finset.image_nonempty.mpr huniv_ne)
  have hbd : ∀ j : Fin n, inner ℝ (E.val t j - a₀) u₀ ≤ h := fun j ↦
    Finset.le_max' vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hQ_le_h : ∀ z ∈ Q, z 0 ≤ h := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hΦ_fst]
    exact inner_le_on_poly E t hbd x hx
  have hzero_Q : (0 : Vec (m + 1)) ∈ Q := ⟨a₀, ha₀_mem, by simp [hΦ_apply]⟩
  have hh_nonneg : 0 ≤ h := by simpa using hQ_le_h 0 hzero_Q
  have hex_max : ∃ z_max ∈ Q, z_max 0 = h := by
    have hmem : h ∈ vals := Finset.max'_mem vals _
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨Φ (E.val t j), ⟨E.val t j, E.val_mem_poly t j, rfl⟩, by rw [hΦ_fst, hj]⟩
  obtain ⟨z_max, hzmax_Q, hzmax_0⟩ := hex_max
  -- Case 1: `h = 0` (then `Q ∩ Hpos = ∅`).
  rcases eq_or_lt_of_le hh_nonneg with hh0 | hh_pos
  · have hempty : Q ∩ Hpos = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzQ hzH
      have := hQ_le_h z hzQ
      simp only [Hpos, Set.mem_ofPred_eq] at hzH
      linarith
    have hempty' : Q' ∩ Hpos = ∅ :=
      Set.eq_empty_of_subset (Set.inter_subset_inter_left Hpos hQ'_sub) hempty
    simp [hempty, hempty']
  -- Upper bound on `Q'`: every `z ∈ Q'` satisfies `z 0 ≤ (1 - α) * h`.
  have hQ'_le : ∀ z ∈ Q', z 0 ≤ (1 - α) * h := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hΦ_fst]
    exact inner_le_one_sub_alpha_on_poly_succ hn E t M hα0 hh_nonneg hMwt hu₀ hMorth hbd x hx
  -- Case 2: `α = 1` (then `Q' ∩ Hpos = ∅`).
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · have hempty' : Q' ∩ Hpos = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzQ' hzH
      have := hQ'_le z hzQ'
      simp only [Hpos, Set.mem_ofPred_eq] at hzH
      linarith
    simp [hempty']
  -- Case 3: `0 < h` and `0 < α < 1`. Apply Steiner symmetrization + Brunn–Minkowski.
  have hCpos : 0 < unitBallVolConst m := unitBallVolConst_pos m
  obtain ⟨R_bd, hQ_bd⟩ := hQ_compact.isBounded.subset_closedBall (0 : Vec (m + 1))
  have hslice_meas : ∀ ξ : ℝ, MeasurableSet (firstSlice Q ξ) := fun ξ ↦
    (hQ_compact.isClosed.preimage (continuous_splitFirstEquiv_symm_right ξ)).measurableSet
  have hslice_fin : ∀ ξ : ℝ, volume (firstSlice Q ξ) ≠ ⊤ := fun ξ ↦ by
    have hsub : firstSlice Q ξ ⊆ Metric.closedBall (0 : Vec m) R_bd := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : (splitFirstEquiv m).symm (ξ, y) ∈ Metric.closedBall (0 : Vec (m + 1)) R_bd :=
        hQ_bd hy
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact (norm_le_splitFirstEquiv_symm ξ y).trans h1
    exact (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top).ne
  have hslice_ne : ∀ ξ ∈ Set.Icc 0 h, (firstSlice Q ξ).Nonempty := by
    intro ξ hξ
    let s : ℝ := ξ / h
    have hs0 : 0 ≤ s := div_nonneg hξ.1 hh_pos.le
    have h1s0 : 0 ≤ 1 - s := by
      have : s ≤ 1 := (div_le_one hh_pos).mpr hξ.2
      linarith
    have hz_mem : (1 - s) • (0 : Vec (m + 1)) + s • z_max ∈ Q :=
      hQ_conv hzero_Q hzmax_Q h1s0 hs0 (by ring)
    refine ⟨(splitFirstEquiv m ((1 - s) • (0 : Vec (m + 1)) + s • z_max)).2, ?_⟩
    have hfst : (splitFirstEquiv m ((1 - s) • (0 : Vec (m + 1)) + s • z_max)).1 = ξ := by
      rw [splitFirstEquiv_fst, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, hzmax_0]
      dsimp only [s]
      exact div_mul_cancel₀ ξ hh_pos.ne'
    change (splitFirstEquiv m).symm (ξ, _) ∈ Q
    rw [← hfst]
    simpa only [Prod.mk.eta, MeasurableEquiv.symm_apply_apply] using hz_mem
  let r : ℝ → ℝ := fun ξ ↦ (volume.real (firstSlice Q ξ) / unitBallVolConst m) ^ ((m : ℝ)⁻¹)
  have hr_nn : ∀ ξ : ℝ, 0 ≤ r ξ := fun ξ ↦
    Real.rpow_nonneg (div_nonneg measureReal_nonneg hCpos.le) _
  have hr_meas : Measurable r := by
    have hSm : MeasurableSet ((splitFirstEquiv m).symm ⁻¹' Q) :=
      (splitFirstEquiv m).symm.measurable hQ_meas
    have hvol_m : Measurable fun ξ : ℝ ↦ volume (firstSlice Q ξ) :=
      measurable_measure_prodMk_left hSm
    exact (hvol_m.ennreal_toReal.div_const (unitBallVolConst m)).pow_const ((m : ℝ)⁻¹)
  have hr_pow : ∀ ξ : ℝ, unitBallVolConst m * r ξ ^ m = volume.real (firstSlice Q ξ) := by
    intro ξ
    dsimp only [r]
    rw [Real.rpow_inv_natCast_pow (div_nonneg measureReal_nonneg hCpos.le) hm.ne',
      mul_div_cancel₀ _ hCpos.ne']
  have hr_conc : ConcaveOn ℝ (Set.Icc 0 h) r := by
    refine ⟨convex_Icc 0 h, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsub : a • firstSlice Q x + b • firstSlice Q y ⊆ firstSlice Q (a * x + b * y) := by
      rintro _ ⟨u, ⟨u', hu', rfl⟩, v, ⟨v', hv', rfl⟩, rfl⟩
      change (splitFirstEquiv m).symm (a * x + b * y, a • u' + b • v') ∈ Q
      rw [splitFirstEquiv_symm_linear]
      exact hQ_conv hu' hv' ha hb hab
    have hfin_sum : volume (a • firstSlice Q x + b • firstSlice Q y) ≠ ⊤ :=
      ne_top_of_le_ne_top (hslice_fin (a * x + b * y)) (measure_mono hsub)
    have hfin_dim : Module.finrank ℝ (Vec m) ≠ 0 := by
      simp only [finrank_euclideanSpace_fin]
      exact hm.ne'
    have hbm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hfin_dim
      (hslice_ne x hx) (hslice_ne y hy) (hslice_meas y).nullMeasurableSet ha hb hfin_sum
    simp only [finrank_euclideanSpace_fin] at hbm
    have hmono : volume.real (a • firstSlice Q x + b • firstSlice Q y) ^ ((m : ℝ)⁻¹) ≤
        volume.real (firstSlice Q (a * x + b * y)) ^ ((m : ℝ)⁻¹) :=
      Real.rpow_le_rpow measureReal_nonneg
        (measureReal_mono hsub (hslice_fin (a * x + b * y))) (by positivity)
    have hbm' : a * volume.real (firstSlice Q x) ^ ((m : ℝ)⁻¹) +
        b * volume.real (firstSlice Q y) ^ ((m : ℝ)⁻¹) ≤
        volume.real (firstSlice Q (a * x + b * y)) ^ ((m : ℝ)⁻¹) := hbm.trans hmono
    have hCinv_pos : 0 < unitBallVolConst m ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos hCpos _
    have hr_div : ∀ ξ : ℝ, r ξ =
        volume.real (firstSlice Q ξ) ^ ((m : ℝ)⁻¹) / unitBallVolConst m ^ ((m : ℝ)⁻¹) := fun ξ ↦
      Real.div_rpow measureReal_nonneg hCpos.le _
    simp only [smul_eq_mul, hr_div]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hbm' hCinv_pos.le
  have hvol_slab : ∀ u : ℝ, 0 ≤ u → u ≤ h →
      volume.real (Q ∩ {z : Vec (m + 1) | z 0 ∈ Set.Ioc 0 u}) =
        ∫ ξ in (0 : ℝ)..u, unitBallVolConst m * r ξ ^ m := by
    intro u hu0 huh
    have hslab_meas : MeasurableSet (Q ∩ {z : Vec (m + 1) | z 0 ∈ Set.Ioc 0 u}) :=
      hQ_meas.inter (measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ 0).measurable)
    have hint_u : IntervalIntegrable (fun ξ ↦ unitBallVolConst m * r ξ ^ m) volume 0 u :=
      (intervalIntegrable_pow_of_concave hh_pos le_rfl hu0 huh hr_meas hr_conc
        (fun ξ _ ↦ hr_nn ξ) m).const_mul _
    have hvol_u : volume (Q ∩ {z : Vec (m + 1) | z 0 ∈ Set.Ioc 0 u}) =
        ENNReal.ofReal (∫ ξ in (0 : ℝ)..u, unitBallVolConst m * r ξ ^ m) := by
      rw [volume_eq_lintegral_firstSlice hslab_meas]
      have hslice_slab : (fun ξ : ℝ ↦
          volume (firstSlice (Q ∩ {z : Vec (m + 1) | z 0 ∈ Set.Ioc 0 u}) ξ)) =
          (Set.Ioc 0 u).indicator (fun ξ ↦ ENNReal.ofReal (unitBallVolConst m * r ξ ^ m)) := by
        funext ξ
        by_cases hξ : ξ ∈ Set.Ioc 0 u
        · have heq : firstSlice (Q ∩ {z : Vec (m + 1) | z 0 ∈ Set.Ioc 0 u}) ξ = firstSlice Q ξ := by
            ext y
            simp only [mem_firstSlice_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
              splitFirstEquiv_symm_fst]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hξ⟩⟩
          rw [Set.indicator_of_mem hξ, heq, hr_pow ξ, measureReal_def,
            ENNReal.ofReal_toReal (hslice_fin ξ)]
        · have heq : firstSlice (Q ∩ {z : Vec (m + 1) | z 0 ∈ Set.Ioc 0 u}) ξ = ∅ := by
            ext y
            simp only [mem_firstSlice_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
              splitFirstEquiv_symm_fst, Set.mem_empty_iff_false, iff_false]
            exact fun h ↦ hξ h.2
          rw [Set.indicator_of_notMem hξ, heq, measure_empty]
      rw [hslice_slab, lintegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hu0]
      symm
      refine MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu0).mp hint_u) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ _
      exact mul_nonneg hCpos.le (pow_nonneg (hr_nn ξ) m)
    rw [measureReal_def, hvol_u, ENNReal.toReal_ofReal]
    apply intervalIntegral.integral_nonneg hu0
    intro ξ _
    exact mul_nonneg hCpos.le (pow_nonneg (hr_nn ξ) m)
  set b_cut := (1 - α) * h
  have hb0 : 0 ≤ b_cut := mul_nonneg (by linarith) hh_pos.le
  have hbh : b_cut ≤ h := by nlinarith
  have hQ'_sub_slab : Q' ∩ Hpos ⊆ Q ∩ {z : Vec (m + 1) | z 0 ∈ Set.Ioc 0 b_cut} := by
    rintro z ⟨hzQ', hzH⟩
    exact ⟨hQ'_sub hzQ', hzH, hQ'_le z hzQ'⟩
  have hQ_pos_eq : Q ∩ Hpos = Q ∩ {z : Vec (m + 1) | z 0 ∈ Set.Ioc 0 h} := by
    ext z
    simp only [Set.mem_inter_iff, Hpos, Set.mem_ofPred_eq, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hQ_le_h z h1⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  have hvol'_le_L : volume.real (Q' ∩ Hpos) ≤
      ∫ ξ in (0 : ℝ)..b_cut, unitBallVolConst m * r ξ ^ m := by
    rw [← hvol_slab b_cut hb0 hbh]
    exact measureReal_mono hQ'_sub_slab
      (ne_top_of_le_ne_top hQ_fin (measure_mono Set.inter_subset_left))
  have hint_L : IntervalIntegrable (fun ξ ↦ unitBallVolConst m * r ξ ^ m) volume 0 b_cut :=
    (intervalIntegrable_pow_of_concave hh_pos le_rfl hb0 hbh hr_meas hr_conc
      (fun ξ _ ↦ hr_nn ξ) m).const_mul _
  have hint_R : IntervalIntegrable (fun ξ ↦ unitBallVolConst m * r ξ ^ m) volume b_cut h :=
    (intervalIntegrable_pow_of_concave hh_pos hb0 hbh le_rfl hr_meas hr_conc
      (fun ξ _ ↦ hr_nn ξ) m).const_mul _
  have hvol_eq_LR : volume.real (Q ∩ Hpos) =
      (∫ ξ in (0 : ℝ)..b_cut, unitBallVolConst m * r ξ ^ m) +
      (∫ ξ in b_cut..h, unitBallVolConst m * r ξ ^ m) := by
    rw [hQ_pos_eq, hvol_slab h hh_pos.le le_rfl,
      ← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R]
  obtain ⟨hL_le, hR_ge⟩ := integral_concave_left_right (by omega : 1 ≤ m + 1) hh_pos hα0 hα_lt
    hr_meas hr_conc (fun ξ _ ↦ hr_nn ξ)
  simp only [Nat.add_sub_cancel] at hL_le hR_ge
  set L := ∫ ξ in (0 : ℝ)..b_cut, unitBallVolConst m * r ξ ^ m
  set R := ∫ ξ in b_cut..h, unitBallVolConst m * r ξ ^ m
  set K := unitBallVolConst m * (r b_cut ^ m * h / (α ^ m * ((m + 1 : ℕ) : ℝ)))
  have hαd_pos : 0 < α ^ (m + 1) := pow_pos hα0 (m + 1)
  have h1αd_pos : 0 < 1 - α ^ (m + 1) := by
    have : α ^ (m + 1) < 1 := pow_lt_one₀ hα0.le hα_lt (Nat.succ_ne_zero m)
    linarith
  have hcross : α ^ (m + 1) * L ≤ (1 - α ^ (m + 1)) * R := by
    calc
      α ^ (m + 1) * L ≤ α ^ (m + 1) * (K * (1 - α ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left hL_le hαd_pos.le
      _ = (1 - α ^ (m + 1)) * (K * α ^ (m + 1)) := by ring
      _ ≤ (1 - α ^ (m + 1)) * R :=
        mul_le_mul_of_nonneg_left hR_ge h1αd_pos.le
  rw [hvol_eq_LR]
  nlinarith

private theorem volume_real_vec1_Icc {a b : ℝ} (hab : a ≤ b) :
    volume.real {z : Vec 1 | z 0 ∈ Set.Icc a b} = b - a := by
  let e : Vec 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hpre : e ⁻¹' Set.Icc a b = {z : Vec 1 | z 0 ∈ Set.Icc a b} := rfl
  rw [measureReal_def, ← hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem volume_poly_contract_one {n : ℕ} (hn : 0 < n) (E : AveragingExec n 1) (t : ℕ)
    (M : Finset (Fin n)) (hMcard : M.card ≤ 1) {α : ℝ} (hα0 : 0 < α)
    (hMwt : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j) :
    volume.real (E.poly (t + 1)) ≤ (1 - α ^ 1) * volume.real (E.poly t) := by
  have hMne : M.Nonempty := nonempty_of_pos_le_weight_sum hn E t hα0 hMwt
  obtain ⟨p₀, hp₀⟩ := hMne
  have hM_eq : M = {p₀} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hp₀, fun j hj ↦ Finset.card_le_one.mp hMcard j hj p₀ hp₀⟩
  let a₀ : Vec 1 := E.val t p₀
  let u₀ : Vec 1 := EuclideanSpace.single (0 : Fin 1) 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  have hu₀_neg : ‖-u₀‖ = 1 := by simp [u₀]
  have hinner_u : ∀ x : Vec 1, inner ℝ (x - a₀) u₀ = x 0 - a₀ 0 := by
    intro x
    rw [real_inner_comm]
    simp [u₀, EuclideanSpace.inner_single_left, PiLp.sub_apply]
  have hinner_negu : ∀ x : Vec 1, inner ℝ (x - a₀) (-u₀) = a₀ 0 - x 0 := by
    intro x
    rw [inner_neg_right, hinner_u]
    ring
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  let coords : Finset ℝ := Finset.univ.image fun j : Fin n ↦ E.val t j 0
  let lo : ℝ := coords.min' (Finset.image_nonempty.mpr huniv_ne)
  let hi : ℝ := coords.max' (Finset.image_nonempty.mpr huniv_ne)
  have hlo_le : ∀ j : Fin n, lo ≤ E.val t j 0 := fun j ↦
    Finset.min'_le coords _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hle_hi : ∀ j : Fin n, E.val t j 0 ≤ hi := fun j ↦
    Finset.le_max' coords _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨j_lo, _, hj_lo⟩ := Finset.mem_image.mp (Finset.min'_mem coords _)
  obtain ⟨j_hi, _, hj_hi⟩ := Finset.mem_image.mp (Finset.max'_mem coords _)
  have hj_lo' : E.val t j_lo 0 = lo := hj_lo
  have hj_hi' : E.val t j_hi 0 = hi := hj_hi
  have hlo_hi : lo ≤ hi := (hlo_le p₀).trans (hle_hi p₀)
  have hpoly_eq : E.poly t = {z : Vec 1 | z 0 ∈ Set.Icc lo hi} := by
    apply Set.Subset.antisymm
    · have hconv : Convex ℝ {z : Vec 1 | z 0 ∈ Set.Icc lo hi} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] at hx hy ⊢
        constructor
        · calc
            lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
            _ ≤ a * x 0 + b * y 0 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
              (mul_le_mul_of_nonneg_left hy.1 hb)
        · calc
            a * x 0 + b * y 0 ≤ a * hi + b * hi := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
              (mul_le_mul_of_nonneg_left hy.2 hb)
            _ = hi := by rw [← add_mul, hab, one_mul]
      refine convexHull_min ?_ hconv
      rintro _ ⟨j, rfl⟩
      exact ⟨hlo_le j, hle_hi j⟩
    · intro z hz
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hz
      by_cases heq : lo = hi
      · have hz0 : z = E.val t j_lo := by
          ext i
          rw [Fin.eq_zero i]
          linarith [hz.1, hz.2, hj_lo']
        rw [hz0]
        exact E.val_mem_poly t j_lo
      · have hlt : lo < hi := lt_of_le_of_ne hlo_hi heq
        let s : ℝ := (z 0 - lo) / (hi - lo)
        have hs0 : 0 ≤ s := div_nonneg (by linarith [hz.1]) (by linarith)
        have h1s0 : 0 ≤ 1 - s := by
          have : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hz.2])
          linarith
        have hcomb : (1 - s) • E.val t j_lo + s • E.val t j_hi = z := by
          ext i
          rw [Fin.eq_zero i]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hj_lo', hj_hi', s]
          have hne : hi - lo ≠ 0 := by linarith
          field_simp [hne]
          ring
        rw [← hcomb]
        exact (E.poly_convex t) (E.val_mem_poly t j_lo) (E.val_mem_poly t j_hi) h1s0 hs0 (by ring)
  have hMorth_u : ∀ j ∈ M, inner ℝ (E.val t j - a₀) u₀ = 0 := by
    intro j hj
    rw [hM_eq, Finset.mem_singleton] at hj
    subst hj
    simp [a₀]
  have hMorth_negu : ∀ j ∈ M, inner ℝ (E.val t j - a₀) (-u₀) = 0 := by
    intro j hj
    rw [inner_neg_right, hMorth_u j hj, neg_zero]
  have hupper := inner_le_one_sub_alpha_on_poly_succ hn E t M hα0 (sub_nonneg.mpr (hle_hi p₀))
    hMwt hu₀ hMorth_u (fun j ↦ by rw [hinner_u]; linarith [hle_hi j])
  have hlower := inner_le_one_sub_alpha_on_poly_succ hn E t M hα0 (sub_nonneg.mpr (hlo_le p₀))
    hMwt hu₀_neg hMorth_negu (fun j ↦ by rw [hinner_negu]; linarith [hlo_le j])
  let lo' : ℝ := lo + α * (a₀ 0 - lo)
  let hi' : ℝ := hi - α * (hi - a₀ 0)
  have hα_le_one : α ≤ 1 := by
    calc
      α ≤ ∑ j ∈ M, E.weight t ⟨0, hn⟩ j := hMwt ⟨0, hn⟩
      _ ≤ ∑ j : Fin n, E.weight t ⟨0, hn⟩ j :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ E.weight_nonneg t ⟨0, hn⟩ j
      _ = 1 := E.weight_sum_one t ⟨0, hn⟩
  have hlo'_hi' : lo' ≤ hi' := by
    dsimp only [lo', hi']
    have h1 : 0 ≤ (1 - α) * (hi - lo) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hsub' : E.poly (t + 1) ⊆ {z : Vec 1 | z 0 ∈ Set.Icc lo' hi'} := by
    intro z hz
    have hu := hupper z hz
    have hl := hlower z hz
    rw [hinner_u] at hu
    rw [hinner_negu] at hl
    exact ⟨by dsimp only [lo']; linarith, by dsimp only [hi']; linarith⟩
  have hslab_fin : volume {z : Vec 1 | z 0 ∈ Set.Icc lo' hi'} ≠ ⊤ := by
    let e : Vec 1 ≃ᵐ ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have hmp : MeasurePreserving e volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
        (PiLp.volume_preserving_ofLp (Fin 1))
    have hpre : e ⁻¹' Set.Icc lo' hi' = {z : Vec 1 | z 0 ∈ Set.Icc lo' hi'} := rfl
    rw [← hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  calc
    volume.real (E.poly (t + 1))
        ≤ volume.real {z : Vec 1 | z 0 ∈ Set.Icc lo' hi'} := measureReal_mono hsub' hslab_fin
    _ = hi' - lo' := volume_real_vec1_Icc hlo'_hi'
    _ = (1 - α ^ 1) * (hi - lo) := by dsimp only [lo', hi']; ring
    _ = (1 - α ^ 1) * volume.real (E.poly t) := by rw [hpoly_eq, volume_real_vec1_Icc hlo_hi]

/-- **Lemma (`lem:contract`, `main.tex:899-1036`, multiplicative form)**:
If at round `t`, a subset `M` of size at most `d` (`d ≥ 1`) receives total averaging weight at
least `α > 0` from every process, then
`volume.real (E.poly (t + 1)) ≤ (1 - α ^ d) * volume.real (E.poly t)`. -/
theorem volume_poly_contract {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (E : AveragingExec n d)
    (t : ℕ) (M : Finset (Fin n)) (hMcard : M.card ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hMwt : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j) :
    volume.real (E.poly (t + 1)) ≤ (1 - α ^ d) * volume.real (E.poly t) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  cases m with
  | zero => exact volume_poly_contract_one hn E t M hMcard hα0 hMwt
  | succ m' =>
    have hα1 : α ≤ 1 := by
      calc
        α ≤ ∑ j ∈ M, E.weight t ⟨0, hn⟩ j := hMwt ⟨0, hn⟩
        _ ≤ ∑ j : Fin n, E.weight t ⟨0, hn⟩ j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ E.weight_nonneg t ⟨0, hn⟩ j
        _ = 1 := E.weight_sum_one t ⟨0, hn⟩
    have hMne : M.Nonempty := nonempty_of_pos_le_weight_sum hn E t hα0 hMwt
    obtain ⟨a₀, u₀, ha₀_mem, hu₀, hMorth⟩ :=
      exists_unit_normal_of_card_le E t hMne hMcard
    let Apos : Set (Vec (m' + 2)) := {x | 0 < inner ℝ (x - a₀) u₀}
    let Aneg : Set (Vec (m' + 2)) := {x | 0 < inner ℝ (x - a₀) (-u₀)}
    let Azero : AffineSubspace ℝ (Vec (m' + 2)) := AffineSubspace.mk' a₀ (ℝ ∙ u₀)ᗮ
    have hAzero_ne_top : Azero ≠ ⊤ := by
      intro htop
      have hmem : a₀ + u₀ ∈ Azero := htop ▸ AffineSubspace.mem_top ℝ (Vec (m' + 2)) (a₀ + u₀)
      have hdir : (a₀ + u₀) -ᵥ a₀ ∈ (ℝ ∙ u₀)ᗮ := AffineSubspace.mem_mk'.mp hmem
      have horth : inner ℝ u₀ u₀ = 0 := by
        have := Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self u₀) hdir
        simpa [vsub_eq_sub] using this
      rw [real_inner_self_eq_norm_sq, hu₀] at horth
      norm_num at horth
    have hvol_zero : volume (Azero : Set (Vec (m' + 2))) = 0 :=
      Measure.addHaar_affineSubspace volume Azero hAzero_ne_top
    have hsplit : ∀ S : Set (Vec (m' + 2)), IsCompact S →
        volume.real S = volume.real (S ∩ Apos) + volume.real (S ∩ Aneg) := by
      intro S hS
      have hSfin : volume S ≠ ⊤ := hS.measure_lt_top.ne
      have hAneg_m : MeasurableSet Aneg :=
        (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner
          continuous_const)).measurableSet
      have hdisj : Disjoint (S ∩ Apos) (S ∩ Aneg) := by
        rw [Set.disjoint_left]
        rintro x ⟨_, hx1⟩ ⟨_, hx2⟩
        simp only [Apos, Aneg, Set.mem_ofPred_eq, inner_neg_right] at hx1 hx2
        linarith
      have hdiff_sub : S \ ((S ∩ Apos) ∪ (S ∩ Aneg)) ⊆ (Azero : Set (Vec (m' + 2))) := by
        intro x hx
        have hnotpos : ¬ 0 < inner ℝ (x - a₀) u₀ := fun h ↦ hx.2 (Or.inl ⟨hx.1, h⟩)
        have hnotneg : ¬ 0 < inner ℝ (x - a₀) (-u₀) := fun h ↦ hx.2 (Or.inr ⟨hx.1, h⟩)
        rw [inner_neg_right] at hnotneg
        have hzero : inner ℝ (x - a₀) u₀ = 0 := by linarith
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal]
        intro w hw
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, vsub_eq_sub, hzero, mul_zero]
      have hdiff_zero : volume (S \ ((S ∩ Apos) ∪ (S ∩ Aneg))) = 0 :=
        measure_mono_null hdiff_sub hvol_zero
      have hunion_sub : (S ∩ Apos) ∪ (S ∩ Aneg) ⊆ S :=
        Set.union_subset Set.inter_subset_left Set.inter_subset_left
      have hvol_eq : volume S = volume ((S ∩ Apos) ∪ (S ∩ Aneg)) := by
        apply le_antisymm
        · calc
            volume S ≤ volume (((S ∩ Apos) ∪ (S ∩ Aneg)) ∪ (S \ ((S ∩ Apos) ∪ (S ∩ Aneg)))) :=
              measure_mono fun x hx ↦ by
                by_cases hm : x ∈ (S ∩ Apos) ∪ (S ∩ Aneg)
                · exact Or.inl hm
                · exact Or.inr ⟨hx, hm⟩
            _ ≤ volume ((S ∩ Apos) ∪ (S ∩ Aneg)) + volume (S \ ((S ∩ Apos) ∪ (S ∩ Aneg))) :=
              measure_union_le _ _
            _ = volume ((S ∩ Apos) ∪ (S ∩ Aneg)) := by rw [hdiff_zero, add_zero]
        · exact measure_mono hunion_sub
      rw [measureReal_def, hvol_eq,
        measure_union hdisj (hS.isClosed.measurableSet.inter hAneg_m),
        ENNReal.toReal_add (ne_top_of_le_ne_top hSfin (measure_mono Set.inter_subset_left))
          (ne_top_of_le_ne_top hSfin (measure_mono Set.inter_subset_left))]
      rfl
    have hpos : volume.real (E.poly (t + 1) ∩ Apos) ≤
        (1 - α ^ (m' + 2)) * volume.real (E.poly t ∩ Apos) :=
      volume_pos_halfspace_contract_succ hn (Nat.succ_pos m') E t M hα0 hα1 hMwt
        hu₀ hMorth ha₀_mem
    have hneg : volume.real (E.poly (t + 1) ∩ Aneg) ≤
        (1 - α ^ (m' + 2)) * volume.real (E.poly t ∩ Aneg) :=
      volume_pos_halfspace_contract_succ hn (Nat.succ_pos m') E t M hα0 hα1 hMwt
        (by rw [norm_neg, hu₀]) (fun j hj ↦ by rw [inner_neg_right, hMorth j hj, neg_zero]) ha₀_mem
    rw [hsplit (E.poly (t + 1)) (E.poly_isCompact (t + 1)), hsplit (E.poly t) (E.poly_isCompact t)]
    linarith

/-- **Lemma (`lem:contract`, `main.tex:899-1036`, ratio form)**:
When `0 < volume.real (E.poly t)` and `M` has size `≤ d` with broadcasting weight `≥ α > 0`,
`volume.real (E.poly (t + 1)) / volume.real (E.poly t) ≤ 1 - α ^ d`. -/
theorem volume_poly_div_contract {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (E : AveragingExec n d)
    (t : ℕ) (M : Finset (Fin n)) (hMcard : M.card ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hMwt : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j)
    (hpos : 0 < volume.real (E.poly t)) :
    volume.real (E.poly (t + 1)) / volume.real (E.poly t) ≤ 1 - α ^ d := by
  rw [div_le_iff₀ hpos]
  exact volume_poly_contract hn hd E t M hMcard hα0 hMwt

/-- Iterated volume contraction over `t` rounds under `HasMinBroadcastWeight d M α`. -/
theorem volume_poly_le_pow_mul {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (E : AveragingExec n d)
    {M : ℕ → Finset (Fin n)} {α : ℝ} (hMBW : E.HasMinBroadcastWeight d M α) (t : ℕ) :
    volume.real (E.poly t) ≤ (1 - α ^ d) ^ t * volume.real (E.poly 0) := by
  have hα1 : α ≤ 1 := hMBW.le_one hn
  have h1α_nn : 0 ≤ 1 - α ^ d := by
    have : α ^ d ≤ 1 := pow_le_one₀ hMBW.1.le hα1
    linarith
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      volume.real (E.poly (t + 1))
          ≤ (1 - α ^ d) * volume.real (E.poly t) :=
            volume_poly_contract hn hd E t (M t) (hMBW.2.1 t).1 hMBW.1 (hMBW.2.2 t)
      _ ≤ (1 - α ^ d) * ((1 - α ^ d) ^ t * volume.real (E.poly 0)) :=
            mul_le_mul_of_nonneg_left ih h1α_nn
      _ = (1 - α ^ d) ^ (t + 1) * volume.real (E.poly 0) := by rw [pow_succ', mul_assoc]

/-! ### Lemma `lem:convex:zero:hyperplane` (`main.tex:1041-1072`) -/

/-- **Lemma (`lem:convex:zero:hyperplane`, `main.tex:1041-1072`)**:
For `d ≥ 1` and a convex set `C ⊆ ℝ^d`, `C` is contained in an affine hyperplane (an affine
subspace of dimension `d - 1`) if and only if `volume C = 0` (in `ℝ≥0∞`). -/
theorem convex_volume_zero_iff_subset_hyperplane {d : ℕ} (hd : 1 ≤ d) {C : Set (Vec d)}
    (hC : Convex ℝ C) :
    (∃ E : AffineSubspace ℝ (Vec d), IsAffineSubspaceDim (d - 1) E ∧ C ⊆ E) ↔
      volume C = 0 := by
  constructor
  · rintro ⟨E, ⟨_, hEdim⟩, hCE⟩
    have hE_ne_top : E ≠ ⊤ := by
      intro htop
      rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hEdim
      omega
    exact measure_mono_null hCE (Measure.addHaar_affineSubspace volume E hE_ne_top)
  · intro hvol0
    by_cases hCempty : C = ∅
    · subst hCempty
      let u₀ : Vec d := EuclideanSpace.single ⟨0, hd⟩ 1
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0
        have := congrFun (congrArg WithLp.ofLp h0) ⟨0, hd⟩
        simp [u₀] at this
      let E : AffineSubspace ℝ (Vec d) := AffineSubspace.mk' 0 (ℝ ∙ u₀)ᗮ
      refine ⟨E, ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩, Set.empty_subset _⟩
      rw [AffineSubspace.direction_mk']
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
      have hspan : Module.finrank ℝ (ℝ ∙ u₀) = 1 := finrank_span_singleton hu₀_ne
      rw [finrank_euclideanSpace_fin, hspan] at hadd
      omega
    · obtain ⟨p₀, hp₀⟩ := Set.nonempty_iff_ne_empty.mpr hCempty
      have hint_empty : ¬ (interior C).Nonempty := by
        rintro ⟨x, hx⟩
        obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hpos : 0 < volume (Metric.ball x r) := Metric.measure_ball_pos volume x hr_pos
        have hle : volume (Metric.ball x r) ≤ volume C :=
          measure_mono (hball.trans interior_subset)
        rw [hvol0] at hle
        exact not_lt_of_ge hle hpos
      have hspan_ne_top : affineSpan ℝ C ≠ ⊤ :=
        (Convex.interior_nonempty_iff_affineSpan_eq_top hC).not.mp hint_empty
      have hdir_ne_top : (affineSpan ℝ C).direction ≠ ⊤ := by
        intro htop
        apply hspan_ne_top
        exact (AffineSubspace.direction_eq_top_iff_of_nonempty
          ⟨p₀, subset_affineSpan ℝ C hp₀⟩).mp htop
      have hperp_ne_bot : (affineSpan ℝ C).directionᗮ ≠ ⊥ := by
        intro hbot
        apply hdir_ne_top
        have := congrArg Submodule.orthogonal hbot
        simpa using this
      obtain ⟨v, hv_orth, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne_bot
      let E : AffineSubspace ℝ (Vec d) := AffineSubspace.mk' p₀ (ℝ ∙ v)ᗮ
      refine ⟨E, ⟨⟨p₀, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩, ?_⟩
      · rw [AffineSubspace.direction_mk']
        have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
        have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv_ne
        rw [finrank_euclideanSpace_fin, hspan] at hadd
        omega
      · intro x hx
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal]
        have hxdir : x -ᵥ p₀ ∈ (affineSpan ℝ C).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hx) (subset_affineSpan ℝ C hp₀)
        intro w hw
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
          Submodule.inner_right_of_mem_orthogonal hxdir hv_orth, mul_zero]

/-! ### Theorem 6 (`thm:poss`, `main.tex:687-691`) -/

/-- **Theorem 6 (`thm:poss`, quantitative rate, `main.tex:690`)**:
For `d ≥ 1`, `n ≥ 1`, an averaging execution with minimum broadcasting weight `α > 0` for
`d`-broadcasting sets, and any `ε > 0`, if `t ≥ α⁻¹ ^ d * log (vol(P(0)) / ε)`, then
`volume.real (E.poly t) ≤ ε`. -/
theorem volume_poly_le_of_log_bound {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (E : AveragingExec n d)
    {M : ℕ → Finset (Fin n)} {α ε : ℝ} (hMBW : E.HasMinBroadcastWeight d M α) (hε : 0 < ε)
    {t : ℕ} (ht : α⁻¹ ^ d * Real.log (volume.real (E.poly 0) / ε) ≤ (t : ℝ)) :
    volume.real (E.poly t) ≤ ε := by
  have hα0 : 0 < α := hMBW.1
  have hα1 : α ≤ 1 := hMBW.le_one hn
  by_cases hvol0 : volume.real (E.poly 0) ≤ ε
  · exact (measureReal_mono (E.poly_antitone (Nat.zero_le t))
      (E.poly_isCompact 0).measure_lt_top.ne).trans hvol0
  · push Not at hvol0
    have hvol_pos : 0 < volume.real (E.poly 0) := hε.trans hvol0
    have hratio_gt : 1 < volume.real (E.poly 0) / ε := (one_lt_div hε).mpr hvol0
    have hlog_pos : 0 < Real.log (volume.real (E.poly 0) / ε) := Real.log_pos hratio_gt
    have hpow := volume_poly_le_pow_mul hn hd E hMBW t
    rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · have ht_pos : 0 < (t : ℝ) := lt_of_lt_of_le (by simpa using hlog_pos) ht
      have ht_ne : t ≠ 0 := by exact_mod_cast ht_pos.ne'
      rw [one_pow, sub_self, zero_pow ht_ne, zero_mul] at hpow
      exact hpow.trans hε.le
    · have h1α_nn : 0 ≤ 1 - α ^ d := by
        have : α ^ d ≤ 1 := pow_le_one₀ hα0.le hα1
        linarith
      have hexp_step : 1 - α ^ d ≤ Real.exp (-(α ^ d)) := by
        linarith [Real.add_one_le_exp (-(α ^ d))]
      have hpow_exp : (1 - α ^ d) ^ t ≤ Real.exp (-((t : ℝ) * α ^ d)) := by
        calc
          (1 - α ^ d) ^ t ≤ (Real.exp (-(α ^ d))) ^ t := pow_le_pow_left₀ h1α_nn hexp_step t
          _ = Real.exp ((t : ℝ) * (-(α ^ d))) := (Real.exp_nat_mul (-(α ^ d)) t).symm
          _ = Real.exp (-((t : ℝ) * α ^ d)) := by ring_nf
      have hlog_le : Real.log (volume.real (E.poly 0) / ε) ≤ (t : ℝ) * α ^ d := by
        have hαd_pos : 0 < α ^ d := pow_pos hα0 d
        have hmul := mul_le_mul_of_nonneg_right ht hαd_pos.le
        have hinv : α⁻¹ ^ d * α ^ d = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hα0.ne', one_pow]
        calc
          Real.log (volume.real (E.poly 0) / ε)
              = (α⁻¹ ^ d * α ^ d) * Real.log (volume.real (E.poly 0) / ε) := by rw [hinv, one_mul]
          _ = (α⁻¹ ^ d * Real.log (volume.real (E.poly 0) / ε)) * α ^ d := by ring
          _ ≤ (t : ℝ) * α ^ d := hmul
      have hexp_le : Real.exp (-((t : ℝ) * α ^ d)) ≤ ε / volume.real (E.poly 0) := by
        calc
          Real.exp (-((t : ℝ) * α ^ d))
              ≤ Real.exp (-(Real.log (volume.real (E.poly 0) / ε))) :=
                Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (volume.real (E.poly 0) / ε)))⁻¹ := Real.exp_neg _
          _ = (volume.real (E.poly 0) / ε)⁻¹ := by
                rw [Real.exp_log (div_pos hvol_pos hε)]
          _ = ε / volume.real (E.poly 0) := inv_div _ _
      calc
        volume.real (E.poly t)
            ≤ (1 - α ^ d) ^ t * volume.real (E.poly 0) := hpow
        _ ≤ Real.exp (-((t : ℝ) * α ^ d)) * volume.real (E.poly 0) :=
              mul_le_mul_of_nonneg_right hpow_exp hvol_pos.le
        _ ≤ (ε / volume.real (E.poly 0)) * volume.real (E.poly 0) :=
              mul_le_mul_of_nonneg_right hexp_le hvol_pos.le
        _ = ε := div_mul_cancel₀ ε hvol_pos.ne'

/-- Stronger polyhedron convergence form of **Theorem 6 (`thm:poss`, `main.tex:687-691`)**:
under `HasMinBroadcastWeight d M α` (`d ≥ 1`, `n ≥ 1`), there exists a `(d - 1)`-dimensional
affine hyperplane `H` such that `P(t)` converges uniformly onto `H`. -/
theorem poly_converges_onto_hyperplane_of_mbw {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (E : AveragingExec n d) {M : ℕ → Finset (Fin n)} {α : ℝ}
    (hMBW : E.HasMinBroadcastWeight d M α) :
    ∃ H : AffineSubspace ℝ (Vec d),
      IsAffineSubspaceDim (d - 1) H ∧
      ∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ x ∈ E.poly t, Metric.infDist x (H : Set (Vec d)) < ε := by
  let Pstar : Set (Vec d) := ⋂ t : ℕ, E.poly t
  have hPstar_conv : Convex ℝ Pstar := convex_iInter fun t ↦ E.poly_convex t
  have hα0 : 0 < α := hMBW.1
  have hα1 : α ≤ 1 := hMBW.le_one hn
  have hvol_zero : volume Pstar = 0 := by
    have hfin : volume Pstar ≠ ⊤ :=
      ne_top_of_le_ne_top (E.poly_isCompact 0).measure_lt_top.ne
        (measure_mono (Set.iInter_subset E.poly 0))
    have hreal_zero : volume.real Pstar = 0 := by
      apply le_antisymm _ measureReal_nonneg
      have htend : Filter.Tendsto (fun t : ℕ ↦ (1 - α ^ d) ^ t * volume.real (E.poly 0))
          Filter.atTop (nhds 0) := by
        have h0 : 0 ≤ 1 - α ^ d := by
          have : α ^ d ≤ 1 := pow_le_one₀ hα0.le hα1
          linarith
        have hlt : 1 - α ^ d < 1 := by
          have : 0 < α ^ d := pow_pos hα0 d
          linarith
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).mul_const
          (volume.real (E.poly 0))
      apply ge_of_tendsto' htend
      intro t
      calc
        volume.real Pstar ≤ volume.real (E.poly t) :=
          measureReal_mono (Set.iInter_subset E.poly t) (E.poly_isCompact t).measure_lt_top.ne
        _ ≤ (1 - α ^ d) ^ t * volume.real (E.poly 0) := volume_poly_le_pow_mul hn hd E hMBW t
    rw [measureReal_def] at hreal_zero
    exact (ENNReal.toReal_eq_zero_iff (volume Pstar)).mp hreal_zero |>.resolve_right hfin
  obtain ⟨H, hHdim, hPstar_sub⟩ :=
    (convex_volume_zero_iff_subset_hyperplane hd hPstar_conv).mpr hvol_zero
  refine ⟨H, hHdim, fun ε hε ↦ ?_⟩
  let U : Set (Vec d) := {x : Vec d | Metric.infDist x (H : Set (Vec d)) < ε}
  have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  let K : ℕ → Set (Vec d) := fun t ↦ E.poly t \ U
  have hK_compact : ∀ t, IsCompact (K t) := fun t ↦ (E.poly_isCompact t).diff hU_open
  have hK_closed : ∀ t, IsClosed (K t) := fun t ↦ (hK_compact t).isClosed
  have hK_anti : Antitone K := fun t₁ t₂ hle ↦
    Set.sdiff_subset_sdiff_left (E.poly_antitone hle)
  have hK_iInter_empty : (⋂ t : ℕ, K t) = ∅ := by
    ext x
    simp only [Set.mem_iInter, K, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxPstar : x ∈ Pstar := Set.mem_iInter.mpr fun t ↦ (hx t).1
    have hxH : x ∈ (H : Set (Vec d)) := hPstar_sub hxPstar
    have hxU : x ∈ U := by
      simp only [U, Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hxH, hε]
    exact (hx 0).2 hxU
  have hex_empty : ∃ T : ℕ, K T = ∅ := by
    by_contra hall
    push Not at hall
    have hnonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K (fun t ↦ hK_anti (Nat.le_succ t)) hall (hK_compact 0) hK_closed
    rw [hK_iInter_empty] at hnonempty
    exact hnonempty.ne_empty rfl
  obtain ⟨T, hKT⟩ := hex_empty
  refine ⟨T, fun t ht x hx ↦ ?_⟩
  have hxT : x ∈ E.poly T := E.poly_antitone ht hx
  by_contra hnotU
  have hxKT : x ∈ K T := ⟨hxT, hnotU⟩
  rw [hKT] at hxKT
  exact hxKT

/-- **Theorem 6 (`thm:poss`, `main.tex:687-691`, execution form)**:
Any averaging execution with minimum broadcasting weight `α > 0` for `d`-broadcasting sets
(`d ≥ 1`, `n ≥ 1`) satisfies `(d - 1)`-dimensional Subspace Agreement and Validity. -/
theorem subspaceConsensus_of_mbw {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (E : AveragingExec n d)
    {M : ℕ → Finset (Fin n)} {α : ℝ} (hMBW : E.HasMinBroadcastWeight d M α) :
    SubspaceAgreement (d - 1) E.val ∧ Validity E.val := by
  obtain ⟨H, hHdim, hconv⟩ := poly_converges_onto_hyperplane_of_mbw hn hd E hMBW
  refine ⟨⟨H, hHdim, fun i ↦ ?_⟩, E.validity⟩
  rw [convergesOnto_iff_tendsto, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := hconv ε hε
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hT t ht (E.val t i) (E.val_mem_poly t i)

/-- **Theorem 6 (`thm:poss`, `main.tex:687-691`, algorithm form)**:
For `d ≥ 1` and `n ≥ 1`, every averaging algorithm that has minimum broadcasting weight `α > 0`
for `d`-broadcasting sets on every execution in an oblivious message adversary `𝒩` (which in
particular forces `𝒩` to be `d`-broadcastable) solves `d`-to-`(d - 1)`-dimensional asymptotic
subspace consensus in `𝒩`, and satisfies `vol(P(t)) ≤ ε` whenever
`t ≥ α⁻¹ ^ d * log (vol(P(0)) / ε)`. -/
theorem solves_codim_one_of_broadcastable {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (𝒩 : ObliviousAdversary n) (A : AveragingAlgorithm n d) {α : ℝ}
    (hMBW : ∀ (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n), (∀ t, G t ∈ 𝒩.graphs) →
      ∃ M : ℕ → Finset (Fin n), (AveragingExec.ofAlgorithm A x₀ G).HasMinBroadcastWeight d M α) :
    SolvesSubspaceConsensus (d - 1) 𝒩 A.toAlgorithm ∧
    ∀ (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n), (∀ t, G t ∈ 𝒩.graphs) →
      ∀ {ε : ℝ}, 0 < ε → ∀ {t : ℕ},
        α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) ≤ (t : ℝ) →
        volume.real (convexHull ℝ (Set.range (A.toAlgorithm.execOutput x₀ G t))) ≤ ε := by
  constructor
  · intro x₀ G hG
    obtain ⟨M, hM⟩ := hMBW x₀ G hG
    have hres := subspaceConsensus_of_mbw hn hd (AveragingExec.ofAlgorithm A x₀ G) hM
    have heq : (AveragingExec.ofAlgorithm A x₀ G).val = A.toAlgorithm.execOutput x₀ G := by
      funext t i
      exact AveragingExec.val_ofAlgorithm A x₀ G t i
    rwa [heq] at hres
  · intro x₀ G hG ε hε t ht
    obtain ⟨M, hM⟩ := hMBW x₀ G hG
    have hval := AveragingExec.val_ofAlgorithm A x₀ G t
    have hrange : Set.range (A.toAlgorithm.execOutput x₀ G t) =
        (AveragingExec.ofAlgorithm A x₀ G).valSet t := by
      rw [AveragingExec.valSet_eq_range]
      ext y
      simp only [Set.mem_range, hval]
    have hP0 : (AveragingExec.ofAlgorithm A x₀ G).poly 0 = convexHull ℝ (Set.range x₀) := by
      rw [AveragingExec.poly_zero_eq_convexHull_range_init, AveragingExec.ofAlgorithm_init]
    rw [hrange]
    exact volume_poly_le_of_log_bound hn hd (AveragingExec.ofAlgorithm A x₀ G) hM hε
      (by rwa [hP0])

/-! ### Corollary 12 (`cor:bound`, `main.tex:1093-1098`) -/

/-- **Corollary 12 (`cor:bound`, Part 1, `main.tex:1095`)**:
In a `d`-rooted oblivious message adversary (`d ≥ 1`, `n ≥ 1`), every `α`-safe averaging
algorithm (`α > 0`) solves `d`-to-`(d - 1)`-dimensional asymptotic subspace consensus. -/
theorem cor_bound_alphaSafe_rooted {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (𝒩 : ObliviousAdversary n) (hroot : 𝒩.IsKRooted d)
    (A : AveragingAlgorithm n d) {α : ℝ} (hα : A.IsAlphaSafe α) :
    SolvesSubspaceConsensus (d - 1) 𝒩 A.toAlgorithm := by
  intro x₀ G hG
  let E := AveragingExec.ofAlgorithm A x₀ G
  let R := relayPeriod n
  have hR : 0 < R := relayPeriod_pos n
  let Eblk := E.blockExec R
  have hblk_bc : ∀ m : ℕ, (Eblk.graph m).IsKBroadcastable d := fun m ↦ by
    simp only [Eblk, AveragingExec.blockExec_graph, E, AveragingExec.ofAlgorithm_graph]
    exact rangeProd_isKBroadcastable_of_relayPeriod G (m * R) (fun j _ ↦ hroot _ (hG _))
  let M : ℕ → Finset (Fin n) := fun m ↦ (hblk_bc m).choose
  have hM_spec : ∀ m, (Eblk.graph m).IsBroadcastSet d (M m) := fun m ↦ (hblk_bc m).choose_spec
  have hblk_safe : Eblk.IsAlphaSafe (α ^ R) :=
    AveragingExec.blockExec_isAlphaSafe (AveragingExec.isAlphaSafe_ofAlgorithm hα x₀ G) R
  have hblk_mbw : Eblk.HasMinBroadcastWeight d M (α ^ R) :=
    AveragingExec.hasMinBroadcastWeight_of_isAlphaSafe hblk_safe hM_spec
  obtain ⟨H, hHdim, hconv⟩ := poly_converges_onto_hyperplane_of_mbw hn hd Eblk hblk_mbw
  have heq : E.val = A.toAlgorithm.execOutput x₀ G := by
    funext t i
    exact AveragingExec.val_ofAlgorithm A x₀ G t i
  rw [← heq]
  refine ⟨⟨H, hHdim, fun i ↦ ?_⟩, E.validity⟩
  rw [convergesOnto_iff_tendsto, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hconv ε hε
  refine ⟨T₀ * R, fun t ht ↦ ?_⟩
  have hm_ge : T₀ ≤ t / R := (Nat.le_div_iff_mul_le hR).mpr ht
  have hmul_le : (t / R) * R ≤ t := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le t R
  have hx_mem : E.val t i ∈ Eblk.poly (t / R) := by
    rw [AveragingExec.blockExec_poly]
    exact E.poly_antitone hmul_le (E.val_mem_poly t i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hT₀ (t / R) hm_ge (E.val t i) hx_mem

private lemma relayBlock_hasMinBroadcastWeight {n d : ℕ}
    {𝒩 : ObliviousAdversary n} (hroot : 𝒩.IsKRooted d)
    (A : AveragingAlgorithm n d) {α : ℝ} (hα : A.IsAlphaSafe α)
    (x₀ : Fin n → Vec d) {G : ℕ → CommGraph n} (hG : ∀ t, G t ∈ 𝒩.graphs) :
    let R := relayPeriod n
    let Gblk : ℕ → CommGraph n := fun m ↦ CommGraph.rangeProd G (m * R) R
    ∃ M : ℕ → Finset (Fin n),
      (AveragingExec.ofAlgorithm A x₀ Gblk).HasMinBroadcastWeight d M α := by
  let R := relayPeriod n
  let Gblk : ℕ → CommGraph n := fun m ↦ CommGraph.rangeProd G (m * R) R
  have hblk_bc : ∀ m, (Gblk m).IsKBroadcastable d := fun m ↦
    rangeProd_isKBroadcastable_of_relayPeriod G (m * R) (fun j _ ↦ hroot _ (hG _))
  refine ⟨fun m ↦ (hblk_bc m).choose, ?_⟩
  refine AveragingExec.hasMinBroadcastWeight_of_isAlphaSafe
    (AveragingExec.isAlphaSafe_ofAlgorithm hα x₀ Gblk) (fun m ↦ ?_)
  simpa only [AveragingExec.ofAlgorithm_graph] using (hblk_bc m).choose_spec

/-- **Corollary 12 (`cor:bound`, Part 2, `main.tex:1096`)**:
Alternating `relayPeriod n ≤ ((π² + 6) / 6) * n + 1` rounds of message relaying with one round
of an `α`-safe averaging algorithm solves `d`-to-`(d - 1)`-dimensional asymptotic subspace
consensus in any `d`-rooted oblivious message adversary (`d ≥ 1`, `n ≥ 1`). -/
theorem cor_bound_relayAlgorithm_rooted {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (𝒩 : ObliviousAdversary n) (hroot : 𝒩.IsKRooted d)
    (A : AveragingAlgorithm n d) {α : ℝ} (hα : A.IsAlphaSafe α) :
    SolvesSubspaceConsensus (d - 1) 𝒩 (AveragingExec.relayAlgorithm (relayPeriod n) A) := by
  intro x₀ G hG
  let R := relayPeriod n
  have hR : 0 < R := relayPeriod_pos n
  let Gblk : ℕ → CommGraph n := fun m ↦ CommGraph.rangeProd G (m * R) R
  let Eblk := AveragingExec.ofAlgorithm A x₀ Gblk
  obtain ⟨M, hmbw⟩ := relayBlock_hasMinBroadcastWeight hroot A hα x₀ hG
  obtain ⟨⟨H, hHdim, hHconv⟩, hVal⟩ := subspaceConsensus_of_mbw hn hd Eblk hmbw
  have hout : ∀ t i, (AveragingExec.relayAlgorithm (relayPeriod n) A).execOutput x₀ G t i =
      Eblk.val (t / R) i := fun t i ↦ by
    rw [AveragingExec.relayAlgorithm_execOutput hR A x₀ G t i,
      ← AveragingExec.val_ofAlgorithm A x₀ Gblk (t / R) i]
  have htend_div : Filter.Tendsto (fun t : ℕ ↦ t / R) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b * R, fun t ht ↦ (Nat.le_div_iff_mul_le hR).mpr ht⟩
  refine ⟨⟨H, hHdim, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · simp_rw [hout]
    exact (hHconv i).comp_tendsto htend_div
  · have hinit : convexHull ℝ (Set.range
        ((AveragingExec.relayAlgorithm (relayPeriod n) A).execOutput x₀ G 0)) =
        convexHull ℝ (Set.range (Eblk.val 0)) := by
      congr 1
      ext y
      simp only [Set.mem_range, hout, Nat.zero_div]
    rw [hinit]
    simp_rw [hout]
    exact (hVal i).comp_tendsto htend_div

private lemma relayAlgorithm_volume_le_of_div_bound {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    {𝒩 : ObliviousAdversary n} (hroot : 𝒩.IsKRooted d)
    (A : AveragingAlgorithm n d) {α ε : ℝ} (hα : A.IsAlphaSafe α) (hε : 0 < ε)
    (x₀ : Fin n → Vec d) {G : ℕ → CommGraph n} (hG : ∀ t, G t ∈ 𝒩.graphs) {t : ℕ}
    (hdiv_ge : α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) ≤
      ((t / relayPeriod n : ℕ) : ℝ)) :
    volume.real (convexHull ℝ (Set.range
      ((AveragingExec.relayAlgorithm (relayPeriod n) A).execOutput x₀ G t))) ≤ ε := by
  let R := relayPeriod n
  have hR : 0 < R := relayPeriod_pos n
  let Gblk : ℕ → CommGraph n := fun m ↦ CommGraph.rangeProd G (m * R) R
  let Eblk := AveragingExec.ofAlgorithm A x₀ Gblk
  obtain ⟨M, hmbw⟩ := relayBlock_hasMinBroadcastWeight hroot A hα x₀ hG
  have hrange : Set.range ((AveragingExec.relayAlgorithm R A).execOutput x₀ G t) =
      Eblk.valSet (t / R) := by
    have hout : ∀ i, (AveragingExec.relayAlgorithm R A).execOutput x₀ G t i =
        Eblk.val (t / R) i := fun i ↦ by
      rw [AveragingExec.relayAlgorithm_execOutput hR A x₀ G t i,
        ← AveragingExec.val_ofAlgorithm A x₀ Gblk (t / R) i]
    rw [AveragingExec.valSet_eq_range]
    ext y
    simp only [Set.mem_range, hout]
  have hP0 : Eblk.poly 0 = convexHull ℝ (Set.range x₀) := by
    rw [AveragingExec.poly_zero_eq_convexHull_range_init]
    exact congrArg (fun f ↦ convexHull ℝ (Set.range f)) (AveragingExec.ofAlgorithm_init A x₀ Gblk)
  rw [hrange]
  exact volume_poly_le_of_log_bound hn hd Eblk hmbw hε (by rwa [hP0])

/-- **Corollary 12 (`cor:bound`, Part 3, exact verbatim bound at macro-round boundaries,
`main.tex:1097`)**:
At every macro-round boundary `t = m * relayPeriod n` satisfying
`t ≥ (((π² + 6) / 6) * n + 1) * α⁻¹ ^ d * log (vol(P(0)) / ε)`, the relayed `α`-safe algorithm
achieves `vol(P(t)) ≤ ε`. -/
theorem cor_bound_relayAlgorithm_volume_rate_macro {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (𝒩 : ObliviousAdversary n) (hroot : 𝒩.IsKRooted d)
    (A : AveragingAlgorithm n d) {α ε : ℝ} (hα : A.IsAlphaSafe α) (hε : 0 < ε)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) (hG : ∀ t, G t ∈ 𝒩.graphs)
    {t : ℕ} (hdvd : relayPeriod n ∣ t)
    (ht : (((Real.pi ^ 2 + 6) / 6) * (n : ℝ) + 1) *
      (α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε)) ≤ (t : ℝ)) :
    volume.real (convexHull ℝ (Set.range
      ((AveragingExec.relayAlgorithm (relayPeriod n) A).execOutput x₀ G t))) ≤ ε := by
  apply relayAlgorithm_volume_le_of_div_bound hn hd hroot A hα hε x₀ hG
  let R := relayPeriod n
  have hR : 0 < R := relayPeriod_pos n
  rcases hdvd with ⟨m, rfl⟩
  rw [Nat.mul_div_right m hR]
  have hRle : (R : ℝ) ≤ ((Real.pi ^ 2 + 6) / 6) * (n : ℝ) + 1 := relayPeriod_le_pi_bound n
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  by_cases hlog : Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (inv_nonneg.mpr hα.1.le) d) hlog).trans (Nat.cast_nonneg m)
  · push Not at hlog
    have hterm_pos : 0 ≤ α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hα.1.le) d) hlog.le
    have h1 : (R : ℝ) * (α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε)) ≤
        (R : ℝ) * (m : ℝ) := by
      calc
        (R : ℝ) * (α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε))
            ≤ (((Real.pi ^ 2 + 6) / 6) * (n : ℝ) + 1) *
              (α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε)) :=
              mul_le_mul_of_nonneg_right hRle hterm_pos
        _ ≤ ((R * m : ℕ) : ℝ) := ht
        _ = (R : ℝ) * (m : ℝ) := by push_cast; ring
    exact le_of_mul_le_mul_left h1 hRpos

/-- **Corollary 12 (`cor:bound`, Part 3, sharp arbitrary-round repair)**:
For ANY round `t : ℕ` (not necessarily a multiple of the relaying period), if
`t ≥ (((π² + 6) / 6) * n + 1) * (α⁻¹ ^ d * log (vol(P(0)) / ε) + 1)`, then the relayed
`α`-safe algorithm achieves `vol(P(t)) ≤ ε`. -/
theorem cor_bound_relayAlgorithm_volume_rate {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (𝒩 : ObliviousAdversary n) (hroot : 𝒩.IsKRooted d)
    (A : AveragingAlgorithm n d) {α ε : ℝ} (hα : A.IsAlphaSafe α) (hε : 0 < ε)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) (hG : ∀ t, G t ∈ 𝒩.graphs)
    {t : ℕ}
    (ht : (((Real.pi ^ 2 + 6) / 6) * (n : ℝ) + 1) *
      (α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) + 1) ≤ (t : ℝ)) :
    volume.real (convexHull ℝ (Set.range
      ((AveragingExec.relayAlgorithm (relayPeriod n) A).execOutput x₀ G t))) ≤ ε := by
  apply relayAlgorithm_volume_le_of_div_bound hn hd hroot A hα hε x₀ hG
  let R := relayPeriod n
  have hR : 0 < R := relayPeriod_pos n
  have hRle : (R : ℝ) ≤ ((Real.pi ^ 2 + 6) / 6) * (n : ℝ) + 1 := relayPeriod_le_pi_bound n
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  by_cases hlog : Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (inv_nonneg.mpr hα.1.le) d) hlog).trans
      (Nat.cast_nonneg _)
  · push Not at hlog
    have hterm_pos : 0 ≤ α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) + 1 :=
      add_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hα.1.le) d) hlog.le) zero_le_one
    have hdiv_lt : (t : ℝ) < ((t / R : ℕ) + 1 : ℝ) * (R : ℝ) := by
      have hnat : t < (t / R + 1) * R := by
        have hrem := Nat.mod_lt t hR
        have hdm := Nat.div_add_mod t R
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / R) R]
        omega
      exact_mod_cast hnat
    have h1 : (R : ℝ) * (α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) + 1) ≤
        ((t / R : ℕ) + 1 : ℝ) * (R : ℝ) := by
      calc
        (R : ℝ) * (α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) + 1)
            ≤ (((Real.pi ^ 2 + 6) / 6) * (n : ℝ) + 1) *
              (α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) + 1) :=
              mul_le_mul_of_nonneg_right hRle hterm_pos
        _ ≤ (t : ℝ) := ht
        _ ≤ ((t / R : ℕ) + 1 : ℝ) * (R : ℝ) := hdiv_lt.le
    have h3 : α⁻¹ ^ d * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε) + 1 ≤
        ((t / R : ℕ) : ℝ) + 1 := by
      nlinarith
    linarith

/-- Witness for the macro-round rounding boundary in **Corollary 12 (`cor:bound`,
`main.tex:1097`)**: at a non-multiple round `t = 1 < relayPeriod 2`, the unrounded literal
threshold `t ≥ (((π² + 6) / 6) * n + 1) * α⁻¹ ^ d * log (vol(P(0)) / ε)` can hold while zero
averaging updates have occurred yet, leaving `vol(P(1)) = vol(P(0)) > ε`. -/
theorem cor_bound_unrounded_counterexample :
    ∃ (𝒩 : ObliviousAdversary 2) (x₀ : Fin 2 → Vec 1) (G : ℕ → CommGraph 2) (ε : ℝ) (t : ℕ),
      𝒩.IsKRooted 1 ∧
      (∀ s, G s ∈ 𝒩.graphs) ∧
      (equalNeighborAlgorithm 2 1).IsAlphaSafe ((1 : ℝ) / 2) ∧
      0 < ε ∧
      (((Real.pi ^ 2 + 6) / 6) * (2 : ℝ) + 1) *
        (((1 : ℝ) / 2)⁻¹ ^ 1 * Real.log (volume.real (convexHull ℝ (Set.range x₀)) / ε)) ≤
        (t : ℝ) ∧
      ε < volume.real (convexHull ℝ (Set.range
        ((AveragingExec.relayAlgorithm (relayPeriod 2) (equalNeighborAlgorithm 2 1)).execOutput
          x₀ G t))) := by
  let Gfull : CommGraph 2 := { edge := fun _ _ ↦ True, refl := fun _ ↦ trivial }
  let 𝒩 : ObliviousAdversary 2 := { graphs := {Gfull}, nonempty := Set.singleton_nonempty Gfull }
  let x₀ : Fin 2 → Vec 1 := fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 1
  let P_coeff : ℝ := ((Real.pi ^ 2 + 6) / 6) * (2 : ℝ) + 1
  have hP_pos : 0 < P_coeff := by positivity
  let ε : ℝ := Real.exp (-(1 : ℝ) / (2 * P_coeff))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt_one : ε < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hpoly0 : convexHull ℝ (Set.range x₀) = {z : Vec 1 | z 0 ∈ Set.Icc 0 1} := by
    apply Set.Subset.antisymm
    · have hconv : Convex ℝ {z : Vec 1 | z 0 ∈ Set.Icc 0 1} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith, by nlinarith⟩
      refine convexHull_min ?_ hconv
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [x₀]
    · intro z hz
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hz
      have hz_eq : z = (1 - z 0) • x₀ 0 + (z 0) • x₀ 1 := by
        ext i
        rw [Fin.eq_zero i]
        simp [x₀]
      rw [hz_eq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ (Set.range x₀) ⟨0, rfl⟩)
        (subset_convexHull ℝ (Set.range x₀) ⟨1, rfl⟩) (by linarith [hz.2]) hz.1 (by ring)
  have hvol0 : volume.real (convexHull ℝ (Set.range x₀)) = 1 := by
    rw [hpoly0, volume_real_vec1_Icc (by norm_num)]
    norm_num
  have hR_gt_one : 1 < relayPeriod 2 := one_lt_relayPeriod (by omega)
  refine ⟨𝒩, x₀, fun _ ↦ Gfull, ε, 1, ?_, fun _ ↦ rfl,
    by simpa using equalNeighborAlgorithm_isAlphaSafe (n := 2) (d := 1) (by omega),
    hε_pos, ?_, ?_⟩
  · intro G hG
    rw [Set.mem_singleton_iff] at hG
    subst hG
    exact ⟨{0}, by simp, fun _ ↦
      ⟨0, Finset.mem_singleton_self 0, Relation.ReflTransGen.single trivial⟩⟩
  · rw [hvol0, Real.log_div one_ne_zero hε_pos.ne', Real.log_one, zero_sub]
    dsimp only [ε]
    rw [Real.log_exp]
    have hne : P_coeff ≠ 0 := hP_pos.ne'
    push_cast
    change P_coeff * (((1 : ℝ) / 2)⁻¹ ^ 1 * -(-1 / (2 * P_coeff))) ≤ (1 : ℝ)
    field_simp [hne]
    linarith
  · have hdiv : 1 / relayPeriod 2 = 0 := Nat.div_eq_of_lt hR_gt_one
    have hrange1 : Set.range ((AveragingExec.relayAlgorithm (relayPeriod 2)
        (equalNeighborAlgorithm 2 1)).execOutput x₀ (fun _ ↦ Gfull) 1) = Set.range x₀ := by
      ext y
      simp only [Set.mem_range,
        AveragingExec.relayAlgorithm_execOutput (relayPeriod_pos 2), hdiv,
        Algorithm.execOutput_zero]
    rw [hrange1, hvol0]
    exact hε_lt_one

end

end Papers.arxiv_2602_19121
