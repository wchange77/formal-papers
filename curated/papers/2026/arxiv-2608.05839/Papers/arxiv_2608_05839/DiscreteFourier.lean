module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2608_05839.DiscreteConvolution

import PaperLib.Analysis.Fourier.FiniteAbelian
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Continuous Convolution, 2D DFT, and Trigonometric Interpolation

Formalization of Section 3.1.1 (`\label{aa_sec:integral}`–`\label{aa_thm:discconvthm}`) of
Auras, Burger, Kabri, Moeller, and Schopf-Kuester (`arXiv:2608.05839v1`):

1. Torus projection (`toTorus2D`, `gridTorusPoint`, `sampleTorusGrid`), continuous convolutions
   (`torusConv`, `omegaConv`), and midpoint quadrature (`\eqref{aa_eq:contconv}`,
   `\eqref{aa_eq:discreteIntegralApproximation}`).
2. 2D trigonometric polynomials (`torusMode`, `trigPoly2D`, `mFourierCoeff_trigPoly2D`,
   `torusConv_trigPoly2D`, `\eqref{aa_eq:trigonoPoly}`).
3. 2D DFT / IDFT (`dft2D`, `idft2D`), character-dual bridge (`prodAddChar`, `prodAddCharEquiv`),
   periodicity, inversion (`idft2D_dft2D`, `dft2D_idft2D`), and orthogonality (`\eqref{aa_eq:dft}`,
   `\eqref{aa_eq:idft}`).
4. Exact DFT sampling (`exact_dft_trigPoly2D`) and trigonometric
   interpolation (`trigInterpKernel`, `trigInterp`, `\eqref{aa_eq:trigointerp}`).
5. Discrete convolution theorem (`discConvCirc_eq_idft2D_mul_dft2D`).
6. Non-degenerate concrete sanity check on `m = 2, n = 4`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2608_05839

/-! ### 1. Torus Projection, Continuous Convolution, and Midpoint Quadrature -/

section TorusAndQuadrature

/-- Canonical projection from `EuclideanSpace ℝ (Fin 2)` onto `UnitAddTorus (Fin 2)`. -/
def toTorus2D (x : EuclideanSpace ℝ (Fin 2)) : UnitAddTorus (Fin 2) :=
  fun i ↦ (x i : UnitAddCircle)

theorem toTorus2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    toTorus2D x = fun i ↦ (x i : UnitAddCircle) := by rfl

@[simp, grind =] theorem toTorus2D_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    toTorus2D x i = (x i : UnitAddCircle) := by rfl

@[simp] theorem toTorus2D_zero : toTorus2D 0 = 0 := by ext i; simp
theorem toTorus2D_add (x y : EuclideanSpace ℝ (Fin 2)) :
    toTorus2D (x + y) = toTorus2D x + toTorus2D y := by ext i; simp
theorem toTorus2D_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    toTorus2D (x - y) = toTorus2D x - toTorus2D y := by ext i; simp
theorem toTorus2D_neg (x : EuclideanSpace ℝ (Fin 2)) :
    toTorus2D (-x) = -toTorus2D x := by ext i; simp

theorem toTorus2D_add_int (x : EuclideanSpace ℝ (Fin 2)) (z : ℤ × ℤ) :
    toTorus2D (x + WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)]) = toTorus2D x := by
  ext i; fin_cases i <;> simp

/-- Grid point `j / n` projected to the 2-torus `UnitAddTorus (Fin 2)`. -/
noncomputable def gridTorusPoint (n : ℕ) (j : ℤ × ℤ) : UnitAddTorus (Fin 2) :=
  toTorus2D (gridPoint n j)

theorem gridTorusPoint_def (n : ℕ) (j : ℤ × ℤ) :
    gridTorusPoint n j = toTorus2D (gridPoint n j) := by rfl

@[simp, grind =] theorem gridTorusPoint_apply (n : ℕ) (j : ℤ × ℤ) (i : Fin 2) :
    gridTorusPoint n j i = (gridPoint n j i : UnitAddCircle) := by rfl

theorem gridTorusPoint_sub (n : ℕ) (i j : ℤ × ℤ) :
    gridTorusPoint n (i - j) = gridTorusPoint n i - gridTorusPoint n j := by
  simp [gridTorusPoint_def, gridPoint_sub, toTorus2D_sub]

theorem gridTorusPoint_periodic {n : ℕ} (hn : n ≠ 0) (j a : ℤ × ℤ) :
    gridTorusPoint n (j.1 + a.1 * n, j.2 + a.2 * n) = gridTorusPoint n j := by
  rw [gridTorusPoint_def, gridPoint_add_mul_period hn, toTorus2D_add_int, ← gridTorusPoint_def]

theorem gridTorusPoint_eq_of_zmod {n : ℕ} [NeZero n] {i j : ℤ × ℤ}
    (h1 : (i.1 : ZMod n) = (j.1 : ZMod n)) (h2 : (i.2 : ZMod n) = (j.2 : ZMod n)) :
    gridTorusPoint n i = gridTorusPoint n j := by
  obtain ⟨k1, hk1⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i.1 j.1 n).1 h1
  obtain ⟨k2, hk2⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i.2 j.2 n).1 h2
  rw [show i = (j.1 + (-k1) * n, j.2 + (-k2) * n) from Prod.ext (by linarith) (by linarith)]
  exact gridTorusPoint_periodic (NeZero.ne n) j (-k1, -k2)

/-- Sampling a function `u : UnitAddTorus (Fin 2) → α` on the centered grid of resolution `n`. -/
noncomputable def sampleTorusGrid {α : Type*} (u : UnitAddTorus (Fin 2) → α) (n : ℕ) :
    (ℤ × ℤ) → α := fun j ↦ u (gridTorusPoint n j)

theorem sampleTorusGrid_def {α : Type*} (u : UnitAddTorus (Fin 2) → α) (n : ℕ) :
    sampleTorusGrid u n = fun j ↦ u (gridTorusPoint n j) := by rfl

@[simp, grind =] theorem sampleTorusGrid_apply {α : Type*} (u : UnitAddTorus (Fin 2) → α)
    (n : ℕ) (j : ℤ × ℤ) : sampleTorusGrid u n j = u (gridTorusPoint n j) := by rfl

@[simp] theorem circPadGrid_sampleTorusGrid {α : Type*} (n : ℕ) [NeZero n]
    (u : UnitAddTorus (Fin 2) → α) :
    circPadGrid n (sampleTorusGrid u n) = sampleTorusGrid u n := by
  ext j; rw [circPadGrid_apply, sampleTorusGrid_apply, sampleTorusGrid_apply]; congr 1
  exact gridTorusPoint_eq_of_zmod (intCast_centeredEquivZMod_symm_eq n _)
    (intCast_centeredEquivZMod_symm_eq n _)

/-- Continuous convolution on the 2-torus: `(κ * u)(x) = ∫ y, κ y * u (x - y)`. -/
noncomputable def torusConv (κ u : UnitAddTorus (Fin 2) → ℂ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∫ y : UnitAddTorus (Fin 2), κ y * u (x - y)

theorem torusConv_def (κ u : UnitAddTorus (Fin 2) → ℂ) :
    torusConv κ u = fun x ↦ ∫ y : UnitAddTorus (Fin 2), κ y * u (x - y) := by rfl

@[simp, grind =] theorem torusConv_apply (κ u : UnitAddTorus (Fin 2) → ℂ)
    (x : UnitAddTorus (Fin 2)) :
    torusConv κ u x = ∫ y : UnitAddTorus (Fin 2), κ y * u (x - y) := by rfl

/-- Continuous convolution on `Ω = (-0.5, 0.5)^2` (`\eqref{aa_eq:contconv}`). -/
noncomputable def omegaConv (κ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y in omegaSet, κ y * u (x - y)

theorem omegaConv_def (κ u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    omegaConv κ u = fun x ↦ ∫ y in omegaSet, κ y * u (x - y) := by rfl

@[simp, grind =] theorem omegaConv_apply (κ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    omegaConv κ u x = ∫ y in omegaSet, κ y * u (x - y) := by rfl

theorem discConvCirc_sampleTorusGrid_eq (m n : ℕ) [NeZero n] (κ : (ℤ × ℤ) → ℂ)
    (u : UnitAddTorus (Fin 2) → ℂ) (i : ℤ × ℤ) :
    discConvCirc m n κ (sampleTorusGrid u n) i =
      ∑ j ∈ centeredBoxFinset m, κ j * u (gridTorusPoint n i - gridTorusPoint n j) := by
  rw [discConvCirc_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [circPadGrid_sampleTorusGrid, sampleTorusGrid_apply, gridTorusPoint_sub]

/-- For `1`-periodic functions lifted from `UnitAddTorus (Fin 2)`, `omegaConv` equals `torusConv`
at `toTorus2D x`. -/
theorem omegaConv_toTorus2D_eq_torusConv (κ u : UnitAddTorus (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (omegaConv (fun y ↦ κ (toTorus2D y)) (fun y ↦ u (toTorus2D y)) x : ℂ) =
      torusConv (fun z ↦ (κ z : ℂ)) (fun z ↦ (u z : ℂ)) (toTorus2D x) := by
  rw [omegaConv_apply, torusConv_apply]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let S_oo : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  let S_oc : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2) + 1)
  have hpre : omegaSet = e ⁻¹' S_oo := by
    ext y; change y ∈ omegaSet ↔ y.ofLp ∈ S_oo
    rw [mem_omegaSet]; simp [S_oo, Fin.forall_fin_two]
  have hset : (∫ y in omegaSet, κ (toTorus2D y) * u (toTorus2D (x - y))) =
      ∫ y in S_oo, κ (fun i ↦ (y i : UnitAddCircle)) *
        u (toTorus2D x - fun i ↦ (y i : UnitAddCircle)) := by
    have hfun : ∀ y : EuclideanSpace ℝ (Fin 2), κ (toTorus2D y) * u (toTorus2D (x - y)) =
        κ (fun i ↦ (e y i : UnitAddCircle)) * u (toTorus2D x - fun i ↦ (e y i : UnitAddCircle)) :=
      fun y ↦ by rw [toTorus2D_sub]; rfl
    simp_rw [hfun]; rw [hpre]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 2)).setIntegral_preimage_emb e.measurableEmbedding
        (fun y : Fin 2 → ℝ ↦ κ (fun i ↦ (y i : UnitAddCircle)) *
          u (toTorus2D x - fun i ↦ (y i : UnitAddCircle))) S_oo
  have hae : S_oo =ᵐ[MeasureTheory.volume] S_oc := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Measure.ae_eq_set_pi fun _ _ ↦ by
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]; exact MeasureTheory.Ioo_ae_eq_Ioc
  have hSoc : S_oc = {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2) + 1)} := by
    ext y; simp [S_oc]
  have heq : (∫ y in omegaSet, κ (toTorus2D y) * u (toTorus2D (x - y))) =
      ∫ y : UnitAddTorus (Fin 2), κ y * u (toTorus2D x - y) := by
    rw [hset, MeasureTheory.setIntegral_congr_set hae, hSoc,
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact (UnitAddTorus.integral_preimage
      (fun z : UnitAddTorus (Fin 2) ↦ κ z * u (toTorus2D x - z)) (fun _ ↦ (-1 / 2 : ℝ))).symm
  rw [heq]
  simpa [Complex.ofReal_mul] using
    (integral_ofReal (𝕜 := ℂ)
      (f := fun z : UnitAddTorus (Fin 2) ↦ κ z * u (toTorus2D x - z))).symm

private lemma mem_Ioc_centered_iff {n : ℕ} (hn : 0 < n) (t : ℝ) :
    t ∈ Set.Ioc (-((n / 2 : ℕ) : ℝ) / n - 1 / (2 * n))
        (-((n / 2 : ℕ) : ℝ) / n - 1 / (2 * n) + 1) ↔
      ∃ a ∈ centeredIndexFinset n,
        t ∈ Set.Ioc ((a : ℝ) / n - 1 / (2 * n)) ((a : ℝ) / n + 1 / (2 * n)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · rintro ⟨hlo, hhi⟩
    let a : ℤ := Int.ceil (t * n + 1 / 2) - 1
    have hc1 : (a : ℝ) < t * n + 1 / 2 := by
      have h := Int.ceil_lt_add_one (t * n + 1 / 2); push_cast [a]; linarith
    have hc2 : t * n + 1 / 2 ≤ (a : ℝ) + 1 := by
      have h := Int.le_ceil (t * n + 1 / 2); push_cast [a]; linarith
    have hmul_lo := mul_lt_mul_of_pos_right hlo hnR
    have hmul_hi := mul_le_mul_of_nonneg_right hhi hnR.le
    have h1 : (-((n / 2 : ℕ) : ℝ) / n - 1 / (2 * n)) * n = -((n / 2 : ℕ) : ℝ) - 1 / 2 := by
      field_simp
    have h2 : (-((n / 2 : ℕ) : ℝ) / n - 1 / (2 * n) + 1) * n =
        -((n / 2 : ℕ) : ℝ) - 1 / 2 + n := by field_simp
    have hc_lo : -((n / 2 : ℕ) : ℤ) < Int.ceil (t * n + 1 / 2) := by
      rw [Int.lt_ceil]; simp only [Int.cast_neg, Int.cast_natCast]; linarith
    have hc_hi : Int.ceil (t * n + 1 / 2) ≤ -((n / 2 : ℕ) : ℤ) + n := by
      rw [Int.ceil_le]; simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast]; linarith
    refine ⟨a, (mem_centeredIndexFinset n a).mpr (by dsimp only [a]; omega), ?_, ?_⟩
    · rw [show (a : ℝ) / n - 1 / (2 * n) = ((a : ℝ) - 1 / 2) / n by ring, div_lt_iff₀ hnR]
      linarith
    · rw [show (a : ℝ) / n + 1 / (2 * n) = ((a : ℝ) + 1 / 2) / n by ring, le_div_iff₀ hnR]
      linarith
  · rintro ⟨a, ha, h1, h2⟩; rw [mem_centeredIndexFinset] at ha
    have hlo_int : -((n / 2 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have hhi_int : (a : ℝ) ≤ -((n / 2 : ℕ) : ℝ) + (n : ℝ) - 1 := by
      exact_mod_cast (show a ≤ -((n / 2 : ℕ) : ℤ) + n - 1 by omega)
    refine ⟨lt_of_le_of_lt ?_ h1, h2.trans ?_⟩
    · rw [show (a : ℝ) / n - 1 / (2 * n) = ((a : ℝ) - 1 / 2) / n by ring,
        show -((n / 2 : ℕ) : ℝ) / n - 1 / (2 * n) = (-((n / 2 : ℕ) : ℝ) - 1 / 2) / n by ring]
      exact div_le_div_of_nonneg_right (by linarith) hnR.le
    · calc (a : ℝ) / n + 1 / (2 * n) = ((a : ℝ) + 1 / 2) / n := by ring
        _ ≤ (-((n / 2 : ℕ) : ℝ) - 1 / 2 + n) / n := div_le_div_of_nonneg_right (by linarith) hnR.le
        _ = -((n / 2 : ℕ) : ℝ) / n - 1 / (2 * n) + 1 := by field_simp

private lemma pairwise_disjoint_centered_Ioc {n : ℕ} (hn : 0 < n) :
    Set.Pairwise (centeredIndexFinset n : Set ℤ) fun a b ↦ Disjoint
      (Set.Ioc ((a : ℝ) / n - 1 / (2 * n)) ((a : ℝ) / n + 1 / (2 * n)))
      (Set.Ioc ((b : ℝ) / n - 1 / (2 * n)) ((b : ℝ) / n + 1 / (2 * n))) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgap : ∀ {x y : ℤ}, x < y →
      (x : ℝ) / n + 1 / (2 * n) ≤ (y : ℝ) / n - 1 / (2 * n) := fun {x y} hxy ↦ by
    have hle : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hxy
    rw [show (x : ℝ) / n + 1 / (2 * n) = ((x : ℝ) + 1 / 2) / n by ring,
      show (y : ℝ) / n - 1 / (2 * n) = ((y : ℝ) - 1 / 2) / n by ring]
    exact div_le_div_of_nonneg_right (by linarith) hnR.le
  exact fun a _ b _ hab ↦ Set.disjoint_left.mpr fun t hta htb ↦ by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · linarith [hgap hlt, hta.2, htb.1]
    · linarith [hgap hlt, htb.2, hta.1]

private lemma torusConv_sub_midpoint_norm_le {n : ℕ} (hn : 0 < n)
    {κ u : UnitAddTorus (Fin 2) → ℂ} (hκ : Continuous κ) (hu : Continuous u)
    (x : UnitAddTorus (Fin 2)) {C : ℝ}
    (hcell : ∀ j ∈ centeredBoxFinset n, ∀ z : UnitAddTorus (Fin 2),
      dist (gridTorusPoint n j) z ≤ 1 / (2 * (n : ℝ)) →
        ‖κ (gridTorusPoint n j) * u (x - gridTorusPoint n j) - κ z * u (x - z)‖ ≤ C) :
    ‖(1 / (n : ℂ) ^ 2) * ∑ j ∈ centeredBoxFinset n,
        κ (gridTorusPoint n j) * u (x - gridTorusPoint n j) - torusConv κ u x‖ ≤ C := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let base : ℝ := -((n / 2 : ℕ) : ℝ) / n - 1 / (2 * n)
  let cellIoc (a : ℤ) : Set ℝ := Set.Ioc ((a : ℝ) / n - 1 / (2 * n)) ((a : ℝ) / n + 1 / (2 * n))
  let cellBox (j : ℤ × ℤ) : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i ↦ if i = 0 then cellIoc j.1 else cellIoc j.2
  let f : UnitAddTorus (Fin 2) → ℂ := fun z ↦ κ z * u (x - z)
  let g : (Fin 2 → ℝ) → ℂ := fun y ↦ f (fun i ↦ (y i : UnitAddCircle))
  have hg_cont : Continuous g := (hκ.mul (hu.comp (continuous_const.sub continuous_id))).comp
    (continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i))
  have hmeas : ∀ j, MeasurableSet (cellBox j) := fun j ↦
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Ioc
  have hint_box : ∀ j ∈ centeredBoxFinset n,
      MeasureTheory.IntegrableOn g (cellBox j) MeasureTheory.volume := fun j _ ↦ by
    let s : Fin 2 → Set ℝ := fun i ↦
      if i = 0 then Set.Icc ((j.1 : ℝ) / n - 1 / (2 * n)) ((j.1 : ℝ) / n + 1 / (2 * n))
      else Set.Icc ((j.2 : ℝ) / n - 1 / (2 * n)) ((j.2 : ℝ) / n + 1 / (2 * n))
    have hcomp : IsCompact (Set.univ.pi s) :=
      isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
    refine (hg_cont.continuousOn.integrableOn_compact hcomp).mono_set fun y hy i hi ↦ ?_
    have hyi := hy i hi
    fin_cases i <;> exact Set.Ioc_subset_Icc_self (by simpa [cellBox, cellIoc, s] using hyi)
  have hdisj : Set.Pairwise (centeredBoxFinset n : Set (ℤ × ℤ))
      (fun j₁ j₂ ↦ Disjoint (cellBox j₁) (cellBox j₂)) := fun j₁ hj₁ j₂ hj₂ hne ↦
    Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      by_cases hfst : j₁.1 = j₂.1
      · exact Set.disjoint_left.mp (pairwise_disjoint_centered_Ioc hn
          ((mem_centeredBoxFinset n j₁).mp hj₁).2 ((mem_centeredBoxFinset n j₂).mp hj₂).2
          (fun h ↦ hne (Prod.ext hfst h))) (hy₁ 1 (Set.mem_univ 1)) (hy₂ 1 (Set.mem_univ 1))
      · exact Set.disjoint_left.mp (pairwise_disjoint_centered_Ioc hn
          ((mem_centeredBoxFinset n j₁).mp hj₁).1 ((mem_centeredBoxFinset n j₂).mp hj₂).1 hfst)
          (hy₁ 0 (Set.mem_univ 0)) (hy₂ 0 (Set.mem_univ 0))
  have hunion : (⋃ j ∈ centeredBoxFinset n, cellBox j) =
      {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc base (base + 1)} := by
    ext y; simp only [Set.mem_iUnion, exists_prop, mem_centeredBoxFinset, Set.mem_ofPred_eq,
      Fin.forall_fin_two]
    exact ⟨fun ⟨j, ⟨h1, h2⟩, hy⟩ ↦
        ⟨(mem_Ioc_centered_iff hn (y 0)).mpr ⟨j.1, h1, hy 0 (Set.mem_univ 0)⟩,
         (mem_Ioc_centered_iff hn (y 1)).mpr ⟨j.2, h2, hy 1 (Set.mem_univ 1)⟩⟩,
      fun ⟨h0, h1⟩ ↦ by
        obtain ⟨a, ha, hya⟩ := (mem_Ioc_centered_iff hn (y 0)).mp h0
        obtain ⟨b, hb, hyb⟩ := (mem_Ioc_centered_iff hn (y 1)).mp h1
        exact ⟨(a, b), ⟨ha, hb⟩, fun i _ ↦ by fin_cases i <;> [exact hya; exact hyb]⟩⟩
  have hvol : ∀ j, MeasureTheory.volume (cellBox j) = ENNReal.ofReal (1 / (n : ℝ) ^ 2) := fun j ↦ by
    have h1 : ∀ a : ℤ, MeasureTheory.volume (cellIoc a) = ENNReal.ofReal (1 / (n : ℝ)) := fun a ↦ by
      rw [Real.volume_Ioc]; congr 1; ring
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp only [Fin.prod_univ_two, ite_true, Fin.isValue, one_ne_zero, ite_false, h1]
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hvr : ∀ j, MeasureTheory.volume.real (cellBox j) = 1 / (n : ℝ) ^ 2 := fun j ↦ by
    rw [MeasureTheory.measureReal_def, hvol j, ENNReal.toReal_ofReal (by positivity)]
  have hsum_eq : (1 / (n : ℂ) ^ 2) * ∑ j ∈ centeredBoxFinset n, f (gridTorusPoint n j) -
      torusConv κ u x = ∑ j ∈ centeredBoxFinset n,
        ∫ y in cellBox j, (f (gridTorusPoint n j) - g y) := by
    have htorus : torusConv κ u x = ∑ j ∈ centeredBoxFinset n, ∫ y in cellBox j, g y := by
      have hpre :
          (∫ z : UnitAddTorus (Fin 2), f z
            ∂MeasureTheory.Measure.pi fun _ ↦ AddCircle.haarAddCircle) =
          ∫ y in {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc base (base + 1)}, g y :=
        UnitAddTorus.integral_preimage f (fun _ ↦ base)
      rw [torusConv_apply, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, hpre, ← hunion]
      exact MeasureTheory.integral_biUnion_finset (centeredBoxFinset n) (fun j _ ↦ hmeas j)
        hdisj hint_box
    rw [Finset.mul_sum, htorus, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hconst : (1 / (n : ℂ) ^ 2) * f (gridTorusPoint n j) =
        ∫ _ in cellBox j, f (gridTorusPoint n j) := by
      rw [MeasureTheory.setIntegral_const, hvr j, Complex.real_smul]; push_cast; ring
    rw [hconst, ← MeasureTheory.integral_sub
      (MeasureTheory.integrableOn_const (by rw [hvol j]; exact ENNReal.ofReal_ne_top))
      (hint_box j hj)]
  have hdist : ∀ j (y : Fin 2 → ℝ), y ∈ cellBox j →
      dist (gridTorusPoint n j) (fun i : Fin 2 ↦ (y i : UnitAddCircle)) ≤ 1 / (2 * (n : ℝ)) := by
    intro j y hy; rw [dist_comm, dist_pi_le_iff (by positivity)]
    intro i; rw [gridTorusPoint_apply, dist_eq_norm, ← AddCircle.coe_sub]
    have hyi : |y i - gridPoint n j i| ≤ 1 / (2 * (n : ℝ)) := by
      fin_cases i
      · have hm : y 0 ∈ cellIoc j.1 := by simpa [cellBox] using hy 0 (Set.mem_univ 0)
        change |y 0 - gridPoint n j 0| ≤ 1 / (2 * (n : ℝ))
        rw [gridPoint_apply_zero]; exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      · have hm : y 1 ∈ cellIoc j.2 := by simpa [cellBox] using hy 1 (Set.mem_univ 1)
        change |y 1 - gridPoint n j 1| ≤ 1 / (2 * (n : ℝ))
        rw [gridPoint_apply_one]; exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hle_half : |y i - gridPoint n j i| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one]; have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact hyi.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    rwa [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hle_half]
  have hcell_bound : ∀ j ∈ centeredBoxFinset n,
      ‖∫ y in cellBox j, (f (gridTorusPoint n j) - g y)‖ ≤ C / (n : ℝ) ^ 2 := fun j hj ↦ by
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (cellBox j)) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, hvol j]; exact ENNReal.ofReal_lt_top⟩
    have hae : ∀ᵐ y ∂(MeasureTheory.volume.restrict (cellBox j)),
        ‖f (gridTorusPoint n j) - g y‖ ≤ C :=
      (MeasureTheory.ae_restrict_mem (hmeas j)).mono fun y hy ↦
        hcell j hj (fun i ↦ (y i : UnitAddCircle)) (hdist j y hy)
    have hle := MeasureTheory.norm_integral_le_of_norm_le_const hae
    rw [MeasureTheory.measureReal_restrict_apply_univ, hvr j] at hle
    exact hle.trans_eq (by ring)
  rw [hsum_eq]
  calc ‖∑ j ∈ centeredBoxFinset n, ∫ y in cellBox j, (f (gridTorusPoint n j) - g y)‖
      ≤ ∑ j ∈ centeredBoxFinset n, ‖∫ y in cellBox j, (f (gridTorusPoint n j) - g y)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ centeredBoxFinset n, (C / (n : ℝ) ^ 2) := Finset.sum_le_sum hcell_bound
    _ = C := by
        rw [Finset.sum_const, nsmul_eq_mul, card_centeredBoxFinset, Nat.cast_pow]
        have hn0 : (n : ℝ) ≠ 0 := hnR.ne'; field_simp

/-- Explicit $O(1/n)$ midpoint quadrature error bound
(`\eqref{aa_eq:discreteIntegralApproximation}`) for bounded Lipschitz periodic functions
`κ, u : UnitAddTorus (Fin 2) → ℂ`. -/
theorem norm_div_sq_mul_discConvCirc_sub_torusConv_le {Kκ Ku : NNReal} {Mκ Mu : ℝ}
    {κ u : UnitAddTorus (Fin 2) → ℂ} (hκ : LipschitzWith Kκ κ) (hu : LipschitzWith Ku u)
    (hMκ : ∀ z, ‖κ z‖ ≤ Mκ) (hMu : ∀ z, ‖u z‖ ≤ Mu) (hMκ0 : 0 ≤ Mκ)
    (n : ℕ) [NeZero n] (i : ℤ × ℤ) :
    ‖(1 / (n : ℂ) ^ 2) * discConvCirc n n (sampleTorusGrid κ n) (sampleTorusGrid u n) i -
        torusConv κ u (gridTorusPoint n i)‖ ≤
      ((Kκ : ℝ) * Mu + Mκ * (Ku : ℝ)) / (2 * n) := by
  rw [discConvCirc_sampleTorusGrid_eq, sampleTorusGrid_def]
  refine torusConv_sub_midpoint_norm_le (NeZero.pos n) hκ.continuous hu.continuous
    (gridTorusPoint n i) fun j _ z hz ↦ ?_
  have hκ_diff : ‖κ (gridTorusPoint n j) - κ z‖ ≤ (Kκ : ℝ) * (1 / (2 * (n : ℝ))) := by
    rw [← dist_eq_norm]
    exact (hκ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hz Kκ.coe_nonneg)
  have hu_diff : ‖u (gridTorusPoint n i - gridTorusPoint n j) - u (gridTorusPoint n i - z)‖ ≤
      (Ku : ℝ) * (1 / (2 * (n : ℝ))) := by
    rw [← dist_eq_norm]
    refine (hu.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ Ku.coe_nonneg)
    rwa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
  rw [show κ (gridTorusPoint n j) * u (gridTorusPoint n i - gridTorusPoint n j) -
        κ z * u (gridTorusPoint n i - z) =
      (κ (gridTorusPoint n j) - κ z) * u (gridTorusPoint n i - gridTorusPoint n j) +
      κ z * (u (gridTorusPoint n i - gridTorusPoint n j) - u (gridTorusPoint n i - z)) by ring]
  calc ‖_ + _‖
      ≤ ‖κ (gridTorusPoint n j) - κ z‖ * ‖u (gridTorusPoint n i - gridTorusPoint n j)‖ +
          ‖κ z‖ * ‖u (gridTorusPoint n i - gridTorusPoint n j) - u (gridTorusPoint n i - z)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ ((Kκ : ℝ) * (1 / (2 * (n : ℝ)))) * Mu + Mκ * ((Ku : ℝ) * (1 / (2 * (n : ℝ)))) :=
        add_le_add (mul_le_mul hκ_diff (hMu _) (norm_nonneg _) (by positivity))
          (mul_le_mul (hMκ _) hu_diff (norm_nonneg _) hMκ0)
    _ = ((Kκ : ℝ) * Mu + Mκ * (Ku : ℝ)) / (2 * n) := by ring

/-- Uniform midpoint quadrature convergence (`\eqref{aa_eq:discreteIntegralApproximation}`)
for continuous functions `κ, u : UnitAddTorus (Fin 2) → ℂ`. -/
theorem uniform_tendsto_midpointQuadrature {κ u : UnitAddTorus (Fin 2) → ℂ}
    (hκ : Continuous κ) (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ x : UnitAddTorus (Fin 2),
      ‖(1 / (n : ℂ) ^ 2) * ∑ j ∈ centeredBoxFinset n,
          κ (gridTorusPoint n j) * u (x - gridTorusPoint n j) - torusConv κ u x‖ < ε := by
  let κC := BoundedContinuousFunction.mkOfCompact (⟨κ, hκ⟩ : C(UnitAddTorus (Fin 2), ℂ))
  let uC := BoundedContinuousFunction.mkOfCompact (⟨u, hu⟩ : C(UnitAddTorus (Fin 2), ℂ))
  let Mκ : ℝ := ‖κC‖ + 1; let Mu : ℝ := ‖uC‖ + 1
  have hMκ : ∀ z, ‖κ z‖ ≤ Mκ := fun z ↦
    (BoundedContinuousFunction.norm_coe_le_norm κC z).trans (by linarith)
  have hMu : ∀ z, ‖u z‖ ≤ Mu := fun z ↦
    (BoundedContinuousFunction.norm_coe_le_norm uC z).trans (by linarith)
  have hMκ_pos : 0 < Mκ := by linarith [norm_nonneg κC]
  have hMu_pos : 0 < Mu := by linarith [norm_nonneg uC]
  obtain ⟨δ₁, hδ₁, hκδ⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hκ)) (ε / (4 * Mu)) (by positivity)
  obtain ⟨δ₂, hδ₂, huδ⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hu)) (ε / (4 * Mκ)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * min δ₁ δ₂))
  refine ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun n hn x ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
  have h1n_lt : 1 / (2 * (n : ℝ)) < min δ₁ δ₂ := by
    have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hN_lt : 1 / (2 * min δ₁ δ₂) < (n : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    rw [div_lt_iff₀ (by positivity)] at hN_lt ⊢; linarith
  refine lt_of_le_of_lt (torusConv_sub_midpoint_norm_le hn_pos hκ hu x
    fun j _ z hz ↦ ?_) (half_lt_self hε)
  have hdist : dist (gridTorusPoint n j) z < min δ₁ δ₂ := lt_of_le_of_lt hz h1n_lt
  have hκ_diff : ‖κ (gridTorusPoint n j) - κ z‖ ≤ ε / (4 * Mu) := by
    rw [← dist_eq_norm]; exact (hκδ (lt_of_lt_of_le hdist (min_le_left _ _))).le
  have hu_diff : ‖u (x - gridTorusPoint n j) - u (x - z)‖ ≤ ε / (4 * Mκ) := by
    rw [← dist_eq_norm]
    refine (huδ (lt_of_lt_of_le (b := min δ₁ δ₂) ?_ (min_le_right δ₁ δ₂))).le
    rwa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
  rw [show κ (gridTorusPoint n j) * u (x - gridTorusPoint n j) - κ z * u (x - z) =
      (κ (gridTorusPoint n j) - κ z) * u (x - gridTorusPoint n j) +
      κ z * (u (x - gridTorusPoint n j) - u (x - z)) by ring]
  calc ‖_ + _‖ ≤ ‖κ (gridTorusPoint n j) - κ z‖ * ‖u (x - gridTorusPoint n j)‖ +
          ‖κ z‖ * ‖u (x - gridTorusPoint n j) - u (x - z)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ (ε / (4 * Mu)) * Mu + Mκ * (ε / (4 * Mκ)) :=
        add_le_add (mul_le_mul hκ_diff (hMu _) (norm_nonneg _) (by positivity))
          (mul_le_mul (hMκ _) hu_diff (norm_nonneg _) hMκ_pos.le)
    _ = ε / 2 := by
        have hMu_ne : Mu ≠ 0 := hMu_pos.ne'; have hMκ_ne : Mκ ≠ 0 := hMκ_pos.ne'; field_simp; ring

/-- Midpoint quadrature convergence of `(1 / n^2) * discConvCirc n n` to `torusConv`
(`\eqref{aa_eq:discreteIntegralApproximation}`). -/
theorem tendsto_div_sq_mul_discConvCirc_sub_torusConv {κ u : UnitAddTorus (Fin 2) → ℂ}
    (hκ : Continuous κ) (hu : Continuous u) (i : ℕ → ℤ × ℤ) :
    Filter.Tendsto (fun n : ℕ ↦
      (1 / ((n + 1 : ℕ) : ℂ) ^ 2) *
        discConvCirc (n + 1) (n + 1) (sampleTorusGrid κ (n + 1)) (sampleTorusGrid u (n + 1))
          (i (n + 1)) -
        torusConv κ u (gridTorusPoint (n + 1) (i (n + 1))))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, _, hN⟩ := uniform_tendsto_midpointQuadrature hκ hu hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right, discConvCirc_sampleTorusGrid_eq, sampleTorusGrid_def]
  exact hN (n + 1) (le_trans hn (Nat.le_succ n)) (gridTorusPoint (n + 1) (i (n + 1)))

end TorusAndQuadrature

/-! ### 2. Two-Dimensional Trigonometric Polynomials -/

section TrigPoly

/-- Frequency embedding `ℤ × ℤ → (Fin 2 → ℤ)` for multivariate torus modes. -/
def torusMode (k : ℤ × ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then k.1 else k.2

theorem torusMode_def (k : ℤ × ℤ) :
    torusMode k = fun i ↦ if i = 0 then k.1 else k.2 := by rfl

@[simp, grind =] theorem torusMode_apply (k : ℤ × ℤ) (i : Fin 2) :
    torusMode k i = if i = 0 then k.1 else k.2 := by rfl

theorem torusMode_neg (k : ℤ × ℤ) : torusMode (-k) = -torusMode k := by
  ext i; fin_cases i <;> simp

@[simp] theorem torusMode_inj {k₁ k₂ : ℤ × ℤ} : torusMode k₁ = torusMode k₂ ↔ k₁ = k₂ :=
  ⟨fun h ↦ Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1), fun h ↦ h ▸ rfl⟩

theorem mFourier_torusMode_gridTorusPoint (k : ℤ × ℤ) (n : ℕ) (j : ℤ × ℤ) :
    UnitAddTorus.mFourier (torusMode k) (gridTorusPoint n j) =
      Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) := by
  rw [gridTorusPoint_def, toTorus2D_def, TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1; simp [Fin.sum_univ_two]; ring

theorem mFourier_neg_torusMode_gridTorusPoint (k : ℤ × ℤ) (n : ℕ) (j : ℤ × ℤ) :
    UnitAddTorus.mFourier (-(torusMode k)) (gridTorusPoint n j) =
      Complex.exp
        (-2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) := by
  rw [← torusMode_neg, mFourier_torusMode_gridTorusPoint]; congr 1; simp; ring

private lemma mFourier_apply_sub (l : Fin 2 → ℤ) (x y : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier l (x - y) = UnitAddTorus.mFourier l x * UnitAddTorus.mFourier (-l) y := by
  rw [sub_eq_add_neg, UnitAddTorus.mFourier_apply_add]; congr 1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by simp only [fourier_apply, smul_neg, neg_smul]

/-- Two-dimensional trigonometric polynomial (`\eqref{aa_eq:trigonoPoly}`). -/
noncomputable def trigPoly2D (m : ℕ) (uHat : (ℤ × ℤ) → ℂ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ k ∈ centeredBoxFinset m, uHat k * UnitAddTorus.mFourier (torusMode k) x

theorem trigPoly2D_def (m : ℕ) (uHat : (ℤ × ℤ) → ℂ) :
    trigPoly2D m uHat =
      fun x ↦ ∑ k ∈ centeredBoxFinset m, uHat k * UnitAddTorus.mFourier (torusMode k) x := by rfl

@[simp, grind =] theorem trigPoly2D_apply (m : ℕ) (uHat : (ℤ × ℤ) → ℂ)
    (x : UnitAddTorus (Fin 2)) :
    trigPoly2D m uHat x =
      ∑ k ∈ centeredBoxFinset m, uHat k * UnitAddTorus.mFourier (torusMode k) x := by rfl

theorem continuous_trigPoly2D (m : ℕ) (uHat : (ℤ × ℤ) → ℂ) : Continuous (trigPoly2D m uHat) := by
  rw [trigPoly2D_def]; fun_prop

theorem trigPoly2D_gridTorusPoint (m : ℕ) (uHat : (ℤ × ℤ) → ℂ) (n : ℕ) (j : ℤ × ℤ) :
    trigPoly2D m uHat (gridTorusPoint n j) = ∑ k ∈ centeredBoxFinset m, uHat k *
      Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) := by
  rw [trigPoly2D_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mFourier_torusMode_gridTorusPoint]

theorem integral_mFourier_neg_mul_mFourier (l₁ l₂ : Fin 2 → ℤ) :
    (∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-l₂) z * UnitAddTorus.mFourier l₁ z) =
      if l₂ = l₁ then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 2)) l₂ l₁
  rw [MeasureTheory.L2.inner_def] at horth
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  refine (MeasureTheory.integral_congr_ae ?_).symm.trans horth
  filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 l₂,
    UnitAddTorus.coeFn_mFourierLp 2 l₁] with z hz₂ hz₁
  rw [hz₂, hz₁, RCLike.inner_apply, UnitAddTorus.mFourier_neg]; simp [mul_comm]

/-- Exact Fourier coefficients of a trigonometric polynomial `trigPoly2D m uHat`. -/
theorem mFourierCoeff_trigPoly2D (m : ℕ) (uHat : (ℤ × ℤ) → ℂ) (r : ℤ × ℤ) :
    UnitAddTorus.mFourierCoeff (trigPoly2D m uHat) (torusMode r) =
      if r ∈ centeredBoxFinset m then uHat r else 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [trigPoly2D_apply, smul_eq_mul, Finset.mul_sum]
  have hint : ∀ k ∈ centeredBoxFinset m, MeasureTheory.Integrable
      (fun z : UnitAddTorus (Fin 2) ↦
        UnitAddTorus.mFourier (-(torusMode r)) z *
          (uHat k * UnitAddTorus.mFourier (torusMode k) z)) :=
    fun k _ ↦ (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum _ hint]
  have hterm : ∀ k ∈ centeredBoxFinset m,
      (∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-(torusMode r)) z *
        (uHat k * UnitAddTorus.mFourier (torusMode k) z)) = if r = k then uHat k else 0 := by
    intro k _
    have hpull : (fun z : UnitAddTorus (Fin 2) ↦ UnitAddTorus.mFourier (-(torusMode r)) z *
        (uHat k * UnitAddTorus.mFourier (torusMode k) z)) = fun z ↦ uHat k *
        (UnitAddTorus.mFourier (-(torusMode r)) z * UnitAddTorus.mFourier (torusMode k) z) :=
      funext fun z ↦ by ring
    rw [hpull, MeasureTheory.integral_const_mul, integral_mFourier_neg_mul_mFourier]
    simp only [torusMode_inj]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

/-- Continuous torus convolution of two trigonometric polynomials multiplies their coefficients. -/
theorem torusConv_trigPoly2D (m : ℕ) (κHat uHat : (ℤ × ℤ) → ℂ) (x : UnitAddTorus (Fin 2)) :
    torusConv (trigPoly2D m κHat) (trigPoly2D m uHat) x =
      trigPoly2D m (fun k ↦ κHat k * uHat k) x := by
  rw [torusConv_apply]
  have hexp : (fun y : UnitAddTorus (Fin 2) ↦ trigPoly2D m κHat y * trigPoly2D m uHat (x - y)) =
      fun y ↦ ∑ k ∈ centeredBoxFinset m, ∑ l ∈ centeredBoxFinset m,
        (κHat k * uHat l * UnitAddTorus.mFourier (torusMode l) x) *
          (UnitAddTorus.mFourier (-(torusMode l)) y * UnitAddTorus.mFourier (torusMode k) y) := by
    funext y; simp only [trigPoly2D_apply, Finset.sum_mul, Finset.mul_sum, mFourier_apply_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexp]
  have hint : ∀ k ∈ centeredBoxFinset m, MeasureTheory.Integrable (fun y : UnitAddTorus (Fin 2) ↦
      ∑ l ∈ centeredBoxFinset m, (κHat k * uHat l * UnitAddTorus.mFourier (torusMode l) x) *
        (UnitAddTorus.mFourier (-(torusMode l)) y * UnitAddTorus.mFourier (torusMode k) y)) :=
    fun k _ ↦ (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum _ hint, trigPoly2D_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hintl : ∀ l ∈ centeredBoxFinset m, MeasureTheory.Integrable (fun y : UnitAddTorus (Fin 2) ↦
      (κHat k * uHat l * UnitAddTorus.mFourier (torusMode l) x) *
        (UnitAddTorus.mFourier (-(torusMode l)) y * UnitAddTorus.mFourier (torusMode k) y)) :=
    fun l _ ↦ (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum _ hintl]
  have hterm : ∀ l ∈ centeredBoxFinset m,
      (∫ y : UnitAddTorus (Fin 2), (κHat k * uHat l * UnitAddTorus.mFourier (torusMode l) x) *
        (UnitAddTorus.mFourier (-(torusMode l)) y * UnitAddTorus.mFourier (torusMode k) y)) =
        if l = k then κHat k * uHat l * UnitAddTorus.mFourier (torusMode l) x else 0 := fun l _ ↦ by
    rw [MeasureTheory.integral_const_mul, integral_mFourier_neg_mul_mFourier]
    simp only [torusMode_inj]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hk h]

end TrigPoly

/-! ### 3. Two-Dimensional DFT / IDFT and Pontryagin Duality Bridge -/

section DiscreteFourier2D

/-- Two-dimensional discrete Fourier transform on `[n]^2` (`\eqref{aa_eq:dft}`). -/
noncomputable def dft2D (n : ℕ) (u : (ℤ × ℤ) → ℂ) (k : ℤ × ℤ) : ℂ :=
  (1 / (n : ℂ) ^ 2) * ∑ j ∈ centeredBoxFinset n,
    u j * Complex.exp (-2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2))

theorem dft2D_def (n : ℕ) (u : (ℤ × ℤ) → ℂ) :
    dft2D n u = fun k ↦ (1 / (n : ℂ) ^ 2) * ∑ j ∈ centeredBoxFinset n, u j *
      Complex.exp (-2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) :=
  by rfl

@[simp, grind =] theorem dft2D_apply (n : ℕ) (u : (ℤ × ℤ) → ℂ) (k : ℤ × ℤ) :
    dft2D n u k = (1 / (n : ℂ) ^ 2) * ∑ j ∈ centeredBoxFinset n, u j *
      Complex.exp (-2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) :=
  by rfl

/-- Two-dimensional inverse discrete Fourier transform on `[n]^2` (`\eqref{aa_eq:idft}`). -/
noncomputable def idft2D (n : ℕ) (uHat : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) : ℂ :=
  ∑ k ∈ centeredBoxFinset n, uHat k *
    Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2))

theorem idft2D_def (n : ℕ) (uHat : (ℤ × ℤ) → ℂ) :
    idft2D n uHat = fun j ↦ ∑ k ∈ centeredBoxFinset n, uHat k *
      Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) :=
  by rfl

@[simp, grind =] theorem idft2D_apply (n : ℕ) (uHat : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) :
    idft2D n uHat j = ∑ k ∈ centeredBoxFinset n, uHat k *
      Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) :=
  by rfl

theorem idft2D_smul (n : ℕ) (c : ℂ) (uHat : (ℤ × ℤ) → ℂ) :
    idft2D n (c • uHat) = c • idft2D n uHat := by
  ext j; simp only [Pi.smul_apply, idft2D_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma exp_two_pi_I_add_int (z : ℂ) (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (z + m)) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
  rw [mul_add, Complex.exp_add, show (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) =
    m * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `(n, n)`-periodicity of `dft2D`. -/
theorem dft2D_periodic {n : ℕ} (hn : n ≠ 0) (u : (ℤ × ℤ) → ℂ) (k a : ℤ × ℤ) :
    dft2D n u (k.1 + a.1 * n, k.2 + a.2 * n) = dft2D n u k := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [dft2D_apply, dft2D_apply]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have harg : -2 * Real.pi * Complex.I *
      (((j.1 : ℂ) / n) * (k.1 + a.1 * n : ℤ) + ((j.2 : ℂ) / n) * (k.2 + a.2 * n : ℤ)) =
      2 * Real.pi * Complex.I * (-(((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2) +
        (-(j.1 * a.1 + j.2 * a.2 : ℤ) : ℤ)) := by push_cast; field_simp; ring
  rw [harg, exp_two_pi_I_add_int]; congr 1; ring

/-- `(n, n)`-periodicity of `idft2D`. -/
theorem idft2D_periodic {n : ℕ} (hn : n ≠ 0) (uHat : (ℤ × ℤ) → ℂ) (j a : ℤ × ℤ) :
    idft2D n uHat (j.1 + a.1 * n, j.2 + a.2 * n) = idft2D n uHat j := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [idft2D_apply, idft2D_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  have harg : 2 * Real.pi * Complex.I *
      ((((j.1 + a.1 * n : ℤ) : ℂ) / n) * k.1 + (((j.2 + a.2 * n : ℤ) : ℂ) / n) * k.2) =
      2 * Real.pi * Complex.I * ((((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2) +
        ((a.1 * k.1 + a.2 * k.2 : ℤ) : ℤ)) := by push_cast; field_simp; ring
  rw [harg, exp_two_pi_I_add_int]

/-- Product additive character on `ZMod n × ZMod n` induced by `ZMod.stdAddChar`. -/
noncomputable def prodAddChar (n : ℕ) [NeZero n] (k : ZMod n × ZMod n) :
    AddChar (ZMod n × ZMod n) ℂ where
  toFun j := ZMod.stdAddChar (j.1 * k.1) * ZMod.stdAddChar (j.2 * k.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' j₁ j₂ := by
    simp only [Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]; ring

theorem prodAddChar_def (n : ℕ) [NeZero n] (k : ZMod n × ZMod n) :
    (prodAddChar n k : ZMod n × ZMod n → ℂ) =
      fun j ↦ ZMod.stdAddChar (j.1 * k.1) * ZMod.stdAddChar (j.2 * k.2) := by rfl

@[simp, grind =] theorem prodAddChar_apply (n : ℕ) [NeZero n] (k j : ZMod n × ZMod n) :
    prodAddChar n k j = ZMod.stdAddChar (j.1 * k.1) * ZMod.stdAddChar (j.2 * k.2) := by rfl

@[simp] theorem prodAddChar_zero (n : ℕ) [NeZero n] : prodAddChar n 0 = 0 := by ext j; simp

theorem prodAddChar_add (n : ℕ) [NeZero n] (k₁ k₂ : ZMod n × ZMod n) :
    prodAddChar n (k₁ + k₂) = prodAddChar n k₁ + prodAddChar n k₂ := by
  ext j; simp only [AddChar.add_apply, prodAddChar_apply, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]; ring

theorem prodAddChar_injective (n : ℕ) [NeZero n] : Function.Injective (prodAddChar n) := by
  intro k₁ k₂ h
  have h1 := DFunLike.congr_fun h (1, 0); have h2 := DFunLike.congr_fun h (0, 1)
  simp only [prodAddChar_apply, one_mul, zero_mul, AddChar.map_zero_eq_one, mul_one] at h1 h2
  exact Prod.ext (ZMod.injective_stdAddChar h1) (ZMod.injective_stdAddChar h2)

theorem prodAddChar_intCast (n : ℕ) [NeZero n] (j k : ℤ × ℤ) :
    prodAddChar n ((k.1 : ZMod n), (k.2 : ZMod n)) ((j.1 : ZMod n), (j.2 : ZMod n)) =
      Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) := by
  rw [prodAddChar_apply, ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, ← Complex.exp_add]; congr 1; push_cast; ring

theorem prodAddChar_neg_intCast (n : ℕ) [NeZero n] (j k : ℤ × ℤ) :
    prodAddChar n ((k.1 : ZMod n), (k.2 : ZMod n)) (-((j.1 : ZMod n), (j.2 : ZMod n))) =
      Complex.exp
        (-2 * Real.pi * Complex.I * (((j.1 : ℂ) / n) * k.1 + ((j.2 : ℂ) / n) * k.2)) := by
  rw [prodAddChar_apply, Prod.fst_neg, Prod.snd_neg, neg_mul, neg_mul, ← Int.cast_mul,
    ← Int.cast_mul, ← Int.cast_neg, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
    ← Complex.exp_add]; congr 1; push_cast; ring

/-- Pontryagin duality isomorphism `(ZMod n × ZMod n) ≃+ AddChar (ZMod n × ZMod n) ℂ`. -/
noncomputable def prodAddCharEquiv (n : ℕ) [NeZero n] :
    (ZMod n × ZMod n) ≃+ AddChar (ZMod n × ZMod n) ℂ :=
  AddEquiv.ofBijective
    ({ toFun := prodAddChar n, map_zero' := prodAddChar_zero n, map_add' := prodAddChar_add n } :
      (ZMod n × ZMod n) →+ AddChar (ZMod n × ZMod n) ℂ) <| by
    classical
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨prodAddChar_injective n, (AddChar.card_eq (α := ZMod n × ZMod n)).symm⟩

theorem prodAddCharEquiv_def (n : ℕ) [NeZero n] :
    (prodAddCharEquiv n : (ZMod n × ZMod n) → AddChar (ZMod n × ZMod n) ℂ) =
      prodAddChar n := by rfl

@[simp, grind =] theorem prodAddCharEquiv_apply (n : ℕ) [NeZero n] (k : ZMod n × ZMod n) :
    prodAddCharEquiv n k = prodAddChar n k := by rfl

@[simp] theorem prodAddCharEquiv_symm_prodAddChar (n : ℕ) [NeZero n] (k : ZMod n × ZMod n) :
    (prodAddCharEquiv n).symm (prodAddChar n k) = k :=
  (prodAddCharEquiv n).symm_apply_apply k

/-- Bridge identifying `dft2D` with `AddChar.dft` on `ZMod n × ZMod n`. -/
theorem dft2D_eq_addCharDft (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → ℂ) (k : ℤ × ℤ) :
    dft2D n u k = (1 / (n : ℂ) ^ 2) *
      AddChar.dft (toZModGrid n u) (prodAddChar n ((k.1 : ZMod n), (k.2 : ZMod n))) := by
  rw [dft2D_apply, AddChar.dft_apply, sum_zmod_prod_eq_sum_centeredBoxFinset]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [toZModGrid_intCast_of_mem n u hj, smul_eq_mul, mul_comm (u j), prodAddChar_neg_intCast]

theorem toZModGrid_dft2D (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → ℂ) (kZ : ZMod n × ZMod n) :
    toZModGrid n (dft2D n u) kZ =
      (1 / (n : ℂ) ^ 2) * AddChar.dft (toZModGrid n u) (prodAddChar n kZ) := by
  rw [toZModGrid_apply, dft2D_eq_addCharDft]
  simp only [centeredBoxEquivZMod_symm_fst, centeredBoxEquivZMod_symm_snd,
    intCast_centeredEquivZMod_symm_eq]

/-- Bridge identifying `idft2D` with `AddChar.dftInv` on `ZMod n × ZMod n`. -/
theorem idft2D_eq_addCharDftInv (n : ℕ) [NeZero n] (uHat : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) :
    idft2D n uHat j =
      (n : ℂ) ^ 2 * AddChar.dftInv (fun χ ↦ toZModGrid n uHat ((prodAddCharEquiv n).symm χ))
        ((j.1 : ZMod n), (j.2 : ZMod n)) := by
  have hn : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [idft2D_apply, AddChar.dftInv_apply, Fintype.card_prod, ZMod.card, ← sq]
  push_cast; rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [← Fintype.sum_equiv (prodAddCharEquiv n).toEquiv _ _ fun k ↦ by
    change _ = (prodAddChar n k) ((j.1 : ZMod n), (j.2 : ZMod n)) *
      toZModGrid n uHat ((prodAddCharEquiv n).symm (prodAddChar n k))
    rw [prodAddCharEquiv_symm_prodAddChar]]
  rw [sum_zmod_prod_eq_sum_centeredBoxFinset]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [toZModGrid_intCast_of_mem n uHat hk, prodAddChar_intCast, mul_comm]

theorem toZModGrid_idft2D (n : ℕ) [NeZero n] (uHat : (ℤ × ℤ) → ℂ) (jZ : ZMod n × ZMod n) :
    toZModGrid n (idft2D n uHat) jZ =
      (n : ℂ) ^ 2 * AddChar.dftInv
        (fun χ ↦ toZModGrid n uHat ((prodAddCharEquiv n).symm χ)) jZ := by
  rw [toZModGrid_apply, idft2D_eq_addCharDftInv]
  simp only [centeredBoxEquivZMod_symm_fst, centeredBoxEquivZMod_symm_snd,
    intCast_centeredEquivZMod_symm_eq]

/-- Exact discrete Fourier inversion: `idft2D n (dft2D n u) = circPadGrid n u`. -/
theorem idft2D_dft2D (n : ℕ) [NeZero n] (u : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) :
    idft2D n (dft2D n u) j = circPadGrid n u j := by
  have hn : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [idft2D_eq_addCharDftInv]
  have hfn : (fun χ ↦ toZModGrid n (dft2D n u) ((prodAddCharEquiv n).symm χ)) =
      (1 / (n : ℂ) ^ 2) • AddChar.dft (toZModGrid n u) := by
    ext χ; rw [toZModGrid_dft2D, Pi.smul_apply, smul_eq_mul]
    exact congrArg ((1 / (n : ℂ) ^ 2) * AddChar.dft (toZModGrid n u) ·)
      ((prodAddCharEquiv n).apply_symm_apply χ)
  rw [hfn, AddChar.dftInv_smul, Pi.smul_apply, smul_eq_mul, AddChar.dftInv_dft_apply,
    ← mul_assoc, mul_one_div_cancel hn, one_mul, circPadGrid_eq_toZModGrid]

/-- On `[n]^2`, `idft2D n (dft2D n u)` recovers `u` exactly. -/
theorem idft2D_dft2D_of_mem {n : ℕ} (hn : 0 < n) (u : (ℤ × ℤ) → ℂ) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset n) : idft2D n (dft2D n u) j = u j := by
  have : NeZero n := ⟨hn.ne'⟩; rw [idft2D_dft2D, circPadGrid_of_mem n u hj]

/-- Exact right Fourier inversion: `dft2D n (idft2D n uHat) = circPadGrid n uHat`. -/
theorem dft2D_idft2D (n : ℕ) [NeZero n] (uHat : (ℤ × ℤ) → ℂ) (k : ℤ × ℤ) :
    dft2D n (idft2D n uHat) k = circPadGrid n uHat k := by
  have hn : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [dft2D_eq_addCharDft]
  have hfn : toZModGrid n (idft2D n uHat) =
      (n : ℂ) ^ 2 • AddChar.dftInv
        (fun χ ↦ toZModGrid n uHat ((prodAddCharEquiv n).symm χ)) := by
    ext jZ; rw [toZModGrid_idft2D, Pi.smul_apply, smul_eq_mul]
  rw [hfn, AddChar.dft_smul, Pi.smul_apply, smul_eq_mul, AddChar.dft_dftInv_apply,
    ← mul_assoc, one_div_mul_cancel hn, one_mul, prodAddCharEquiv_symm_prodAddChar,
    circPadGrid_eq_toZModGrid]

/-- On `[n]^2`, `dft2D n (idft2D n uHat)` recovers `uHat` exactly. -/
theorem dft2D_idft2D_of_mem {n : ℕ} (hn : 0 < n) (uHat : (ℤ × ℤ) → ℂ) {k : ℤ × ℤ}
    (hk : k ∈ centeredBoxFinset n) : dft2D n (idft2D n uHat) k = uHat k := by
  have : NeZero n := ⟨hn.ne'⟩; rw [dft2D_idft2D, circPadGrid_of_mem n uHat hk]

/-- Character orthogonality on `[n]^2`: the exponential sum vanishes unless `k₁ ≡ k₂ (mod n)`. -/
theorem sum_exp_centeredBoxFinset_sub_eq_ite (n : ℕ) [NeZero n] (k₁ k₂ : ℤ × ℤ) :
    ∑ j ∈ centeredBoxFinset n, Complex.exp (2 * Real.pi * Complex.I *
        (((j.1 : ℂ) / n) * (k₁.1 - k₂.1) + ((j.2 : ℂ) / n) * (k₁.2 - k₂.2))) =
      if (k₁.1 : ZMod n) = (k₂.1 : ZMod n) ∧ (k₁.2 : ZMod n) = (k₂.2 : ZMod n)
      then (n : ℂ) ^ 2 else 0 := by
  have hsum : (∑ j ∈ centeredBoxFinset n, Complex.exp (2 * Real.pi * Complex.I *
      (((j.1 : ℂ) / n) * (k₁.1 - k₂.1) + ((j.2 : ℂ) / n) * (k₁.2 - k₂.2)))) =
      ∑ q : ZMod n × ZMod n, star (prodAddChar n ((k₂.1 : ZMod n), (k₂.2 : ZMod n)) q) *
        prodAddChar n ((k₁.1 : ZMod n), (k₁.2 : ZMod n)) q := by
    rw [sum_zmod_prod_eq_sum_centeredBoxFinset]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : star (prodAddChar n ((k₂.1 : ZMod n), (k₂.2 : ZMod n))
        ((j.1 : ZMod n), (j.2 : ZMod n))) =
        prodAddChar n ((k₂.1 : ZMod n), (k₂.2 : ZMod n)) (-((j.1 : ZMod n), (j.2 : ZMod n))) := by
      rw [RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]
    rw [hconj, prodAddChar_neg_intCast, prodAddChar_intCast, ← Complex.exp_add]
    congr 1; ring
  rw [hsum, AddChar.sum_star_mul_eq_ite, Fintype.card_prod, ZMod.card, ← sq]; push_cast
  have heq : (prodAddChar n ((k₂.1 : ZMod n), (k₂.2 : ZMod n)) =
      prodAddChar n ((k₁.1 : ZMod n), (k₁.2 : ZMod n))) ↔
      ((k₁.1 : ZMod n) = (k₂.1 : ZMod n) ∧ (k₁.2 : ZMod n) = (k₂.2 : ZMod n)) := by
    rw [(prodAddChar_injective n).eq_iff, Prod.ext_iff, eq_comm (a := (k₂.1 : ZMod n)),
      eq_comm (a := (k₂.2 : ZMod n))]
  by_cases h : (k₁.1 : ZMod n) = (k₂.1 : ZMod n) ∧ (k₁.2 : ZMod n) = (k₂.2 : ZMod n)
  · simp [h, heq.mpr h]
  · simp [h, mt heq.mp h]

/-- Orthogonality on `[n]^2` for pairs `k₁, k₂ ∈ centeredBoxFinset n`. -/
theorem sum_exp_centeredBoxFinset_eq_ite (n : ℕ) (k₁ k₂ : ℤ × ℤ)
    (hk₁ : k₁ ∈ centeredBoxFinset n) (hk₂ : k₂ ∈ centeredBoxFinset n) :
    ∑ j ∈ centeredBoxFinset n, Complex.exp (2 * Real.pi * Complex.I *
        (((j.1 : ℂ) / n) * (k₁.1 - k₂.1) + ((j.2 : ℂ) / n) * (k₁.2 - k₂.2))) =
      if k₁ = k₂ then (n : ℂ) ^ 2 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hk₁
  · have : NeZero n := ⟨hn.ne'⟩; rw [sum_exp_centeredBoxFinset_sub_eq_ite]
    have hiff : ((k₁.1 : ZMod n) = (k₂.1 : ZMod n) ∧ (k₁.2 : ZMod n) = (k₂.2 : ZMod n)) ↔
        k₁ = k₂ :=
      ⟨fun ⟨h1, h2⟩ ↦ by
        have := congrArg (fun p : ZMod n × ZMod n ↦ ((centeredBoxEquivZMod n).symm p).1)
          (Prod.ext h1 h2 : ((k₁.1 : ZMod n), (k₁.2 : ZMod n)) = ((k₂.1 : ZMod n), (k₂.2 : ZMod n)))
        simpa [centeredBoxEquivZMod_symm_intCast_eq_self hk₁,
          centeredBoxEquivZMod_symm_intCast_eq_self hk₂] using this,
       fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    by_cases h : k₁ = k₂
    · simp [h]
    · simp [h, mt hiff.mp h]

end DiscreteFourier2D

/-! ### 4. Exact DFT Sampling (`aa_lem:exactdft`) and Trigonometric Interpolation -/

section ExactDFTAndTrigInterp

/-- Lemma: for `m ≤ n`, `0 < n`, the DFT of the grid-sampled
trigonometric polynomial `trigPoly2D m uHat` recovers `uHat` on `[m]^2` and vanishes on
`[n]^2 \ [m]^2`. -/
theorem exact_dft_trigPoly2D {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) (uHat : (ℤ × ℤ) → ℂ)
    {k : ℤ × ℤ} (hk : k ∈ centeredBoxFinset n) :
    dft2D n (sampleTorusGrid (trigPoly2D m uHat) n) k =
      if k ∈ centeredBoxFinset m then uHat k else 0 := by
  let f : (ℤ × ℤ) → ℂ := fun l ↦ if l ∈ centeredBoxFinset m then uHat l else 0
  have hsample : sampleTorusGrid (trigPoly2D m uHat) n = idft2D n f := by
    ext j; rw [sampleTorusGrid_apply, trigPoly2D_gridTorusPoint, idft2D_apply,
      ← Finset.sum_subset (centeredBoxFinset_mono hmn)]
    · exact Finset.sum_congr rfl fun l hl ↦ by simp only [f, hl, ↓reduceIte]
    · intro l _ hlm; simp only [f, hlm, ↓reduceIte, zero_mul]
  rw [hsample, dft2D_idft2D_of_mem hn f hk]

/-- Two-dimensional Dirichlet-type trigonometric interpolation kernel `\psi_n(x)`. -/
noncomputable def trigInterpKernel (n : ℕ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  (1 / (n : ℂ) ^ 2) * ∑ k ∈ centeredBoxFinset n, UnitAddTorus.mFourier (torusMode k) x

theorem trigInterpKernel_def (n : ℕ) : trigInterpKernel n = fun x ↦
    (1 / (n : ℂ) ^ 2) * ∑ k ∈ centeredBoxFinset n, UnitAddTorus.mFourier (torusMode k) x := by rfl

@[simp, grind =] theorem trigInterpKernel_apply (n : ℕ) (x : UnitAddTorus (Fin 2)) :
    trigInterpKernel n x =
      (1 / (n : ℂ) ^ 2) * ∑ k ∈ centeredBoxFinset n, UnitAddTorus.mFourier (torusMode k) x := by rfl

theorem trigInterpKernel_gridTorusPoint (n : ℕ) [NeZero n] (i : ℤ × ℤ) :
    trigInterpKernel n (gridTorusPoint n i) =
      if (i.1 : ZMod n) = 0 ∧ (i.2 : ZMod n) = 0 then 1 else 0 := by
  have hn : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [trigInterpKernel_apply]
  have hsum : (∑ k ∈ centeredBoxFinset n,
      UnitAddTorus.mFourier (torusMode k) (gridTorusPoint n i)) =
      ∑ k ∈ centeredBoxFinset n, Complex.exp (2 * Real.pi * Complex.I *
        (((k.1 : ℂ) / n) * (i.1 - (0 : ℤ)) + ((k.2 : ℂ) / n) * (i.2 - (0 : ℤ)))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [mFourier_torusMode_gridTorusPoint]; congr 1; simp; ring
  have hsub := sum_exp_centeredBoxFinset_sub_eq_ite n i (0, 0)
  simp only [Int.cast_zero, sub_zero] at hsum hsub ⊢
  rw [hsum, hsub]; split_ifs
  · exact one_div_mul_cancel hn
  · exact mul_zero _

/-- Trigonometric interpolation operator from values on `[n]^2`. -/
noncomputable def trigInterp (n : ℕ) (uVals : (ℤ × ℤ) → ℂ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ j ∈ centeredBoxFinset n, uVals j * trigInterpKernel n (x - gridTorusPoint n j)

theorem trigInterp_def (n : ℕ) (uVals : (ℤ × ℤ) → ℂ) : trigInterp n uVals = fun x ↦
    ∑ j ∈ centeredBoxFinset n, uVals j * trigInterpKernel n (x - gridTorusPoint n j) := by rfl

@[simp, grind =] theorem trigInterp_apply (n : ℕ) (uVals : (ℤ × ℤ) → ℂ)
    (x : UnitAddTorus (Fin 2)) : trigInterp n uVals x =
    ∑ j ∈ centeredBoxFinset n, uVals j * trigInterpKernel n (x - gridTorusPoint n j) := by rfl

/-- Equivalence (`\eqref{aa_eq:trigointerp}`) between kernel trigonometric interpolation and
evaluating the trigonometric polynomial with DFT coefficients `dft2D n uVals`. -/
theorem trigInterp_eq_trigPoly2D_dft2D (n : ℕ) (uVals : (ℤ × ℤ) → ℂ)
    (x : UnitAddTorus (Fin 2)) : trigInterp n uVals x = trigPoly2D n (dft2D n uVals) x := by
  rw [trigInterp_apply, trigPoly2D_apply]
  simp only [trigInterpKernel_apply, mFourier_apply_sub]
  have h1 : (∑ j ∈ centeredBoxFinset n, uVals j * ((1 / (n : ℂ) ^ 2) *
      ∑ k ∈ centeredBoxFinset n, UnitAddTorus.mFourier (torusMode k) x *
        UnitAddTorus.mFourier (-(torusMode k)) (gridTorusPoint n j))) =
      ∑ j ∈ centeredBoxFinset n, ∑ k ∈ centeredBoxFinset n, uVals j * ((1 / (n : ℂ) ^ 2) *
        (UnitAddTorus.mFourier (torusMode k) x *
          UnitAddTorus.mFourier (-(torusMode k)) (gridTorusPoint n j))) :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dft2D_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mFourier_neg_torusMode_gridTorusPoint]; ring

/-- On `[n]^2`, `trigInterp n uVals` reproduces `uVals` at grid points `gridTorusPoint n j`. -/
theorem trigInterp_gridTorusPoint {n : ℕ} (hn : 0 < n) (uVals : (ℤ × ℤ) → ℂ) {j : ℤ × ℤ}
    (hj : j ∈ centeredBoxFinset n) : trigInterp n uVals (gridTorusPoint n j) = uVals j := by
  rw [trigInterp_eq_trigPoly2D_dft2D, trigPoly2D_gridTorusPoint, ← idft2D_apply,
    idft2D_dft2D_of_mem hn uVals hj]

/-- Everywhere on the integer grid, `trigInterp n uVals` equals `circPadGrid n uVals`. -/
theorem trigInterp_gridTorusPoint_eq_circPadGrid (n : ℕ) [NeZero n] (uVals : (ℤ × ℤ) → ℂ)
    (j : ℤ × ℤ) : trigInterp n uVals (gridTorusPoint n j) = circPadGrid n uVals j := by
  rw [trigInterp_eq_trigPoly2D_dft2D, trigPoly2D_gridTorusPoint, ← idft2D_apply, idft2D_dft2D]

/-- Exact sampling-interpolation reproduction (`\eqref{aa_eq:trigointerp}`) for trigonometric
polynomials of degree `m ≤ n`. -/
theorem trigInterp_trigPoly2D_eq {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) (uHat : (ℤ × ℤ) → ℂ)
    (x : UnitAddTorus (Fin 2)) :
    trigInterp n (sampleTorusGrid (trigPoly2D m uHat) n) x = trigPoly2D m uHat x := by
  rw [trigInterp_eq_trigPoly2D_dft2D, trigPoly2D_apply, trigPoly2D_apply,
    ← Finset.sum_subset (centeredBoxFinset_mono hmn)]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [exact_dft_trigPoly2D hmn hn uHat (centeredBoxFinset_mono hmn hk),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  · intro k hk hkm
    rw [exact_dft_trigPoly2D hmn hn uHat hk, ite_eq_right_iff.mpr (fun h ↦ absurd h hkm), zero_mul]

end ExactDFTAndTrigInterp

/-! ### 5. Discrete Convolution Theorem (`aa_thm:discconvthm`) -/

section DiscreteConvolutionTheorem

/-- Pointwise DFT multiplicativity for same-size circular discrete convolution. -/
theorem dft2D_discConvCirc (n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → ℂ) (k : ℤ × ℤ) :
    dft2D n (discConvCirc n n κ u) k = (n : ℂ) ^ 2 * (dft2D n κ k * dft2D n u k) := by
  have hn : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [dft2D_eq_addCharDft, dft2D_eq_addCharDft, dft2D_eq_addCharDft]
  have hconv : toZModGrid n (discConvCirc n n κ u) =
      AddChar.discreteConv (toZModGrid n κ) (toZModGrid n u) := by
    ext p; exact toZModGrid_discConvCirc_self_eq_discreteConv n κ u p
  rw [hconv, AddChar.dft_discreteConv_apply]; field_simp

/-- Theorem (`\label{aa_thm:discconvthm}`, Discrete Convolution Theorem):
`(1 / n^2) • discConvCirc n n κ u = idft2D n (fun k ↦ dft2D n κ k * dft2D n u k)`. -/
theorem discConvCirc_eq_idft2D_mul_dft2D (n : ℕ) [NeZero n] (κ u : (ℤ × ℤ) → ℂ) :
    (1 / (n : ℂ) ^ 2) • discConvCirc n n κ u = idft2D n (fun k ↦ dft2D n κ k * dft2D n u k) := by
  have hn1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext j; rw [Pi.smul_apply, smul_eq_mul]
  have hidft : idft2D n (dft2D n (discConvCirc n n κ u)) j = discConvCirc n n κ u j := by
    rw [idft2D_dft2D, circPadGrid_eq_toZModGrid]
    obtain ⟨k1, hk1⟩ := exists_mul_period_eq_centeredEquivZMod_symm n j.1
    obtain ⟨k2, hk2⟩ := exists_mul_period_eq_centeredEquivZMod_symm n j.2
    rw [toZModGrid_apply, centeredBoxEquivZMod_symm_eq, hk1, hk2, discConvCirc_periodic]
  have hrhs : idft2D n (dft2D n (discConvCirc n n κ u)) j =
      (n : ℂ) ^ 2 * idft2D n (fun k ↦ dft2D n κ k * dft2D n u k) j := by
    have hfn : dft2D n (discConvCirc n n κ u) = (n : ℂ) ^ 2 • fun k ↦ dft2D n κ k * dft2D n u k :=
      funext (dft2D_discConvCirc n κ u)
    rw [hfn, idft2D_smul, Pi.smul_apply, smul_eq_mul]
  rw [← hidft, hrhs]; field_simp

end DiscreteConvolutionTheorem

/-! ### 6. Non-Degenerate Sanity Check (`m = 2, n = 4`) -/

section SanityChecks

theorem exact_dft_trigPoly2D_two_four_in :
    dft2D 4 (sampleTorusGrid (trigPoly2D 2 fun k ↦ (k.1 : ℂ) + 2 * Complex.I * k.2 + 3) 4)
      (-1, 0) = 2 := by
  have hk : ((-1 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 4 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hm : ((-1 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 2 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  rw [exact_dft_trigPoly2D (by omega) (by norm_num) _ hk, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
  norm_num

theorem exact_dft_trigPoly2D_two_four_out :
    dft2D 4 (sampleTorusGrid (trigPoly2D 2 fun k ↦ (k.1 : ℂ) + 2 * Complex.I * k.2 + 3) 4)
      (-2, 1) = 0 := by
  have hk : ((-2 : ℤ), (1 : ℤ)) ∈ centeredBoxFinset 4 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hm : ((-2 : ℤ), (1 : ℤ)) ∉ centeredBoxFinset 2 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  rw [exact_dft_trigPoly2D (by omega) (by norm_num) _ hk,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]

theorem trigInterp_trigPoly2D_two_four (x : UnitAddTorus (Fin 2)) :
    trigInterp 4 (sampleTorusGrid (trigPoly2D 2 fun k ↦ (k.1 : ℂ) + 2 * Complex.I * k.2 + 3) 4)
      x = trigPoly2D 2 (fun k ↦ (k.1 : ℂ) + 2 * Complex.I * k.2 + 3) x :=
  trigInterp_trigPoly2D_eq (by omega) (by norm_num) _ x

theorem discConvCirc_two_four_sanity :
    dft2D 4 ((1 / ((4 : ℕ) : ℂ) ^ 2) • discConvCirc 4 4
      (sampleTorusGrid (trigPoly2D 2 fun k ↦ if k = (-1, 0) then 2 else 1) 4)
      (sampleTorusGrid (trigPoly2D 2 fun k ↦ (k.1 : ℂ) + 2 * Complex.I * k.2 + 3) 4))
      (-1, 0) = 4 := by
  rw [discConvCirc_eq_idft2D_mul_dft2D]
  have hk : ((-1 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 4 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hm : ((-1 : ℤ), (0 : ℤ)) ∈ centeredBoxFinset 2 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  rw [dft2D_idft2D_of_mem (by norm_num) _ hk, exact_dft_trigPoly2D (by omega) (by norm_num) _ hk,
    exact_dft_trigPoly2D (by omega) (by norm_num) _ hk, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
  norm_num

end SanityChecks

end Papers.arxiv_2608_05839
