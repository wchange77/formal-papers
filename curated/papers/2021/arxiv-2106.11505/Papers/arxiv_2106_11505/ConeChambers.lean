module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2106_11505.ConeGeometry

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Leroux Cone-Chamber and Rational-Wall Extraction Theorem

This module proves that any predicate `Y : Set (Fin k → ℕ)` satisfying `HasAffineSubmonoidPumping Y`
(i.e. both `Y` and `Yᶜ`, and all their affine preimages, admit finite submonoid-coset covers and
monotone-sequence submonoid pumping) is semilinear (`IsSemilinearSet Y`).

## Main definitions

- `HasSubmonoidPumping`: finite submonoid-coset cover + monotone-sequence submonoid pumping.
- `HasAffineSubmonoidPumping`: closure of `HasSubmonoidPumping` under all affine preimages for
  both `Y` and `Yᶜ`.

## Main results

- `isSemilinearSet_of_hasAffineSubmonoidPumping`: every `Y : Set (Fin k → ℕ)` satisfying
  `HasAffineSubmonoidPumping Y` is semilinear.
-/

public section

namespace Papers.arxiv_2106_11505

section ConeChambers

open Set Metric Matrix Pointwise

/-- A set `Y : Set (Fin k → ℕ)` has submonoid pumping if it is a finite union of cosets of
additive submonoids AND every infinite sequence in `Y` has `i < j` with `f i ≤ f j` and an
additive submonoid `M` containing `f j - f i` such that `f i + M ⊆ Y`. -/
@[expose] def HasSubmonoidPumping {k : ℕ} (Y : Set (Fin k → ℕ)) : Prop :=
  (∃ (n : ℕ) (x : Fin n → Fin k → ℕ) (M : Fin n → AddSubmonoid (Fin k → ℕ)),
    Y = ⋃ i : Fin n, x i +ᵥ (M i : Set (Fin k → ℕ))) ∧
  (∀ f : ℕ → Fin k → ℕ, (∀ n, f n ∈ Y) →
    ∃ i j : ℕ, i < j ∧ f i ≤ f j ∧
      ∃ M : AddSubmonoid (Fin k → ℕ),
        f j - f i ∈ M ∧ ∀ m ∈ M, f i + m ∈ Y)

/-- Both `Y` and `Yᶜ`, and all their preimages under affine maps `m ↦ a + L m`, satisfy
`HasSubmonoidPumping`. -/
@[expose] def HasAffineSubmonoidPumping {k : ℕ} (Y : Set (Fin k → ℕ)) : Prop :=
  ∀ (k' : ℕ) (a : Fin k → ℕ) (L : (Fin k' → ℕ) →+ (Fin k → ℕ)),
    HasSubmonoidPumping { m : Fin k' → ℕ | a + L m ∈ Y } ∧
    HasSubmonoidPumping { m : Fin k' → ℕ | a + L m ∉ Y }

/-- `HasAffineSubmonoidPumping` is inherited by affine preimages. -/
theorem hasAffineSubmonoidPumping_preimage {k k₁ : ℕ} {Y : Set (Fin k → ℕ)}
    (hY : HasAffineSubmonoidPumping Y) (a₁ : Fin k → ℕ) (L₁ : (Fin k₁ → ℕ) →+ (Fin k → ℕ)) :
    HasAffineSubmonoidPumping { m : Fin k₁ → ℕ | a₁ + L₁ m ∈ Y } := by
  intro k₂ a₂ L₂
  have h := hY k₂ (a₁ + L₁ a₂) (L₁.comp L₂)
  simpa [AddMonoidHom.comp_apply, map_add, add_assoc] using h

/-- `HasAffineSubmonoidPumping` is symmetric under complement. -/
theorem hasAffineSubmonoidPumping_compl {k : ℕ} {Y : Set (Fin k → ℕ)}
    (hY : HasAffineSubmonoidPumping Y) : HasAffineSubmonoidPumping Yᶜ := by
  intro k' a L
  obtain ⟨h1, h2⟩ := hY k' a L
  simpa [Set.mem_compl_iff] using And.intro h2 h1

/-! ### Semilinearity of integer linear equations, half-spaces, and hyperplanes -/

/-- Integer dot product `∑ r, f r * (z r : ℤ)`. -/
@[expose] def intDot {k : ℕ} (f : Fin k → ℤ) (z : Fin k → ℕ) : ℤ :=
  ∑ r : Fin k, f r * (z r : ℤ)

/-- `intDot` is additive in its second argument. -/
theorem intDot_add {k : ℕ} (f : Fin k → ℤ) (x y : Fin k → ℕ) :
    intDot f (x + y) = intDot f x + intDot f y := by
  simp [intDot, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

/-- `intDot` with the `c`-th standard basis vector extracts `(z c : ℤ)`. -/
theorem intDot_single_one {k : ℕ} (c : Fin k) (z : Fin k → ℕ) :
    intDot (Pi.single c 1) z = (z c : ℤ) := by
  simp [intDot, Pi.single_apply]

/-- Casting `intDot f z` to `ℝ` equals the real dot product `(f : ℝ) ⬝ᵥ toRealVec z`. -/
theorem intDot_cast_real {k : ℕ} (f : Fin k → ℤ) (z : Fin k → ℕ) :
    (intDot f z : ℝ) = (fun r ↦ (f r : ℝ)) ⬝ᵥ toRealVec z := by
  simp [intDot, dotProduct, toRealVec_apply]

/-- An integer linear equation `{ z | intDot f z = c }` is semilinear. -/
theorem isSemilinearSet_intDot_eq {k : ℕ} (f : Fin k → ℤ) (c : ℤ) :
    IsSemilinearSet { z : Fin k → ℕ | intDot f z = c } := by
  let fpos : Fin k → ℕ := fun r ↦ (f r).toNat
  let fneg : Fin k → ℕ := fun r ↦ (-f r).toNat
  let cpos : ℕ := c.toNat
  let cneg : ℕ := (-c).toNat
  have heq : { z : Fin k → ℕ | intDot f z = c } =
      { z : Fin k → ℕ | ![cneg] + Matrix.of ![fpos] *ᵥ z = ![cpos] + Matrix.of ![fneg] *ᵥ z } := by
    ext z
    simp only [Set.mem_ofPred_eq, intDot, funext_iff, Fin.forall_fin_one, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Matrix.of_apply]
    constructor
    · intro h
      have hcast : (cneg : ℤ) + ∑ r : Fin k, (fpos r : ℤ) * (z r : ℤ) =
          (cpos : ℤ) + ∑ r : Fin k, (fneg r : ℤ) * (z r : ℤ) := by
        have hsub : (∑ r : Fin k, (fpos r : ℤ) * (z r : ℤ)) -
            (∑ r : Fin k, (fneg r : ℤ) * (z r : ℤ)) = c := by
          rw [← Finset.sum_sub_distrib, ← h]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr : (fpos r : ℤ) - (fneg r : ℤ) = f r := by simp only [fpos, fneg]; omega
          rw [← sub_mul, hr]
        have hc : (cpos : ℤ) - (cneg : ℤ) = c := by simp only [cpos, cneg]; omega
        linarith
      exact_mod_cast hcast
    · intro h
      have hcast : (cneg : ℤ) + ∑ r : Fin k, (fpos r : ℤ) * (z r : ℤ) =
          (cpos : ℤ) + ∑ r : Fin k, (fneg r : ℤ) * (z r : ℤ) := by
        exact_mod_cast h
      have hc : (cpos : ℤ) - (cneg : ℤ) = c := by simp only [cpos, cneg]; omega
      have hsub : ∑ r : Fin k, f r * (z r : ℤ) =
          (∑ r : Fin k, (fpos r : ℤ) * (z r : ℤ)) -
          (∑ r : Fin k, (fneg r : ℤ) * (z r : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr : (fpos r : ℤ) - (fneg r : ℤ) = f r := by simp only [fpos, fneg]; omega
        rw [← sub_mul, hr]
      linarith
  rw [heq]
  exact Nat.isSemilinearSet_setOfPred_mulVec_eq ![cneg] ![cpos]
    (Matrix.of ![fpos]) (Matrix.of ![fneg])

/-- An integer half-space `{ z | c ≤ intDot f z }` is semilinear. -/
theorem isSemilinearSet_intDot_ge {k : ℕ} (f : Fin k → ℤ) (c : ℤ) :
    IsSemilinearSet { z : Fin k → ℕ | c ≤ intDot f z } := by
  let f' : Fin (k + 1) → ℤ := Fin.snoc f (-1)
  let proj : (Fin (k + 1) → ℕ) →+ (Fin k → ℕ) :=
    { toFun := fun w r ↦ w r.castSucc
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have himg : { z : Fin k → ℕ | c ≤ intDot f z } =
      proj '' { w : Fin (k + 1) → ℕ | intDot f' w = c } := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hle
      let s : ℕ := (intDot f z - c).toNat
      refine ⟨Fin.snoc z s, ?_, ?_⟩
      · simp only [intDot, Fin.sum_univ_castSucc, f', Fin.snoc_castSucc, Fin.snoc_last,
          neg_one_mul]
        have hs : (s : ℤ) = intDot f z - c := Int.toNat_of_nonneg (by linarith)
        simp only [intDot] at hs
        linarith
      · funext r; simp [proj]
    · rintro ⟨w, hw, rfl⟩
      simp only [intDot, Fin.sum_univ_castSucc, f', Fin.snoc_castSucc, Fin.snoc_last,
        neg_one_mul] at hw
      have hlast : (0 : ℤ) ≤ (w (Fin.last k) : ℤ) := Int.natCast_nonneg _
      simp only [intDot, proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      linarith
  rw [himg]
  exact (isSemilinearSet_intDot_eq f' c).image proj

/-- An integer half-space `{ z | intDot f z ≤ c }` is semilinear. -/
theorem isSemilinearSet_intDot_le {k : ℕ} (f : Fin k → ℤ) (c : ℤ) :
    IsSemilinearSet { z : Fin k → ℕ | intDot f z ≤ c } := by
  have heq : { z : Fin k → ℕ | intDot f z ≤ c } =
      { z : Fin k → ℕ | -c ≤ intDot (-f) z } := by
    ext z
    simp only [Set.mem_ofPred_eq, intDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact isSemilinearSet_intDot_ge (-f) (-c)

/-- Given the induction hypothesis for dimensions `< k`, intersecting `Y` with any proper rational
affine hyperplane `{ z | intDot f z = c }` (`f ≠ 0`) yields a semilinear set. -/
theorem isSemilinearSet_inter_ratHyperplane {k : ℕ}
    (ih : ∀ k' < k, ∀ Y' : Set (Fin k' → ℕ), HasAffineSubmonoidPumping Y' → IsSemilinearSet Y')
    {Y : Set (Fin k → ℕ)} (hY : HasAffineSubmonoidPumping Y)
    {f : Fin k → ℤ} (hf : f ≠ 0) (c : ℤ) :
    IsSemilinearSet (Y ∩ { z : Fin k → ℕ | intDot f z = c }) := by
  classical
  have hH_sl : IsSemilinearSet { z : Fin k → ℕ | intDot f z = c } :=
    isSemilinearSet_intDot_eq f c
  have hH_prop := hH_sl.isProperSemilinearSet
  rw [isProperSemilinearSet_iff] at hH_prop
  rcases hH_prop with ⟨T, hT, hH_eq⟩
  rw [hH_eq, Set.sUnion_eq_biUnion, Set.inter_iUnion₂]
  refine IsSemilinearSet.biUnion_finset fun L hL ↦ ?_
  have hL_sub : L ⊆ { z : Fin k → ℕ | intDot f z = c } := by
    rw [hH_eq]; exact Set.subset_sUnion_of_mem hL
  rcases hT L hL with ⟨a, P, hP_fin, hP_indep, rfl⟩
  have : Fintype P := hP_fin.fintype
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  -- Every period `p ∈ P` satisfies `intDot f p = 0`.
  have hP_ker : ∀ p ∈ P, intDot f p = 0 := by
    intro p hp
    have ha_mem : a ∈ { z : Fin k → ℕ | intDot f z = c } :=
      hL_sub ⟨0, AddSubmonoid.zero_mem _, by simp⟩
    have hap_mem : a + p ∈ { z : Fin k → ℕ | intDot f z = c } :=
      hL_sub ⟨p, AddSubmonoid.subset_closure hp, by simp⟩
    simp only [Set.mem_ofPred_eq, intDot, Pi.add_apply, Nat.cast_add, mul_add,
      Finset.sum_add_distrib] at ha_mem hap_mem
    simp only [intDot]
    linarith
  -- The `ℚ`-linear functional `x ↦ ∑ r, (f r : ℚ) * x r` is nonzero and kills `toRatVec '' P`.
  let φ : (Fin k → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ ∑ r : Fin k, (f r : ℚ) * x r
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring }
  have hφ_ne : φ ≠ 0 := by
    intro h0
    apply hf
    funext r
    have hr := congrArg (fun g : (Fin k → ℚ) →ₗ[ℚ] ℚ ↦ g (Pi.single r 1)) h0
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hr
    have hsum : ∑ i : Fin k, (f i : ℚ) * Pi.single (M := fun _ : Fin k ↦ ℚ) r (1 : ℚ) i =
        (f r : ℚ) := by
      simp [Pi.single_apply]
    rw [hsum] at hr
    exact_mod_cast hr
  have hker_lt : LinearMap.ker φ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hφ_ne
    refine LinearMap.ext fun x ↦ ?_
    have : x ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using this
  have hker_dim : Module.finrank ℚ (LinearMap.ker φ) < k := by
    have hlt := Submodule.finrank_lt (ne_of_lt hker_lt)
    simpa [Module.finrank_fin_fun] using hlt
  -- `toRatVec` on `P` is `ℚ`-linearly independent inside `LinearMap.ker φ`.
  have hP_rat_indep : LinearIndependent ℚ (fun i : Fin (Fintype.card P) ↦ toRatVec (e i).1) := by
    have hli_nat : LinearIndepOn ℕ id P := hP_indep
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [linearIndepOn_iff_linearIndepOn_finset] at hli_nat
    -- Clear denominators of `g`.
    let Dq : ℕ := ∏ j : Fin (Fintype.card P), (g j).den
    have hDq_pos : 0 < Dq := Finset.prod_pos fun j _ ↦ (g j).pos
    let g_int : Fin (Fintype.card P) → ℤ := fun j ↦ (g j).num * (Dq / (g j).den : ℕ)
    have hg_int_eq : ∀ j, (g_int j : ℚ) = (Dq : ℚ) * g j := by
      intro j
      have hdvd : (g j).den ∣ Dq := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hden_ne : ((g j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (g j).pos)
      simp only [g_int, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
      conv_rhs => rw [← Rat.num_div_den (g j)]
      field_simp [hden_ne]
    have hsum_int : ∑ j : Fin (Fintype.card P), g_int j • (fun r ↦ ((e j).1 r : ℤ)) = 0 := by
      funext r
      have hr := congrFun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toRatVec_apply,
        Pi.zero_apply] at hr ⊢
      have hmul : (Dq : ℚ) * ∑ j : Fin (Fintype.card P), g j * ((e j).1 r : ℚ) = 0 := by
        rw [hr, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hcast : (∑ j : Fin (Fintype.card P), g_int j * ((e j).1 r : ℤ) : ℚ) = 0 := by
        rw [← hmul]; push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hg_int_eq j]; ring
      exact_mod_cast hcast
    -- Split `g_int = g_pos - g_neg` and apply `ℕ`-linear independence of `P`.
    let g_pos : (Fin k → ℕ) → ℕ := fun x ↦ if hx : x ∈ P then (g_int (e.symm ⟨x, hx⟩)).toNat else 0
    let g_neg : (Fin k → ℕ) → ℕ := fun x ↦ if hx : x ∈ P then (-g_int (e.symm ⟨x, hx⟩)).toNat else 0
    let S_P : Finset (Fin k → ℕ) := Finset.univ.image fun j : Fin (Fintype.card P) ↦ (e j).1
    have hS_sub : (S_P : Set (Fin k → ℕ)) ⊆ P := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, -, rfl⟩
      exact (e j).2
    have hlin_fin := (linearIndepOn_finset_iffₛ.mp (hli_nat S_P hS_sub)) g_pos g_neg
    have hsum_eq : ∑ x ∈ S_P, g_pos x • x = ∑ x ∈ S_P, g_neg x • x := by
      have heq_img : ∀ (hfun : (Fin k → ℕ) → Fin k → ℕ),
          ∑ x ∈ S_P, hfun x = ∑ j : Fin (Fintype.card P), hfun (e j).1 := by
        intro hfun
        refine Finset.sum_image fun j₁ _ j₂ _ heq ↦ e.injective (Subtype.ext heq)
      rw [heq_img, heq_img]
      funext r
      have hr := congrFun hsum_int r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
      have hcast : (∑ j : Fin (Fintype.card P), (g_pos (e j).1 : ℤ) * ((e j).1 r : ℤ)) -
          (∑ j : Fin (Fintype.card P), (g_neg (e j).1 : ℤ) * ((e j).1 r : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib, ← hr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (e j).1 ∈ P := (e j).2
        have hpos_j : g_pos (e j).1 = (g_int j).toNat := by simp [g_pos, hj]
        have hneg_j : g_neg (e j).1 = (-g_int j).toNat := by simp [g_neg, hj]
        rw [hpos_j, hneg_j, ← sub_mul]
        congr 1; omega
      exact_mod_cast (sub_eq_zero.mp hcast)
    have hgi_eq := hlin_fin hsum_eq (e i).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hiP : (e i).1 ∈ P := (e i).2
    simp only [g_pos, g_neg, hiP, ↓reduceDIte] at hgi_eq
    rw [show (⟨(e i).1, hiP⟩ : P) = e i from Subtype.eta _ _, Equiv.symm_apply_apply] at hgi_eq
    have hgi0 : g_int i = 0 := by omega
    have hDq_ne : (Dq : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDq_pos)
    have h0 : (Dq : ℚ) * g i = 0 := by rw [← hg_int_eq i, hgi0, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hDq_ne
  -- Lift `toRatVec (e i)` into `LinearMap.ker φ`, yielding `card P ≤ finrank (ker φ) < k`.
  let v_ker : Fin (Fintype.card P) → LinearMap.ker φ := fun i ↦
    ⟨toRatVec (e i).1, by
      simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, toRatVec_apply]
      have hk0 := hP_ker (e i).1 (e i).2
      simp only [intDot] at hk0
      exact_mod_cast hk0⟩
  have hv_indep : LinearIndependent ℚ v_ker := by
    refine LinearIndependent.of_comp (LinearMap.ker φ).subtype ?_
    simpa [v_ker, Function.comp_def] using hP_rat_indep
  have hcard_lt : Fintype.card P < k :=
    lt_of_le_of_lt (by simpa using hv_indep.fintype_card_le_finrank) hker_dim
  -- Parametrize `a +ᵥ closure P` by `m : Fin (card P) → ℕ ↦ a + L_P m`.
  let L_P : (Fin (Fintype.card P) → ℕ) →+ (Fin k → ℕ) :=
    { toFun := fun m ↦ ∑ i : Fin (Fintype.card P), m i • (e i).1
      map_zero' := by simp
      map_add' := fun m₁ m₂ ↦ by simp [add_smul, Finset.sum_add_distrib] }
  have hrange : a +ᵥ (AddSubmonoid.closure P : Set (Fin k → ℕ)) =
      a +ᵥ Set.range L_P := by
    congr 1
    ext x
    simp only [SetLike.mem_coe, Set.mem_range]
    have hPf : (P : Set (Fin k → ℕ)) = (hP_fin.toFinset : Set (Fin k → ℕ)) := by simp
    conv_lhs => rw [hPf, AddSubmonoid.mem_closure_finset]
    constructor
    · rintro ⟨c, -, rfl⟩
      refine ⟨fun i ↦ c (e i).1, ?_⟩
      simp only [L_P, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← Finset.sum_coe_sort hP_fin.toFinset]
      let e' : Fin (Fintype.card P) ≃ hP_fin.toFinset :=
        e.trans (Equiv.subtypeEquivRight fun x ↦ (hP_fin.mem_toFinset).symm)
      exact Fintype.sum_equiv e' _ _ (fun i ↦ rfl)
    · rintro ⟨m, rfl⟩
      refine ⟨fun x ↦ if hx : x ∈ P then m (e.symm ⟨x, hx⟩) else 0, ?_, ?_⟩
      · intro x hx
        simp only [Function.mem_support, ne_eq] at hx
        by_contra hnot
        have hnotP : x ∉ P := by simpa [hP_fin.mem_toFinset] using hnot
        exact hx (dite_eq_right hnotP)
      · simp only [L_P, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← Finset.sum_coe_sort hP_fin.toFinset]
        let e' : Fin (Fintype.card P) ≃ hP_fin.toFinset :=
          e.trans (Equiv.subtypeEquivRight fun x ↦ (hP_fin.mem_toFinset).symm)
        refine (Fintype.sum_equiv e' _ _ fun i ↦ ?_).symm
        have hi : (e i).1 ∈ P := (e i).2
        simp [e', hi]
  have hinter_eq : Y ∩ (a +ᵥ (AddSubmonoid.closure P : Set (Fin k → ℕ))) =
      a +ᵥ (L_P '' { m : Fin (Fintype.card P) → ℕ | a + L_P m ∈ Y }) := by
    rw [hrange]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_vadd_set, Set.mem_range, Set.mem_image,
      Set.mem_ofPred_eq, vadd_eq_add]
    constructor
    · rintro ⟨hzY, _, ⟨m, rfl⟩, rfl⟩
      exact ⟨L_P m, ⟨m, hzY, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨m, hmY, rfl⟩, rfl⟩
      exact ⟨hmY, L_P m, ⟨m, rfl⟩, rfl⟩
  rw [hinter_eq]
  have hY'_sl : IsSemilinearSet { m : Fin (Fintype.card P) → ℕ | a + L_P m ∈ Y } :=
    ih (Fintype.card P) hcard_lt _ (hasAffineSubmonoidPumping_preimage hY a L_P)
  exact (hY'_sl.image L_P).vadd a

/-! ### Full-rank vs. thin submonoids -/

/-- Every submonoid `M ≤ (Fin k → ℕ)` is either full-rank (contains `k` elements with nonzero
integer determinant) or thin (annihilated by a nonzero integer linear functional). -/
theorem exists_basis_or_rat_hyperplane {k : ℕ} (M : AddSubmonoid (Fin k → ℕ)) :
    (∃ b : Fin k → Fin k → ℕ, (∀ t, b t ∈ M) ∧
      (Matrix.of fun r t : Fin k ↦ (b t r : ℤ)).det ≠ 0) ∨
    (∃ f : Fin k → ℤ, f ≠ 0 ∧ ∀ m ∈ M, intDot f m = 0) := by
  classical
  let V : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ (toRatVec '' (M : Set (Fin k → ℕ)))
  by_cases htop : V = ⊤
  · left
    obtain ⟨s, hs_sub, hs_span, hs_indep⟩ :=
      exists_linearIndependent ℚ (toRatVec '' (M : Set (Fin k → ℕ)))
    have hV_eq : Submodule.span ℚ s = ⊤ := hs_span.trans htop
    have : Finite s := hs_indep.finite
    have : Fintype s := Fintype.ofFinite s
    have hrange_s : Set.range (Subtype.val : s → Fin k → ℚ) = s := Subtype.range_coe
    let B : Module.Basis s ℚ (Fin k → ℚ) :=
      Module.Basis.mk hs_indep (by rw [hrange_s, hV_eq])
    have hcard : Fintype.card s = k := by
      have h1 := Module.finrank_eq_card_basis B
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    have hmem : ∀ t : Fin k, ∃ m ∈ M, toRatVec m = (e t).1 := fun t ↦ hs_sub (e t).2
    choose b hbM hbrat using hmem
    refine ⟨b, hbM, ?_⟩
    -- The `ℚ`-matrix of `b` transforms the standard basis to the basis `B ∘ e`, so its det ≠ 0.
    let B' : Module.Basis (Fin k) ℚ (Fin k → ℚ) := B.reindex e.symm
    have hB'_apply : ∀ t : Fin k, B' t = toRatVec (b t) := by
      intro t; simp [B', B, hbrat]
    let A : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun r t ↦ (b t r : ℚ)
    have hAdet : A.det ≠ 0 := by
      have hA_eq : A = (Pi.basisFun ℚ (Fin k)).toMatrix B' := by
        ext r t
        simp [A, Module.Basis.toMatrix_apply, hB'_apply, toRatVec_apply]
      intro h0
      have hmul := (Pi.basisFun ℚ (Fin k)).toMatrix_mul_toMatrix_flip B'
      have hdet1 := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one, ← hA_eq, h0, zero_mul] at hdet1
      exact zero_ne_one hdet1
    have hint_cast : ((Matrix.of fun r t : Fin k ↦ (b t r : ℤ)).det : ℚ) = A.det := by
      have hmap : A = (Int.castRingHom ℚ).mapMatrix (Matrix.of fun r t : Fin k ↦ (b t r : ℤ)) := by
        ext r t; simp [A]
      rw [hmap, ← RingHom.map_det]; rfl
    intro h0
    apply hAdet
    rw [← hint_cast, h0, Int.cast_zero]
  · right
    have hlt : V < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨φ, hφ_ne, hV_ker⟩ := Submodule.exists_le_ker_of_lt_top V hlt
    let q : Fin k → ℚ := fun r ↦ φ (Pi.single r 1)
    have hq_ne : q ≠ 0 := by
      intro h0
      apply hφ_ne
      refine LinearMap.ext fun x ↦ ?_
      have hx : x = ∑ r : Fin k, x r • Pi.single r 1 := by
        funext i; simp [Pi.single_apply]
      have hqr : ∀ r : Fin k, φ (Pi.single r 1) = 0 := fun r ↦ congrFun h0 r
      rw [hx, map_sum]
      simp [hqr]
    let Dq : ℕ := ∏ r : Fin k, (q r).den
    have hDq_pos : 0 < Dq := Finset.prod_pos fun r _ ↦ (q r).pos
    let f : Fin k → ℤ := fun r ↦ (q r).num * (Dq / (q r).den : ℕ)
    have hf_cast : ∀ r : Fin k, (f r : ℚ) = (Dq : ℚ) * q r := by
      intro r
      have hdvd : (q r).den ∣ Dq := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
      have hden_ne : ((q r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (q r).pos)
      simp only [f, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
      conv_rhs => rw [← Rat.num_div_den (q r)]
      field_simp [hden_ne]
    refine ⟨f, ?_, ?_⟩
    · intro h0
      apply hq_ne
      funext r
      have hDq_ne : (Dq : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDq_pos)
      have hr : (Dq : ℚ) * q r = 0 := by rw [← hf_cast r, h0, Pi.zero_apply, Int.cast_zero]
      exact (mul_eq_zero.mp hr).resolve_left hDq_ne
    · intro m hm
      have hφm : φ (toRatVec m) = 0 :=
        LinearMap.mem_ker.mp (hV_ker (Submodule.subset_span ⟨m, hm, rfl⟩))
      have hφ_dot : φ (toRatVec m) = ∑ r : Fin k, q r * (m r : ℚ) := by
        have hm_eq : toRatVec m = ∑ r : Fin k, (m r : ℚ) • Pi.single r 1 := by
          funext i; simp [toRatVec_apply, Pi.single_apply]
        conv_lhs => rw [hm_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hmul : (Dq : ℚ) * (∑ r : Fin k, q r * (m r : ℚ)) = 0 := by
        rw [← hφ_dot, hφm, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hcast : (intDot f m : ℚ) = 0 := by
        simp only [intDot, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        rw [← hmul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hf_cast r]; ring
      exact_mod_cast hcast

/-! ### Covering `[0, ∞)^k`, true walls, chamber purity, and irrational-wall killing -/

/-- A vector `w : Fin k → ℝ` is a true wall for `(A, B)` if there is a point `p ∈ (0, ∞)^k` with
`w ⬝ᵥ p = 0` and a ball `Metric.ball p ε ⊆ (0, ∞)^k` whose open half-balls lie in `A \ B` and
`B \ A` (in either order). -/
@[expose] def IsTrueWall {k : ℕ} (A B : Set (Fin k → ℝ)) (w : Fin k → ℝ) : Prop :=
  ∃ (p : Fin k → ℝ) (ε : ℝ), 0 < ε ∧ (∀ r : Fin k, 0 < p r) ∧ w ⬝ᵥ p = 0 ∧
    Metric.ball p ε ⊆ { x | ∀ r : Fin k, 0 < x r } ∧
    ((∀ x ∈ Metric.ball p ε, w ⬝ᵥ x < 0 → x ∈ A \ B) ∧
     (∀ x ∈ Metric.ball p ε, 0 < w ⬝ᵥ x → x ∈ B \ A) ∨
     (∀ x ∈ Metric.ball p ε, w ⬝ᵥ x < 0 → x ∈ B \ A) ∧
     (∀ x ∈ Metric.ball p ε, 0 < w ⬝ᵥ x → x ∈ A \ B))

/-- Two vectors in `Fin k → ℝ` are parallel if one is a real scalar multiple of the other
(for nonzero vectors, equivalently they have the same orthogonal hyperplane). -/
private theorem nonzero_annihilator_of_two_nonpar {k : ℕ} {p₁ w₁ w₂ : Fin k → ℝ}
    (hw₂ : w₂ ≠ 0) (hnonpar : ∀ c : ℝ, w₁ ≠ c • w₂)
    (hp₁_w₁ : w₁ ⬝ᵥ p₁ ≠ 0) :
    (w₁ ⬝ᵥ p₁) • w₂ - (w₂ ⬝ᵥ p₁) • w₁ ≠ 0 := by
  intro h0
  have heq : (w₁ ⬝ᵥ p₁) • w₂ = (w₂ ⬝ᵥ p₁) • w₁ := sub_eq_zero.mp h0
  by_cases h2 : w₂ ⬝ᵥ p₁ = 0
  · rw [h2, zero_smul] at heq
    rcases smul_eq_zero.mp heq with h1 | h2'
    · exact hp₁_w₁ h1
    · exact hw₂ h2'
  · exact hnonpar ((w₁ ⬝ᵥ p₁) / (w₂ ⬝ᵥ p₁)) (by
      have h := congrArg (fun v : Fin k → ℝ ↦ (w₂ ⬝ᵥ p₁)⁻¹ • v) heq.symm
      simpa [smul_smul, inv_mul_cancel₀ h2, div_eq_inv_mul, mul_comm] using h)

/-- **Open chamber purity**: Suppose `A, B ⊆ Fin k → ℝ` are closed sets covering `[0, ∞)^k`,
`A ⊆ closure (A \ B)`, `B ⊆ closure (B \ A)`, and `H : Finset (Fin k → ℝ)` is a finite set of
nonzero vectors separating `A ∩ B` (every `x ∈ A ∩ B` lies in `ker(w)` for some `w ∈ H`). Then
every open chamber of the true walls `W := { w ∈ H | IsTrueWall A B w }` inside `(0, ∞)^k` is pure
(either `⊆ A \ B` or `⊆ B \ A`). -/
theorem open_chamber_pure {k : ℕ} {A B : Set (Fin k → ℝ)}
    (hA : IsClosed A) (hB : IsClosed B)
    (hcov : { x : Fin k → ℝ | ∀ r : Fin k, 0 ≤ x r } ⊆ A ∪ B)
    (hAdense : A ⊆ closure (A \ B)) (hBdense : B ⊆ closure (B \ A))
    (H : Finset (Fin k → ℝ)) (hH_ne : ∀ w ∈ H, w ≠ 0)
    (hsep : ∀ x ∈ A ∩ B, ∃ w ∈ H, w ⬝ᵥ x = 0)
    (σ : { w // w ∈ H ∧ IsTrueWall A B w } → Bool) :
    let U : Set (Fin k → ℝ) :=
      { x | (∀ r : Fin k, 0 < x r) ∧
        ∀ w : { w // w ∈ H ∧ IsTrueWall A B w },
          if σ w then 0 < w.1 ⬝ᵥ x else w.1 ⬝ᵥ x < 0 }
    U ⊆ A \ B ∨ U ⊆ B \ A := by
  classical
  intro U
  have hU_open : IsOpen U := by
    have hpos : IsOpen { x : Fin k → ℝ | ∀ r : Fin k, 0 < x r } := by
      have heq : { x : Fin k → ℝ | ∀ r : Fin k, 0 < x r } =
          ⋂ r : Fin k, { x | 0 < x r } := by ext x; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun r ↦ isOpen_lt continuous_const (continuous_apply r)
    have hwalls : IsOpen { x : Fin k → ℝ | ∀ w : { w // w ∈ H ∧ IsTrueWall A B w },
        if σ w then 0 < w.1 ⬝ᵥ x else w.1 ⬝ᵥ x < 0 } := by
      have heq : { x : Fin k → ℝ | ∀ w : { w // w ∈ H ∧ IsTrueWall A B w },
          if σ w then 0 < w.1 ⬝ᵥ x else w.1 ⬝ᵥ x < 0 } =
          ⋂ w : { w // w ∈ H ∧ IsTrueWall A B w },
            { x | if σ w then 0 < w.1 ⬝ᵥ x else w.1 ⬝ᵥ x < 0 } := by ext x; simp
      rw [heq]
      have : Finite { w // w ∈ H ∧ IsTrueWall A B w } :=
        Finite.of_injective (fun w : { w // w ∈ H ∧ IsTrueWall A B w } ↦ (⟨w.1, w.2.1⟩ : H))
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H → Fin k → ℝ) h)
      refine isOpen_iInter_of_finite fun w ↦ ?_
      have hdot : Continuous (fun x : Fin k → ℝ ↦ w.1 ⬝ᵥ x) := by
        simp only [dotProduct]
        exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r)
      cases hσ : σ w <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact isOpen_lt hdot continuous_const
      · exact isOpen_lt continuous_const hdot
    exact hpos.inter hwalls
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun r ↦ ?_, fun w ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, one_mul, zero_add]; exact hy.1 r
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.1 r, hy.1 r]
    · have hdot : w.1 ⬝ᵥ (a • x + b • y) = a * (w.1 ⬝ᵥ x) + b * (w.1 ⬝ᵥ y) := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rw [hdot]
      have hxw := hx.2 w
      have hyw := hy.2 w
      cases hσ : σ w <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxw hyw ⊢
      · by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith
          rw [hb1, zero_mul, one_mul, zero_add]; exact hyw
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith
      · by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith
          rw [hb1, zero_mul, one_mul, zero_add]; exact hyw
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith
  -- Any preconnected subset of `(0, ∞)^k` disjoint from `⋃_{w ∈ H} ker(w)` is pure.
  have hconn_pure : ∀ S : Set (Fin k → ℝ), IsPreconnected S →
      S ⊆ { x | ∀ i : Fin k, 0 < x i } →
      (∀ w ∈ H, ∀ x ∈ S, w ⬝ᵥ x ≠ 0) →
      S ⊆ A \ B ∨ S ⊆ B \ A := by
    intro S hS_conn hS_pos hS_avoid
    rcases S.eq_empty_or_nonempty with rfl | ⟨q, hqS⟩
    · left; simp
    have hdisj : Disjoint (S ∩ A) (S ∩ B) := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      obtain ⟨w, hwH, hwx⟩ := hsep x ⟨hxA.2, hxB.2⟩
      exact hS_avoid w hwH x hxA.1 hwx
    have hcover : S ⊆ A ∪ B := fun x hx ↦ hcov (fun i ↦ le_of_lt (hS_pos hx i))
    have hsub_compl : S ⊆ Bᶜ ∪ Aᶜ := by
      intro x hx
      by_cases hxB : x ∈ B
      · right; intro hxA; exact Set.disjoint_left.mp hdisj ⟨hx, hxA⟩ ⟨hx, hxB⟩
      · left; exact hxB
    have hdisj_compl : S ∩ (Bᶜ ∩ Aᶜ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hnotB hnotA
      rcases hcover hx with hA' | hB'
      · exact hnotA hA'
      · exact hnotB hB'
    by_cases hqB : q ∈ B
    · right
      have hqA : q ∉ A := fun hqA ↦
        Set.disjoint_left.mp hdisj ⟨hqS, hqA⟩ ⟨hqS, hqB⟩
      have hsubB : S ⊆ B := by
        intro x hx
        by_contra hxB
        obtain ⟨y, hyS, hyBc, hyAc⟩ :=
          hS_conn Bᶜ Aᶜ hB.isOpen_compl hA.isOpen_compl hsub_compl ⟨x, hx, hxB⟩ ⟨q, hqS, hqA⟩
        have hy_empty : y ∈ (∅ : Set (Fin k → ℝ)) := hdisj_compl ▸ ⟨hyS, hyBc, hyAc⟩
        exact hy_empty
      intro x hx
      exact ⟨hsubB hx, fun hxA ↦ Set.disjoint_left.mp hdisj ⟨hx, hxA⟩ ⟨hx, hsubB hx⟩⟩
    · left
      have hsubA : S ⊆ A := by
        intro x hx
        by_contra hxA
        obtain ⟨y, hyS, hyBc, hyAc⟩ :=
          hS_conn Bᶜ Aᶜ hB.isOpen_compl hA.isOpen_compl hsub_compl ⟨q, hqS, hqB⟩ ⟨x, hx, hxA⟩
        have hy_empty : y ∈ (∅ : Set (Fin k → ℝ)) := hdisj_compl ▸ ⟨hyS, hyBc, hyAc⟩
        exact hy_empty
      intro x hx
      exact ⟨hsubA hx, fun hxB ↦ Set.disjoint_left.mp hdisj ⟨hx, hsubA hx⟩ ⟨hx, hxB⟩⟩
  -- Prove `U ⊆ A \ B ∨ U ⊆ B \ A` by contradiction via a generic segment.
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnotA, hnotB⟩
  obtain ⟨q₂, hq₂U, hq₂_notA⟩ := Set.not_subset.mp hnotA
  obtain ⟨q₁, hq₁U, hq₁_notB⟩ := Set.not_subset.mp hnotB
  -- Cleanly extract `q₁ ∈ A` and `q₂ ∈ B`:
  have hq₁_in_A : q₁ ∈ A := by
    by_contra h1
    exact hq₁_notB ⟨(hcov (fun r ↦ le_of_lt (hq₁U.1 r))).resolve_left h1, h1⟩
  have hq₂_in_B : q₂ ∈ B := by
    by_contra h2
    exact hq₂_notA ⟨(hcov (fun r ↦ le_of_lt (hq₂U.1 r))).resolve_right h2, h2⟩
  -- Use `hAdense` and `hBdense` + openness of `U` to obtain open balls in `U \ B` and `U \ A`.
  obtain ⟨p₁₀, hp₁₀U, hp₁₀AB⟩ :=
    (_root_.mem_closure_iff.mp (hAdense hq₁_in_A)) U hU_open hq₁U
  obtain ⟨p₂₀, hp₂₀U, hp₂₀BA⟩ :=
    (_root_.mem_closure_iff.mp (hBdense hq₂_in_B)) U hU_open hq₂U
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.isOpen_iff.mp (hU_open.inter hB.isOpen_compl) p₁₀ ⟨hp₁₀U, hp₁₀AB.2⟩
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.isOpen_iff.mp (hU_open.inter hA.isOpen_compl) p₂₀ ⟨hp₂₀U, hp₂₀BA.2⟩
  -- Pick `p₁ ∈ ball p₁₀ r₁` avoiding all hyperplanes in `H`.
  let hs₁ : List ((Fin k → ℝ) × ℝ) := H.toList.map fun w ↦ (w, 0)
  have hs₁_ne : ∀ h ∈ hs₁, h.1 ≠ 0 := by
    intro h hh
    simp only [hs₁, List.mem_map, Finset.mem_toList] at hh
    rcases hh with ⟨w, hw, rfl⟩
    exact hH_ne w hw
  obtain ⟨p₁, ε₁, hε₁, hsub₁, havoid₁⟩ := exists_ball_disjoint_hyperplanes hr₁ hs₁ hs₁_ne
  have hp₁_U : p₁ ∈ U := (hball₁ (hsub₁ (Metric.mem_ball_self hε₁))).1
  have hp₁_notB : p₁ ∉ B := (hball₁ (hsub₁ (Metric.mem_ball_self hε₁))).2
  have hp₁_AB : p₁ ∈ A \ B := ⟨(hcov (fun r ↦ le_of_lt (hp₁_U.1 r))).resolve_right hp₁_notB,
    hp₁_notB⟩
  have hp₁_H : ∀ w ∈ H, w ⬝ᵥ p₁ ≠ 0 := fun w hw ↦
    havoid₁ (w, 0) (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩) p₁
      (Metric.mem_ball_self hε₁)
  -- For every non-parallel pair `(w₁, w₂) ∈ H × H`, construct an annihilator of `p₁` and
  -- `ker(w₁) ∩ ker(w₂)`, and pick `p₂ ∈ ball p₂₀ r₂` avoiding all of `H` and all annihilators.
  let pairs : List ((Fin k → ℝ) × (Fin k → ℝ)) :=
    (H.toList.flatMap fun w₁ ↦ H.toList.map fun w₂ ↦ (w₁, w₂)).filter
      fun pr ↦ decide (∀ c : ℝ, pr.1 ≠ c • pr.2)
  let annList : List ((Fin k → ℝ) × ℝ) :=
    pairs.map fun pr ↦ ((pr.1 ⬝ᵥ p₁) • pr.2 - (pr.2 ⬝ᵥ p₁) • pr.1, 0)
  let hs₂ : List ((Fin k → ℝ) × ℝ) := hs₁ ++ annList
  have hs₂_ne : ∀ h ∈ hs₂, h.1 ≠ 0 := by
    intro h hh
    rcases List.mem_append.mp hh with h1 | h2
    · exact hs₁_ne h h1
    · simp only [annList, List.mem_map, pairs, List.mem_filter, List.mem_flatMap,
        Finset.mem_toList, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨w₁, w₂⟩, ⟨⟨w₁', hw₁', w₂', hw₂', heq⟩, hnp⟩, rfl⟩
      injection heq with h1' h2'; subst w₁'; subst w₂'
      exact nonzero_annihilator_of_two_nonpar (hH_ne w₂ hw₂') hnp (hp₁_H w₁ hw₁')
  obtain ⟨p₂, ε₂, hε₂, hsub₂, havoid₂⟩ := exists_ball_disjoint_hyperplanes hr₂ hs₂ hs₂_ne
  have hp₂_U : p₂ ∈ U := (hball₂ (hsub₂ (Metric.mem_ball_self hε₂))).1
  have hp₂_notA : p₂ ∉ A := (hball₂ (hsub₂ (Metric.mem_ball_self hε₂))).2
  have hp₂_BA : p₂ ∈ B \ A := ⟨(hcov (fun r ↦ le_of_lt (hp₂_U.1 r))).resolve_left hp₂_notA,
    hp₂_notA⟩
  have hp₂_H : ∀ w ∈ H, w ⬝ᵥ p₂ ≠ 0 := fun w hw ↦
    havoid₂ (w, 0) (List.mem_append_left _ (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩))
      p₂ (Metric.mem_ball_self hε₂)
  -- Segment `γ t = (1 - t) • p₁ + t • p₂` stays in `U` for `t ∈ [0, 1]`.
  let γ : ℝ → Fin k → ℝ := fun t ↦ (1 - t) • p₁ + t • p₂
  have hγ_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    hU_conv hp₁_U hp₂_U (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_dot : ∀ (w : Fin k → ℝ) (t : ℝ),
      w ⬝ᵥ γ t = (1 - t) * (w ⬝ᵥ p₁) + t * (w ⬝ᵥ p₂) := fun w t ↦ by
    simp only [γ, dotProduct_add, dotProduct_smul, smul_eq_mul]
  -- Two hyperplanes in `H` vanishing at the same `γ t` (`t ∈ (0, 1)`) must be parallel!
  have hpar_at : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w₁ ∈ H, ∀ w₂ ∈ H,
      w₁ ⬝ᵥ γ t = 0 → w₂ ⬝ᵥ γ t = 0 → ∃ c : ℝ, w₁ = c • w₂ := by
    intro t ht w₁ hw₁ w₂ hw₂ h1 h2
    by_contra hnp
    push Not at hnp
    have hmem_p : (w₁, w₂) ∈ pairs := by
      simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_map, Finset.mem_toList,
        decide_eq_true_eq]
      exact ⟨⟨w₁, hw₁, w₂, hw₂, rfl⟩, hnp⟩
    have hmem_a : ((w₁ ⬝ᵥ p₁) • w₂ - (w₂ ⬝ᵥ p₁) • w₁, (0 : ℝ)) ∈ hs₂ :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(w₁, w₂), hmem_p, rfl⟩)
    have hu_p2 : ((w₁ ⬝ᵥ p₁) • w₂ - (w₂ ⬝ᵥ p₁) • w₁) ⬝ᵥ p₂ ≠ 0 :=
      havoid₂ _ hmem_a p₂ (Metric.mem_ball_self hε₂)
    have hu_γ : ((w₁ ⬝ᵥ p₁) • w₂ - (w₂ ⬝ᵥ p₁) • w₁) ⬝ᵥ γ t = 0 := by
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, h1, h2, mul_zero, sub_self]
    have hu_p1 : ((w₁ ⬝ᵥ p₁) • w₂ - (w₂ ⬝ᵥ p₁) • w₁) ⬝ᵥ p₁ = 0 := by
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    rw [hγ_dot, hu_p1, mul_zero, zero_add] at hu_γ
    exact hu_p2 ((mul_eq_zero.mp hu_γ).resolve_left (ne_of_gt ht.1))
  -- Collect the finite set `S_t` of crossing times `t ∈ (0, 1)` where some `w ∈ H` vanishes.
  let rootOf (w : Fin k → ℝ) : ℝ := (w ⬝ᵥ p₁) / (w ⬝ᵥ p₁ - w ⬝ᵥ p₂)
  let S_t : Finset ℝ :=
    (H.image rootOf).filter fun t ↦ 0 < t ∧ t < 1 ∧ ∃ w ∈ H, w ⬝ᵥ γ t = 0
  have hroot_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ H, w ⬝ᵥ γ t = 0 → t ∈ S_t := by
    intro t ht w hw hzero
    have hne_diff : w ⬝ᵥ p₁ - w ⬝ᵥ p₂ ≠ 0 := by
      intro heq
      rw [hγ_dot] at hzero
      have h2 : w ⬝ᵥ p₂ = w ⬝ᵥ p₁ := by linarith
      rw [h2] at hzero
      have h1 : w ⬝ᵥ p₁ = 0 := by linarith
      exact hp₁_H w hw h1
    have ht_eq : rootOf w = t := by
      rw [hγ_dot] at hzero
      simp only [rootOf]
      field_simp [hne_diff]
      linarith
    simp only [S_t, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨w, hw, ht_eq⟩, ht.1, ht.2, w, hw, hzero⟩
  -- Take the sorted list `pts := (insert 0 (insert 1 S_t)).sort (· ≤ ·)`.
  let pts : List ℝ := (insert (0 : ℝ) (insert (1 : ℝ) S_t)).sort (· ≤ ·)
  have hpts_sorted : pts.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort (insert (0 : ℝ) (insert (1 : ℝ) S_t)) (· ≤ ·)
    have hnd := Finset.sort_nodup (insert (0 : ℝ) (insert (1 : ℝ) S_t)) (· ≤ ·)
    exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hpts_mem : ∀ t : ℝ, t ∈ pts ↔ t = 0 ∨ t = 1 ∨ t ∈ S_t := by
    intro t; simp [pts]
  have hpts_bounds : ∀ t ∈ pts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases (hpts_mem t).mp ht with rfl | rfl | hS
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · simp only [S_t, Finset.mem_filter] at hS
      exact ⟨le_of_lt hS.2.1, le_of_lt hS.2.2.1⟩
  have hpts_len : 2 ≤ pts.length := by
    have h0 : (0 : ℝ) ∈ pts := (hpts_mem 0).mpr (Or.inl rfl)
    have h1 : (1 : ℝ) ∈ pts := (hpts_mem 1).mpr (Or.inr (Or.inl rfl))
    have hcard : ({(0 : ℝ), 1} : Finset ℝ) ⊆ insert 0 (insert 1 S_t) := by
      intro x hx; simp at hx ⊢; tauto
    have h2 : 2 ≤ (insert (0 : ℝ) (insert (1 : ℝ) S_t)).card := by
      calc 2 = ({(0 : ℝ), 1} : Finset ℝ).card := by norm_num
        _ ≤ (insert (0 : ℝ) (insert (1 : ℝ) S_t)).card := Finset.card_le_card hcard
    simpa [pts, Finset.length_sort] using h2
  have hpts_first : pts[0]'(by omega) = 0 := by
    have h0mem : (0 : ℝ) ∈ pts := (hpts_mem 0).mpr (Or.inl rfl)
    obtain ⟨j, hj, hj0⟩ := List.getElem_of_mem h0mem
    have hle : pts[0]'(by omega) ≤ 0 := by
      by_cases hjz : j = 0
      · subst hjz; exact le_of_eq hj0
      · rw [← hj0]
        exact le_of_lt (List.pairwise_iff_getElem.mp hpts_sorted 0 j (by omega) hj (by omega))
    exact le_antisymm hle (hpts_bounds _ (List.getElem_mem _)).1
  have hpts_last : pts[pts.length - 1]'(by omega) = 1 := by
    have h1mem : (1 : ℝ) ∈ pts := (hpts_mem 1).mpr (Or.inr (Or.inl rfl))
    obtain ⟨j, hj, hj1⟩ := List.getElem_of_mem h1mem
    have hge : 1 ≤ pts[pts.length - 1]'(by omega) := by
      by_cases hje : j = pts.length - 1
      · subst hje; exact le_of_eq hj1.symm
      · rw [← hj1]
        exact le_of_lt (List.pairwise_iff_getElem.mp hpts_sorted j (pts.length - 1) hj (by omega)
          (by omega))
    exact le_antisymm (hpts_bounds _ (List.getElem_mem _)).2 hge
  -- Each open interval `(pts[i], pts[i+1])` maps purely into `A \ B` or `B \ A`.
  have hint_pure : ∀ (i : ℕ) (hi : i + 1 < pts.length),
      γ '' Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi) ⊆ A \ B ∨
      γ '' Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi) ⊆ B \ A := by
    intro i hi
    refine hconn_pure _ (isPreconnected_Ioo.image γ (by
      have hcont : Continuous γ := by
        dsimp only [γ]
        exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact hcont.continuousOn)) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have h0 := (hpts_bounds _ (List.getElem_mem (by omega : i < pts.length))).1
      have h1 := (hpts_bounds _ (List.getElem_mem hi)).2
      exact (hγ_U t ⟨le_trans h0 (le_of_lt ht.1), le_trans (le_of_lt ht.2) h1⟩).1
    · rintro w hw _ ⟨t, ht, rfl⟩ hzero
      have h0 := (hpts_bounds _ (List.getElem_mem (by omega : i < pts.length))).1
      have h1 := (hpts_bounds _ (List.getElem_mem hi)).2
      have ht_in : t ∈ S_t :=
        hroot_mem t ⟨lt_of_le_of_lt h0 ht.1, lt_of_lt_of_le ht.2 h1⟩ w hw hzero
      have ht_pts : t ∈ pts := (hpts_mem t).mpr (Or.inr (Or.inr ht_in))
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht_pts
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have := List.pairwise_iff_getElem.mp hpts_sorted j i hj (by omega) hlt
        linarith [ht.1]
      · linarith [ht.1]
      · rcases lt_trichotomy j (i + 1) with hlt1 | rfl | hgt1
        · omega
        · linarith [ht.2]
        · have := List.pairwise_iff_getElem.mp hpts_sorted (i + 1) j hi hj hgt1
          linarith [ht.2]
  -- Interval `0` is in `A \ B` (since `γ 0 = p₁ ∈ Bᶜ`, open!).
  have hfirst_AB : γ '' Set.Ioo (pts[0]'(by omega)) (pts[1]'(by omega)) ⊆ A \ B := by
    rcases hint_pure 0 (by omega) with hAB | hBA
    · exact hAB
    · exfalso
      have hcont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hopen : IsOpen (γ ⁻¹' Bᶜ) := hB.isOpen_compl.preimage hcont
      have h0mem : (0 : ℝ) ∈ γ ⁻¹' Bᶜ := by simpa [γ] using hp₁_notB
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
      have hlt01 : pts[0]'(by omega) < pts[1]'(by omega) :=
        List.pairwise_iff_getElem.mp hpts_sorted 0 1 (by omega) (by omega) (by omega)
      rw [hpts_first] at hlt01
      let s := min (δ / 2) ((pts[1]'(by omega)) / 2)
      have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hlt01)
      have hs_in : s ∈ Set.Ioo (pts[0]'(by omega)) (pts[1]'(by omega)) := by
        rw [hpts_first]
        exact ⟨hs_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact (hδ_sub hs_ball) (hBA ⟨s, hs_in, rfl⟩).1
  -- Last interval `pts.length - 2` is in `B \ A` (since `γ 1 = p₂ ∈ Aᶜ`, open!).
  have hlast_BA : γ '' Set.Ioo (pts[pts.length - 2]'(by omega))
      (pts[pts.length - 1]'(by omega)) ⊆ B \ A := by
    have hidx : pts.length - 2 + 1 < pts.length := by omega
    have hpure := hint_pure (pts.length - 2) hidx
    have hEq : pts.length - 2 + 1 = pts.length - 1 := by omega
    simp only [hEq] at hpure
    rcases hpure with hAB | hBA
    · exfalso
      have hcont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hopen : IsOpen (γ ⁻¹' Aᶜ) := hA.isOpen_compl.preimage hcont
      have h1mem : (1 : ℝ) ∈ γ ⁻¹' Aᶜ := by simpa [γ] using hp₂_notA
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 1 h1mem
      have hlt_last : pts[pts.length - 2]'(by omega) < pts[pts.length - 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hpts_sorted (pts.length - 2) (pts.length - 1)
          (by omega) (by omega) (by omega)
      rw [hpts_last] at hlt_last
      let s := 1 - min (δ / 2) ((1 - pts[pts.length - 2]'(by omega)) / 2)
      have hgap : 0 < 1 - pts[pts.length - 2]'(by omega) := sub_pos.mpr hlt_last
      have hmin_pos : 0 < min (δ / 2) ((1 - pts[pts.length - 2]'(by omega)) / 2) :=
        lt_min (half_pos hδ) (half_pos hgap)
      have hs_in : s ∈ Set.Ioo (pts[pts.length - 2]'(by omega))
          (pts[pts.length - 1]'(by omega)) := by
        rw [hpts_last]
        have hle : min (δ / 2) ((1 - pts[pts.length - 2]'(by omega)) / 2) ≤
            (1 - pts[pts.length - 2]'(by omega)) / 2 := min_le_right _ _
        exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
      have hs_ball : s ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hle : min (δ / 2) ((1 - pts[pts.length - 2]'(by omega)) / 2) ≤ δ / 2 :=
          min_le_left _ _
        rw [show s - 1 = -min (δ / 2) ((1 - pts[pts.length - 2]'(by omega)) / 2) by
          dsimp only [s]; ring, abs_neg, abs_of_pos hmin_pos]
        linarith
      exact (hδ_sub hs_ball) (hAB ⟨s, hs_in, rfl⟩).1
    · exact hBA
  -- Find a transition index `j` (`0 ≤ j` and `j + 2 < pts.length`) where interval `j` is `A \ B`
  -- and interval `j + 1` is `B \ A`.
  have hswitch : ∃ (j : ℕ) (hj : j + 2 < pts.length),
      (γ '' Set.Ioo (pts[j]'(by omega)) (pts[j + 1]'(by omega)) ⊆ A \ B) ∧
      (γ '' Set.Ioo (pts[j + 1]'(by omega)) (pts[j + 2]'hj) ⊆ B \ A) := by
    have hnot_all : ¬ ∀ i : ℕ, (hi : i + 1 < pts.length) →
        γ '' Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'hi) ⊆ A \ B := by
      intro hall
      have h1 := hall (pts.length - 2) (by omega)
      have hEq : pts.length - 2 + 1 = pts.length - 1 := by omega
      simp only [hEq] at h1
      have hlt : pts[pts.length - 2]'(by omega) < pts[pts.length - 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hpts_sorted (pts.length - 2) (pts.length - 1)
          (by omega) (by omega) (by omega)
      let mid := (pts[pts.length - 2]'(by omega) + pts[pts.length - 1]'(by omega)) / 2
      have hmid : mid ∈ Set.Ioo (pts[pts.length - 2]'(by omega))
          (pts[pts.length - 1]'(by omega)) := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      exact (hlast_BA ⟨mid, hmid, rfl⟩).2 (h1 ⟨mid, hmid, rfl⟩).1
    push Not at hnot_all
    let k_bad := Nat.find hnot_all
    obtain ⟨hk_lt, hk_notAB⟩ := Nat.find_spec hnot_all
    have hk_pos : 0 < k_bad := by
      by_contra h0
      have hk0 : k_bad = 0 := by omega
      apply hk_notAB
      have heq0 : pts[k_bad]'(by omega) = pts[0]'(by omega) := by simp [hk0]
      have heq1 : pts[k_bad + 1]'hk_lt = pts[1]'(by omega) := by simp [hk0]
      rw [heq0, heq1]
      exact hfirst_AB
    refine ⟨k_bad - 1, by omega, ?_, ?_⟩
    · have hprev := Nat.find_min hnot_all (show k_bad - 1 < k_bad by omega)
      push Not at hprev
      have h1 := hprev (by omega)
      have hEq : k_bad - 1 + 1 = k_bad := by omega
      simpa [hEq] using h1
    · have hEq1 : k_bad - 1 + 1 = k_bad := by omega
      have hEq2 : k_bad - 1 + 2 = k_bad + 1 := by omega
      simp only [hEq1, hEq2]
      exact (hint_pure k_bad hk_lt).resolve_left hk_notAB
  obtain ⟨j, hj, hleft_AB, hright_BA⟩ := hswitch
  let tstar : ℝ := pts[j + 1]'(by omega)
  have htstar_0 : 0 < tstar := by
    have hlt := List.pairwise_iff_getElem.mp hpts_sorted 0 (j + 1) (by omega) (by omega) (by omega)
    rwa [hpts_first] at hlt
  have htstar_1 : tstar < 1 := by
    have hlt := List.pairwise_iff_getElem.mp hpts_sorted (j + 1) (pts.length - 1)
      (by omega) (by omega) (by omega)
    rwa [hpts_last] at hlt
  have htstar_S : tstar ∈ S_t := by
    rcases (hpts_mem tstar).mp (List.getElem_mem (by omega : j + 1 < pts.length)) with
      h0 | h1 | hS
    · linarith
    · linarith
    · exact hS
  obtain ⟨wstar, hwstar_H, hwstar_zero⟩ := (Finset.mem_filter.mp htstar_S).2.2.2
  -- Show `IsTrueWall A B wstar`, contradicting `γ tstar ∈ U`!
  have htrue : IsTrueWall A B wstar := by
    let pstar : Fin k → ℝ := γ tstar
    have hpstar_U : pstar ∈ U := hγ_U tstar ⟨le_of_lt htstar_0, le_of_lt htstar_1⟩
    -- Non-parallel hyperplanes in `H` are nonzero at `pstar`, so stay nonzero on a small ball.
    let H_other : Finset (Fin k → ℝ) := H.filter fun w ↦ w ⬝ᵥ pstar ≠ 0
    have hopen_other : IsOpen (U ∩ ⋂ w ∈ H_other, { x : Fin k → ℝ | w ⬝ᵥ x ≠ 0 }) := by
      refine hU_open.inter (isOpen_biInter_finset fun w _ ↦ ?_)
      have hdot : Continuous (fun x : Fin k → ℝ ↦ w ⬝ᵥ x) := by
        simp only [dotProduct]
        exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r)
      exact isOpen_ne.preimage hdot
    have hpstar_mem : pstar ∈ U ∩ ⋂ w ∈ H_other, { x : Fin k → ℝ | w ⬝ᵥ x ≠ 0 } := by
      refine ⟨hpstar_U, ?_⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, H_other, Finset.mem_filter]
      intro w hw; exact hw.2
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hopen_other pstar hpstar_mem
    -- Every `w ∈ H` vanishing at `x ∈ ball pstar ε` must satisfy `wstar ⬝ᵥ x = 0`!
    have hball_avoid : ∀ w ∈ H, ∀ x ∈ Metric.ball pstar ε, wstar ⬝ᵥ x ≠ 0 → w ⬝ᵥ x ≠ 0 := by
      intro w hw x hx hwx_ne hwx0
      by_cases hwp : w ⬝ᵥ pstar = 0
      · obtain ⟨c, rfl⟩ := hpar_at tstar ⟨htstar_0, htstar_1⟩ w hw wstar hwstar_H hwp hwstar_zero
        rw [smul_dotProduct, smul_eq_mul] at hwx0
        rcases mul_eq_zero.mp hwx0 with rfl | hx0
        · exact hH_ne 0 (by simpa using hw) rfl
        · exact hwx_ne hx0
      · have hw_other : w ∈ H_other := Finset.mem_filter.mpr ⟨hw, hwp⟩
        have hne := Set.mem_iInter₂.mp (hball_sub hx).2 w hw_other
        exact hne hwx0
    -- Both open half-balls are convex (hence preconnected) and avoid all `w ∈ H`, hence pure!
    have hneg_pure : (Metric.ball pstar ε ∩ { x | wstar ⬝ᵥ x < 0 }) ⊆ A \ B ∨
        (Metric.ball pstar ε ∩ { x | wstar ⬝ᵥ x < 0 }) ⊆ B \ A := by
      refine hconn_pure _ ?_ ?_ ?_
      · refine ((convex_ball pstar ε).inter ?_).isPreconnected
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith
          rw [hb1, zero_mul, one_mul, zero_add]; exact hy
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith
      · intro x hx; exact (hball_sub hx.1).1.1
      · intro w hw x hx; exact hball_avoid w hw x hx.1 (ne_of_lt hx.2)
    have hpos_pure : (Metric.ball pstar ε ∩ { x | 0 < wstar ⬝ᵥ x }) ⊆ A \ B ∨
        (Metric.ball pstar ε ∩ { x | 0 < wstar ⬝ᵥ x }) ⊆ B \ A := by
      refine hconn_pure _ ?_ ?_ ?_
      · refine ((convex_ball pstar ε).inter ?_).isPreconnected
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith
          rw [hb1, zero_mul, one_mul, zero_add]; exact hy
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          nlinarith
      · intro x hx; exact (hball_sub hx.1).1.1
      · intro w hw x hx; exact hball_avoid w hw x hx.1 (ne_of_gt hx.2)
    -- Evaluate `γ` just left (`tstar - δ`) and just right (`tstar + δ`) of `tstar`.
    have hcont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hopen_t : IsOpen (γ ⁻¹' Metric.ball pstar ε) := Metric.isOpen_ball.preimage hcont
    obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ :=
      Metric.isOpen_iff.mp hopen_t tstar (Metric.mem_ball_self hε)
    have hlt_L : pts[j]'(by omega) < tstar :=
      List.pairwise_iff_getElem.mp hpts_sorted j (j + 1) (by omega) (by omega) (by omega)
    have hlt_R : tstar < pts[j + 2]'hj :=
      List.pairwise_iff_getElem.mp hpts_sorted (j + 1) (j + 2) (by omega) hj (by omega)
    let δ := min (δ₀ / 2) (min ((tstar - pts[j]'(by omega)) / 2) ((pts[j + 2]'hj - tstar) / 2))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hδ₀) (lt_min (half_pos (sub_pos.mpr hlt_L)) (half_pos (sub_pos.mpr hlt_R)))
    have htL_in : tstar - δ ∈ Set.Ioo (pts[j]'(by omega)) tstar := by
      have h1 : δ ≤ (tstar - pts[j]'(by omega)) / 2 :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      exact ⟨by linarith, by linarith⟩
    have htR_in : tstar + δ ∈ Set.Ioo tstar (pts[j + 2]'hj) := by
      have h1 : δ ≤ (pts[j + 2]'hj - tstar) / 2 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hγL_ball : γ (tstar - δ) ∈ Metric.ball pstar ε :=
      hδ₀_sub (by
        rw [Metric.mem_ball, Real.dist_eq, show tstar - δ - tstar = -δ by ring, abs_neg,
          abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hγR_ball : γ (tstar + δ) ∈ Metric.ball pstar ε :=
      hδ₀_sub (by
        rw [Metric.mem_ball, Real.dist_eq, show tstar + δ - tstar = δ by ring, abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hγL_AB : γ (tstar - δ) ∈ A \ B := hleft_AB ⟨tstar - δ, htL_in, rfl⟩
    have hγR_BA : γ (tstar + δ) ∈ B \ A := hright_BA ⟨tstar + δ, htR_in, rfl⟩
    have hslope_ne : wstar ⬝ᵥ p₂ - wstar ⬝ᵥ p₁ ≠ 0 := by
      intro h0
      rw [hγ_dot] at hwstar_zero
      have h2 : wstar ⬝ᵥ p₂ = wstar ⬝ᵥ p₁ := by linarith
      rw [h2] at hwstar_zero
      have : wstar ⬝ᵥ p₁ = 0 := by linarith
      exact hp₁_H wstar hwstar_H this
    have hvalL : wstar ⬝ᵥ γ (tstar - δ) = -δ * (wstar ⬝ᵥ p₂ - wstar ⬝ᵥ p₁) := by
      rw [hγ_dot] at hwstar_zero ⊢; linarith
    have hvalR : wstar ⬝ᵥ γ (tstar + δ) = δ * (wstar ⬝ᵥ p₂ - wstar ⬝ᵥ p₁) := by
      rw [hγ_dot] at hwstar_zero ⊢; linarith
    refine ⟨pstar, ε, hε, hpstar_U.1, hwstar_zero, fun x hx ↦ (hball_sub hx).1.1, ?_⟩
    rcases lt_or_gt_of_ne hslope_ne with hneg | hpos
    · right
      have hL_pos : 0 < wstar ⬝ᵥ γ (tstar - δ) := by rw [hvalL]; nlinarith
      have hR_neg : wstar ⬝ᵥ γ (tstar + δ) < 0 := by rw [hvalR]; nlinarith
      refine ⟨fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
      · exact (hneg_pure.resolve_left fun hAB ↦
          hγR_BA.2 (hAB ⟨hγR_ball, hR_neg⟩).1) ⟨hx, hlt⟩
      · exact (hpos_pure.resolve_right fun hBA ↦
          hγL_AB.2 (hBA ⟨hγL_ball, hL_pos⟩).1) ⟨hx, hgt⟩
    · left
      have hL_neg : wstar ⬝ᵥ γ (tstar - δ) < 0 := by rw [hvalL]; nlinarith
      have hR_pos : 0 < wstar ⬝ᵥ γ (tstar + δ) := by rw [hvalR]; nlinarith
      refine ⟨fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
      · exact (hneg_pure.resolve_right fun hBA ↦
          hγL_AB.2 (hBA ⟨hγL_ball, hL_neg⟩).1) ⟨hx, hlt⟩
      · exact (hpos_pure.resolve_left fun hAB ↦
          hγR_BA.2 (hAB ⟨hγR_ball, hR_pos⟩).1) ⟨hx, hgt⟩
  have hmemU := (hγ_U tstar ⟨le_of_lt htstar_0, le_of_lt htstar_1⟩).2 ⟨wstar, hwstar_H, htrue⟩
  cases hσ : σ ⟨wstar, hwstar_H, htrue⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hmemU
  · linarith
  · linarith

end ConeChambers

end Papers.arxiv_2106_11505
