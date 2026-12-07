module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Generalized Weight Structure of Polar Codes: Selected Template Polynomials",
   arXiv:2601.10362 (v1), https://arxiv.org/abs/2601.10362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10362.MonomialCode
public import Papers.arxiv_2601_10362.WeightTemplates

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orbit Counting and Disjoint $k$-Sum Codeword Enumeration

Formalizes Subsection V-A and Proposition 2 / Eq. (13) /
Appendix H of Subsection V-B of
`arXiv:2601.10362v1` on `PaperLib` and `MonomialCode` carriers under standard Lean axioms.

## Formalization notes

* Proposition 2 (`\label{prop:k-disjoint-enum-decreasing-final}`, Eq. (13), lines 1335–1360) and
  Appendix H (lines 2238–2308) fail under the stated hypotheses:
  1. Ordered $k$-tuples overcount unordered $k$-sets (`prop_two_ordered_overcount_disproof`).
  2. Interlaced supports admit nontrivial $\mathbb{F}_2$-stabilizers
     (`disjointKSumEnum_interlaced_stabilizer_counterexample`), so the unordered sum still exceeds
     $\lvert A_{w_{2,2}}^{(2)}(\mathcal{I})\rvert$ (`prop_two_interlaced_stabilizer_disproof`).
  3. On `blockSeparatedKTuples` with $r \ge 2$, local stabilizers vanish and orbits are disjoint
     (`card_biUnion_tupleLocalLtaOrbit_blockSeparated`).
-/

public section

namespace Papers.arxiv_2601_10362

open Finset Function InformationTheory TauCeti
open scoped BigOperators

private lemma zmod_two_eq_zero_or_one''' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
private lemma zmod_two_add_self''' : ∀ z : ZMod 2, z + z = 0 := by decide
private lemma zmod_two_mul_eq_one_iff''' : ∀ u v : ZMod 2, u * v = 1 ↔ u = 1 ∧ v = 1 := by decide
private lemma zmod_two_prod_eq_one_iff''' {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, f i = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, zmod_two_mul_eq_one_iff''', ih, forall_mem_insert]
private lemma aglFuncRep_lta_mul {m : ℕ} (σ τ : lowerTriangularAffineSubgroup m)
    (P : (Fin m → ZMod 2) → ZMod 2) : aglFuncRep (ZMod 2) m (σ * τ).1 P =
      aglFuncRep (ZMod 2) m σ.1 (aglFuncRep (ZMod 2) m τ.1 P) := by
  ext x; simp only [aglFuncRep_apply, Subgroup.coe_mul, aglActVec_mul]
private lemma aglFuncRep_lta_one {m : ℕ} (P : (Fin m → ZMod 2) → ZMod 2) :
    aglFuncRep (ZMod 2) m (1 : lowerTriangularAffineSubgroup m).1 P = P := by
  ext x; simp only [aglFuncRep_apply, OneMemClass.coe_one, aglActVec_one]
private lemma aglFuncRep_lta_inv_apply {m : ℕ} (σ : lowerTriangularAffineSubgroup m) (P :
    (Fin m → ZMod 2) → ZMod 2) : aglFuncRep (ZMod 2) m σ⁻¹.1 (aglFuncRep (ZMod 2) m σ.1 P) =
  P := by rw [← aglFuncRep_lta_mul, inv_mul_cancel, aglFuncRep_lta_one]

/-! ### 1. General orbit-counting scheme for weight templates (Subsection V-A) -/

section GeneralOrbitCounting

/-- The head stabilizer $G_h = \mathrm{Stab}_{\mathrm{LTA}(m, 2)}(h)$ fixing $h$. -/
noncomputable def headStabilizer {m : ℕ} (h : Finset (Fin m)) :
    Finset (lowerTriangularAffineSubgroup m) := (Finset.univ.image (ltaEquivParams m).symm).filter
  fun σ ↦ aglFuncRep (ZMod 2) m σ.1 (monomialEval h) = monomialEval h
theorem headStabilizer_def {m : ℕ} (h : Finset (Fin m)) :
    headStabilizer h = (Finset.univ.image (ltaEquivParams m).symm).filter
      fun σ ↦ aglFuncRep (ZMod 2) m σ.1 (monomialEval h) = monomialEval h := by rfl
@[simp, grind =] theorem mem_headStabilizer {m : ℕ} {h : Finset (Fin m)}
    {σ : lowerTriangularAffineSubgroup m} : σ ∈ headStabilizer h ↔
      aglFuncRep (ZMod 2) m σ.1 (monomialEval h) = monomialEval h := by
  simp only [headStabilizer, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun _ ↦ ⟨ltaEquivParams m σ, Equiv.symm_apply_apply _ _⟩
theorem one_mem_headStabilizer {m : ℕ} (h : Finset (Fin m)) :
    (1 : lowerTriangularAffineSubgroup m) ∈ headStabilizer h := by
  rw [mem_headStabilizer, aglFuncRep_lta_one]
@[simp] theorem headStabilizer_empty {m : ℕ} :
    headStabilizer (∅ : Finset (Fin m)) = Finset.univ.image (ltaEquivParams m).symm := by
  ext σ; simp only [headStabilizer, mem_filter, mem_image, mem_univ, true_and,
    and_iff_left_iff_imp]; intro _; ext x; simp [aglFuncRep_apply]
/-- The head-fixed orbit $\mathcal{O}(P) = G_h \cdot P$. -/
noncomputable def headFixedOrbit {m : ℕ} (h : Finset (Fin m)) (P : (Fin m → ZMod 2) → ZMod 2) :
    Finset ((Fin m → ZMod 2) → ZMod 2) :=
  (headStabilizer h).image (fun σ : lowerTriangularAffineSubgroup m ↦ aglFuncRep (ZMod 2) m σ.1 P)
theorem headFixedOrbit_def {m : ℕ} (h : Finset (Fin m)) (P : (Fin m → ZMod 2) → ZMod 2) :
    headFixedOrbit h P = (headStabilizer h).image
      (fun σ : lowerTriangularAffineSubgroup m ↦ aglFuncRep (ZMod 2) m σ.1 P) := by rfl
@[simp, grind =] theorem mem_headFixedOrbit {m : ℕ} {h : Finset (Fin m)}
    {P Q : (Fin m → ZMod 2) → ZMod 2} : Q ∈ headFixedOrbit h P ↔
      ∃ σ ∈ headStabilizer h, aglFuncRep (ZMod 2) m σ.1 P = Q := by simp [headFixedOrbit]
@[simp] theorem headFixedOrbit_empty {m : ℕ} (P : (Fin m → ZMod 2) → ZMod 2) :
    headFixedOrbit ∅ P = ltaOrbit P := by
  rw [headFixedOrbit_def, headStabilizer_empty, ltaOrbit_def, Finset.image_image]; rfl
/-- For $\sigma \in G_h$, $\sigma \cdot (h \cdot Q) = h \cdot (\sigma \cdot Q)$. -/
theorem headStabilizer_act_nestedPolyEval {m : ℕ} {h : Finset (Fin m)}
    {σ : lowerTriangularAffineSubgroup m} (hσ : σ ∈ headStabilizer h)
    (Q : (Fin m → ZMod 2) → ZMod 2) : aglFuncRep (ZMod 2) m σ.1 (nestedPolyEval h Q) =
      nestedPolyEval h (aglFuncRep (ZMod 2) m σ.1 Q) := by
  ext x; simp only [aglFuncRep_apply, nestedPolyEval_apply, ← monomialEval_apply]
  rw [show monomialEval h (aglActVec σ.1 x) = aglFuncRep (ZMod 2) m σ.1 (monomialEval h) x from
    by simp [aglFuncRep_apply], mem_headStabilizer.mp hσ]
/-- Order isomorphism identifying `Fin (m - h.card)` with `Finset.univ \ h`. -/
def coordComplOrderIso {m : ℕ} (h : Finset (Fin m)) : Fin (m - h.card) ≃o ↥(Finset.univ \ h) :=
  (Finset.univ \ h).orderIsoOfFin (by rw [card_sdiff, card_univ, Fintype.card_fin, inter_univ])
/-- Projection onto the $m - \lvert h\rvert$ coordinates outside $h$. -/
def projCoordCompl {m : ℕ} (h : Finset (Fin m)) (x : Fin m → ZMod 2) :
    Fin (m - h.card) → ZMod 2 := fun k ↦ x (coordComplOrderIso h k).1
@[simp, grind =] theorem projCoordCompl_apply {m : ℕ} (h : Finset (Fin m)) (x : Fin m → ZMod 2)
    (k : Fin (m - h.card)) : projCoordCompl h x k = x (coordComplOrderIso h k).1 := by rfl
/-- Lift $z \in \mathbb{F}_2^{m-\lvert h\rvert}$ to $\mathbb{F}_2^m$ with $x_j = 1$ on $h$. -/
def liftCoordOne {m : ℕ} (h : Finset (Fin m)) (z : Fin (m - h.card) → ZMod 2) :
    Fin m → ZMod 2 := fun j ↦ if hj : j ∈ h then 1 else
  z ((coordComplOrderIso h).symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩)
@[simp] theorem liftCoordOne_of_mem {m : ℕ} {h : Finset (Fin m)} (z : Fin (m - h.card) → ZMod 2)
    {j : Fin m} (hj : j ∈ h) : liftCoordOne h z j = 1 := by simp [liftCoordOne, hj]
@[simp] theorem liftCoordOne_compl {m : ℕ} (h : Finset (Fin m)) (z : Fin (m - h.card) → ZMod 2)
    (k : Fin (m - h.card)) : liftCoordOne h z (coordComplOrderIso h k).1 = z k := by
  have hk : (coordComplOrderIso h k).1 ∉ h := (mem_sdiff.mp (coordComplOrderIso h k).2).2
  simp only [liftCoordOne, hk, ↓reduceDIte]; congr 1
  exact (coordComplOrderIso h).symm_apply_apply k
/-- Restriction of $Q$ to the $h = 1$ affine slice in $m - \lvert h\rvert$ variables. -/
def restrictCoordOne {m : ℕ} (h : Finset (Fin m)) (Q : (Fin m → ZMod 2) → ZMod 2) :
    (Fin (m - h.card) → ZMod 2) → ZMod 2 := fun z ↦ Q (liftCoordOne h z)
@[simp, grind =] theorem restrictCoordOne_apply {m : ℕ} (h : Finset (Fin m))
    (Q : (Fin m → ZMod 2) → ZMod 2) (z : Fin (m - h.card) → ZMod 2) :
    restrictCoordOne h Q z = Q (liftCoordOne h z) := by rfl
/-- Restriction of $\sigma \in G_h$ to $\mathrm{LTA}(m - \lvert h\rvert, 2)$ outside $h$. -/
noncomputable def headStabilizerRestrict {m : ℕ} (h : Finset (Fin m))
    (σ : lowerTriangularAffineSubgroup m) (_hσ : σ ∈ headStabilizer h) :
    lowerTriangularAffineSubgroup (m - h.card) := ltaOfParams (fun p ↦ (aglLinearPartHom σ.1).val
      (coordComplOrderIso h p.2.1).1 (coordComplOrderIso h p.1).1) (fun k ↦ aglTranslationVec σ.1
      (coordComplOrderIso h k).1 + ∑ a ∈ h ∩ Finset.Iio (coordComplOrderIso h k).1,
      (aglLinearPartHom σ.1).val a (coordComplOrderIso h k).1)
private lemma aglActVec_headStabilizerRestrict {m : ℕ} (h : Finset (Fin m))
    (σ : lowerTriangularAffineSubgroup m) (hσ : σ ∈ headStabilizer h)
    {x : Fin m → ZMod 2} (hx : ∀ a ∈ h, x a = 1) (k : Fin (m - h.card)) :
    aglActVec (headStabilizerRestrict h σ hσ).1 (projCoordCompl h x) k =
      aglActVec σ.1 x (coordComplOrderIso h k).1 := by
  let e := coordComplOrderIso h; rw [headStabilizerRestrict, aglActVec_ltaOfParams,
    aglActVec_apply_of_mem_lowerTriangularAffineSubgroup σ.2 x (e k).1]
  have hφ : Finset.univ.image (fun i : Finset.Iio k ↦ (e i.1).1) =
      Finset.Iio (e k).1 \ (h ∩ Finset.Iio (e k).1) := by
    ext a; simp only [mem_image, mem_univ, true_and, mem_sdiff, mem_Iio, mem_inter]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ ⟨e.strictMono (mem_Iio.mp i.2),
        fun ha ↦ (mem_sdiff.mp (e i.1).2).2 ha.1⟩, fun ⟨hak, hna⟩ ↦ ?_⟩
    let i := e.symm ⟨a, mem_sdiff.mpr ⟨mem_univ a, fun ha ↦ hna ⟨ha, hak⟩⟩⟩
    exact ⟨⟨i, mem_Iio.mpr (e.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by simpa [i] using hak)))⟩,
      by simp [i]⟩
  have h_compl : (∑ i : Finset.Iio k, (aglLinearPartHom σ.1).val (e i.1).1 (e k).1 *
        projCoordCompl h x i.1) = ∑ a ∈ Finset.Iio (e k).1 \ (h ∩ Finset.Iio (e k).1),
      (aglLinearPartHom σ.1).val a (e k).1 * x a := by
    rw [← hφ, Finset.sum_image fun i _ j _ hij ↦ Subtype.ext (e.injective (Subtype.ext hij))]; rfl
  have h_head : (∑ a ∈ h ∩ Finset.Iio (e k).1, (aglLinearPartHom σ.1).val a (e k).1) =
      ∑ a ∈ h ∩ Finset.Iio (e k).1, (aglLinearPartHom σ.1).val a (e k).1 * x a :=
    sum_congr rfl fun a ha ↦ by rw [hx a (mem_inter.mp ha).1, mul_one]
  rw [projCoordCompl_apply, h_compl, h_head, show ∀ a b c d : ZMod 2,
      a + b + (c + d) = a + (b + d) + c from fun _ _ _ _ ↦ by ring,
    Finset.sum_sdiff (inter_subset_right : h ∩ Finset.Iio (e k).1 ⊆ Finset.Iio (e k).1)]
/-- Action of $\sigma \in G_h$ on $h \cdot Q$ via `headStabilizerRestrict` when $Q$ avoids $h$. -/
theorem aglFuncRep_restrictCoordOne {m : ℕ} {h : Finset (Fin m)}
    {σ : lowerTriangularAffineSubgroup m} (hσ : σ ∈ headStabilizer h)
    {Q : (Fin m → ZMod 2) → ZMod 2} (hQ : IsDisjointFromMonomial h Q) :
    aglFuncRep (ZMod 2) m σ.1 (nestedPolyEval h Q) =
      nestedPolyEval h (fun x ↦ aglFuncRep (ZMod 2) (m - h.card)
        (headStabilizerRestrict h σ hσ).1 (restrictCoordOne h Q) (projCoordCompl h x)) := by
  rw [isDisjointFromMonomial_def] at hQ; rw [headStabilizer_act_nestedPolyEval hσ Q]
  ext x; simp only [nestedPolyEval_apply, aglFuncRep_apply, restrictCoordOne_apply]
  by_cases hx : ∀ a ∈ h, x a = 1
  · congr 1; apply hQ; intro j hj
    let k := (coordComplOrderIso h).symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩
    rw [← show (coordComplOrderIso h k).1 = j by simp [k],
      ← aglActVec_headStabilizerRestrict h σ hσ hx k, liftCoordOne_compl]
  · push Not at hx; rcases hx with ⟨a, ha, hxa⟩
    simp [prod_eq_zero ha ((zmod_two_eq_zero_or_one''' (x a)).resolve_right hxa)]
/-- Surjectivity of `headStabilizerRestrict h : G_h → LTA(m - |h|, 2)`. -/
theorem headStabilizerRestrict_surjective {m : ℕ} (h : Finset (Fin m))
    (τ : lowerTriangularAffineSubgroup (m - h.card)) :
    ∃ (σ : lowerTriangularAffineSubgroup m) (hσ : σ ∈ headStabilizer h),
      headStabilizerRestrict h σ hσ = τ := by
  let b : (p : Σ j : Fin m, Finset.Iio j) → ZMod 2 := fun p ↦
    if hj : p.1 ∈ h then 0 else if hi : p.2.1 ∈ h then 0 else (aglLinearPartHom τ.1).val
      ((coordComplOrderIso h).symm ⟨p.2.1, mem_sdiff.mpr ⟨mem_univ p.2.1, hi⟩⟩)
      ((coordComplOrderIso h).symm ⟨p.1, mem_sdiff.mpr ⟨mem_univ p.1, hj⟩⟩)
  let eps : Fin m → ZMod 2 := fun j ↦ if hj : j ∈ h then 0 else
    aglTranslationVec τ.1 ((coordComplOrderIso h).symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩)
  let σ := ltaOfParams b eps; have hσ : σ ∈ headStabilizer h := by
    rw [mem_headStabilizer]; ext x; simp only [aglFuncRep_apply, monomialEval_apply]
    exact prod_congr rfl fun j hj ↦ by rw [aglActVec_ltaOfParams]; simp [b, eps, hj]
  refine ⟨σ, hσ, (ltaEquivParams (m - h.card)).injective (Prod.ext ?_ ?_)⟩
  · ext ⟨k, ⟨i, hi⟩⟩; have h_lt : (coordComplOrderIso h i).1 < (coordComplOrderIso h k).1 :=
      (coordComplOrderIso h).strictMono (mem_Iio.mp hi)
    have hi_not : (coordComplOrderIso h i).1 ∉ h := (mem_sdiff.mp (coordComplOrderIso h i).2).2
    have hk_not : (coordComplOrderIso h k).1 ∉ h := (mem_sdiff.mp (coordComplOrderIso h k).2).2
    simp only [ltaEquivParams_apply, headStabilizerRestrict, aglLinearPartHom_ltaOfParams,
      ne_of_lt (mem_Iio.mp hi), ↓reduceIte, hi, ↓reduceDIte, σ, ne_of_lt h_lt, mem_Iio.mpr h_lt,
      b, hk_not, hi_not, (coordComplOrderIso h).symm_apply_apply]
  · ext k
    have hk_not : (coordComplOrderIso h k).1 ∉ h := (mem_sdiff.mp (coordComplOrderIso h k).2).2
    have hsum0 : (∑ a ∈ h ∩ Finset.Iio (coordComplOrderIso h k).1,
        (aglLinearPartHom (ltaOfParams b eps).1).val a (coordComplOrderIso h k).1) = 0 :=
      sum_eq_zero fun a ha ↦ by
        rcases mem_inter.mp ha with ⟨hah, hai⟩; rw [aglLinearPartHom_ltaOfParams]
        simp [ne_of_lt (mem_Iio.mp hai), hai, b, hk_not, hah]
    simp only [ltaEquivParams_apply, headStabilizerRestrict, aglTranslationVec_ltaOfParams, σ,
      hsum0, add_zero, eps, hk_not, ↓reduceDIte, (coordComplOrderIso h).symm_apply_apply]
/-- Head-fixed orbit size equals $\lvert\mathrm{LTA}(m-\lvert h\rvert,2)\cdot Q|_h\rvert$. -/
theorem card_headFixedOrbit_nestedPolyEval {m : ℕ} (h : Finset (Fin m))
    {Q : (Fin m → ZMod 2) → ZMod 2} (hQ : IsDisjointFromMonomial h Q) :
    (headFixedOrbit h (nestedPolyEval h Q)).card = (ltaOrbit (restrictCoordOne h Q)).card := by
  let Φ : ((Fin (m - h.card) → ZMod 2) → ZMod 2) → ((Fin m → ZMod 2) → ZMod 2) :=
    fun R ↦ nestedPolyEval h (fun x ↦ R (projCoordCompl h x))
  have h_eq :
      headFixedOrbit h (nestedPolyEval h Q) = (ltaOrbit (restrictCoordOne h Q)).image Φ := by
    ext P; simp only [mem_headFixedOrbit, mem_image, mem_ltaOrbit]; constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨_, ⟨headStabilizerRestrict h σ hσ, rfl⟩, (aglFuncRep_restrictCoordOne hσ hQ).symm⟩
    · rintro ⟨R, ⟨τ, rfl⟩, rfl⟩; rcases headStabilizerRestrict_surjective h τ with ⟨σ, hσ, rfl⟩
      exact ⟨σ, hσ, aglFuncRep_restrictCoordOne hσ hQ⟩
  rw [h_eq, card_image_of_injective _ fun R₁ R₂ hR ↦ by
    ext z; simpa [Φ, nestedPolyEval_apply, prod_eq_one fun j hj ↦ liftCoordOne_of_mem z hj,
      show projCoordCompl h (liftCoordOne h z) = z from funext (liftCoordOne_compl h z)] using
      congr_fun hR (liftCoordOne h z)]
/-- Global $\mathrm{LTA}(m, 2)$-orbit factorization when $\mathrm{Stab}(h Q) \subseteq G_h$. -/
theorem card_ltaOrbit_nestedPolyEval_of_stabilizer_subset {m : ℕ} (h : Finset (Fin m))
    {Q : (Fin m → ZMod 2) → ZMod 2} (hQ : IsDisjointFromMonomial h Q)
    (hStab : ∀ σ : lowerTriangularAffineSubgroup m,
      aglFuncRep (ZMod 2) m σ.1 (nestedPolyEval h Q) = nestedPolyEval h Q →
      σ ∈ headStabilizer h) : (ltaOrbit (nestedPolyEval h Q)).card =
      2 ^ (h.card + monomialFreedom h) * (ltaOrbit (restrictCoordOne h Q)).card := by
  classical
  let P := nestedPolyEval h Q; let rep : {H // H ∈ ltaOrbit (monomialEval h)} →
    lowerTriangularAffineSubgroup m := fun H ↦ Classical.choose (mem_ltaOrbit.mp H.2)
  have hrep : ∀ H : {H // H ∈ ltaOrbit (monomialEval h)}, aglFuncRep (ZMod 2) m (rep H).1
      (monomialEval h) = H.1 := fun H ↦ Classical.choose_spec (mem_ltaOrbit.mp H.2)
  let fiber : {H // H ∈ ltaOrbit (monomialEval h)} → Finset ((Fin m → ZMod 2) → ZMod 2) :=
    fun H ↦ (headFixedOrbit h P).image (aglFuncRep (ZMod 2) m (rep H).1)
  have h_union :
      (Finset.univ : Finset {H // H ∈ ltaOrbit (monomialEval h)}).biUnion fiber = ltaOrbit P := by
    ext R; simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_headFixedOrbit, mem_ltaOrbit,
      fiber]; constructor
    · rintro ⟨H, T, ⟨γ, _, rfl⟩, rfl⟩; exact ⟨rep H * γ, aglFuncRep_lta_mul (rep H) γ P⟩
    · rintro ⟨τ, rfl⟩; let H : {H // H ∈ ltaOrbit (monomialEval h)} :=
        ⟨aglFuncRep (ZMod 2) m τ.1 (monomialEval h), mem_ltaOrbit.mpr ⟨τ, rfl⟩⟩
      have hγ : (rep H)⁻¹ * τ ∈ headStabilizer h := by
        rw [mem_headStabilizer, aglFuncRep_lta_mul]
        change aglFuncRep (ZMod 2) m (rep H)⁻¹.1 H.1 = monomialEval h
        rw [← hrep H, aglFuncRep_lta_inv_apply]
      exact ⟨H, _, ⟨(rep H)⁻¹ * τ, hγ, rfl⟩, by rw [← aglFuncRep_lta_mul, mul_inv_cancel_left]⟩
  have h_disj : Set.PairwiseDisjoint
      (Finset.univ : Finset {H // H ∈ ltaOrbit (monomialEval h)}) fiber := by
    intro H₁ _ H₂ _ hne; rw [Function.onFun, disjoint_left]; intro R hR₁ hR₂
    simp only [fiber, mem_image, mem_headFixedOrbit] at hR₁ hR₂
    rcases hR₁ with ⟨T₁, ⟨γ₁, hγ₁, rfl⟩, rfl⟩; rcases hR₂ with ⟨T₂, ⟨γ₂, hγ₂, rfl⟩, hR⟩
    have h_stab : aglFuncRep (ZMod 2) m ((rep H₁ * γ₁)⁻¹ * (rep H₂ * γ₂)).1 P = P := by
      rw [aglFuncRep_lta_mul, aglFuncRep_lta_mul, hR, ← aglFuncRep_lta_mul (rep H₁) γ₁ P,
        ← aglFuncRep_lta_mul, inv_mul_cancel, aglFuncRep_lta_one]
    have h_eq := congr_arg (aglFuncRep (ZMod 2) m (rep H₁ * γ₁).1) (mem_headStabilizer.mp
      (hStab _ h_stab)); rw [← aglFuncRep_lta_mul, mul_inv_cancel_left, aglFuncRep_lta_mul,
      aglFuncRep_lta_mul, mem_headStabilizer.mp hγ₁, mem_headStabilizer.mp hγ₂, hrep H₁, hrep H₂]
      at h_eq; exact hne (Subtype.ext h_eq.symm)
  have h_card : ∀ H : {H // H ∈ ltaOrbit (monomialEval h)}, (fiber H).card =
      (headFixedOrbit h P).card := fun H ↦ card_image_of_injective _ (fun _ _ h ↦ by
    simpa [aglFuncRep_lta_inv_apply] using congr_arg (aglFuncRep (ZMod 2) m (rep H)⁻¹.1) h)
  rw [← h_union, card_biUnion h_disj]; simp_rw [h_card, sum_const, card_univ, Fintype.card_coe]
  rw [smul_eq_mul, card_ltaOrbit_monomialEval, card_headFixedOrbit_nestedPolyEval h hQ]
/-- The tail orbit $\mathcal{O}_j = G_h \cdot u_j$ of a tail monomial $u_j$ under $G_h$. -/
noncomputable def tailOrbit {m : ℕ} (h u : Finset (Fin m)) :
    Finset ((Fin m → ZMod 2) → ZMod 2) := headFixedOrbit h (monomialEval u)
theorem tailOrbit_def {m : ℕ} (h u : Finset (Fin m)) :
    tailOrbit h u = headFixedOrbit h (monomialEval u) := by rfl
/-- The Minkowski sum $\mathcal{S} = \mathcal{O}_1 + \cdots + \mathcal{O}_\nu$ of tail orbits. -/
noncomputable def tailMinkowskiSum {m ν : ℕ} (h : Finset (Fin m)) (u : Fin ν → Finset (Fin m)) :
    Finset ((Fin m → ZMod 2) → ZMod 2) :=
  (Fintype.piFinset (fun j : Fin ν ↦ tailOrbit h (u j))).image
    (fun a : ∀ _ : Fin ν, (Fin m → ZMod 2) → ZMod 2 ↦ ∑ j : Fin ν, a j)
theorem tailMinkowskiSum_def {m ν : ℕ} (h : Finset (Fin m)) (u : Fin ν → Finset (Fin m)) :
    tailMinkowskiSum h u = (Fintype.piFinset (fun j : Fin ν ↦ tailOrbit h (u j))).image
      (fun a : ∀ _ : Fin ν, (Fin m → ZMod 2) → ZMod 2 ↦ ∑ j : Fin ν, a j) := by rfl
/-- Pairwise collision exponent $\alpha_{q_a, q_b} \in \{0, 1, 2\}$ of disjoint quadratics. -/
def quadPairCollisionExp {m : ℕ} (qa qb : Finset (Fin m)) : ℕ :=
  if (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∀ v ∈ qb, u₁ < v ∧ v < u₂) ∨
      (∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∀ u ∈ qa, v₁ < u ∧ u < v₂) then 2
  else if ∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∃ v ∈ qb, u₁ < v ∧ v < u₂ then 1 else 0
private lemma quadPair_interlaced_imp {m : ℕ} {qa qb : Finset (Fin m)} (hdisj : Disjoint qa qb)
    (hn : ¬ (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∀ v ∈ qb, u₁ < v ∧ v < u₂))
    (h : ∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∃ v ∈ qb, u₁ < v ∧ v < u₂) :
    ∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∃ u ∈ qa, v₁ < u ∧ u < v₂ := by
  rcases h with ⟨u₁, hu₁, u₂, hu₂, v, hv, hu₁v, hvu₂⟩
  have h_not : ¬ ∀ w ∈ qb, u₁ < w ∧ w < u₂ := fun h_all ↦ hn ⟨u₁, hu₁, u₂, hu₂, h_all⟩
  push Not at h_not; rcases h_not with ⟨w, hw, hw_le⟩; rcases le_or_gt w u₁ with hwu₁ | hu₁w
  · exact ⟨w, hw, v, hv, u₁, hu₁,
      lt_of_le_of_ne hwu₁ (fun h ↦ disjoint_right.mp hdisj hw (h ▸ hu₁)), hu₁v⟩
  · exact ⟨v, hv, w, hw, u₂, hu₂, hvu₂,
      lt_of_le_of_ne (hw_le hu₁w) (fun h ↦ disjoint_left.mp hdisj hu₂ (h ▸ hw))⟩
theorem quadPairCollisionExp_comm {m : ℕ} {qa qb : Finset (Fin m)} (hdisj : Disjoint qa qb) :
    quadPairCollisionExp qa qb = quadPairCollisionExp qb qa := by
  unfold quadPairCollisionExp; by_cases hn : (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∀ v ∈ qb, u₁ < v ∧ v < u₂) ∨
      (∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∀ u ∈ qa, v₁ < u ∧ u < v₂)
  · simp [hn, or_comm.mp hn]
  · have hn' := mt (@or_comm (∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∀ u ∈ qa, v₁ < u ∧ u < v₂)
      (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∀ v ∈ qb, u₁ < v ∧ v < u₂)).mp hn
    simp only [hn, hn', ↓reduceIte]
    have h_inter : (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∃ v ∈ qb, u₁ < v ∧ v < u₂) ↔ (∃ v₁ ∈ qb, ∃ v₂ ∈ qb,
        ∃ u ∈ qa, v₁ < u ∧ u < v₂) := ⟨quadPair_interlaced_imp hdisj (fun h ↦ hn (Or.inl h)),
      quadPair_interlaced_imp hdisj.symm (fun h ↦ hn (Or.inr h))⟩
    by_cases hi : ∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∃ v ∈ qb, u₁ < v ∧ v < u₂
    · simp [hi, h_inter.mp hi]
    · simp [hi, mt h_inter.mpr hi]
theorem quadPairCollisionExp_le_two {m : ℕ} (qa qb : Finset (Fin m)) :
    quadPairCollisionExp qa qb ≤ 2 := by unfold quadPairCollisionExp; split_ifs <;> omega
/-- Master orbit-size exponent $\deg(h) + \lvert\lambda_h\rvert + \beta_Q - \alpha_Q$. -/
def masterOrbitExponent (degH lambdaH betaQ alphaQ : ℕ) : ℕ := degH + lambdaH + betaQ - alphaQ
/-- Master orbit-size formula $2^{\deg(h) + \lvert\lambda_h\rvert + \beta_Q - \alpha_Q}$. -/
def masterOrbitSize (degH lambdaH betaQ alphaQ : ℕ) : ℕ :=
  2 ^ masterOrbitExponent degH lambdaH betaQ alphaQ
theorem card_tailOrbit_empty {m : ℕ} (u : Finset (Fin m)) :
    (tailOrbit ∅ u).card = masterOrbitSize 0 0 (u.card + monomialFreedom u) 0 := by
  simp [tailOrbit_def, headFixedOrbit_empty, card_ltaOrbit_monomialEval, masterOrbitSize,
    masterOrbitExponent]
theorem card_tailOrbit_empty_eq {m : ℕ} (u : Finset (Fin m)) :
    (tailOrbit ∅ u).card = 2 ^ (u.card + monomialFreedom u) := by
  simp [card_tailOrbit_empty, masterOrbitSize, masterOrbitExponent]
theorem card_ltaOrbit_monomialEval_eq_masterOrbitSize {m : ℕ} (f : Finset (Fin m)) :
    (ltaOrbit (monomialEval f)).card = masterOrbitSize f.card (monomialFreedom f) 0 0 := by
  simp [card_ltaOrbit_monomialEval, masterOrbitSize, masterOrbitExponent]
end GeneralOrbitCounting

/-! ### 2. Enumeration of disjoint $k$-sum codewords (Proposition 2, Appendix H) -/

section DisjointKSumEnumeration

/-- The local LTA subgroup $\mathcal{A}_{\mathrm{low}, f} \subseteq \mathrm{LTA}(m, 2)$. -/
noncomputable def localLtaGroup {m : ℕ} (f : Finset (Fin m)) :
    Finset (lowerTriangularAffineSubgroup m) := @Finset.filter _ (fun σ ↦
  (∀ i j : Fin m, i < j → (aglLinearPartHom σ.1).val i j ≠ 0 → j ∈ f ∧ i ∉ f) ∧
  (∀ j : Fin m, aglTranslationVec σ.1 j ≠ 0 → j ∈ f)) (Classical.decPred _)
  (Finset.univ.image (ltaEquivParams m).symm)
theorem localLtaGroup_def {m : ℕ} (f : Finset (Fin m)) : localLtaGroup f = @Finset.filter _
    (fun σ ↦ (∀ i j : Fin m, i < j → (aglLinearPartHom σ.1).val i j ≠ 0 → j ∈ f ∧ i ∉ f) ∧
      (∀ j : Fin m, aglTranslationVec σ.1 j ≠ 0 → j ∈ f)) (Classical.decPred _)
    (Finset.univ.image (ltaEquivParams m).symm) := by rfl
@[simp, grind =] theorem mem_localLtaGroup {m : ℕ} {f : Finset (Fin m)}
    {σ : lowerTriangularAffineSubgroup m} : σ ∈ localLtaGroup f ↔
      (∀ i j : Fin m, i < j → (aglLinearPartHom σ.1).val i j ≠ 0 → j ∈ f ∧ i ∉ f) ∧
      (∀ j : Fin m, aglTranslationVec σ.1 j ≠ 0 → j ∈ f) := by
  simp only [localLtaGroup, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun _ ↦ ⟨ltaEquivParams m σ, Equiv.symm_apply_apply _ _⟩
theorem one_mem_localLtaGroup {m : ℕ} (f : Finset (Fin m)) :
    (1 : lowerTriangularAffineSubgroup m) ∈ localLtaGroup f := by
  rw [mem_localLtaGroup]
  refine ⟨fun i j hij hB ↦ (hB (by simp [ne_of_lt hij])).elim, fun j heps ↦ ?_⟩
  rw [OneMemClass.coe_one, aglTranslationVec_one] at heps; exact (heps rfl).elim
private def localFreePairs {m : ℕ} (f : Finset (Fin m)) : Finset (Σ j : Fin m, Finset.Iio j) :=
  f.sigma fun j ↦ (Finset.Iio j).attach.filter fun u ↦ u.1 ∉ f
private lemma card_localFreePairs {m : ℕ} (f : Finset (Fin m)) :
    (localFreePairs f).card = monomialFreedom f := by
  rw [localFreePairs, card_sigma, monomialFreedom_eq_sum_card_notMem]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← show ((Finset.Iio j).attach.filter fun u ↦ u.1 ∉ f).image Subtype.val =
      Finset.univ.filter fun u : Fin m ↦ u < j ∧ u ∉ f from by
    ext u; simp only [mem_image, mem_filter, mem_attach, true_and, mem_univ, Subtype.exists]
    exact ⟨fun ⟨_, hv, hn, hvu⟩ ↦ ⟨hvu ▸ mem_Iio.mp hv, hvu ▸ hn⟩,
      fun ⟨h1, h2⟩ ↦ ⟨u, mem_Iio.mpr h1, h2, rfl⟩⟩,
    card_image_of_injective _ Subtype.coe_injective]
private noncomputable def localLtaEquivProd {m : ℕ} (f : Finset (Fin m)) :
    { σ : lowerTriangularAffineSubgroup m // σ ∈ localLtaGroup f } ≃
      (f → ZMod 2) × (localFreePairs f → ZMod 2) where
  toFun σ := (fun j ↦ aglTranslationVec σ.1.1 j.1,
    fun p ↦ (aglLinearPartHom σ.1.1).val p.1.2.1 p.1.1)
  invFun p := ⟨ltaOfParams (fun q ↦ if hq : q ∈ localFreePairs f then p.2 ⟨q, hq⟩ else 0)
      (fun j ↦ if hj : j ∈ f then p.1 ⟨j, hj⟩ else 0), mem_localLtaGroup.mpr
    ⟨fun i j hij hB ↦ by
      rw [aglLinearPartHom_ltaOfParams] at hB
      simp only [ne_of_lt hij, ↓reduceIte, mem_Iio.mpr hij, ↓reduceDIte] at hB
      split_ifs at hB with hq; exacts [by simpa [localFreePairs] using hq, (hB rfl).elim],
    fun j heps ↦ by
      rw [aglTranslationVec_ltaOfParams] at heps; by_contra hjf; simp [hjf] at heps⟩⟩
  left_inv σ := Subtype.ext <| (ltaEquivParams m).injective <| Prod.ext (funext fun q ↦ by
      simp only [ltaEquivParams_apply, aglLinearPartHom_ltaOfParams,
        ne_of_lt (mem_Iio.mp q.2.2), ↓reduceIte, q.2.2, ↓reduceDIte]
      split_ifs with hq
      · rfl
      · symm; by_contra hB; exact hq <| by
          simpa [localFreePairs] using (mem_localLtaGroup.mp σ.2).1 q.2.1 q.1 (mem_Iio.mp q.2.2) hB)
    (funext fun j ↦ by
      simp only [ltaEquivParams_apply, aglTranslationVec_ltaOfParams]; by_cases hjf : j ∈ f
      · simp [hjf]
      · simp only [hjf, ↓reduceDIte]; symm; by_contra heps
        exact hjf ((mem_localLtaGroup.mp σ.2).2 j heps))
  right_inv p := Prod.ext (funext fun j ↦ by
      change aglTranslationVec (ltaOfParams _ _).1 j.1 = p.1 j
      rw [aglTranslationVec_ltaOfParams]; simp [j.2])
    (funext fun ⟨⟨j, u⟩, hq⟩ ↦ by
      change (aglLinearPartHom (ltaOfParams _ _).1).val u.1 j = p.2 ⟨⟨j, u⟩, hq⟩
      rw [aglLinearPartHom_ltaOfParams]; simp [ne_of_lt (mem_Iio.mp u.2), u.2, hq])
/-- $\mathcal{A}_{\mathrm{low}, f}$ has cardinality $2^{\deg(f) + \lvert\lambda_f\rvert}$. -/
theorem card_localLtaGroup {m : ℕ} (f : Finset (Fin m)) : (localLtaGroup f).card =
    2 ^ (f.card + monomialFreedom f) := by rw [← Fintype.card_coe (localLtaGroup f),
  Fintype.card_congr (localLtaEquivProd f), Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
  ZMod.card, Fintype.card_coe, Fintype.card_coe, card_localFreePairs, ← pow_add]
private lemma card_pi_localLtaGroup {m k r : ℕ} {F : Fin k → Finset (Fin m)}
    (hdeg : ∀ i, (F i).card = r) : Fintype.card (∀ i : Fin k, localLtaGroup (F i)) =
      2 ^ (k * r + ∑ i : Fin k, monomialFreedom (F i)) := by
  rw [Fintype.card_pi, show (∏ i : Fin k, Fintype.card (localLtaGroup (F i))) =
      ∏ i : Fin k, 2 ^ (r + monomialFreedom (F i)) from
    prod_congr rfl fun i _ ↦ by rw [Fintype.card_coe, card_localLtaGroup, hdeg i],
    prod_pow_eq_pow_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
private def localLinForm {m : ℕ} (σ : lowerTriangularAffineSubgroup m) (y : Fin m → ZMod 2)
    (j : Fin m) : ZMod 2 :=
  (∑ i ∈ Finset.Iio j, (aglLinearPartHom σ.1).val i j * y i) + aglTranslationVec σ.1 j
private lemma aglActVec_eq_add_localLinForm {m : ℕ} (σ : lowerTriangularAffineSubgroup m)
    (x : Fin m → ZMod 2) (j : Fin m) : aglActVec σ.1 x j = x j + localLinForm σ x j := by
  rw [aglActVec_apply_of_mem_lowerTriangularAffineSubgroup σ.2, localLinForm, add_assoc]
/-- $\mathcal{A}_{\mathrm{low}, f}$ acts freely on $f$. -/
theorem localLtaGroup_act_injOn {m : ℕ} (f : Finset (Fin m)) :
    Set.InjOn (fun σ : lowerTriangularAffineSubgroup m ↦
      aglFuncRep (ZMod 2) m σ.1 (monomialEval f)) (localLtaGroup f) := by
  intro σ₁ hσ₁ σ₂ hσ₂ h_eq; rw [mem_coe, mem_localLtaGroup] at hσ₁ hσ₂
  have h_lin_eq : ∀ (y : Fin m → ZMod 2) (j : Fin m), j ∈ f →
      localLinForm σ₁ y j = localLinForm σ₂ y j := fun y j hj ↦ by
    let x : Fin m → ZMod 2 := fun k ↦ if k ∈ f then localLinForm σ₁ y k + 1 else y k
    have hx_lin : ∀ (σ : lowerTriangularAffineSubgroup m), (∀ i k : Fin m, i < k →
        (aglLinearPartHom σ.1).val i k ≠ 0 → k ∈ f ∧ i ∉ f) →
        ∀ k ∈ f, localLinForm σ x k = localLinForm σ y k := fun σ hσ k _ ↦ by
      simp only [localLinForm, add_left_inj]; exact sum_congr rfl fun i hi ↦
        if hB : (aglLinearPartHom σ.1).val i k = 0 then by simp [hB]
        else by simp [x, (hσ i k (mem_Iio.mp hi) hB).2]
    have hp_one : aglFuncRep (ZMod 2) m σ₁.1 (monomialEval f) x = 1 := by
      rw [aglFuncRep_apply, monomialEval_apply, zmod_two_prod_eq_one_iff''']; intro k hk; rw
        [aglActVec_eq_add_localLinForm σ₁ x k, hx_lin σ₁ hσ₁.1 k hk, show x k = localLinForm σ₁ y k
        + 1 by simp [x, hk], add_right_comm, zmod_two_add_self''', zero_add]
    have hq_one := (congr_fun h_eq x).symm.trans hp_one; dsimp only at hq_one
    rw [aglFuncRep_apply, monomialEval_apply, zmod_two_prod_eq_one_iff'''] at hq_one
    have hqj := hq_one j hj; rw [aglActVec_eq_add_localLinForm σ₂ x j, hx_lin σ₂ hσ₂.1 j hj,
      show x j = localLinForm σ₁ y j + 1 by simp [x, hj]] at hqj
    have h_zero : localLinForm σ₁ y j + localLinForm σ₂ y j = 0 :=
      add_right_cancel (b := 1) <| by rw [add_right_comm, hqj, zero_add]
    simpa [add_assoc, zmod_two_add_self'''] using congr_arg (· + localLinForm σ₂ y j) h_zero
  apply (ltaEquivParams m).injective; refine Prod.ext (funext fun ⟨j, ⟨i, hij⟩⟩ ↦ ?_)
    (funext fun j ↦ ?_)
  · simp only [ltaEquivParams_apply]; by_cases hjf : j ∈ f
    · have h_diff := h_lin_eq (fun k ↦ if k = i then 1 else 0) j hjf
      simp only [localLinForm, show aglTranslationVec σ₁.1 j = aglTranslationVec σ₂.1 j by
        simpa [localLinForm] using h_lin_eq 0 j hjf, add_left_inj] at h_diff
      rw [← add_sum_erase _ _ hij, ← add_sum_erase _ _ hij, sum_eq_zero fun k hk ↦ by
        simp [(mem_erase.mp hk).1], sum_eq_zero fun k hk ↦ by simp [(mem_erase.mp hk).1], add_zero,
        add_zero] at h_diff; simpa using h_diff
    · rw [show (aglLinearPartHom σ₁.1).val i j = 0 from by_contra fun hne ↦
          hjf (hσ₁.1 i j (mem_Iio.mp hij) hne).1, show (aglLinearPartHom σ₂.1).val i j = 0 from
          by_contra fun hne ↦ hjf (hσ₂.1 i j (mem_Iio.mp hij) hne).1]
  · simp only [ltaEquivParams_apply]; by_cases hjf : j ∈ f
    · simpa [localLinForm] using h_lin_eq 0 j hjf
    · rw [show aglTranslationVec σ₁.1 j = 0 from by_contra fun hne ↦ hjf (hσ₁.2 j hne),
        show aglTranslationVec σ₂.1 j = 0 from by_contra fun hne ↦ hjf (hσ₂.2 j hne)]
/-- $\mathcal{A}_{\mathrm{low}, f} \cdot f = \mathrm{LTA}(m, 2) \cdot f$. -/
theorem image_localLtaGroup_act_eq_ltaOrbit {m : ℕ} (f : Finset (Fin m)) : (localLtaGroup f).image
    (fun σ : lowerTriangularAffineSubgroup m ↦ aglFuncRep (ZMod 2) m σ.1 (monomialEval f)) =
      ltaOrbit (monomialEval f) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rintro P hP; rcases mem_image.mp hP with ⟨σ, _, rfl⟩; exact mem_ltaOrbit.mpr ⟨σ, rfl⟩
  · rw [card_image_of_injOn (localLtaGroup_act_injOn f), card_localLtaGroup,
      card_ltaOrbit_monomialEval]
/-- Ordered $k$-tuples of pairwise-disjoint degree-$r$ monomials in $\mathcal{I}$. -/
noncomputable def disjointKTuples {m : ℕ} (I : Finset (Finset (Fin m))) (k r : ℕ) :
    Finset (Fin k → Finset (Fin m)) := Finset.univ.filter fun F : Fin k → Finset (Fin m) ↦
  (∀ i : Fin k, F i ∈ I ∧ (F i).card = r) ∧ (∀ i j : Fin k, i ≠ j → Disjoint (F i) (F j))
@[simp, grind =] theorem mem_disjointKTuples {m : ℕ} {I : Finset (Finset (Fin m))} {k r : ℕ}
    {F : Fin k → Finset (Fin m)} : F ∈ disjointKTuples I k r ↔
      (∀ i : Fin k, F i ∈ I ∧ (F i).card = r) ∧
        Pairwise (fun i j : Fin k ↦ Disjoint (F i) (F j)) := by simp [disjointKTuples, Pairwise]
/-- Evaluation map $P_F^{(\gamma_1, \dots, \gamma_k)} = \sum_{i=1}^k \gamma_i \cdot f_i$. -/
def tupleLocalLtaEval {m k : ℕ} (F : Fin k → Finset (Fin m))
    (γ : ∀ i : Fin k, localLtaGroup (F i)) (x : Fin m → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, aglFuncRep (ZMod 2) m (γ i).1.1 (monomialEval (F i)) x
theorem tupleLocalLtaEval_def {m k : ℕ} (F : Fin k → Finset (Fin m))
    (γ : ∀ i : Fin k, localLtaGroup (F i)) : tupleLocalLtaEval F γ = fun x : Fin m → ZMod 2 ↦
      ∑ i : Fin k, aglFuncRep (ZMod 2) m (γ i).1.1 (monomialEval (F i)) x := by rfl
@[simp, grind =] theorem tupleLocalLtaEval_apply {m k : ℕ} (F : Fin k → Finset (Fin m))
    (γ : ∀ i : Fin k, localLtaGroup (F i)) (x : Fin m → ZMod 2) : tupleLocalLtaEval F γ x =
      ∑ i : Fin k, aglFuncRep (ZMod 2) m (γ i).1.1 (monomialEval (F i)) x := by rfl
/-- The local LTA orbit $\mathcal{A}_{\mathrm{low}, F} \cdot F$ of a $k$-tuple $F$. -/
noncomputable def tupleLocalLtaOrbit {m k : ℕ} (F : Fin k → Finset (Fin m)) :
    Finset ((Fin m → ZMod 2) → ZMod 2) := Finset.univ.image (tupleLocalLtaEval F)
theorem tupleLocalLtaOrbit_def {m k : ℕ} (F : Fin k → Finset (Fin m)) :
    tupleLocalLtaOrbit F = Finset.univ.image (tupleLocalLtaEval F) := by rfl
@[grind =] theorem mem_tupleLocalLtaOrbit {m k : ℕ} {F : Fin k → Finset (Fin m)}
    {P : (Fin m → ZMod 2) → ZMod 2} : P ∈ tupleLocalLtaOrbit F ↔
      ∃ γ : ∀ i : Fin k, localLtaGroup (F i), tupleLocalLtaEval F γ = P := by
  simp [tupleLocalLtaOrbit]
theorem tupleLocalLtaOrbit_subset_monomialCode {m k r : ℕ} {I : Finset (Finset (Fin m))}
    (hI : IsDecreasingMonomialSet I) {F : Fin k → Finset (Fin m)}
    (hF : F ∈ disjointKTuples I k r) :
    (tupleLocalLtaOrbit F : Set ((Fin m → ZMod 2) → ZMod 2)) ⊆ monomialCode I := by
  intro P hP; rcases mem_tupleLocalLtaOrbit.mp hP with ⟨γ, rfl⟩; rw [show tupleLocalLtaEval F γ =
    ∑ i : Fin k, aglFuncRep (ZMod 2) m (γ i).1.1 (monomialEval (F i)) by ext x; simp]
  exact Submodule.sum_mem _ fun i _ ↦
    ltaAct_monomialEval_mem_monomialCode hI (γ i).1 ((mem_disjointKTuples.mp hF).1 i).1
private noncomputable def combineDisjointLocalLta {m k : ℕ} {F : Fin k → Finset (Fin m)}
    (γ : ∀ i : Fin k, localLtaGroup (F i)) : lowerTriangularAffineSubgroup m := ltaOfParams
  (fun p ↦ if h : ∃ i : Fin k, p.1 ∈ F i then
    (aglLinearPartHom (γ (Classical.choose h)).1.1).val p.2.1 p.1 else 0)
  (fun j ↦ if h : ∃ i : Fin k, j ∈ F i then
    aglTranslationVec (γ (Classical.choose h)).1.1 j else 0)
private lemma aglActVec_combineDisjointLocalLta_of_mem {m k : ℕ} {F : Fin k → Finset (Fin m)}
    (hdisj : Pairwise (fun i j : Fin k ↦ Disjoint (F i) (F j)))
    (γ : ∀ i : Fin k, localLtaGroup (F i)) (x : Fin m → ZMod 2) {i : Fin k} {j : Fin m}
    (hj : j ∈ F i) : aglActVec (combineDisjointLocalLta γ).1 x j = aglActVec (γ i).1.1 x j := by
  have hex : ∃ i' : Fin k, j ∈ F i' := ⟨i, hj⟩
  have hσ_eq : (γ (Classical.choose hex)).1 = (γ i).1 := by
    have hch : Classical.choose hex = i :=
      by_contra fun hne ↦ disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hj
    generalize hk : Classical.choose hex = k'; obtain rfl := hk.symm.trans hch; rfl
  rw [combineDisjointLocalLta, aglActVec_ltaOfParams,
    aglActVec_apply_of_mem_lowerTriangularAffineSubgroup (γ i).1.2]; simp only [hex, ↓reduceDIte]
  let g : Fin m → ZMod 2 := fun u ↦ (aglLinearPartHom (γ i).1.1).val u j * x u
  rw [show (∑ u : Finset.Iio j, (aglLinearPartHom (γ (Classical.choose hex)).1.1).val u.1 j *
      x u.1) = ∑ u : Finset.Iio j, (aglLinearPartHom (γ i).1.1).val u.1 j * x u.1 from
        sum_congr rfl fun _ _ ↦ by rw [hσ_eq],
    congr_arg (fun σ : lowerTriangularAffineSubgroup m ↦ aglTranslationVec σ.1 j) hσ_eq]
  change x j + (∑ u : Finset.Iio j, g u.1) + _ = x j + (∑ u ∈ Finset.Iio j, g u) + _
  rw [Finset.sum_coe_sort (Finset.Iio j) g]
theorem hammingNorm_mem_tupleLocalLtaOrbit {m k r : ℕ} (hr : 1 ≤ r)
    {I : Finset (Finset (Fin m))} {F : Fin k → Finset (Fin m)}
    (hF : F ∈ disjointKTuples I k r) {P : (Fin m → ZMod 2) → ZMod 2}
    (hP : P ∈ tupleLocalLtaOrbit F) :
    2 * hammingNorm P = 2 ^ (m - k * r) * (2 ^ (k * r) - (2 ^ r - 2) ^ k) := by
  rcases mem_disjointKTuples.mp hF with ⟨hdeg, hdisj⟩; rcases mem_tupleLocalLtaOrbit.mp hP with
    ⟨γ, rfl⟩; rw [show tupleLocalLtaEval F γ = aglFuncRep (ZMod 2) m (combineDisjointLocalLta γ).1
      (factoredPolyEval ∅ F) from by
    ext x; simp only [tupleLocalLtaEval_apply, aglFuncRep_apply, factoredPolyEval_apply, prod_empty,
      one_mul, monomialEval_apply]; exact sum_congr rfl fun i _ ↦ prod_congr rfl fun j hj ↦
      (aglActVec_combineDisjointLocalLta_of_mem hdisj γ x hj).symm, hammingNorm_aglFuncRep_lta]
  exact two_mul_hammingNorm_factoredPolyEval_empty_nat hr F (fun i ↦ (hdeg i).2) hdisj
/-- Disjoint $k$-sum codeword set $A_{w_{k,r}}^{(k)}(\mathcal{I})$. -/
noncomputable def disjointKSumCodewords {m : ℕ} (I : Finset (Finset (Fin m))) (k r : ℕ) :
    Finset ((Fin m → ZMod 2) → ZMod 2) := (disjointKTuples I k r).biUnion tupleLocalLtaOrbit
theorem disjointKSumCodewords_def {m : ℕ} (I : Finset (Finset (Fin m))) (k r : ℕ) :
    disjointKSumCodewords I k r = (disjointKTuples I k r).biUnion tupleLocalLtaOrbit := by rfl
@[grind =] theorem mem_disjointKSumCodewords {m : ℕ} {I : Finset (Finset (Fin m))}
    {k r : ℕ} {P : (Fin m → ZMod 2) → ZMod 2} : P ∈ disjointKSumCodewords I k r ↔
      ∃ F ∈ disjointKTuples I k r, P ∈ tupleLocalLtaOrbit F := by simp [disjointKSumCodewords]
theorem disjointKSumCodewords_subset_monomialCode {m k r : ℕ} {I : Finset (Finset (Fin m))}
    (hI : IsDecreasingMonomialSet I) :
    (disjointKSumCodewords I k r : Set ((Fin m → ZMod 2) → ZMod 2)) ⊆ monomialCode I := by
  intro P hP; rcases mem_disjointKSumCodewords.mp (mem_coe.mp hP) with ⟨F, hF, hPF⟩
  exact tupleLocalLtaOrbit_subset_monomialCode hI hF hPF
theorem hammingNorm_mem_disjointKSumCodewords {m k r : ℕ} (hr : 1 ≤ r)
    {I : Finset (Finset (Fin m))} {P : (Fin m → ZMod 2) → ZMod 2}
    (hP : P ∈ disjointKSumCodewords I k r) :
    2 * hammingNorm P = 2 ^ (m - k * r) * (2 ^ (k * r) - (2 ^ r - 2) ^ k) := by
  rcases mem_disjointKSumCodewords.mp hP with ⟨F, hF, hPF⟩
  exact hammingNorm_mem_tupleLocalLtaOrbit hr hF hPF
private lemma mem_tupleLocalLtaOrbit_iff_lta {m k : ℕ} (F : Fin k → Finset (Fin m))
    (P : (Fin m → ZMod 2) → ZMod 2) : P ∈ tupleLocalLtaOrbit F ↔
      ∃ γ : Fin k → lowerTriangularAffineSubgroup m,
        P = ∑ i : Fin k, aglFuncRep (ZMod 2) m (γ i).1 (monomialEval (F i)) := by
  constructor
  · rintro hP; rcases mem_tupleLocalLtaOrbit.mp hP with ⟨γ, rfl⟩
    exact ⟨fun i ↦ (γ i).1, by ext x; simp⟩
  · rintro ⟨γ, rfl⟩; have h_each : ∀ i : Fin k, ∃ σ ∈ localLtaGroup (F i),
        aglFuncRep (ZMod 2) m σ.1 (monomialEval (F i)) =
          aglFuncRep (ZMod 2) m (γ i).1 (monomialEval (F i)) := fun i ↦ by
      have h_orb : aglFuncRep (ZMod 2) m (γ i).1 (monomialEval (F i)) ∈
          ltaOrbit (monomialEval (F i)) := mem_ltaOrbit.mpr ⟨γ i, rfl⟩
      rwa [← image_localLtaGroup_act_eq_ltaOrbit, mem_image] at h_orb
    choose σ hσ_mem hσ_eq using h_each; exact mem_tupleLocalLtaOrbit.mpr ⟨fun i ↦ ⟨σ i, hσ_mem i⟩,
      by ext x; simp only [tupleLocalLtaEval_apply, Finset.sum_apply]
         exact sum_congr rfl fun i _ ↦ congr_fun (hσ_eq i) x⟩
theorem mem_disjointKSumCodewords_iff_lta {m : ℕ} {I : Finset (Finset (Fin m))} {k r : ℕ}
    {P : (Fin m → ZMod 2) → ZMod 2} : P ∈ disjointKSumCodewords I k r ↔
      ∃ F ∈ disjointKTuples I k r, ∃ γ : Fin k → lowerTriangularAffineSubgroup m,
        P = ∑ i : Fin k, aglFuncRep (ZMod 2) m (γ i).1 (monomialEval (F i)) := by
  simp only [mem_disjointKSumCodewords, mem_tupleLocalLtaOrbit_iff_lta]
/-- Ordered-tuple Eq. (13) sum $\sum_{F} 2^{kr + \sum_i \lvert\lambda_{f_i}\rvert}$. -/
noncomputable def disjointKSumEnum {m : ℕ} (I : Finset (Finset (Fin m))) (k r : ℕ) : ℕ :=
  ∑ F ∈ disjointKTuples I k r, 2 ^ (k * r + ∑ i : Fin k, monomialFreedom (F i))
theorem disjointKSumEnum_def {m : ℕ} (I : Finset (Finset (Fin m))) (k r : ℕ) :
    disjointKSumEnum I k r =
      ∑ F ∈ disjointKTuples I k r, 2 ^ (k * r + ∑ i : Fin k, monomialFreedom (F i)) := by rfl
private lemma rm42_pair_mem {A B : Finset (Fin 4)} (hA : A.card = 2) (hB : B.card = 2)
    (hdisj : Disjoint A B) : ![A, B] ∈ disjointKTuples (reedMullerMonomialSet 4 2) 2 2 := by
  rw [mem_disjointKTuples]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp [mem_reedMullerMonomialSet, hA, hB]
  · fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
/-- Non-vacuity witness for Proposition 2 on $m = 4, k = 2, r = 2$. -/
theorem disjointKSumEnum_nonvacuity : let I := reedMullerMonomialSet 4 2;
    IsDecreasingMonomialSet I ∧ I.Nonempty ∧ (disjointKSumCodewords I 2 2).Nonempty ∧
      monomialEval ({0, 1} : Finset (Fin 4)) + monomialEval ({2, 3} : Finset (Fin 4)) ∈
        disjointKSumCodewords I 2 2 ∧ hammingNorm (monomialEval ({0, 1} : Finset (Fin 4)) +
        monomialEval ({2, 3} : Finset (Fin 4))) = 6 := by
  intro I; have hF := rm42_pair_mem (by decide : ({0, 1} : Finset (Fin 4)).card = 2)
    (by decide : ({2, 3} : Finset (Fin 4)).card = 2) (by decide)
  have hmem : monomialEval ({0, 1} : Finset (Fin 4)) + monomialEval ({2, 3} : Finset (Fin 4)) ∈
      disjointKSumCodewords I 2 2 := by
    rw [mem_disjointKSumCodewords_iff_lta]
    exact ⟨![{0, 1}, {2, 3}], hF, fun _ ↦ 1, by simp [Fin.sum_univ_two]⟩
  have h2 := hammingNorm_mem_disjointKSumCodewords (by norm_num : 1 ≤ 2) hmem; exact
    ⟨isDecreasingMonomialSet_reedMullerMonomialSet 4 2, ⟨∅, by simp [I]⟩, ⟨_, hmem⟩, hmem,
      by omega⟩
/-- Ordered-tuple overcount witness ($m = 4, k = 2, r = 2$). -/
theorem disjointKSumEnum_ordered_overcount_counterexample : let I := reedMullerMonomialSet 4 2;
    let F : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}];
    let F' : Fin 2 → Finset (Fin 4) := ![{2, 3}, {0, 1}];
    F ∈ disjointKTuples I 2 2 ∧ F' ∈ disjointKTuples I 2 2 ∧ F ≠ F' ∧
      tupleLocalLtaOrbit F = tupleLocalLtaOrbit F' := by
  intro I F F'; refine ⟨rm42_pair_mem (by decide) (by decide) (by decide), rm42_pair_mem
    (by decide) (by decide) (by decide), fun h ↦ absurd (congr_fun h 0) (by decide), ?_⟩
  ext P; simp only [mem_tupleLocalLtaOrbit_iff_lta]
  constructor <;> rintro ⟨γ, rfl⟩ <;> exact ⟨fun i ↦ match i with | ⟨0, _⟩ => γ 1 | ⟨1, _⟩ => γ 0,
    by simp [F, F', Fin.sum_univ_two, add_comm]⟩
private lemma card_tupleLocalLtaOrbit_le {m k r : ℕ} {I : Finset (Finset (Fin m))}
    {F : Fin k → Finset (Fin m)} (hF : F ∈ disjointKTuples I k r) :
    (tupleLocalLtaOrbit F).card ≤ 2 ^ (k * r + ∑ i : Fin k, monomialFreedom (F i)) := by
  rw [tupleLocalLtaOrbit_def, ← card_pi_localLtaGroup fun i ↦ ((mem_disjointKTuples.mp hF).1 i).2,
    ← card_univ]; exact card_image_le
private lemma prop_two_ordered_overcount_aux {m k r : ℕ} (I : Finset (Finset (Fin m)))
    {F F' : Fin k → Finset (Fin m)} (hF : F ∈ disjointKTuples I k r)
    (hF' : F' ∈ disjointKTuples I k r) (hne : F ≠ F')
    (horb : tupleLocalLtaOrbit F = tupleLocalLtaOrbit F') :
    (disjointKSumCodewords I k r).card < disjointKSumEnum I k r := by
  have h_sub : disjointKSumCodewords I k r ⊆
      ((disjointKTuples I k r).erase F').biUnion tupleLocalLtaOrbit := fun P hP ↦ by
    rcases mem_disjointKSumCodewords.mp hP with ⟨G, hG, hPG⟩; by_cases hGF' : G = F'
    · subst hGF'; exact mem_biUnion.mpr ⟨F, mem_erase.mpr ⟨hne, hF⟩, horb ▸ hPG⟩
    · exact mem_biUnion.mpr ⟨G, mem_erase.mpr ⟨hGF', hG⟩, hPG⟩
  have h_card_le : (disjointKSumCodewords I k r).card ≤ ∑ G ∈ (disjointKTuples I k r).erase F',
      2 ^ (k * r + ∑ i : Fin k, monomialFreedom (G i)) := ((card_le_card h_sub).trans
    card_biUnion_le).trans (sum_le_sum fun G hG ↦ card_tupleLocalLtaOrbit_le (mem_of_mem_erase hG))
  rw [disjointKSumEnum_def, ← add_sum_erase _ _ hF']
  have h_pos : 0 < 2 ^ (k * r + ∑ i : Fin k, monomialFreedom (F' i)) := Nat.pow_pos (by norm_num)
  omega
/-- Case-2 disproof of Eq. (13) in Proposition 2 on $\mathcal{I}_{\mathrm{RM}}(2, 4)$. -/
theorem prop_two_ordered_overcount_disproof : let I := reedMullerMonomialSet 4 2;
    IsDecreasingMonomialSet I ∧ (disjointKSumCodewords I 2 2).card < disjointKSumEnum I 2 2 := by
  intro I; obtain ⟨hF, hF', hne, horb⟩ := disjointKSumEnum_ordered_overcount_counterexample
  exact ⟨isDecreasingMonomialSet_reedMullerMonomialSet 4 2,
    prop_two_ordered_overcount_aux I hF hF' hne horb⟩

private noncomputable def interlacedGamma0 : lowerTriangularAffineSubgroup 4 :=
  ltaOfParams (fun p ↦ if p.1 = 2 ∧ p.2.1 = 1 then 1 else 0) 0
private noncomputable def interlacedGamma1 : lowerTriangularAffineSubgroup 4 :=
  ltaOfParams (fun p ↦ if p.1 = 3 ∧ p.2.1 = 0 then 1 else 0) 0
private lemma lta_single_pair_act {m : ℕ} (a c d : Fin m) (hac : a ≠ c) (hdc : d < c)
    (x : Fin m → ZMod 2) :
    aglFuncRep (ZMod 2) m (ltaOfParams (fun p ↦ if p.1 = c ∧ p.2.1 = d then (1 : ZMod 2) else 0)
      0).1 (monomialEval {a, c}) x = x a * (x c + x d) := by
  simp only [aglFuncRep_apply, monomialEval_apply, prod_insert (mem_singleton.not.mpr hac),
    prod_singleton, aglActVec_ltaOfParams, Pi.zero_apply, add_zero]
  have h0 : (∑ i : Finset.Iio a, (if a = c ∧ i.1 = d then (1 : ZMod 2) else 0) * x i.1) = 0 :=
    sum_eq_zero fun i _ ↦ by simp [hac]
  have h1 : (∑ i : Finset.Iio c, (if True ∧ i.1 = d then (1 : ZMod 2) else 0) * x i.1) =
      x d := by
    let d' : Finset.Iio c := ⟨d, mem_Iio.mpr hdc⟩; rw [← add_sum_erase _ _ (mem_univ d'),
      sum_eq_zero fun i hi ↦ by simp [show i.1 ≠ d from fun h ↦ (mem_erase.mp hi).1
        (Subtype.ext h)], add_zero]; simp [d']
  rw [h0, h1, add_zero]
private lemma ltaOfParams_single_pred {m : ℕ} (a b : Fin m) (F : Finset (Fin m)) (ha : a ∈ F)
    (hb : b ∉ F) :
    let σ := ltaOfParams (fun p ↦ if p.1 = a ∧ p.2.1 = b then (1 : ZMod 2) else 0) 0
    (∀ i j : Fin m, i < j → (aglLinearPartHom σ.1).val i j ≠ 0 → j ∈ F ∧ i ∉ F) ∧
      (∀ j : Fin m, aglTranslationVec σ.1 j ≠ 0 → j ∈ F) := by
  refine ⟨fun i j hij hB ↦ ?_, fun j heps ↦ ?_⟩
  · rw [aglLinearPartHom_ltaOfParams] at hB
    simp only [ne_of_lt hij, ↓reduceIte, mem_Iio.mpr hij, ↓reduceDIte] at hB
    split_ifs at hB with hji; exacts [by rcases hji with ⟨rfl, rfl⟩; exact ⟨ha, hb⟩, (hB rfl).elim]
  · simp only [aglTranslationVec_ltaOfParams, Pi.zero_apply, ne_eq, not_true_eq_false] at heps
private lemma interlaced_stabilizer_aux {m : ℕ} (F : Fin 2 → Finset (Fin m))
    (σ₀ σ₁ : lowerTriangularAffineSubgroup m)
    (hσ₀ : (∀ i j : Fin m, i < j → (aglLinearPartHom σ₀.1).val i j ≠ 0 → j ∈ F 0 ∧ i ∉ F 0) ∧
      (∀ j : Fin m, aglTranslationVec σ₀.1 j ≠ 0 → j ∈ F 0))
    (hσ₁ : (∀ i j : Fin m, i < j → (aglLinearPartHom σ₁.1).val i j ≠ 0 → j ∈ F 1 ∧ i ∉ F 1) ∧
      (∀ j : Fin m, aglTranslationVec σ₁.1 j ≠ 0 → j ∈ F 1)) (hne : σ₀ ≠ 1)
    (heq : aglFuncRep (ZMod 2) m σ₀.1 (monomialEval (F 0)) +
        aglFuncRep (ZMod 2) m σ₁.1 (monomialEval (F 1)) =
      monomialEval (F 0) + monomialEval (F 1)) :
    ∃ γ : ∀ i : Fin 2, localLtaGroup (F i), γ ≠ (fun i ↦ ⟨1, one_mem_localLtaGroup (F i)⟩) ∧
      tupleLocalLtaEval F γ = tupleLocalLtaEval F (fun i ↦ ⟨1, one_mem_localLtaGroup (F i)⟩) := by
  let γ : ∀ i : Fin 2, localLtaGroup (F i) := fun i ↦ match i with
    | ⟨0, _⟩ => ⟨σ₀, mem_localLtaGroup.mpr hσ₀⟩ | ⟨1, _⟩ => ⟨σ₁, mem_localLtaGroup.mpr hσ₁⟩
  refine ⟨γ, fun h_id ↦ hne (congr_arg Subtype.val (congr_fun h_id 0)), ?_⟩
  ext x; simp only [tupleLocalLtaEval_apply, Fin.sum_univ_two, aglFuncRep_lta_one]
  exact congr_fun heq x
/-- Interlaced-support stabilizer counterexample ($m = 4, k = 2, r = 2$). -/
theorem disjointKSumEnum_interlaced_stabilizer_counterexample :
    let F : Fin 2 → Finset (Fin 4) := ![{0, 2}, {1, 3}]; ∃ γ : ∀ i : Fin 2, localLtaGroup (F i),
      γ ≠ (fun i ↦ ⟨1, one_mem_localLtaGroup (F i)⟩) ∧ tupleLocalLtaEval F γ =
        tupleLocalLtaEval F (fun i ↦ ⟨1, one_mem_localLtaGroup (F i)⟩) := by
  intro F; have hσ₀ := ltaOfParams_single_pred 2 1 (F 0) (by decide) (by decide)
  have hσ₁ := ltaOfParams_single_pred 3 0 (F 1) (by decide) (by decide)
  have hne : interlacedGamma0 ≠ 1 := fun h0 ↦ by
    have hL : (aglLinearPartHom interlacedGamma0.1).val 1 2 = 1 := by
      rw [interlacedGamma0, aglLinearPartHom_ltaOfParams]; decide
    have hR : (aglLinearPartHom (1 : lowerTriangularAffineSubgroup 4).1).val 1 2 = 0 := by simp
    have hB := congr_arg (fun σ : lowerTriangularAffineSubgroup 4 ↦ (aglLinearPartHom σ.1).val
      1 2) h0; rw [hL, hR] at hB; exact absurd hB (by decide)
  have heq : aglFuncRep (ZMod 2) 4 interlacedGamma0.1 (monomialEval (F 0)) +
      aglFuncRep (ZMod 2) 4 interlacedGamma1.1 (monomialEval (F 1)) =
      monomialEval (F 0) + monomialEval (F 1) := by
    ext x; simp only [Pi.add_apply, F, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [interlacedGamma0, interlacedGamma1, lta_single_pair_act 0 2 1 (by decide) (by decide),
      lta_single_pair_act 1 3 0 (by decide) (by decide)]
    simp only [monomialEval_apply, prod_insert (by decide : (0 : Fin 4) ∉ ({2} : Finset
      (Fin 4))), prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))), prod_singleton]
    calc x 0 * (x 2 + x 1) + x 1 * (x 3 + x 0)
        = (x 0 * x 2 + x 1 * x 3) + (x 0 * x 1 + x 0 * x 1) := by ring
      _ = x 0 * x 2 + x 1 * x 3 := by rw [zmod_two_add_self''', add_zero]
  exact interlaced_stabilizer_aux F interlacedGamma0 interlacedGamma1 hσ₀ hσ₁ hne heq
/-- Unordered $k$-sets of pairwise-disjoint degree-$r$ monomials in $\mathcal{I}$. -/
noncomputable def disjointKSets {m : ℕ} (I : Finset (Finset (Fin m))) (k r : ℕ) :
    Finset (Finset (Finset (Fin m))) := ((I.filter (·.card = r)).powersetCard k).filter fun S ↦
  ∀ f ∈ S, ∀ g ∈ S, f ≠ g → Disjoint f g
@[simp, grind =] theorem mem_disjointKSets {m : ℕ} {I : Finset (Finset (Fin m))} {k r : ℕ}
    {S : Finset (Finset (Fin m))} : S ∈ disjointKSets I k r ↔
      S ⊆ I.filter (·.card = r) ∧ S.card = k ∧ ∀ f ∈ S, ∀ g ∈ S, f ≠ g → Disjoint f g := by
  simp [disjointKSets, mem_powersetCard, and_assoc]
/-- Unordered $k$-sum enumerator $\sum_S 2^{kr + \sum_{f\in S}\lvert\lambda_f\rvert}$. -/
noncomputable def disjointKSumUnorderedEnum {m : ℕ} (I : Finset (Finset (Fin m))) (k r : ℕ) :
    ℕ := ∑ S ∈ disjointKSets I k r, 2 ^ (k * r + ∑ f ∈ S, monomialFreedom f)
private lemma tupleLocalLtaOrbit_eq_of_image_eq {m k : ℕ} {F₁ F₂ : Fin k → Finset (Fin m)}
    (h1 : Function.Injective F₁) (himg : Finset.univ.image F₁ = Finset.univ.image F₂) :
    tupleLocalLtaOrbit F₁ = tupleLocalLtaOrbit F₂ := by
  have hex : ∀ i : Fin k, ∃ j : Fin k, F₂ j = F₁ i := fun i ↦ by
    rcases mem_image.mp (himg ▸ mem_image_of_mem F₁ (mem_univ i)) with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  choose φ hφ using hex; let e : Fin k ≃ Fin k := Equiv.ofBijective φ
    (Finite.injective_iff_bijective.mp fun a b hab ↦ h1 ((hφ a).symm.trans (hab ▸ hφ b)))
  have he : ∀ i : Fin k, F₂ (e i) = F₁ i := hφ
  ext P; simp only [mem_tupleLocalLtaOrbit_iff_lta]; constructor
  · rintro ⟨γ, rfl⟩; refine ⟨fun j ↦ γ (e.symm j), Fintype.sum_equiv e (fun i ↦ aglFuncRep
      (ZMod 2) m (γ i).1 (monomialEval (F₁ i))) (fun j ↦ aglFuncRep (ZMod 2) m (γ (e.symm j)).1
      (monomialEval (F₂ j))) fun i ↦ by rw [Equiv.symm_apply_apply, he i]⟩
  · rintro ⟨γ, rfl⟩; refine ⟨fun i ↦ γ (e i), (Fintype.sum_equiv e (fun i ↦ aglFuncRep (ZMod 2) m
      (γ (e i)).1 (monomialEval (F₁ i))) (fun j ↦ aglFuncRep (ZMod 2) m (γ j).1
      (monomialEval (F₂ j))) fun i ↦ by rw [he i]).symm⟩
private lemma prop_two_interlaced_stabilizer_aux {m r : ℕ} (hr : 1 ≤ r)
    (I : Finset (Finset (Fin m))) (F : Fin 2 → Finset (Fin m)) (hF_mem : F ∈ disjointKTuples I 2 r)
    (h_ex : ∃ γ : ∀ i : Fin 2, localLtaGroup (F i), γ ≠ (fun i ↦ ⟨1, one_mem_localLtaGroup (F i)⟩) ∧
      tupleLocalLtaEval F γ = tupleLocalLtaEval F (fun i ↦ ⟨1, one_mem_localLtaGroup (F i)⟩)) :
    (tupleLocalLtaOrbit F).card < 2 ^ (2 * r + ∑ i : Fin 2, monomialFreedom (F i)) ∧
      (disjointKSumCodewords I 2 r).card < disjointKSumUnorderedEnum I 2 r := by
  classical
  have hlt_F : (tupleLocalLtaOrbit F).card <
      2 ^ (2 * r + ∑ i : Fin 2, monomialFreedom (F i)) := by
    obtain ⟨γ, hne, heq⟩ := h_ex; have himg : Finset.univ.image (tupleLocalLtaEval F) =
        (Finset.univ.erase γ).image (tupleLocalLtaEval F) := by
      refine Subset.antisymm ?_ (image_subset_image (erase_subset _ _))
      intro P hP; rcases mem_image.mp hP with ⟨δ, _, rfl⟩; by_cases hδ : δ = γ
      · exact mem_image.mpr ⟨fun i ↦ ⟨1, one_mem_localLtaGroup (F i)⟩,
          mem_erase.mpr ⟨hne.symm, mem_univ _⟩, hδ ▸ heq.symm⟩
      · exact mem_image.mpr ⟨δ, mem_erase.mpr ⟨hδ, mem_univ _⟩, rfl⟩
    rw [tupleLocalLtaOrbit_def, himg,
      ← card_pi_localLtaGroup fun i ↦ ((mem_disjointKTuples.mp hF_mem).1 i).2]
    exact lt_of_le_of_lt card_image_le ((card_erase_lt_of_mem (mem_univ γ)).trans_eq card_univ)
  refine ⟨hlt_F, ?_⟩
  let rep : {S // S ∈ disjointKSets I 2 r} → (Fin 2 → Finset (Fin m)) := fun S i ↦
    ((S.1.equivFin).symm (Fin.cast (mem_disjointKSets.mp S.2).2.1.symm i)).1
  have hrep_inj : ∀ S : {S // S ∈ disjointKSets I 2 r}, Function.Injective (rep S) :=
    fun S i j hij ↦ Fin.cast_injective _ ((S.1.equivFin).symm.injective (Subtype.ext hij))
  have hrep_img : ∀ S : {S // S ∈ disjointKSets I 2 r}, Finset.univ.image (rep S) = S.1 := by
    intro S; ext f; simp only [mem_image, mem_univ, true_and, rep]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((S.1.equivFin).symm _).2,
      fun hf ↦ ⟨Fin.cast (mem_disjointKSets.mp S.2).2.1 (S.1.equivFin ⟨f, hf⟩), by simp⟩⟩
  have hrep_mem : ∀ S : {S // S ∈ disjointKSets I 2 r}, rep S ∈ disjointKTuples I 2 r := fun S ↦ by
    have hS := mem_disjointKSets.mp S.2; rw [mem_disjointKTuples]
    exact ⟨fun i ↦ mem_filter.mp (hS.1 ((S.1.equivFin).symm _).2), fun i j hij ↦
      hS.2.2 _ ((S.1.equivFin).symm _).2 _ ((S.1.equivFin).symm _).2 (fun h ↦ hij (hrep_inj S h))⟩
  have hrep_sum : ∀ S : {S // S ∈ disjointKSets I 2 r},
      (∑ i : Fin 2, monomialFreedom (rep S i)) = ∑ f ∈ S.1, monomialFreedom f :=
    fun S ↦ by rw [← hrep_img S, Finset.sum_image (fun i _ j _ hij ↦ hrep_inj S hij)]
  have tuple_inj : ∀ G ∈ disjointKTuples I 2 r, Function.Injective G := fun G hG i j hij ↦ by
    by_contra hne; have hdisj : Disjoint (G i) (G j) := (mem_disjointKTuples.mp hG).2 hne
    rw [hij, disjoint_self] at hdisj; have hc := ((mem_disjointKTuples.mp hG).1 j).2
    simp [hdisj] at hc; omega
  have tuple_set : ∀ G ∈ disjointKTuples I 2 r, Finset.univ.image G ∈ disjointKSets I 2 r :=
    fun G hG ↦ mem_disjointKSets.mpr ⟨image_subset_iff.mpr fun i _ ↦ mem_filter.mpr
      ((mem_disjointKTuples.mp hG).1 i), by rw [card_image_of_injective _ (tuple_inj G hG),
        card_univ, Fintype.card_fin], fun f hf g hg hne ↦ by
      rcases mem_image.mp hf with ⟨i, _, rfl⟩; rcases mem_image.mp hg with ⟨j, _, rfl⟩
      exact (mem_disjointKTuples.mp hG).2 (fun hij ↦ hne (hij ▸ rfl))⟩
  have h_sub : disjointKSumCodewords I 2 r ⊆ (Finset.univ : Finset
      {S // S ∈ disjointKSets I 2 r}).biUnion fun S ↦ tupleLocalLtaOrbit (rep S) := fun P hP ↦ by
    rcases mem_disjointKSumCodewords.mp hP with ⟨G, hG, hPG⟩
    exact mem_biUnion.mpr ⟨⟨_, tuple_set G hG⟩, mem_univ _, (tupleLocalLtaOrbit_eq_of_image_eq
      (tuple_inj G hG) (hrep_img ⟨_, tuple_set G hG⟩).symm) ▸ hPG⟩
  let S₀ : Finset (Finset (Fin m)) := Finset.univ.image F
  have hS₀_mem : S₀ ∈ disjointKSets I 2 r := tuple_set F hF_mem
  have hlt_S₀ : (tupleLocalLtaOrbit (rep ⟨S₀, hS₀_mem⟩)).card <
      2 ^ (2 * r + ∑ f ∈ S₀, monomialFreedom f) := by
    rw [tupleLocalLtaOrbit_eq_of_image_eq (hrep_inj ⟨S₀, hS₀_mem⟩) (hrep_img ⟨S₀, hS₀_mem⟩),
      ← (Finset.sum_image (fun i _ j _ hij ↦ tuple_inj F hF_mem hij)).symm]; exact hlt_F
  have h_sum_lt : (∑ S : {S // S ∈ disjointKSets I 2 r}, (tupleLocalLtaOrbit (rep S)).card) <
      ∑ S : {S // S ∈ disjointKSets I 2 r}, 2 ^ (2 * r + ∑ f ∈ S.1, monomialFreedom f) :=
    Finset.sum_lt_sum (fun S _ ↦ by
      rw [← hrep_sum S]; exact card_tupleLocalLtaOrbit_le (hrep_mem S))
      ⟨⟨S₀, hS₀_mem⟩, mem_univ _, hlt_S₀⟩
  have h_rhs : (∑ S : {S // S ∈ disjointKSets I 2 r},
      2 ^ (2 * r + ∑ f ∈ S.1, monomialFreedom f)) = disjointKSumUnorderedEnum I 2 r := by
    rw [disjointKSumUnorderedEnum, ← Finset.sum_coe_sort (disjointKSets I 2 r)]
  exact lt_of_le_of_lt ((card_le_card h_sub).trans card_biUnion_le) (h_rhs ▸ h_sum_lt)
/-- Case-2 disproof of the unordered sum for Proposition 2 on $\mathcal{I}_{\mathrm{RM}}(2, 4)$. -/
theorem prop_two_interlaced_stabilizer_disproof : let I := reedMullerMonomialSet 4 2;
    let F : Fin 2 → Finset (Fin 4) := ![{0, 2}, {1, 3}]; (tupleLocalLtaOrbit F).card <
      2 ^ (2 * 2 + ∑ i : Fin 2, monomialFreedom (F i)) ∧
      (disjointKSumCodewords I 2 2).card < disjointKSumUnorderedEnum I 2 2 := by
  intro I F; exact prop_two_interlaced_stabilizer_aux (by norm_num) I F
    (rm42_pair_mem (by decide) (by decide) (by decide))
    disjointKSumEnum_interlaced_stabilizer_counterexample
/-- Block-separated $k$-tuples in $\mathcal{F}_{k,r}(\mathcal{I})$. -/
noncomputable def blockSeparatedKTuples {m : ℕ} (I : Finset (Finset (Fin m))) (k r : ℕ) :
    Finset (Fin k → Finset (Fin m)) :=
  (disjointKTuples I k r).filter fun F ↦ ∀ i j : Fin k, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b
theorem blockSeparatedKTuples_def {m : ℕ} (I : Finset (Finset (Fin m))) (k r : ℕ) :
    blockSeparatedKTuples I k r = (disjointKTuples I k r).filter fun F ↦
      ∀ i j : Fin k, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b := by rfl
@[simp, grind =] theorem mem_blockSeparatedKTuples {m : ℕ} {I : Finset (Finset (Fin m))}
    {k r : ℕ} {F : Fin k → Finset (Fin m)} : F ∈ blockSeparatedKTuples I k r ↔
      F ∈ disjointKTuples I k r ∧ ∀ i j : Fin k, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b := by
  simp [blockSeparatedKTuples]
private lemma powerset_insert_split {α : Type*} [DecidableEq α] (s : Finset α) (a : α)
    (ha : a ∉ s) : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) ∧
      Set.InjOn (insert a) (s.powerset : Set (Finset α)) ∧
      Disjoint s.powerset (s.powerset.image (insert a)) :=
  ⟨powerset_insert s a, fun T₁ hT₁ T₂ hT₂ h_eq ↦ by
    simpa [erase_insert (fun h ↦ ha (mem_powerset.mp hT₁ h)),
      erase_insert (fun h ↦ ha (mem_powerset.mp hT₂ h))] using congr_arg (Finset.erase · a) h_eq,
    disjoint_left.mpr fun _ hU1 hU2 ↦ by
      rcases mem_image.mp hU2 with ⟨T, _, rfl⟩
      exact ha (mem_powerset.mp hU1 (mem_insert_self a T))⟩
private def monomialLexLt {m : ℕ} (k f : Finset (Fin m)) : Prop :=
  k.card < f.card ∨ (k.card = f.card ∧ ∑ i ∈ k, i.val < ∑ i ∈ f, i.val)
private lemma booleanPolyCoeff_monomialEval {m : ℕ} (A B : Finset (Fin m)) :
    booleanPolyCoeff (monomialEval A) B = if A = B then 1 else 0 := by
  rw [show monomialEval A = booleanPolyEval (fun C ↦ if C = A then 1 else 0) by
      ext x; simp [booleanPolyEval_apply], booleanPolyCoeff_booleanPolyEval]
  by_cases hAB : A = B <;> simp [hAB, eq_comm]
private lemma booleanPolyCoeff_add {m : ℕ} (P Q : (Fin m → ZMod 2) → ZMod 2) (B : Finset (Fin m)) :
    booleanPolyCoeff (P + Q) B = booleanPolyCoeff P B + booleanPolyCoeff Q B := by
  simp [booleanPolyCoeff_apply, sum_add_distrib]
private lemma booleanPolyCoeff_smul {m : ℕ} (c : ZMod 2) (P : (Fin m → ZMod 2) → ZMod 2)
    (B : Finset (Fin m)) : booleanPolyCoeff (c • P) B = c * booleanPolyCoeff P B := by
  simp [booleanPolyCoeff_apply, mul_sum]
private lemma booleanPolyCoeff_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → (Fin m → ZMod 2) → ZMod 2) (B : Finset (Fin m)) :
    booleanPolyCoeff (∑ k ∈ s, f k) B = ∑ k ∈ s, booleanPolyCoeff (f k) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [booleanPolyCoeff_apply]
  | insert x s hx ih => rw [sum_insert hx, booleanPolyCoeff_add, ih, sum_insert hx]
private lemma booleanPolyCoeff_mul_x {m : ℕ} (u : Fin m) (P : (Fin m → ZMod 2) → ZMod 2)
    (B : Finset (Fin m)) : booleanPolyCoeff (fun x ↦ x u * P x) B =
      if u ∈ B then booleanPolyCoeff P B + booleanPolyCoeff P (B.erase u) else 0 := by
  rw [booleanPolyCoeff_apply]; split_ifs with huB
  · obtain ⟨hpow', h_inj, h_disj⟩ := powerset_insert_split (B.erase u) u (notMem_erase u B)
    have hpow : B.powerset = (B.erase u).powerset ∪ (B.erase u).powerset.image (insert u) :=
      (by rw [insert_erase huB] : B.powerset = (insert u (B.erase u)).powerset).trans hpow'
    have h0 : (∑ C ∈ (B.erase u).powerset, (if u ∈ C then (1 : ZMod 2) else 0) *
        P (fun j ↦ if j ∈ C then 1 else 0)) = 0 := sum_eq_zero fun C hC ↦ by
      have huC : u ∉ C := fun h ↦ notMem_erase u B (mem_powerset.mp hC h); simp [huC]
    have h_lhs : (∑ C ∈ B.powerset, (if u ∈ C then (1 : ZMod 2) else 0) *
          P (fun j ↦ if j ∈ C then 1 else 0)) = ∑ C ∈ (B.erase u).powerset,
        P (fun j ↦ if j ∈ insert u C then 1 else 0) := by
      rw [hpow, sum_union h_disj, h0, zero_add,
        sum_image h_inj]; exact sum_congr rfl fun C _ ↦ by simp
    have h_rhs : booleanPolyCoeff P B + booleanPolyCoeff P (B.erase u) = ∑ C ∈ (B.erase u).powerset,
        P (fun j ↦ if j ∈ insert u C then 1 else 0) := by
      rw [booleanPolyCoeff_apply, booleanPolyCoeff_apply, hpow, sum_union h_disj, sum_image h_inj,
        add_assoc, add_comm (∑ C ∈ (B.erase u).powerset,
          P (fun j ↦ if j ∈ insert u C then 1 else 0)), ← add_assoc, ← sum_add_distrib,
        sum_eq_zero (fun _ _ ↦ zmod_two_add_self''' _), zero_add]
    exact h_lhs.trans h_rhs.symm
  · exact sum_eq_zero fun C hC ↦ by
      have huC : u ∉ C := fun h ↦ huB (mem_powerset.mp hC h); simp [huC]
private lemma booleanPolyCoeff_lta_monomialEval {m : ℕ} (σ : lowerTriangularAffineSubgroup m)
    (A : Finset (Fin m)) : booleanPolyCoeff (aglFuncRep (ZMod 2) m σ.1 (monomialEval A)) A = 1 ∧
      ∀ B, booleanPolyCoeff (aglFuncRep (ZMod 2) m σ.1 (monomialEval A)) B ≠ 0 →
        B = A ∨ monomialLexLt B A := by
  induction A using Finset.induction_on with
  | empty =>
    rw [show aglFuncRep (ZMod 2) m σ.1 (monomialEval ∅) = monomialEval ∅ by
      ext x; simp [aglFuncRep_apply]]; refine ⟨by simp, fun B hB ↦ ?_⟩
    rw [booleanPolyCoeff_monomialEval] at hB
    split_ifs at hB with h; exacts [Or.inl h.symm, (hB rfl).elim]
  | insert a A ha ih =>
    let P := aglFuncRep (ZMod 2) m σ.1 (monomialEval A); have h_decomp : ∀ B,
        booleanPolyCoeff (aglFuncRep (ZMod 2) m σ.1 (monomialEval (insert a A))) B =
          booleanPolyCoeff (fun x ↦ x a * P x) B + (∑ i ∈ Finset.Iio a,
            (aglLinearPartHom σ.1).val i a * booleanPolyCoeff (fun x ↦ x i * P x) B) +
            aglTranslationVec σ.1 a * booleanPolyCoeff P B := fun B ↦ by
      rw [show aglFuncRep (ZMod 2) m σ.1 (monomialEval (insert a A)) = (fun x ↦ x a * P x) +
          (∑ i ∈ Finset.Iio a, (aglLinearPartHom σ.1).val i a • (fun x ↦ x i * P x)) +
          aglTranslationVec σ.1 a • P from by
        ext x; rw [aglFuncRep_apply, monomialEval_insert ha]
        simp only [P, aglFuncRep_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [aglActVec_apply_of_mem_lowerTriangularAffineSubgroup σ.2 x a, add_mul, add_mul, sum_mul]
        congr 1; congr 1; exact sum_congr rfl fun i _ ↦ mul_assoc _ _ _, booleanPolyCoeff_add,
        booleanPolyCoeff_add, booleanPolyCoeff_smul, booleanPolyCoeff_sum]
      simp_rw [booleanPolyCoeff_smul]
    have h_van : ∀ B, ¬ (B = A ∨ monomialLexLt B A) → booleanPolyCoeff P B = 0 :=
      fun B hB ↦ by_contra fun h0 ↦ hB (ih.2 B h0)
    have h_lt_ins : ∀ B, (B = A ∨ monomialLexLt B A) → monomialLexLt B (insert a A) := by
      rintro B (rfl | (hlt | ⟨hc, _⟩)) <;> dsimp only [monomialLexLt] <;>
        rw [card_insert_of_notMem ha] <;> exact Or.inl (by omega)
    have h_mul_van : ∀ B (u : Fin m), u ≤ a → ¬ (B = insert a A ∨ monomialLexLt B (insert a A)) →
        booleanPolyCoeff (fun x ↦ x u * P x) B = 0 := by
      intro B u hua hB; rw [booleanPolyCoeff_mul_x]; split_ifs with huB
      · have hB_not : ¬ (B = A ∨ monomialLexLt B A) := fun h ↦ hB (Or.inr (h_lt_ins B h))
        have hBer_not : ¬ (B.erase u = A ∨ monomialLexLt (B.erase u) A) := fun h ↦ hB <| by
          have hBc : (insert a A).card ≤ B.card :=
            by_contra fun hc ↦ hB (Or.inr (Or.inl (by omega)))
          rw [card_insert_of_notMem ha] at hBc; have hcard : B.card = A.card + 1 := by
            rcases h with h1 | (h1 | ⟨h1, _⟩) <;> [have := congr_arg Finset.card h1; skip; skip] <;>
              rw [card_erase_of_mem huB] at * <;> omega
          have hsum_ge : ∑ x ∈ insert a A, x.val ≤ ∑ x ∈ B, x.val := by_contra fun hs ↦
            hB (Or.inr (Or.inr ⟨by rw [card_insert_of_notMem ha, hcard], by omega⟩))
          rw [sum_insert ha, ← add_sum_erase B (fun x : Fin m ↦ x.val) huB] at hsum_ge
          have hua' : u.val ≤ a.val := hua; rcases h with h1 | (h1 | ⟨_, hs⟩)
          · have h_ua : u = a := by
              have : ∑ x ∈ B.erase u, x.val = ∑ x ∈ A, x.val := (by rw [h1])
              exact Fin.ext (by omega)
            subst h_ua; left; rw [← h1, insert_erase huB]
          · rw [card_erase_of_mem huB] at h1; omega
          · omega
        rw [h_van B hB_not, h_van (B.erase u) hBer_not, add_zero]
      · rfl
    constructor
    · rw [h_decomp, booleanPolyCoeff_mul_x]; have ha_ins : a ∈ insert a A := mem_insert_self a A
      have hP_ins : booleanPolyCoeff P (insert a A) = 0 := h_van (insert a A) fun h ↦ by
        rcases h_lt_ins (insert a A) h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      have h_rest : (∑ i ∈ Finset.Iio a, (aglLinearPartHom σ.1).val i a *
          booleanPolyCoeff (fun x ↦ x i * P x) (insert a A)) = 0 := sum_eq_zero fun i hi ↦ by
        rw [booleanPolyCoeff_mul_x]; split_ifs with hiB
        · have hi_lt : i < a := mem_Iio.mp hi
          have h_er : ¬ ((insert a A).erase i = A ∨ monomialLexLt ((insert a A).erase i) A) := by
            have h_sum := add_sum_erase (insert a A) (fun x : Fin m ↦ x.val) hiB
            rw [sum_insert ha] at h_sum; have hi' : i.val < a.val := hi_lt
            rintro (h1 | (h1 | ⟨_, hs⟩))
            · have := congr_arg (fun s : Finset (Fin m) ↦ ∑ x ∈ s, x.val) h1; omega
            · rw [card_erase_of_mem hiB, card_insert_of_notMem ha] at h1; omega
            · omega
          rw [hP_ins, h_van _ h_er, add_zero, mul_zero]
        · rw [mul_zero]
      have hPA : booleanPolyCoeff P A = 1 := ih.1; simp only [ha_ins, ↓reduceIte, erase_insert ha,
        hP_ins, hPA, zero_add, h_rest, mul_zero, add_zero]
    · intro B hB; by_contra h_not; apply hB; rw [h_decomp, h_mul_van B a le_rfl h_not,
        sum_eq_zero fun i hi ↦ by rw [h_mul_van B i (le_of_lt (mem_Iio.mp hi)) h_not, mul_zero],
        h_van B fun h ↦ h_not (Or.inr (h_lt_ins B h))]; ring
private def flipSubset {m : ℕ} (T : Finset (Fin m)) (x : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun u ↦ if u ∈ T then x u + 1 else x u
private def subsetDeriv {m : ℕ} (S : Finset (Fin m)) (P : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) : ZMod 2 := ∑ T ∈ S.powerset, P (flipSubset T x)
private lemma subsetDeriv_eq_zero_of_const {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty)
    {P : (Fin m → ZMod 2) → ZMod 2} {x : Fin m → ZMod 2}
    (hconst : ∀ T ∈ S.powerset, P (flipSubset T x) = P x) : subsetDeriv S P x = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (card_pos.mpr hS)) with ⟨d, hd⟩
  rw [subsetDeriv, sum_congr rfl hconst, sum_const, card_powerset, hd, pow_succ, nsmul_eq_mul]
  push_cast; rw [show (2 : ZMod 2) = 0 by decide, mul_zero, zero_mul]
private lemma sum_powerset_flip_prod_eq_one {m : ℕ} (S : Finset (Fin m)) (z : Fin m → ZMod 2) :
    ∑ T ∈ S.powerset, ∏ b ∈ S, (if b ∈ T then z b + 1 else z b) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    obtain ⟨hpow, h_inj, h_disj⟩ := powerset_insert_split S s hs
    rw [hpow, sum_union h_disj, sum_image h_inj]
    have h1 : (∑ T ∈ S.powerset, ∏ b ∈ insert s S, (if b ∈ T then z b + 1 else z b)) = z s := by
      have h_eq : ∀ T ∈ S.powerset, (∏ b ∈ insert s S, (if b ∈ T then z b + 1 else z b)) =
          z s * ∏ b ∈ S, (if b ∈ T then z b + 1 else z b) := fun T hT ↦ by
        rw [prod_insert hs, ite_eq_right_iff.mpr fun h ↦
          absurd h (fun h' ↦ hs (mem_powerset.mp hT h'))]
      rw [sum_congr rfl h_eq, ← mul_sum, ih, mul_one]
    have h2 : (∑ T ∈ S.powerset, ∏ b ∈ insert s S,
        (if b ∈ insert s T then z b + 1 else z b)) = z s + 1 := by
      have h_eq : ∀ T ∈ S.powerset, (∏ b ∈ insert s S, (if b ∈ insert s T then z b + 1 else z b)) =
          (z s + 1) * ∏ b ∈ S, (if b ∈ T then z b + 1 else z b) := fun T _ ↦ by
        rw [prod_insert hs, ite_eq_left_iff.mpr (fun h ↦ absurd (mem_insert_self s T) h)]
        congr 1; exact prod_congr rfl fun b hb ↦ by simp [show b ≠ s from fun h ↦ hs (h ▸ hb)]
      rw [sum_congr rfl h_eq, ← mul_sum, ih, mul_one]
    rw [h1, h2, ← add_assoc, zmod_two_add_self''', zero_add]
private lemma subsetDeriv_below_zero {m k : ℕ} {F : Fin k → Finset (Fin m)}
    (hord : ∀ i j : Fin k, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b) {s₀ : Fin k}
    {S : Finset (Fin m)} (hS_ne : S.Nonempty) (hS_sub : S ⊆ F s₀) {j : Fin k} (hj : j < s₀)
    (γ : localLtaGroup (F j)) (y : Fin m → ZMod 2) :
    subsetDeriv S (aglFuncRep (ZMod 2) m γ.1.1 (monomialEval (F j))) y = 0 := by
  refine subsetDeriv_eq_zero_of_const hS_ne fun T hT ↦ ?_; simp only [aglFuncRep_apply,
    monomialEval_apply]; refine prod_congr rfl fun b hb ↦ ?_
  rw [aglActVec_apply_of_mem_lowerTriangularAffineSubgroup γ.1.2]
  have hb_not : b ∉ T := fun hbT ↦
    lt_irrefl b (hord j s₀ hj b hb b (hS_sub (mem_powerset.mp hT hbT)))
  have hfb : flipSubset T y b = y b := by simp [flipSubset, hb_not]
  have hsum : (∑ u ∈ Finset.Iio b, (aglLinearPartHom γ.1.1).val u b * flipSubset T y u) =
      ∑ u ∈ Finset.Iio b, (aglLinearPartHom γ.1.1).val u b * y u := sum_congr rfl fun u hu ↦ by
    have hu_not : u ∉ T := fun huT ↦ lt_irrefl u (lt_trans (mem_Iio.mp hu)
      (hord j s₀ hj b hb u (hS_sub (mem_powerset.mp hT huT))))
    simp [flipSubset, hu_not]
  rw [hfb, hsum, ← aglActVec_apply_of_mem_lowerTriangularAffineSubgroup γ.1.2]
private lemma subsetDeriv_localLta_self {m : ℕ} {A : Finset (Fin m)} (γ : localLtaGroup A)
    {a : Fin m} (ha : a ∈ A) (y : Fin m → ZMod 2) : subsetDeriv (A.erase a)
      (aglFuncRep (ZMod 2) m γ.1.1 (monomialEval A)) y = aglActVec γ.1.1 y a := by
  let z : Fin m → ZMod 2 := fun b ↦ aglActVec γ.1.1 y b
  have hlin : ∀ (T : Finset (Fin m)), T ⊆ A → ∀ b, localLinForm γ.1 (flipSubset T y) b =
      localLinForm γ.1 y b := fun T hT b ↦ by
    simp only [localLinForm, add_left_inj]; exact sum_congr rfl fun v hv ↦
      if hB : (aglLinearPartHom γ.1.1).val v b = 0 then by simp [hB]
      else by have hvT : v ∉ T := fun hvT ↦
        ((mem_localLtaGroup.mp γ.2).1 v b (mem_Iio.mp hv) hB).2 (hT hvT); simp [flipSubset, hvT]
  rw [subsetDeriv, sum_congr rfl fun T hT ↦ show aglFuncRep (ZMod 2) m γ.1.1 (monomialEval A)
      (flipSubset T y) = z a * ∏ b ∈ A.erase a, (if b ∈ T then z b + 1 else z b) from by
    have hTA : T ⊆ A := (mem_powerset.mp hT).trans (erase_subset a A)
    have haT : a ∉ T := fun haT ↦ notMem_erase a A (mem_powerset.mp hT haT)
    simp only [aglFuncRep_apply, monomialEval_apply]; rw [← mul_prod_erase _ _ ha]; congr 1
    · rw [aglActVec_eq_add_localLinForm, hlin T hTA a]
      simp [flipSubset, haT, z, aglActVec_eq_add_localLinForm]
    · refine prod_congr rfl fun b _ ↦ ?_; rw [aglActVec_eq_add_localLinForm, hlin T hTA b]
      by_cases hbT : b ∈ T <;> simp [flipSubset, hbT, z, aglActVec_eq_add_localLinForm]
      ring,
    ← mul_sum, sum_powerset_flip_prod_eq_one, mul_one]
private lemma blockOrdered_sum_lt {m r : ℕ} (hr : 1 ≤ r) {A B : Finset (Fin m)} (hA : A.card = r)
    (hB : B.card = r) (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b) : ∑ a ∈ A, a.val < ∑ b ∈ B, b.val := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hA ▸ hr)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (hB ▸ hr)
  rcases Finset.exists_max_image A id ⟨a₀, ha₀⟩ with ⟨aM, haM, ha_le⟩
  rcases Finset.exists_min_image B id ⟨b₀, hb₀⟩ with ⟨bm, hbm, hb_ge⟩
  have hab : aM.val < bm.val := hlt aM haM bm hbm; have hA_le : ∑ a ∈ A, a.val ≤ r * aM.val :=
    (sum_le_sum fun a ha ↦ (ha_le a ha : a.val ≤ aM.val)).trans (by rw [sum_const, hA, smul_eq_mul])
  have hB_ge : r * bm.val ≤ ∑ b ∈ B, b.val := (by rw [sum_const, hB, smul_eq_mul] :
    r * bm.val = ∑ _b ∈ B, bm.val).le.trans (sum_le_sum fun b hb ↦ (hb_ge b hb : bm.val ≤ b.val))
  nlinarith
private lemma blockOrdered_maxBlock_eq {m k r : ℕ} (hr : 1 ≤ r) {s₀ : Fin k}
    {Fa Fb : Fin k → Finset (Fin m)} (hFa_deg : ∀ i, (Fa i).card = r)
    (hFb_deg : ∀ i, (Fb i).card = r) (hFa_ord : ∀ i j, i < j → ∀ a ∈ Fa i, ∀ b ∈ Fa j, a < b)
    (hFb_ord : ∀ i j, i < j → ∀ a ∈ Fb i, ∀ b ∈ Fb j, a < b)
    (γa : ∀ i, localLtaGroup (Fa i)) (γb : ∀ i, localLtaGroup (Fb i))
    (h_eq : (∑ j ∈ Finset.univ.filter (· ≤ s₀),
          aglFuncRep (ZMod 2) m (γa j).1.1 (monomialEval (Fa j))) =
        ∑ j ∈ Finset.univ.filter (· ≤ s₀),
          aglFuncRep (ZMod 2) m (γb j).1.1 (monomialEval (Fb j))) : Fa s₀ = Fb s₀ := by
  let L := Finset.univ.filter (· ≤ s₀); by_contra hne
  have h_abs : ∀ {F₁ F₂ : Fin k → Finset (Fin m)} (h1d : ∀ i, (F₁ i).card = r)
      (h2d : ∀ i, (F₂ i).card = r) (h1o : ∀ i j, i < j → ∀ a ∈ F₁ i, ∀ b ∈ F₁ j, a < b)
      (h2o : ∀ i j, i < j → ∀ a ∈ F₂ i, ∀ b ∈ F₂ j, a < b) (γ₁ : ∀ i, localLtaGroup (F₁ i))
      (γ₂ : ∀ i, localLtaGroup (F₂ i)),
      (∑ j ∈ L, aglFuncRep (ZMod 2) m (γ₁ j).1.1 (monomialEval (F₁ j))) =
        ∑ j ∈ L, aglFuncRep (ZMod 2) m (γ₂ j).1.1 (monomialEval (F₂ j)) →
      F₁ s₀ ≠ F₂ s₀ → ∑ a ∈ F₁ s₀, a.val ≤ ∑ b ∈ F₂ s₀, b.val → False := by
    intro F₁ F₂ h1d h2d h1o h2o γ₁ γ₂ h_eq' hne' hsum'
    have h_coeff := congr_arg (fun P ↦ booleanPolyCoeff P (F₂ s₀)) h_eq'
    have h_zero : ∀ {F : Fin k → Finset (Fin m)} (hFd : ∀ i, (F i).card = r)
        (hFo : ∀ i j, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b) (γ : ∀ i, localLtaGroup (F i))
        {j}, j < s₀ → ∑ a ∈ F s₀, a.val ≤ ∑ b ∈ F₂ s₀, b.val →
        booleanPolyCoeff (aglFuncRep (ZMod 2) m (γ j).1.1 (monomialEval (F j))) (F₂ s₀) = 0 := by
      intro F hFd hFo γ j hj_lt hle_s; by_contra h0; have h_lt := blockOrdered_sum_lt hr (hFd j)
        (hFd s₀) (hFo j s₀ hj_lt); rcases (booleanPolyCoeff_lta_monomialEval (γ j).1 (F j)).2
        (F₂ s₀) h0 with h_eq_f | (h_card | ⟨_, _⟩)
      · have : ∑ b ∈ F₂ s₀, b.val = ∑ a ∈ F j, a.val := (by rw [h_eq_f])
        omega
      · rw [h2d s₀, hFd j] at h_card; exact lt_irrefl r h_card
      · omega
    have h_lhs : booleanPolyCoeff
        (∑ j ∈ L, aglFuncRep (ZMod 2) m (γ₁ j).1.1 (monomialEval (F₁ j))) (F₂ s₀) = 0 := by
      rw [booleanPolyCoeff_sum]; refine sum_eq_zero fun j hj ↦ ?_
      rcases eq_or_lt_of_le (mem_filter.mp hj).2 with hjs | hj_lt
      · rw [hjs]; by_contra h0; rcases (booleanPolyCoeff_lta_monomialEval (γ₁ s₀).1 (F₁ s₀)).2
          (F₂ s₀) h0 with h_eq_f | (h_card | ⟨_, _⟩)
        · exact hne' h_eq_f.symm
        · rw [h2d s₀, h1d s₀] at h_card; exact lt_irrefl r h_card
        · omega
      · exact h_zero h1d h1o γ₁ hj_lt hsum'
    have h_rhs : booleanPolyCoeff
        (∑ j ∈ L, aglFuncRep (ZMod 2) m (γ₂ j).1.1 (monomialEval (F₂ j))) (F₂ s₀) = 1 := by
      have hs₀L : s₀ ∈ L := mem_filter.mpr ⟨mem_univ s₀, le_rfl⟩; rw [booleanPolyCoeff_sum,
        ← add_sum_erase _ _ hs₀L, (booleanPolyCoeff_lta_monomialEval (γ₂ s₀).1 (F₂ s₀)).1]
      have h_rest : (∑ j ∈ L.erase s₀, booleanPolyCoeff (aglFuncRep (ZMod 2) m (γ₂ j).1.1
          (monomialEval (F₂ j))) (F₂ s₀)) = 0 := sum_eq_zero fun j hj ↦ h_zero h2d h2o γ₂
        (lt_of_le_of_ne (mem_filter.mp (mem_of_mem_erase hj)).2 (mem_erase.mp hj).1) le_rfl
      rw [h_rest, add_zero]
    rw [h_lhs, h_rhs] at h_coeff; exact absurd h_coeff (by decide)
  rcases le_total (∑ a ∈ Fa s₀, a.val) (∑ b ∈ Fb s₀, b.val) with hsum | hsum
  · exact h_abs hFa_deg hFb_deg hFa_ord hFb_ord γa γb h_eq hne hsum
  · exact h_abs hFb_deg hFa_deg hFb_ord hFa_ord γb γa h_eq.symm (Ne.symm hne) hsum
private lemma aglFuncRep_congr_sigma {m : ℕ} {A B : Finset (Fin m)} (hAB : A = B)
    (σ : localLtaGroup A) (τ : localLtaGroup B) (hστ : σ.1 = τ.1) :
    aglFuncRep (ZMod 2) m σ.1.1 (monomialEval A) =
      aglFuncRep (ZMod 2) m τ.1.1 (monomialEval B) := by subst hAB; rw [hστ]
private lemma blockOrdered_step {m k r : ℕ} (hr : 2 ≤ r) {F₁ F₂ : Fin k → Finset (Fin m)}
    (hdeg₁ : ∀ i, (F₁ i).card = r) (hdeg₂ : ∀ i, (F₂ i).card = r)
    (hord₁ : ∀ i j, i < j → ∀ a ∈ F₁ i, ∀ b ∈ F₁ j, a < b)
    (hord₂ : ∀ i j, i < j → ∀ a ∈ F₂ i, ∀ b ∈ F₂ j, a < b)
    (γ₁ : ∀ i, localLtaGroup (F₁ i)) (γ₂ : ∀ i, localLtaGroup (F₂ i))
    (h_eq : tupleLocalLtaEval F₁ γ₁ = tupleLocalLtaEval F₂ γ₂)
    (s₀ : Fin k) (h_above : ∀ j, s₀ < j → F₁ j = F₂ j ∧ (γ₁ j).1 = (γ₂ j).1) :
    F₁ s₀ = F₂ s₀ ∧ (γ₁ s₀).1 = (γ₂ s₀).1 := by
  let L := Finset.univ.filter (· ≤ s₀); have h_eq_L : (∑ j ∈ L, aglFuncRep (ZMod 2) m (γ₁ j).1.1
      (monomialEval (F₁ j))) = ∑ j ∈ L, aglFuncRep (ZMod 2) m (γ₂ j).1.1 (monomialEval (F₂ j)) := by
    have h_split : ∀ (F : Fin k → Finset (Fin m)) (γ : ∀ i, localLtaGroup (F i)),
        tupleLocalLtaEval F γ = (∑ j ∈ L, aglFuncRep (ZMod 2) m (γ j).1.1 (monomialEval (F j))) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ s₀),
            aglFuncRep (ZMod 2) m (γ j).1.1 (monomialEval (F j)) := fun F γ ↦ by
      ext x; simp only [tupleLocalLtaEval_apply, Pi.add_apply, Finset.sum_apply]
      rw [← sum_filter_add_sum_filter_not Finset.univ (· ≤ s₀)]
    have h_tail : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ s₀),
          aglFuncRep (ZMod 2) m (γ₁ j).1.1 (monomialEval (F₁ j))) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ s₀),
          aglFuncRep (ZMod 2) m (γ₂ j).1.1 (monomialEval (F₂ j)) := sum_congr rfl fun j hj ↦ by
      obtain ⟨hFj, hγj⟩ := h_above j (lt_of_not_ge (mem_filter.mp hj).2)
      exact aglFuncRep_congr_sigma hFj (γ₁ j) (γ₂ j) hγj
    rw [h_split F₁ γ₁, h_split F₂ γ₂, h_tail] at h_eq; exact add_right_cancel h_eq
  have hF_eq : F₁ s₀ = F₂ s₀ :=
    blockOrdered_maxBlock_eq (by omega) hdeg₁ hdeg₂ hord₁ hord₂ γ₁ γ₂ h_eq_L
  refine ⟨hF_eq, localLtaGroup_act_injOn (F₁ s₀) (γ₁ s₀).2 (by rw [hF_eq]; exact (γ₂ s₀).2) ?_⟩
  ext y; simp only [aglFuncRep_apply, monomialEval_apply]; refine prod_congr rfl fun a ha ↦ ?_
  let S := (F₁ s₀).erase a; have hs₀L : s₀ ∈ L := mem_filter.mpr ⟨mem_univ s₀, le_rfl⟩
  have hS_ne : S.Nonempty := by rw [← card_pos, card_erase_of_mem ha, hdeg₁ s₀]; omega
  have h_split : ∀ (F : Fin k → Finset (Fin m)) (γ : ∀ j, localLtaGroup (F j)), subsetDeriv S
      (∑ j ∈ L, aglFuncRep (ZMod 2) m (γ j).1.1 (monomialEval (F j))) y = subsetDeriv S
      (aglFuncRep (ZMod 2) m (γ s₀).1.1 (monomialEval (F s₀))) y + ∑ j ∈ L.erase s₀,
      subsetDeriv S (aglFuncRep (ZMod 2) m (γ j).1.1 (monomialEval (F j))) y := fun F γ ↦ by
    have h_sum : (∑ j ∈ L, aglFuncRep (ZMod 2) m (γ j).1.1 (monomialEval (F j))) = aglFuncRep
        (ZMod 2) m (γ s₀).1.1 (monomialEval (F s₀)) + ∑ j ∈ L.erase s₀, aglFuncRep (ZMod 2) m
        (γ j).1.1 (monomialEval (F j)) := by
      ext z; simp only [Pi.add_apply, Finset.sum_apply]; rw [← add_sum_erase _ _ hs₀L]
    rw [h_sum, show ∀ P Q : (Fin m → ZMod 2) → ZMod 2, subsetDeriv S (P + Q) y = subsetDeriv S P y
      + subsetDeriv S Q y from fun _ _ ↦ by simp [subsetDeriv, sum_add_distrib]]
    congr 1; simp only [subsetDeriv, Finset.sum_apply]; rw [Finset.sum_comm]
  have hz : ∀ (F : Fin k → Finset (Fin m)) (hord : ∀ i j, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b)
      (hsub : S ⊆ F s₀) (γ : ∀ j, localLtaGroup (F j)), (∑ j ∈ L.erase s₀, subsetDeriv S
        (aglFuncRep (ZMod 2) m (γ j).1.1 (monomialEval (F j))) y) = 0 := fun F hord hsub γ ↦
    sum_eq_zero fun j hj ↦ subsetDeriv_below_zero hord hS_ne hsub
      (lt_of_le_of_ne (mem_filter.mp (mem_of_mem_erase hj)).2 (mem_erase.mp hj).1) (γ j) y
  have h_tot := congr_arg (fun P ↦ subsetDeriv S P y) h_eq_L; rwa [h_split F₁ γ₁, h_split F₂ γ₂,
    hz F₁ hord₁ (erase_subset _ _) γ₁, hz F₂ hord₂ (hF_eq ▸ erase_subset _ _) γ₂, add_zero,
    add_zero, subsetDeriv_localLta_self (γ₁ s₀) ha y, (by dsimp [S]; rw [hF_eq] : S =
      (F₂ s₀).erase a), subsetDeriv_localLta_self (γ₂ s₀) (hF_eq ▸ ha) y] at h_tot
private lemma tupleLocalLtaEval_eq_imp_of_blockOrdered {m k r : ℕ} (hr : 2 ≤ r)
    {F₁ F₂ : Fin k → Finset (Fin m)} (hdeg₁ : ∀ i, (F₁ i).card = r) (hdeg₂ : ∀ i, (F₂ i).card = r)
    (hord₁ : ∀ i j, i < j → ∀ a ∈ F₁ i, ∀ b ∈ F₁ j, a < b)
    (hord₂ : ∀ i j, i < j → ∀ a ∈ F₂ i, ∀ b ∈ F₂ j, a < b)
    (γ₁ : ∀ i, localLtaGroup (F₁ i)) (γ₂ : ∀ i, localLtaGroup (F₂ i))
    (h_eq : tupleLocalLtaEval F₁ γ₁ = tupleLocalLtaEval F₂ γ₂) :
    ∀ i : Fin k, F₁ i = F₂ i ∧ (γ₁ i).1 = (γ₂ i).1 := by
  rcases k with _ | k'; exacts [fun i ↦ Fin.elim0 i, fun i ↦ (by
    intro s; induction s using Fin.reverseInduction with
    | last => intro i hle; obtain rfl := le_antisymm (Fin.le_last i) hle
              exact blockOrdered_step hr hdeg₁ hdeg₂ hord₁ hord₂ γ₁ γ₂ h_eq (Fin.last k')
                fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j))
    | cast s ih => intro i hle; rcases eq_or_lt_of_le hle with rfl | hlt
                   · exact blockOrdered_step hr hdeg₁ hdeg₂ hord₁ hord₂ γ₁ γ₂ h_eq s.castSucc ih
                   · exact ih i hlt :
      ∀ (s i : Fin (k' + 1)), s ≤ i → F₁ i = F₂ i ∧ (γ₁ i).1 = (γ₂ i).1)
    ⟨0, Nat.zero_lt_succ k'⟩ i (Nat.zero_le _)]
/-- On block-separated tuples of degree $r \ge 2$, `tupleLocalLtaEval F` is injective. -/
theorem tupleLocalLtaEval_injective_of_blockOrdered {m k r : ℕ} (hr : 2 ≤ r)
    {F : Fin k → Finset (Fin m)} (hdeg : ∀ i : Fin k, (F i).card = r)
    (hord : ∀ i j : Fin k, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b) :
    Function.Injective (tupleLocalLtaEval F) := fun γ₁ γ₂ h_eq ↦ funext fun i ↦
  Subtype.ext (tupleLocalLtaEval_eq_imp_of_blockOrdered hr hdeg hdeg hord hord γ₁ γ₂ h_eq i).2
/-- Exact local LTA orbit cardinality on block-separated tuples ($r \ge 2$). -/
theorem card_tupleLocalLtaOrbit_of_blockOrdered {m k r : ℕ} (hr : 2 ≤ r)
    {I : Finset (Finset (Fin m))} {F : Fin k → Finset (Fin m)}
    (hF : F ∈ disjointKTuples I k r) (hord : ∀ i j : Fin k, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b) :
    (tupleLocalLtaOrbit F).card = 2 ^ (k * r + ∑ i : Fin k, monomialFreedom (F i)) := by
  have hdeg := fun i ↦ ((mem_disjointKTuples.mp hF).1 i).2; rw [tupleLocalLtaOrbit_def,
    card_image_of_injective _ (tupleLocalLtaEval_injective_of_blockOrdered hr hdeg hord),
    card_univ, card_pi_localLtaGroup hdeg]
/-- Distinct block-separated tuples of degree $r \ge 2$ have pairwise disjoint local LTA orbits. -/
theorem disjoint_tupleLocalLtaOrbit_of_blockOrdered {m k r : ℕ} (hr : 2 ≤ r)
    {I : Finset (Finset (Fin m))} {F₁ F₂ : Fin k → Finset (Fin m)}
    (hF₁ : F₁ ∈ blockSeparatedKTuples I k r) (hF₂ : F₂ ∈ blockSeparatedKTuples I k r)
    (hne : F₁ ≠ F₂) : Disjoint (tupleLocalLtaOrbit F₁) (tupleLocalLtaOrbit F₂) := by
  rw [disjoint_left]; intro P hP₁ hP₂; rcases mem_tupleLocalLtaOrbit.mp hP₁ with ⟨γ₁, rfl⟩
  rcases mem_tupleLocalLtaOrbit.mp hP₂ with ⟨γ₂, h_eq⟩; rcases mem_blockSeparatedKTuples.mp hF₁ with
    ⟨hD₁, hord₁⟩; rcases mem_blockSeparatedKTuples.mp hF₂ with ⟨hD₂, hord₂⟩
  exact hne (funext fun i ↦ (tupleLocalLtaEval_eq_imp_of_blockOrdered hr
    (fun i ↦ ((mem_disjointKTuples.mp hD₁).1 i).2)
    (fun i ↦ ((mem_disjointKTuples.mp hD₂).1 i).2) hord₁ hord₂ γ₁ γ₂ h_eq.symm i).1)
/-- Sharp repaired enumeration for Proposition 2 on block-separated tuples ($2 \le r$). -/
theorem card_biUnion_tupleLocalLtaOrbit_blockSeparated {m k r : ℕ} (hr : 2 ≤ r)
    (I : Finset (Finset (Fin m))) :
    ((blockSeparatedKTuples I k r).biUnion tupleLocalLtaOrbit).card = ∑ F ∈
      blockSeparatedKTuples I k r, 2 ^ (k * r + ∑ i : Fin k, monomialFreedom (F i)) := by
  rw [card_biUnion fun F₁ hF₁ F₂ hF₂ hne ↦ disjoint_tupleLocalLtaOrbit_of_blockOrdered hr hF₁ hF₂
    hne]; exact sum_congr rfl fun F hF ↦ card_tupleLocalLtaOrbit_of_blockOrdered hr
    (mem_blockSeparatedKTuples.mp hF).1 (mem_blockSeparatedKTuples.mp hF).2
end DisjointKSumEnumeration
end Papers.arxiv_2601_10362
