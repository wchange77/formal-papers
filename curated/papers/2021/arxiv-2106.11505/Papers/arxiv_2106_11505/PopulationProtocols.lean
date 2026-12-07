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
public import Papers.arxiv_2106_11505.Defs
public import Papers.arxiv_2106_11505.PopulationProtocolsBool
public import Papers.arxiv_2106_11505.PopulationProtocolsThreshold

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Population Protocols Compute All Semilinear Predicates (Theorem 1, Reverse Direction)

This module proves the reverse direction (`⇐`) of Theorem 1 (`main.tex:574–577`, citing
Angluin–Aspnes–Eisenstat 2006/2007): every semilinear predicate `S : Set (Α → ℕ)` is stably
computable by a population protocol.

## Main results

- `isProperLinearSet_imp_computableByPopulationProtocol`: every proper linear set in `Α → ℕ` is a
  finite intersection of linear threshold and linear modulo predicates, hence stably computable by
  a population protocol.
- `isSemilinearSet_imp_computableByPopulationProtocol`: every semilinear set in `Α → ℕ` is stably
  computable by a population protocol (via `IsSemilinearSet.isProperSemilinearSet`).
- `computableByPopulationProtocol_geTwo` and `computableByPopulationProtocol_even`: concrete
  semilinear predicates used as separating witnesses against literal Definition 1–3 memory systems
  in `MemorySystemPower.lean`.
-/

public section

namespace Papers.arxiv_2106_11505

open scoped Pointwise

section PopulationProtocolConstructions

variable {Α : Type*} [Fintype Α] [DecidableEq Α]

/-! ### Proper linear sets and Theorem 1 (`⇐`): Semilinear → Population Protocol -/

/-- Canonical embedding `(Α → ℕ) →+ (Α → ℚ)`. -/
private def toRatVecHom : (Α → ℕ) →+ (Α → ℚ) :=
  (Nat.castAddMonoidHom ℚ).compLeft Α

omit [Fintype Α] [DecidableEq Α] in
private theorem toRatVecHom_inj (x y : Α → ℕ) : toRatVecHom x = toRatVecHom y ↔ x = y := by
  refine ⟨fun h ↦ ?_, congrArg toRatVecHom⟩
  funext a
  simpa [toRatVecHom] using congrFun h a

omit [Fintype Α] [DecidableEq Α] in
private theorem linearIndepOn_toRatVecHom {t : Set (Α → ℕ)} (ht : LinearIndepOn ℕ id t) :
    LinearIndepOn ℚ toRatVecHom t := by
  classical
  rw [linearIndepOn_iff'']
  intro s f hs hf heq i hi
  rw [linearIndepOn_iff_linearIndepOn_finset] at ht
  specialize ht s hs
  rw [linearIndepOn_finset_iffₛ] at ht
  let Dq : ℕ := ∏ j ∈ s, (f j).den
  have hDq_pos : 0 < Dq := Finset.prod_pos fun j _ ↦ (f j).pos
  have hDq_ne : (Dq : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDq_pos.ne'
  let g : (Α → ℕ) → ℤ := fun j ↦ (f j).num * ((Dq / (f j).den : ℕ) : ℤ)
  have hg_eq : ∀ j ∈ s, (g j : ℚ) = (Dq : ℚ) * f j := by
    intro j hj
    have hdvd : (f j).den ∣ Dq := Finset.dvd_prod_of_mem (fun x ↦ (f x).den) hj
    have hmul : ((Dq / (f j).den : ℕ) : ℚ) * ((f j).den : ℚ) = (Dq : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((f j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f j).pos.ne'
    calc (g j : ℚ) = ((f j).num : ℚ) * ((Dq / (f j).den : ℕ) : ℚ) := by
            simp only [g, Int.cast_mul, Int.cast_natCast]
      _ = ((Dq / (f j).den : ℕ) : ℚ) * ((f j).den : ℚ) * (((f j).num : ℚ) / ((f j).den : ℚ)) := by
          field_simp [hden_ne]
      _ = (Dq : ℚ) * f j := by rw [hmul, Rat.num_div_den]
  have hsum_int : ∑ j ∈ s, (g j : ℚ) • toRatVecHom j = 0 := by
    have hmul : (Dq : ℚ) • (∑ j ∈ s, f j • toRatVecHom j) = 0 := by rw [heq, smul_zero]
    rw [Finset.smul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hg_eq j hj, mul_smul]
  specialize ht (Int.toNat ∘ g) (Int.toNat ∘ (-·) ∘ g) ?_ i hi
  · rw [← toRatVecHom_inj, map_sum, map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hsum_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_nsmul, Function.comp_apply, id_eq, ← Nat.cast_smul_eq_nsmul ℚ]
    rw [← sub_smul]
    congr 1
    have hsplit : ((g j).toNat : ℤ) - ((-g j).toNat : ℤ) = g j := by omega
    exact_mod_cast hsplit
  · have hgi0 : g i = 0 := by
      have h1 : (g i).toNat = (-g i).toNat := by simpa using ht
      omega
    have h0 : (Dq : ℚ) * f i = 0 := by rw [← hg_eq i hi, hgi0, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hDq_ne

/-- Every proper linear set in `Α → ℕ` is a finite intersection of linear threshold and linear
modulo predicates, hence stably computable by a population protocol. -/
theorem isProperLinearSet_imp_computableByPopulationProtocol {s : Set (Α → ℕ)}
    (hs : IsProperLinearSet s) : ComputableByPopulationProtocol s := by
  classical
  rcases hs with ⟨base, periods, hfin_p, hindep_p, rfl⟩
  let hli := linearIndepOn_toRatVecHom hindep_p
  let basisSet : Set (Α → ℕ) :=
    hli.extend (Set.subset_union_left (s := periods) (t := Set.range (Pi.basisFun ℕ Α)))
  have hp_sub : periods ⊆ basisSet := hli.subset_extend _
  have hb_sub : basisSet ⊆ periods ∪ Set.range (Pi.basisFun ℕ Α) := hli.extend_subset _
  have hfin_b : basisSet.Finite := (hfin_p.union (Set.finite_range _)).subset hb_sub
  have : Fintype basisSet := hfin_b.fintype
  have hli_b : LinearIndepOn ℚ toRatVecHom basisSet := hli.linearIndepOn_extend _
  have hspan_b : Submodule.span ℚ (toRatVecHom '' basisSet) = ⊤ := by
    rw [show basisSet = hli.extend _ from rfl, hli.span_image_extend_eq_span_image, ← top_le_iff]
    apply (Submodule.span_mono (Set.image_mono Set.subset_union_right)).trans'
    rw [top_le_iff]
    convert (Pi.basisFun ℚ Α).span_eq
    ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    congr!
    funext a
    simp [toRatVecHom, Pi.basisFun_apply, Pi.single_apply]
  let B : Module.Basis basisSet ℚ (Α → ℚ) :=
    Module.Basis.mk hli_b (Set.image_eq_range _ _ ▸ top_le_iff.2 hspan_b)
  have hB_apply : ∀ i : basisSet, B i = toRatVecHom i.1 := fun i ↦ Module.Basis.mk_apply _ _ i
  -- Characterize `x ∈ base +ᵥ closure periods` via `B`-coordinates of `x - base`.
  have hmem_iff : ∀ x : Α → ℕ,
      x ∈ base +ᵥ (AddSubmonoid.closure periods : Set (Α → ℕ)) ↔
        ∀ i : basisSet,
          if i.1 ∈ periods then
            ∃ k : ℕ, B.repr (toRatVecHom x - toRatVecHom base) i = (k : ℚ)
          else
            B.repr (toRatVecHom x - toRatVecHom base) i = 0 := by
    intro x
    simp only [Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      rw [map_add, add_sub_cancel_left]
      have hy' : y ∈ AddSubmonoid.closure (hfin_p.toFinset : Set (Α → ℕ)) := by simpa using hy
      rw [AddSubmonoid.mem_closure_finset] at hy'
      rcases hy' with ⟨f, -, rfl⟩
      have hrepr : toRatVecHom (∑ z ∈ hfin_p.toFinset, f z • z) =
          ∑ z ∈ hfin_p.toFinset, (f z : ℚ) • toRatVecHom z := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun z _ ↦ by rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      have hfs_sum : ∀ (s : Finset (Α → ℕ)) (F : (Α → ℕ) → basisSet →₀ ℚ),
          (∑ z ∈ s, F z) i = ∑ z ∈ s, F z i := by
        intro s F
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha]
      rw [hrepr, map_sum, hfs_sum hfin_p.toFinset]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hterm : ∀ z ∈ hfin_p.toFinset,
          (f z : ℚ) * B.repr (toRatVecHom z) i = if z = i.1 then (f z : ℚ) else 0 := by
        intro z hz
        have hz_b : z ∈ basisSet := hp_sub (hfin_p.mem_toFinset.mp hz)
        have : B.repr (toRatVecHom z) i = B.repr (B ⟨z, hz_b⟩) i := by rw [hB_apply]
        rw [this, B.repr_self, Finsupp.single_apply]
        by_cases hzi : z = i.1
        · simp [hzi]
        · have hne : (⟨z, hz_b⟩ : basisSet) ≠ i := fun h ↦ hzi (congrArg Subtype.val h)
          simp [hne, hzi]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hip
      · refine ⟨f i.1, ?_⟩
        rw [Finset.sum_ite_eq']
        simp [hfin_p.mem_toFinset.mpr hip]
      · exact Finset.sum_eq_zero fun z hz ↦
          ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hfin_p.mem_toFinset.mp hz) hip
    · intro hcoord
      have hnonneg : ∀ i : basisSet, ∃ k : ℕ,
          (i.1 ∉ periods → k = 0) ∧ B.repr (toRatVecHom x - toRatVecHom base) i = (k : ℚ) := by
        intro i
        have hi := hcoord i
        split_ifs at hi with hip
        · obtain ⟨k, hk⟩ := hi
          exact ⟨k, fun h ↦ absurd hip h, hk⟩
        · exact ⟨0, fun _ ↦ rfl, by simpa using hi⟩
      choose k hk0 hk using hnonneg
      let y : Α → ℕ := ∑ i : basisSet, k i • i.1
      refine ⟨y, ?_, ?_⟩
      · refine AddSubmonoid.sum_mem _ fun i _ ↦ ?_
        by_cases hip : i.1 ∈ periods
        · exact (AddSubmonoid.closure periods).nsmul_mem (AddSubmonoid.subset_closure hip) _
        · simp [hk0 i hip]
      · rw [← toRatVecHom_inj, map_add, add_comm, ← eq_sub_iff_add_eq]
        rw [← B.sum_repr (toRatVecHom x - toRatVecHom base)]
        simp only [y, map_sum, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hk i, hB_apply]
  -- For each `i : basisSet`, rewrite the coordinate condition as threshold & modulo predicates!
  have hcoord_comp : ∀ i : basisSet,
      ComputableByPopulationProtocol
        { x : Α → ℕ | if i.1 ∈ periods then
            ∃ k : ℕ, B.repr (toRatVecHom x - toRatVecHom base) i = (k : ℚ)
          else
            B.repr (toRatVecHom x - toRatVecHom base) i = 0 } := by
    intro i
    -- Express `B.repr (toRatVecHom x - toRatVecHom base) i = ∑ a, q_a * x_a - q_0`.
    let q : Α → ℚ := fun a ↦ B.repr (Pi.single a 1) i
    let q₀ : ℚ := B.repr (toRatVecHom base) i
    have hlin : ∀ x : Α → ℕ,
        B.repr (toRatVecHom x - toRatVecHom base) i = (∑ a : Α, q a * (x a : ℚ)) - q₀ := by
      intro x
      rw [map_sub, Finsupp.sub_apply]
      congr 1
      have hx_sum : toRatVecHom x = ∑ a : Α, (x a : ℚ) • Pi.single a (1 : ℚ) := by
        funext a
        simp [toRatVecHom, Finset.sum_apply, Pi.single_apply]
      have hfs_sum : ∀ (s : Finset Α) (F : Α → basisSet →₀ ℚ),
          (∑ a ∈ s, F a) i = ∑ a ∈ s, F a i := by
        intro s F
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      rw [hx_sum, map_sum, hfs_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    -- Clear denominators using `D = q₀.den * ∏ a, (q a).den > 0`.
    let D : ℕ := q₀.den * ∏ a : Α, (q a).den
    have hD_pos : 0 < D :=
      Nat.mul_pos q₀.den_pos (Finset.prod_pos fun a _ ↦ (q a).den_pos)
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hD_pos_q : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
    let α : Α → ℤ := fun a ↦ (q a).num * ((D / (q a).den : ℕ) : ℤ)
    let c₀ : ℤ := q₀.num * ((D / q₀.den : ℕ) : ℤ)
    have hα_q : ∀ a : Α, (α a : ℚ) = (D : ℚ) * q a := by
      intro a
      have hdvd : (q a).den ∣ D := dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun b : Α ↦ (q b).den) (Finset.mem_univ a)) _
      have hmul : ((D / (q a).den : ℕ) : ℚ) * ((q a).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((q a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q a).den_pos.ne'
      calc (α a : ℚ) = ((q a).num : ℚ) * ((D / (q a).den : ℕ) : ℚ) := by
              simp only [α, Int.cast_mul, Int.cast_natCast]
        _ = ((D / (q a).den : ℕ) : ℚ) * ((q a).den : ℚ) *
              (((q a).num : ℚ) / ((q a).den : ℚ)) := by field_simp [hden_ne]
        _ = (D : ℚ) * q a := by rw [hmul, Rat.num_div_den]
    have hc₀_q : (c₀ : ℚ) = (D : ℚ) * q₀ := by
      have hdvd : q₀.den ∣ D := dvd_mul_right _ _
      have hmul : ((D / q₀.den : ℕ) : ℚ) * (q₀.den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : (q₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₀.den_pos.ne'
      calc (c₀ : ℚ) = (q₀.num : ℚ) * ((D / q₀.den : ℕ) : ℚ) := by
              simp only [c₀, Int.cast_mul, Int.cast_natCast]
        _ = ((D / q₀.den : ℕ) : ℚ) * (q₀.den : ℚ) * ((q₀.num : ℚ) / (q₀.den : ℚ)) := by
            field_simp [hden_ne]
        _ = (D : ℚ) * q₀ := by rw [hmul, Rat.num_div_den]
    have hscaled : ∀ x : Α → ℕ,
        (D : ℚ) * B.repr (toRatVecHom x - toRatVecHom base) i =
          ((∑ a : Α, α a * (x a : ℤ)) - c₀ : ℤ) := by
      intro x
      rw [hlin x, mul_sub, Finset.mul_sum, ← hc₀_q]
      simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hα_q a, mul_assoc]
    split_ifs with hip
    · -- `∃ k : ℕ, coord = k` ↔ `c₀ ≤ ∑ α x` ∧ `(∑ α x) % D = c₀ % D`!
      have hset : { x : Α → ℕ | ∃ k : ℕ, B.repr (toRatVecHom x - toRatVecHom base) i = (k : ℚ) } =
          { x : Α → ℕ | c₀ ≤ ∑ a : Α, α a * (x a : ℤ) } ∩
          { x : Α → ℕ | (∑ a : Α, α a * (x a : ℤ)) % (D : ℤ) = c₀ % (D : ℤ) } := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨k, hk⟩
          have hs := hscaled x
          rw [hk] at hs
          have hint : (D : ℤ) * (k : ℤ) = (∑ a : Α, α a * (x a : ℤ)) - c₀ := by
            exact_mod_cast hs
          refine ⟨by nlinarith, ?_⟩
          have heq : ∑ a : Α, α a * (x a : ℤ) = c₀ + (D : ℤ) * (k : ℤ) := by linarith
          rw [heq, Int.add_mul_emod_self_left]
        · rintro ⟨hle, hmod⟩
          have hdvd : (D : ℤ) ∣ (∑ a : Α, α a * (x a : ℤ)) - c₀ :=
            Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
          rcases hdvd with ⟨k, hk⟩
          have hk0 : 0 ≤ k := by nlinarith
          refine ⟨k.toNat, ?_⟩
          have hs := hscaled x
          rw [hk, show (k : ℤ) = (k.toNat : ℤ) from (Int.toNat_of_nonneg hk0).symm] at hs
          have hqeq : (D : ℚ) * B.repr (toRatVecHom x - toRatVecHom base) i =
              (D : ℚ) * (k.toNat : ℚ) := by
            rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hs
            exact hs
          exact mul_left_cancel₀ hD_ne hqeq
      rw [hset]
      exact computableByPopulationProtocol_inter
        (computableByPopulationProtocol_threshold α c₀)
        (computableByPopulationProtocol_mod hD_pos α c₀)
    · -- `coord = 0` ↔ `c₀ ≤ ∑ α x` ∧ `-c₀ ≤ ∑ (-α) x`!
      have hset : { x : Α → ℕ | B.repr (toRatVecHom x - toRatVecHom base) i = 0 } =
          { x : Α → ℕ | c₀ ≤ ∑ a : Α, α a * (x a : ℤ) } ∩
          { x : Α → ℕ | -c₀ ≤ ∑ a : Α, (-α a) * (x a : ℤ) } := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, neg_mul, Finset.sum_neg_distrib,
          neg_le_neg_iff]
        have hs := hscaled x
        constructor
        · intro h0
          rw [h0, mul_zero] at hs
          have hint : (∑ a : Α, α a * (x a : ℤ)) - c₀ = 0 := by exact_mod_cast hs.symm
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          have h0 : (∑ a : Α, α a * (x a : ℤ)) - c₀ = 0 := by linarith
          rw [h0, Int.cast_zero] at hs
          exact (mul_eq_zero.mp hs).resolve_left hD_ne
      rw [hset]
      exact computableByPopulationProtocol_inter
        (computableByPopulationProtocol_threshold α c₀)
        (computableByPopulationProtocol_threshold (fun a ↦ -α a) (-c₀))
  have heq : base +ᵥ (AddSubmonoid.closure periods : Set (Α → ℕ)) =
      ⋂ i ∈ (Finset.univ : Finset basisSet),
        { x : Α → ℕ | if i.1 ∈ periods then
            ∃ k : ℕ, B.repr (toRatVecHom x - toRatVecHom base) i = (k : ℚ)
          else
            B.repr (toRatVecHom x - toRatVecHom base) i = 0 } := by
    ext x
    simp [hmem_iff x]
  rw [heq]
  exact computableByPopulationProtocol_biInter_finset Finset.univ (fun i _ ↦ hcoord_comp i)

/-- **Theorem 1, Reverse Direction (`main.tex:574–577`, Angluin–Aspnes–Eisenstat 2006)**:
Every semilinear predicate `S : Set (Α → ℕ)` is stably computable by a population protocol. -/
theorem isSemilinearSet_imp_computableByPopulationProtocol {S : Set (Α → ℕ)}
    (hS : IsSemilinearSet S) : ComputableByPopulationProtocol S := by
  classical
  have hprop := hS.isProperSemilinearSet
  rw [isProperSemilinearSet_iff] at hprop
  rcases hprop with ⟨T, hT, rfl⟩
  rw [Set.sUnion_eq_biUnion]
  exact computableByPopulationProtocol_biUnion_finset T
    (fun t ht ↦ isProperLinearSet_imp_computableByPopulationProtocol (hT t ht))

/-! ### Concrete separating predicates for Theorem 2 Part 2 -/

/-- The threshold predicate `x 0 ≥ 2` on `Fin 2 → ℕ` is stably computable by a population
protocol. -/
theorem computableByPopulationProtocol_geTwo :
    ComputableByPopulationProtocol { x : Fin 2 → ℕ | 2 ≤ x 0 } := by
  have heq : { x : Fin 2 → ℕ | 2 ≤ x 0 } =
      { x : Fin 2 → ℕ | (2 : ℤ) ≤ ∑ a : Fin 2, (if a = 0 then (1 : ℤ) else 0) * (x a : ℤ) } := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, zero_mul, add_zero, one_mul]
    exact Int.ofNat_le.symm
  rw [heq]
  exact computableByPopulationProtocol_threshold (fun a : Fin 2 ↦ if a = 0 then 1 else 0) 2

/-- The parity predicate `Even (x 0)` on `Fin 2 → ℕ` is stably computable by a population
protocol. -/
theorem computableByPopulationProtocol_even :
    ComputableByPopulationProtocol { x : Fin 2 → ℕ | Even (x 0) } := by
  have heq : { x : Fin 2 → ℕ | Even (x 0) } =
      { x : Fin 2 → ℕ |
        (∑ a : Fin 2, (if a = 0 then (1 : ℤ) else 0) * (x a : ℤ)) % (2 : ℤ) =
          (0 : ℤ) % (2 : ℤ) } := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, zero_mul, add_zero, one_mul, Int.zero_emod, Nat.even_iff]
    omega
  rw [heq]
  exact computableByPopulationProtocol_mod (by decide : 0 < 2)
    (fun a : Fin 2 ↦ if a = 0 then 1 else 0) 0

end PopulationProtocolConstructions

end Papers.arxiv_2106_11505
