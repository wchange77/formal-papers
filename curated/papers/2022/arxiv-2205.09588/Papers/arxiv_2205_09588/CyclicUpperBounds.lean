module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Evron, Edward Moroshko, Rachel Ward,
   Nati Srebro, Daniel Soudry, "How catastrophic can catastrophic forgetting be in linear
   regression?", arXiv:2205.09588 (v1), https://arxiv.org/abs/2205.09588. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09588.ForgettingDynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dimension-Independent, Spectral, and Rank-Dependent Cyclic Upper Bounds

This module formalizes Appendix C.2.1 (`93a_general_UB.tex`) of `arXiv:2205.09588v1`, together
with the explicit counterexample and repaired spectral bounds for Source Erratum 2.

## Main declarations

* `Papers.arxiv_2205_09588.id_sub_prefixProd_eq_sum`,
  `Papers.arxiv_2205_09588.id_eq_sum_sub_prefixProd_add`: telescoping operator identity
  (`clm:identity_trick`).
* `Papers.arxiv_2205_09588.id_sub_proj_eq_sum_prefixProd`: projection telescoping corollary
  (`cor:vec_property`).
* `Papers.arxiv_2205_09588.norm_id_sub_proj_apply_sq_le`,
  `Papers.arxiv_2205_09588.norm_id_sub_proj_comp_cyclic_apply_sq_le`,
  `Papers.arxiv_2205_09588.norm_id_sub_cyclic_apply_sq_le`,
  `Papers.arxiv_2205_09588.norm_cyclic_pow_sub_succ_le`,
  `Papers.arxiv_2205_09588.norm_id_sub_proj_comp_cyclic_pow_sq_le`,
  `Papers.arxiv_2205_09588.norm_cyclic_pow_sub_succ_le_sqrt`: dimension-independent cyclic
  contraction bounds (`lem:dimension_independent`, parts 10a–10e).
* `Papers.arxiv_2205_09588.exists_counterexample_symmetric_cyclic_diff_norm`,
  `Papers.arxiv_2205_09588.norm_pow_sub_succ_le_inv_e_of_posSemidef`,
  `Papers.arxiv_2205_09588.norm_sq_pow_sub_succ_le_inv_e_of_isSelfAdjoint`,
  `Papers.arxiv_2205_09588.norm_pow_apply_sq_sub_succ_le_inv_e_of_isSelfAdjoint`: explicit
  `d = 2, T = 7, n = 2` counterexample and repaired `1 / (e * n)` bounds for self-adjoint PSD and
  general self-adjoint contractions.
* `Papers.arxiv_2205_09588.norm_pow_sub_succ_le_rank_div`,
  `Papers.arxiv_2205_09588.norm_pow_sub_succ_le_dim_div`: rank- and dimension-dependent
  contraction decay (`lem:rank_dependent_bound`).

## Source correspondence

* `93a_general_UB.tex`: `clm:identity_trick`, `cor:vec_property`,
  `lem:dimension_independent`, remark (lines 700–718), and `lem:rank_dependent_bound`.

## Formalization Notes

* `lem:dimension_independent` part 10e (`93a_general_UB.tex:76–80, 1271–1293`) claims
  `‖M ^ (n - 1) - M ^ n‖ ≤ 1 / (e * (n - 1))` for every symmetric cyclic projection product `M`.
  This fails when `M` has negative eigenvalues, as shown by the explicit `d = 2, T = 7, n = 2`
  self-adjoint cyclic product in `exists_counterexample_symmetric_cyclic_diff_norm` with
  `‖M ^ 1 - M ^ 2‖ = 2457 / 4096 > (Real.exp 1)⁻¹`. The bound holds for self-adjoint positive
  semidefinite contractions (`norm_pow_sub_succ_le_inv_e_of_posSemidef`), while general self-adjoint
  contractions satisfy the squared-operator bound `norm_sq_pow_sub_succ_le_inv_e_of_isSelfAdjoint`
  and the quadratic decay bound `norm_pow_apply_sq_sub_succ_le_inv_e_of_isSelfAdjoint`.
-/

public section

namespace Papers.arxiv_2205_09588

open scoped InnerProductSpace

/-! ### Telescoping operator identities (`clm:identity_trick`, `cor:vec_property`) -/

section TelescopingIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Telescoping identity (`clm:identity_trick`, zero-indexed form):
`I - P_{m-1} ⋯ P_0 = ∑_{ℓ < m} (I - P_ℓ) P_{ℓ-1} ⋯ P_0`. -/
theorem id_sub_prefixProd_eq_sum (P : ℕ → (E →L[ℝ] E)) (m : ℕ) :
    ContinuousLinearMap.id ℝ E - prefixProd P m =
      ∑ ℓ ∈ Finset.range m, (ContinuousLinearMap.id ℝ E - P ℓ) ∘L prefixProd P ℓ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, prefixProd_succ, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.id_comp]
    abel

/-- Telescoping identity (`clm:identity_trick`, split first-term form): for `1 ≤ m`,
`I = (I - P_0) + ∑_{ℓ=0}^{m-2} (I - P_{ℓ+1}) P_ℓ ⋯ P_0 + P_{m-1} ⋯ P_0`. -/
theorem id_eq_sum_sub_prefixProd_add (P : ℕ → (E →L[ℝ] E)) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousLinearMap.id ℝ E =
      (ContinuousLinearMap.id ℝ E - P 0) +
        (∑ ℓ ∈ Finset.range (m - 1),
          (ContinuousLinearMap.id ℝ E - P (ℓ + 1)) ∘L prefixProd P (ℓ + 1)) +
        prefixProd P m := by
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hsub := id_sub_prefixProd_eq_sum P m
  conv_rhs at hsub =>
    rw [hm_eq, Finset.sum_range_succ', prefixProd_zero, ContinuousLinearMap.comp_id]
  calc
    ContinuousLinearMap.id ℝ E
        = (ContinuousLinearMap.id ℝ E - prefixProd P m) + prefixProd P m := by abel
    _ = ((∑ ℓ ∈ Finset.range (m - 1),
            (ContinuousLinearMap.id ℝ E - P (ℓ + 1)) ∘L prefixProd P (ℓ + 1)) +
          (ContinuousLinearMap.id ℝ E - P 0)) + prefixProd P m := by rw [hsub]
    _ = (ContinuousLinearMap.id ℝ E - P 0) +
          (∑ ℓ ∈ Finset.range (m - 1),
            (ContinuousLinearMap.id ℝ E - P (ℓ + 1)) ∘L prefixProd P (ℓ + 1)) +
          prefixProd P m := by abel

/-- Projection telescoping corollary (`cor:vec_property`): when `P m` is idempotent,
`I - P_m = ∑_{ℓ ≤ m} (I - P_m) (I - P_ℓ) P_{ℓ-1} ⋯ P_0`. -/
theorem id_sub_proj_eq_sum_prefixProd (P : ℕ → (E →L[ℝ] E)) (m : ℕ)
    (hidem : P m ∘L P m = P m) :
    ContinuousLinearMap.id ℝ E - P m =
      ∑ ℓ ∈ Finset.range (m + 1),
        (ContinuousLinearMap.id ℝ E - P m) ∘L
          (ContinuousLinearMap.id ℝ E - P ℓ) ∘L prefixProd P ℓ := by
  have hcomp_sum :
      (ContinuousLinearMap.id ℝ E - P m) ∘L
          (ContinuousLinearMap.id ℝ E - prefixProd P (m + 1)) =
        ∑ ℓ ∈ Finset.range (m + 1),
          (ContinuousLinearMap.id ℝ E - P m) ∘L
            (ContinuousLinearMap.id ℝ E - P ℓ) ∘L prefixProd P ℓ := by
    rw [id_sub_prefixProd_eq_sum P (m + 1)]
    let L : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E E E) (ContinuousLinearMap.id ℝ E - P m)
    change L (∑ ℓ ∈ Finset.range (m + 1), _) = _
    rw [map_sum]
    rfl
  have htail : (ContinuousLinearMap.id ℝ E - P m) ∘L prefixProd P (m + 1) = 0 := by
    rw [prefixProd_succ, ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.id_comp, hidem, sub_self, ContinuousLinearMap.zero_comp]
  calc
    ContinuousLinearMap.id ℝ E - P m
        = (ContinuousLinearMap.id ℝ E - P m) ∘L ContinuousLinearMap.id ℝ E := by
            rw [ContinuousLinearMap.comp_id]
    _ = (ContinuousLinearMap.id ℝ E - P m) ∘L
          ((ContinuousLinearMap.id ℝ E - prefixProd P (m + 1)) + prefixProd P (m + 1)) := by
            congr 1; abel
    _ = (ContinuousLinearMap.id ℝ E - P m) ∘L
          (ContinuousLinearMap.id ℝ E - prefixProd P (m + 1)) +
          (ContinuousLinearMap.id ℝ E - P m) ∘L prefixProd P (m + 1) :=
            ContinuousLinearMap.comp_add _ _ _
    _ = ∑ ℓ ∈ Finset.range (m + 1),
          (ContinuousLinearMap.id ℝ E - P m) ∘L
            (ContinuousLinearMap.id ℝ E - P ℓ) ∘L prefixProd P ℓ := by
            rw [hcomp_sum, htail, add_zero]

end TelescopingIdentities

/-! ### Dimension-independent cyclic contraction bounds (`lem:dimension_independent`) -/

section DimensionIndependent

private theorem norm_id_sub_starProjection_apply_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] (v : E) :
    ‖(ContinuousLinearMap.id ℝ E - U.starProjection) v‖ ^ 2 =
      ‖v‖ ^ 2 - ‖U.starProjection v‖ ^ 2 := by
  have hsplit : U.starProjection v + (ContinuousLinearMap.id ℝ E - U.starProjection) v = v := by
    simp
  have horth :
      ⟪U.starProjection v, (ContinuousLinearMap.id ℝ E - U.starProjection) v⟫_ℝ = 0 := by
    rw [← Submodule.starProjection_orthogonal (U := U)]
    exact (Submodule.mem_orthogonal U _).mp
      (Submodule.starProjection_apply_mem Uᗮ v) _ (Submodule.starProjection_apply_mem U v)
  have hpyth : ‖v‖ ^ 2 =
      ‖U.starProjection v‖ ^ 2 + ‖(ContinuousLinearMap.id ℝ E - U.starProjection) v‖ ^ 2 := by
    conv_lhs => rw [← hsplit, norm_add_sq_real, horth]
    ring
  linarith

private theorem norm_id_sub_starProjection_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] (v : E) :
    ‖(ContinuousLinearMap.id ℝ E - U.starProjection) v‖ ≤ ‖v‖ := by
  rw [← Submodule.starProjection_orthogonal (U := U)]
  exact Uᗮ.norm_starProjection_apply_le v

private theorem starProjection_comp_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] :
    U.starProjection ∘L U.starProjection = U.starProjection := by
  rw [← ContinuousLinearMap.mul_def]
  exact IsIdempotentElem.eq U.isIdempotentElem_starProjection

private theorem norm_prefixProd_le_prefixProd_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : ℕ → (E →L[ℝ] E)) (hP : ∀ t v, ‖P t v‖ ≤ ‖v‖)
    {a b : ℕ} (hab : a ≤ b) (v : E) :
    ‖prefixProd P b v‖ ≤ ‖prefixProd P a v‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [prefixProd_add, ContinuousLinearMap.comp_apply]
  exact norm_prefixProd_apply_le (fun j ↦ P (a + j)) (fun j ↦ hP (a + j)) k _

private theorem sum_norm_id_sub_prefixProd_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : ℕ → Submodule ℝ E) [∀ t, (U t).HasOrthogonalProjection]
    (k : ℕ) (v : E) :
    ∑ ℓ ∈ Finset.range k,
        ‖(ContinuousLinearMap.id ℝ E - (U ℓ).starProjection)
          (prefixProd (fun t ↦ (U t).starProjection) ℓ v)‖ ^ 2 =
      ‖v‖ ^ 2 - ‖prefixProd (fun t ↦ (U t).starProjection) k v‖ ^ 2 := by
  let P : ℕ → (E →L[ℝ] E) := fun t ↦ (U t).starProjection
  have hterm : ∀ ℓ,
      ‖(ContinuousLinearMap.id ℝ E - (U ℓ).starProjection) (prefixProd P ℓ v)‖ ^ 2 =
        ‖prefixProd P ℓ v‖ ^ 2 - ‖prefixProd P (ℓ + 1) v‖ ^ 2 := fun ℓ ↦ by
    rw [norm_id_sub_starProjection_apply_sq, prefixProd_apply_succ]
  dsimp only [P] at hterm
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun ℓ ↦ ‖prefixProd P ℓ v‖ ^ 2) k, prefixProd_zero,
    ContinuousLinearMap.id_apply]

/-- Lemma `lem:dimension_independent` part (10a):
`‖(I - P_m) v‖² ≤ (m + 1) (‖v‖² - ‖M v‖²)` in 0-indexed coordinates. -/
theorem norm_id_sub_proj_apply_sq_le {T : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Fin T → Submodule ℝ E)
    (m : Fin T) (v : E) :
    ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection) v‖ ^ 2 ≤
      ((m : ℕ) + 1 : ℝ) *
        (‖v‖ ^ 2 -
          ‖prefixProd (fun t ↦ (K (cyclicOrdering T m.pos t)).starProjection) T v‖ ^ 2) := by
  let U : ℕ → Submodule ℝ E := fun t ↦ K (cyclicOrdering T m.pos t)
  let P : ℕ → (E →L[ℝ] E) := fun t ↦ (U t).starProjection
  have hm_eq : U (m : ℕ) = K m := by
    dsimp [U]
    rw [cyclicOrdering_of_lt m.pos m.isLt]
  have hPm : P (m : ℕ) = (K m).starProjection := by
    dsimp only [P]
    rw [hm_eq]
  have hidem : P (m : ℕ) ∘L P (m : ℕ) = P (m : ℕ) :=
    starProjection_comp_starProjection (U (m : ℕ))
  have hrepr : (ContinuousLinearMap.id ℝ E - (K m).starProjection) v =
      ∑ ℓ ∈ Finset.range ((m : ℕ) + 1),
        (ContinuousLinearMap.id ℝ E - (K m).starProjection)
          ((ContinuousLinearMap.id ℝ E - P ℓ) (prefixProd P ℓ v)) := by
    have hclm := congrArg (fun f : E →L[ℝ] E ↦ f v)
      (id_sub_proj_eq_sum_prefixProd P (m : ℕ) hidem)
    rw [hPm, sum_apply] at hclm
    exact hclm.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (𝕜 := ℝ) (Finset.range ((m : ℕ) + 1))
    (fun ℓ ↦ (ContinuousLinearMap.id ℝ E - (K m).starProjection)
      ((ContinuousLinearMap.id ℝ E - P ℓ) (prefixProd P ℓ v)))
  rw [← hrepr, Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
  have hterm_le : ∀ ℓ,
      ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection)
          ((ContinuousLinearMap.id ℝ E - P ℓ) (prefixProd P ℓ v))‖ ^ 2 ≤
        ‖(ContinuousLinearMap.id ℝ E - P ℓ) (prefixProd P ℓ v)‖ ^ 2 := fun ℓ ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_id_sub_starProjection_apply_le (K m) _) 2
  have hsum_le :
      ∑ ℓ ∈ Finset.range ((m : ℕ) + 1),
          ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection)
            ((ContinuousLinearMap.id ℝ E - P ℓ) (prefixProd P ℓ v))‖ ^ 2 ≤
        ‖v‖ ^ 2 - ‖prefixProd P T v‖ ^ 2 := by
    calc
      ∑ ℓ ∈ Finset.range ((m : ℕ) + 1),
          ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection)
            ((ContinuousLinearMap.id ℝ E - P ℓ) (prefixProd P ℓ v))‖ ^ 2
          ≤ ∑ ℓ ∈ Finset.range ((m : ℕ) + 1),
              ‖(ContinuousLinearMap.id ℝ E - P ℓ) (prefixProd P ℓ v)‖ ^ 2 :=
            Finset.sum_le_sum fun ℓ _ ↦ hterm_le ℓ
      _ = ‖v‖ ^ 2 - ‖prefixProd P ((m : ℕ) + 1) v‖ ^ 2 :=
            sum_norm_id_sub_prefixProd_sq U ((m : ℕ) + 1) v
      _ ≤ ‖v‖ ^ 2 - ‖prefixProd P T v‖ ^ 2 := by
            have hle := norm_prefixProd_le_prefixProd_of_le P
              (fun t w ↦ (U t).norm_starProjection_apply_le w) m.isLt v
            have hsq : ‖prefixProd P T v‖ ^ 2 ≤ ‖prefixProd P ((m : ℕ) + 1) v‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
            linarith
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))

/-- Remark to Lemma `lem:dimension_independent` part (10a) (`93a_general_UB.tex:700–718`):
`‖(I - P_m) M v‖² ≤ (T - m - 1) (‖v‖² - ‖M v‖²)` in 0-indexed coordinates. -/
theorem norm_id_sub_proj_comp_cyclic_apply_sq_le {T : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Fin T → Submodule ℝ E)
    (m : Fin T) (v : E) :
    ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection)
        (prefixProd (fun t ↦ (K (cyclicOrdering T m.pos t)).starProjection) T v)‖ ^ 2 ≤
      ((T : ℝ) - (m : ℕ) - 1) *
        (‖v‖ ^ 2 -
          ‖prefixProd (fun t ↦ (K (cyclicOrdering T m.pos t)).starProjection) T v‖ ^ 2) := by
  let U : ℕ → Submodule ℝ E := fun t ↦ K (cyclicOrdering T m.pos t)
  let P : ℕ → (E →L[ℝ] E) := fun t ↦ (U t).starProjection
  let a : ℕ := (m : ℕ) + 1
  let k : ℕ := T - a
  have ha_le : a ≤ T := m.isLt
  have hk_add : a + k = T := Nat.add_sub_cancel' ha_le
  let Q : ℕ → (E →L[ℝ] E) := fun j ↦ P (a + j)
  let w : E := prefixProd P a v
  have hm_eq : U (m : ℕ) = K m := by
    dsimp [U]
    rw [cyclicOrdering_of_lt m.pos m.isLt]
  have hw_mem : w ∈ K m := by
    dsimp only [w, a]
    rw [prefixProd_apply_succ, ← hm_eq]
    exact Submodule.starProjection_apply_mem (U (m : ℕ)) _
  have hw_zero : (ContinuousLinearMap.id ℝ E - (K m).starProjection) w = 0 := by
    rw [sub_apply, ContinuousLinearMap.id_apply,
      (K m).starProjection_eq_self_iff.mpr hw_mem, sub_self]
  have hM_eq : prefixProd P T v = prefixProd Q k w := by
    have hsplit := prefixProd_add P a k
    rw [hk_add] at hsplit
    exact congrArg (fun f : E →L[ℝ] E ↦ f v) hsplit
  have hdiff :
      (ContinuousLinearMap.id ℝ E - (K m).starProjection) (prefixProd P T v) =
        -((ContinuousLinearMap.id ℝ E - (K m).starProjection)
          ((ContinuousLinearMap.id ℝ E - prefixProd Q k) w)) := by
    have hw_self : (K m).starProjection w = w := (K m).starProjection_eq_self_iff.mpr hw_mem
    rw [hM_eq]
    simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, hw_self]
    abel
  have hsum_repr :
      (ContinuousLinearMap.id ℝ E - (K m).starProjection)
          ((ContinuousLinearMap.id ℝ E - prefixProd Q k) w) =
        ∑ j ∈ Finset.range k,
          (ContinuousLinearMap.id ℝ E - (K m).starProjection)
            ((ContinuousLinearMap.id ℝ E - Q j) (prefixProd Q j w)) := by
    have hclm := congrArg (fun f : E →L[ℝ] E ↦ f w) (id_sub_prefixProd_eq_sum Q k)
    rw [hclm, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  rw [hdiff, norm_neg, hsum_repr]
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (𝕜 := ℝ) (Finset.range k)
    (fun j ↦ (ContinuousLinearMap.id ℝ E - (K m).starProjection)
      ((ContinuousLinearMap.id ℝ E - Q j) (prefixProd Q j w)))
  rw [Finset.card_range] at hcs
  have hcast : (k : ℝ) = (T : ℝ) - (m : ℕ) - 1 := by
    rw [Nat.cast_sub ha_le]
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast] at hcs
  have hterm_le : ∀ j,
      ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection)
          ((ContinuousLinearMap.id ℝ E - Q j) (prefixProd Q j w))‖ ^ 2 ≤
        ‖(ContinuousLinearMap.id ℝ E - Q j) (prefixProd Q j w)‖ ^ 2 := fun j ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_id_sub_starProjection_apply_le (K m) _) 2
  have hsum_q :
      ∑ j ∈ Finset.range k, ‖(ContinuousLinearMap.id ℝ E - Q j) (prefixProd Q j w)‖ ^ 2 =
        ‖w‖ ^ 2 - ‖prefixProd Q k w‖ ^ 2 :=
    sum_norm_id_sub_prefixProd_sq (fun j ↦ U (a + j)) k w
  have hw_le_v : ‖w‖ ≤ ‖v‖ :=
    norm_prefixProd_apply_le P (fun t u ↦ (U t).norm_starProjection_apply_le u) a v
  have hsum_le :
      ∑ j ∈ Finset.range k,
          ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection)
            ((ContinuousLinearMap.id ℝ E - Q j) (prefixProd Q j w))‖ ^ 2 ≤
        ‖v‖ ^ 2 - ‖prefixProd P T v‖ ^ 2 := by
    calc
      ∑ j ∈ Finset.range k,
          ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection)
            ((ContinuousLinearMap.id ℝ E - Q j) (prefixProd Q j w))‖ ^ 2
          ≤ ∑ j ∈ Finset.range k,
              ‖(ContinuousLinearMap.id ℝ E - Q j) (prefixProd Q j w)‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ‖w‖ ^ 2 - ‖prefixProd P T v‖ ^ 2 := by rw [hsum_q, hM_eq]
      _ ≤ ‖v‖ ^ 2 - ‖prefixProd P T v‖ ^ 2 := by
            have hsq : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le_v 2
            linarith
  have hnn : 0 ≤ (T : ℝ) - (m : ℕ) - 1 := by
    rw [← hcast]
    exact Nat.cast_nonneg k
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum_le hnn)

/-- Lemma `lem:dimension_independent` part (10b):
`‖(I - M) v‖² ≤ T (‖v‖² - ‖M v‖²)`. -/
theorem norm_id_sub_cyclic_apply_sq_le {T : ℕ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Fin T → Submodule ℝ E) (v : E) :
    ‖(ContinuousLinearMap.id ℝ E -
        prefixProd (fun t ↦ (K (cyclicOrdering T hT t)).starProjection) T) v‖ ^ 2 ≤
      (T : ℝ) *
        (‖v‖ ^ 2 -
          ‖prefixProd (fun t ↦ (K (cyclicOrdering T hT t)).starProjection) T v‖ ^ 2) := by
  let U : ℕ → Submodule ℝ E := fun t ↦ K (cyclicOrdering T hT t)
  let P : ℕ → (E →L[ℝ] E) := fun t ↦ (U t).starProjection
  have hrepr : (ContinuousLinearMap.id ℝ E - prefixProd P T) v =
      ∑ ℓ ∈ Finset.range T, (ContinuousLinearMap.id ℝ E - P ℓ) (prefixProd P ℓ v) := by
    have hclm := congrArg (fun f : E →L[ℝ] E ↦ f v) (id_sub_prefixProd_eq_sum P T)
    rw [sum_apply] at hclm
    exact hclm
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (𝕜 := ℝ) (Finset.range T)
    (fun ℓ ↦ (ContinuousLinearMap.id ℝ E - P ℓ) (prefixProd P ℓ v))
  rw [← hrepr, Finset.card_range, sum_norm_id_sub_prefixProd_sq U T v] at hcs
  exact hcs

/-- Lemma `lem:dimension_independent` part (10c): for any contraction `M` (`‖M‖ ≤ 1`), `n : ℕ`,
and `‖u‖ ≤ 1`, `‖M^n u‖² - ‖M^{n+1} u‖² ≤ 2 ‖M^n - M^{n+1}‖`. -/
theorem norm_cyclic_pow_sub_succ_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E →L[ℝ] E} (hM : ‖M‖ ≤ 1) (n : ℕ) {u : E} (hu : ‖u‖ ≤ 1) :
    ‖(M ^ n) u‖ ^ 2 - ‖(M ^ (n + 1)) u‖ ^ 2 ≤ 2 * ‖M ^ n - M ^ (n + 1)‖ := by
  have hpow_le : ∀ k : ℕ, ‖M ^ k‖ ≤ 1 := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hM).trans ih)
  have hdiff_id :
      ‖(M ^ n) u‖ ^ 2 - ‖(M ^ (n + 1)) u‖ ^ 2 =
        ⟪(M ^ n - M ^ (n + 1)) u, (M ^ n) u⟫_ℝ +
          ⟪(M ^ (n + 1)) u, (M ^ n - M ^ (n + 1)) u⟫_ℝ := by
    rw [sub_apply, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h1 : ⟪(M ^ n - M ^ (n + 1)) u, (M ^ n) u⟫_ℝ ≤ ‖M ^ n - M ^ (n + 1)‖ := by
    calc
      ⟪(M ^ n - M ^ (n + 1)) u, (M ^ n) u⟫_ℝ
          ≤ ‖(M ^ n - M ^ (n + 1)) u‖ * ‖(M ^ n) u‖ := real_inner_le_norm _ _
      _ ≤ (‖M ^ n - M ^ (n + 1)‖ * ‖u‖) * (‖M ^ n‖ * ‖u‖) := by
            gcongr
            · exact (M ^ n - M ^ (n + 1)).le_opNorm u
            · exact (M ^ n).le_opNorm u
      _ ≤ (‖M ^ n - M ^ (n + 1)‖ * 1) * (1 * 1) := by
            gcongr
            exact hpow_le n
      _ = ‖M ^ n - M ^ (n + 1)‖ := by ring
  have h2 : ⟪(M ^ (n + 1)) u, (M ^ n - M ^ (n + 1)) u⟫_ℝ ≤ ‖M ^ n - M ^ (n + 1)‖ := by
    calc
      ⟪(M ^ (n + 1)) u, (M ^ n - M ^ (n + 1)) u⟫_ℝ
          ≤ ‖(M ^ (n + 1)) u‖ * ‖(M ^ n - M ^ (n + 1)) u‖ := real_inner_le_norm _ _
      _ ≤ (‖M ^ (n + 1)‖ * ‖u‖) * (‖M ^ n - M ^ (n + 1)‖ * ‖u‖) := by
            gcongr
            · exact (M ^ (n + 1)).le_opNorm u
            · exact (M ^ n - M ^ (n + 1)).le_opNorm u
      _ ≤ (1 * 1) * (‖M ^ n - M ^ (n + 1)‖ * 1) := by
            gcongr
            exact hpow_le (n + 1)
      _ = ‖M ^ n - M ^ (n + 1)‖ := by ring
  linarith

/-- Lemma `lem:dimension_independent` part (10d):
`‖(I - P_m) M^n‖² ≤ 2 (m + 1) ‖M^n - M^{n+1}‖`. -/
theorem norm_id_sub_proj_comp_cyclic_pow_sq_le {T : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Fin T → Submodule ℝ E)
    (m : Fin T) (n : ℕ) :
    ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection) ∘L
        (prefixProd (fun t ↦ (K (cyclicOrdering T m.pos t)).starProjection) T ^ n)‖ ^ 2 ≤
      2 * ((m : ℕ) + 1 : ℝ) *
        ‖prefixProd (fun t ↦ (K (cyclicOrdering T m.pos t)).starProjection) T ^ n -
          prefixProd (fun t ↦ (K (cyclicOrdering T m.pos t)).starProjection) T ^ (n + 1)‖ := by
  let U : ℕ → Submodule ℝ E := fun t ↦ K (cyclicOrdering T m.pos t)
  let M : E →L[ℝ] E := prefixProd (fun t ↦ (U t).starProjection) T
  have hM : ‖M‖ ≤ 1 :=
    norm_prefixProd_le_one (fun t ↦ (U t).starProjection)
      (fun t ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using (U t).norm_starProjection_apply_le v) T
  let c : ℝ := 2 * ((m : ℕ) + 1 : ℝ) * ‖M ^ n - M ^ (n + 1)‖
  have hc_nn : 0 ≤ c := by positivity
  have hbound : ∀ u : E,
      ‖((ContinuousLinearMap.id ℝ E - (K m).starProjection) ∘L (M ^ n)) u‖ ≤
        Real.sqrt c * ‖u‖ := fun u ↦ by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let u0 : E := ‖u‖⁻¹ • u
      have hu0_norm : ‖u0‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      have h10a := norm_id_sub_proj_apply_sq_le K m ((M ^ n) u0)
      have hM_succ : M ((M ^ n) u0) = (M ^ (n + 1)) u0 := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hM_succ] at h10a
      have h10c := norm_cyclic_pow_sub_succ_le hM n hu0_norm
      have hu0_sq :
          ‖((ContinuousLinearMap.id ℝ E - (K m).starProjection) ∘L (M ^ n)) u0‖ ^ 2 ≤ c := by
        calc
          ‖((ContinuousLinearMap.id ℝ E - (K m).starProjection) ∘L (M ^ n)) u0‖ ^ 2
              ≤ ((m : ℕ) + 1 : ℝ) * (‖(M ^ n) u0‖ ^ 2 - ‖(M ^ (n + 1)) u0‖ ^ 2) := h10a
          _ ≤ ((m : ℕ) + 1 : ℝ) * (2 * ‖M ^ n - M ^ (n + 1)‖) :=
                mul_le_mul_of_nonneg_left h10c (by positivity)
          _ = c := by dsimp [c]; ring
      have hu_eq : u = ‖u‖ • u0 := by
        dsimp [u0]
        rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      have hu_sq :
          ‖((ContinuousLinearMap.id ℝ E - (K m).starProjection) ∘L (M ^ n)) u‖ ^ 2 ≤
            (Real.sqrt c * ‖u‖) ^ 2 := by
        conv_lhs => rw [hu_eq, map_smul, norm_smul, Real.norm_of_nonneg hu_pos.le, mul_pow]
        rw [mul_pow, Real.sq_sqrt hc_nn, mul_comm c (‖u‖ ^ 2)]
        exact mul_le_mul_of_nonneg_left hu0_sq (sq_nonneg _)
      exact (abs_le_of_sq_le_sq' hu_sq (mul_nonneg (Real.sqrt_nonneg c) hu_pos.le)).2
  have hop := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) hbound
  have hsq : ‖(ContinuousLinearMap.id ℝ E - (K m).starProjection) ∘L (M ^ n)‖ ^ 2 ≤
      (Real.sqrt c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [Real.sq_sqrt hc_nn] at hsq
  exact hsq

/-- Lemma `lem:dimension_independent` part (10e, first statement): for `1 ≤ n`,
`‖M^{n-1} - M^n‖ ≤ √(T / n)`. -/
theorem norm_cyclic_pow_sub_succ_le_sqrt {T : ℕ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Fin T → Submodule ℝ E)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖prefixProd (fun t ↦ (K (cyclicOrdering T hT t)).starProjection) T ^ (n - 1) -
        prefixProd (fun t ↦ (K (cyclicOrdering T hT t)).starProjection) T ^ n‖ ≤
      Real.sqrt ((T : ℝ) / n) := by
  let U : ℕ → Submodule ℝ E := fun t ↦ K (cyclicOrdering T hT t)
  let M : E →L[ℝ] E := prefixProd (fun t ↦ (U t).starProjection) T
  have hM : ‖M‖ ≤ 1 :=
    norm_prefixProd_le_one (fun t ↦ (U t).starProjection)
      (fun t ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using (U t).norm_starProjection_apply_le v) T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hbound : ∀ v : E, ‖(M ^ (n - 1) - M ^ n) v‖ ≤ Real.sqrt ((T : ℝ) / n) * ‖v‖ := fun v ↦ by
    have hanti : Antitone fun t : ℕ ↦ ‖(M ^ t - M ^ (t + 1)) v‖ ^ 2 := by
      refine antitone_nat_of_succ_le fun t ↦ ?_
      have hstep : (M ^ (t + 1) - M ^ (t + 2)) v = M ((M ^ t - M ^ (t + 1)) v) := by
        simp only [sub_apply, pow_succ', mul_apply_eq_comp, map_sub]
      rw [hstep]
      have hle := (M.le_opNorm ((M ^ t - M ^ (t + 1)) v)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hM)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hmin_sum :
        (n : ℝ) * ‖(M ^ (n - 1) - M ^ n) v‖ ^ 2 ≤
          ∑ t ∈ Finset.range n, ‖(M ^ t - M ^ (t + 1)) v‖ ^ 2 := by
      calc
        (n : ℝ) * ‖(M ^ (n - 1) - M ^ n) v‖ ^ 2
            = ∑ _ ∈ Finset.range n, ‖(M ^ (n - 1) - M ^ n) v‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range n, ‖(M ^ t - M ^ (t + 1)) v‖ ^ 2 := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              have ht_le : t ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp ht)
              have hsucc : (n - 1) + 1 = n := Nat.sub_add_cancel hn
              simpa only [hsucc] using hanti ht_le
    have hterm_le : ∀ t : ℕ,
        ‖(M ^ t - M ^ (t + 1)) v‖ ^ 2 ≤
          (T : ℝ) * (‖(M ^ t) v‖ ^ 2 - ‖(M ^ (t + 1)) v‖ ^ 2) := fun t ↦ by
      have hid : (M ^ t - M ^ (t + 1)) v =
          (ContinuousLinearMap.id ℝ E - M) ((M ^ t) v) := by
        simp [pow_succ']
      have hM_eq : M ((M ^ t) v) = (M ^ (t + 1)) v := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have h10b := norm_id_sub_cyclic_apply_sq_le hT K ((M ^ t) v)
      change ‖(ContinuousLinearMap.id ℝ E - M) ((M ^ t) v)‖ ^ 2 ≤
          (T : ℝ) * (‖(M ^ t) v‖ ^ 2 - ‖M ((M ^ t) v)‖ ^ 2) at h10b
      rw [← hid, hM_eq] at h10b
      exact h10b
    have htele :
        ∑ t ∈ Finset.range n, (‖(M ^ t) v‖ ^ 2 - ‖(M ^ (t + 1)) v‖ ^ 2) =
          ‖v‖ ^ 2 - ‖(M ^ n) v‖ ^ 2 := by
      rw [Finset.sum_range_sub' (fun t ↦ ‖(M ^ t) v‖ ^ 2) n, pow_zero, one_apply_eq_self]
    have hnsq : (n : ℝ) * ‖(M ^ (n - 1) - M ^ n) v‖ ^ 2 ≤ (T : ℝ) * ‖v‖ ^ 2 := by
      calc
        (n : ℝ) * ‖(M ^ (n - 1) - M ^ n) v‖ ^ 2
            ≤ ∑ t ∈ Finset.range n, ‖(M ^ t - M ^ (t + 1)) v‖ ^ 2 := hmin_sum
        _ ≤ ∑ t ∈ Finset.range n,
              (T : ℝ) * (‖(M ^ t) v‖ ^ 2 - ‖(M ^ (t + 1)) v‖ ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ hterm_le t
        _ = (T : ℝ) * ∑ t ∈ Finset.range n,
              (‖(M ^ t) v‖ ^ 2 - ‖(M ^ (t + 1)) v‖ ^ 2) := (Finset.mul_sum _ _ _).symm
        _ = (T : ℝ) * (‖v‖ ^ 2 - ‖(M ^ n) v‖ ^ 2) := by rw [htele]
        _ ≤ (T : ℝ) * ‖v‖ ^ 2 := by
            have hle : ‖v‖ ^ 2 - ‖(M ^ n) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
              nlinarith [sq_nonneg ‖(M ^ n) v‖]
            exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg T)
    have hdiv : ‖(M ^ (n - 1) - M ^ n) v‖ ^ 2 ≤ ((T : ℝ) / n) * ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
      linarith
    have hsq_rhs : ((T : ℝ) / n) * ‖v‖ ^ 2 = (Real.sqrt ((T : ℝ) / n) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq_rhs] at hdiv
    exact (abs_le_of_sq_le_sq' hdiv (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).2
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound

end DimensionIndependent

/-! ### Source Erratum 2: Symmetric Counterexample and Repaired Spectral Bounds -/

section SpectralBounds

private noncomputable def ceVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private theorem ceVec_norm_sq (a b : ℝ) : ‖ceVec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [ceVec, Real.norm_eq_abs, sq_abs]

private theorem ceVec_inner (a b c d : ℝ) :
    ⟪ceVec a b, ceVec c d⟫_ℝ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [ceVec, RCLike.inner_apply, mul_comm]

private theorem starProjection_span_singleton_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ‖u‖ = 1) (x : E) :
    (ℝ ∙ u).starProjection x = ⟪u, x⟫_ℝ • u := by
  have hmem : ⟪u, x⟫_ℝ • u ∈ ℝ ∙ u := Submodule.mem_span_singleton.mpr ⟨⟪u, x⟫_ℝ, rfl⟩
  have horth : x - ⟪u, x⟫_ℝ • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm x u, sub_self]
  have hadd := congrArg (ℝ ∙ u).starProjection (sub_add_cancel x (⟪u, x⟫_ℝ • u))
  rw [map_add, (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ u)).mpr horth, zero_add,
    Submodule.starProjection_eq_self_iff.mpr hmem] at hadd
  exact hadd.symm

/-- Source Erratum 2 counterexample (`93a_general_UB.tex:76–80, 1271–1293`): an explicit
`d = 2, T = 7, n = 2` cyclic projection product `M = P_7 ⋯ P_1` that is self-adjoint, yet
`‖M ^ 1 - M ^ 2‖ = 2457 / 4096 > (Real.exp 1)⁻¹`. -/
theorem exists_counterexample_symmetric_cyclic_diff_norm :
    ∃ K : Fin 7 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      let M := prefixProd (fun t ↦ (K (cyclicOrdering 7 (by decide) t)).starProjection) 7
      IsSelfAdjoint M ∧ ‖M ^ 1 - M ^ 2‖ = 2457 / 4096 ∧
        (Real.exp 1)⁻¹ < ‖M ^ 1 - M ^ 2‖ := by
  let s : ℝ := Real.sqrt 3 / 2
  have hs_sq : s ^ 2 = 3 / 4 := by
    dsimp [s]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let u : Fin 7 → EuclideanSpace ℝ (Fin 2)
    | 0 => ceVec 1 0
    | 1 => ceVec s (1 / 2)
    | 2 => ceVec (1 / 2) s
    | 3 => ceVec 0 1
    | 4 => ceVec (-1 / 2) s
    | 5 => ceVec (-s) (1 / 2)
    | 6 => ceVec 1 0
  let K : Fin 7 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun m ↦ ℝ ∙ u m
  have hu_norm : ∀ m : Fin 7, ‖u m‖ = 1 := fun m ↦ by
    have hsq : ‖u m‖ ^ 2 = 1 := by
      fin_cases m <;> dsimp [u] <;> rw [ceVec_norm_sq] <;> nlinarith [hs_sq]
    nlinarith [norm_nonneg (u m)]
  have hproj : ∀ (m : Fin 7) (x : EuclideanSpace ℝ (Fin 2)),
      (K m).starProjection x = ⟪u m, x⟫_ℝ • u m := fun m x ↦
    starProjection_span_singleton_apply (hu_norm m) x
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    prefixProd (fun t ↦ (K (cyclicOrdering 7 (by decide) t)).starProjection) 7
  have h10 : ⟪u 1, u 0⟫_ℝ = s := by
    dsimp [u]; rw [ceVec_inner]; ring
  have h21 : ⟪u 2, u 1⟫_ℝ = s := by
    dsimp [u]; rw [ceVec_inner]; ring
  have h32 : ⟪u 3, u 2⟫_ℝ = s := by
    dsimp [u]; rw [ceVec_inner]; ring
  have h43 : ⟪u 4, u 3⟫_ℝ = s := by
    dsimp [u]; rw [ceVec_inner]; ring
  have h54 : ⟪u 5, u 4⟫_ℝ = s := by
    dsimp [u]; rw [ceVec_inner]; ring
  have h65 : ⟪u 6, u 5⟫_ℝ = -s := by
    dsimp [u]; rw [ceVec_inner]; ring
  have hM_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
      M x = ((-27 / 64 : ℝ) * ⟪u 0, x⟫_ℝ) • u 0 := fun x ↦ by
    have hu6 : u 6 = u 0 := rfl
    have hc : ∀ t (ht : t < 7), cyclicOrdering 7 (by decide) t = ⟨t, ht⟩ :=
      fun t ht ↦ cyclicOrdering_of_lt (by decide) ht
    dsimp only [M]
    rw [prefixProd_apply_succ, prefixProd_apply_succ, prefixProd_apply_succ,
      prefixProd_apply_succ, prefixProd_apply_succ, prefixProd_apply_succ,
      prefixProd_apply_succ, prefixProd_zero, ContinuousLinearMap.id_apply]
    simp only [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
      hc 4 (by decide), hc 5 (by decide), hc 6 (by decide)]
    change (K 6).starProjection ((K 5).starProjection ((K 4).starProjection
      ((K 3).starProjection ((K 2).starProjection ((K 1).starProjection
        ((K 0).starProjection x)))))) = _
    simp only [hproj, real_inner_smul_right, h10, h21, h32, h43, h54, h65]
    rw [hu6]
    congr 1
    have hs6 : s ^ 6 = 27 / 64 := by
      calc
        s ^ 6 = (s ^ 2) ^ 3 := by ring
        _ = (3 / 4 : ℝ) ^ 3 := by rw [hs_sq]
        _ = 27 / 64 := by norm_num
    have hprod : ⟪u 0, x⟫_ℝ * s * s * s * s * s * -s = -(s ^ 6) * ⟪u 0, x⟫_ℝ := by ring
    rw [hprod, hs6]
    ring
  have hM_sa : IsSelfAdjoint M := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
    simp only [ContinuousLinearMap.coe_coe, hM_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (u 0) x]
    ring
  have hdiff_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
      (M ^ 1 - M ^ 2) x = ((-2457 / 4096 : ℝ) * ⟪u 0, x⟫_ℝ) • u 0 := fun x ↦ by
    have hM2 : (M ^ 2) x = ((729 / 4096 : ℝ) * ⟪u 0, x⟫_ℝ) • u 0 := by
      rw [pow_two, mul_apply_eq_comp, hM_apply, hM_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu_norm 0, one_pow, mul_one]
      congr 1
      ring
    rw [sub_apply, pow_one, hM_apply, hM2, ← sub_smul]
    congr 1
    ring
  have hnorm_eq : ‖M ^ 1 - M ^ 2‖ = 2457 / 4096 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      rw [hdiff_apply, norm_smul, hu_norm 0, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_neg (by norm_num : (-2457 / 4096 : ℝ) < 0)]
      have hcs : |⟪u 0, x⟫_ℝ| ≤ ‖x‖ := by
        simpa [hu_norm 0] using abs_real_inner_le_norm (u 0) x
      nlinarith
    · have hle := (M ^ 1 - M ^ 2).le_opNorm (u 0)
      rw [hdiff_apply, real_inner_self_eq_norm_sq, hu_norm 0, one_pow, mul_one, mul_one,
        norm_smul, hu_norm 0, mul_one, Real.norm_eq_abs,
        abs_of_neg (by norm_num : (-2457 / 4096 : ℝ) < 0)] at hle
      linarith
  have hexp_lt : (Real.exp 1)⁻¹ < ‖M ^ 1 - M ^ 2‖ := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hinv_lt : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2_lt_e
    rw [hnorm_eq]
    linarith
  exact ⟨K, hM_sa, hnorm_eq, hexp_lt⟩

private theorem eigenvalue_nonneg_of_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hM_symm : (M : E →ₗ[ℝ] E).IsSymmetric) (hM_psd : ∀ v : E, 0 ≤ ⟪v, M v⟫_ℝ)
    (i : Fin (Module.finrank ℝ E)) :
    0 ≤ hM_symm.eigenvalues rfl i := by
  let b := hM_symm.eigenvectorBasis rfl
  have h := hM_psd (b i)
  change 0 ≤ ⟪b i, (M : E →ₗ[ℝ] E) (b i)⟫_ℝ at h
  rw [hM_symm.apply_eigenvectorBasis, real_inner_smul_right, real_inner_self_eq_norm_sq,
    b.norm_eq_one, one_pow, mul_one] at h
  exact h

private theorem abs_eigenvalue_le_of_opNorm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hM_symm : (M : E →ₗ[ℝ] E).IsSymmetric) (hM_norm : ‖M‖ ≤ 1)
    (i : Fin (Module.finrank ℝ E)) :
    |hM_symm.eigenvalues rfl i| ≤ 1 := by
  let b := hM_symm.eigenvectorBasis rfl
  have hinner : ⟪b i, M (b i)⟫_ℝ = hM_symm.eigenvalues rfl i := by
    have hb : (M : E →ₗ[ℝ] E) (b i) = hM_symm.eigenvalues rfl i • b i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM_symm.apply_eigenvectorBasis rfl i
    change ⟪b i, (M : E →ₗ[ℝ] E) (b i)⟫_ℝ = _
    rw [hb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
  rw [← hinner]
  calc
    |⟪b i, M (b i)⟫_ℝ| ≤ ‖b i‖ * ‖M (b i)‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖M‖ * ‖b i‖) :=
          mul_le_mul (b.norm_eq_one i).le (M.le_opNorm (b i)) (norm_nonneg _) zero_le_one
    _ ≤ 1 := by
          rw [b.norm_eq_one, mul_one, one_mul]
          exact hM_norm

private theorem scalar_pow_sub_succ_le_inv_e {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    |μ ^ k - μ ^ (k + 1)| ≤ (Real.exp 1 * (k : ℝ))⁻¹ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  let x : ℝ := 1 - μ
  have hx0 : 0 ≤ x := sub_nonneg.mpr hμ1
  have hμ_eq : μ = 1 - x := by dsimp [x]; ring
  have hdiff_nn : 0 ≤ μ ^ k - μ ^ (k + 1) := by
    rw [pow_succ, ← mul_one_sub]
    exact mul_nonneg (pow_nonneg hμ0 k) hx0
  rw [abs_of_nonneg hdiff_nn, pow_succ, ← mul_one_sub]
  have h1 : μ ^ k ≤ Real.exp (-((k : ℝ) * x)) := by
    have hexp : μ ≤ Real.exp (-x) := by
      have h := Real.add_one_le_exp (-x)
      linarith
    calc
      μ ^ k ≤ (Real.exp (-x)) ^ k := pow_le_pow_left₀ hμ0 hexp k
      _ = Real.exp ((k : ℝ) * (-x)) := (Real.exp_nat_mul (-x) k).symm
      _ = Real.exp (-((k : ℝ) * x)) := by ring_nf
  have h2 : Real.exp 1 * ((k : ℝ) * x) ≤ Real.exp ((k : ℝ) * x) :=
    Real.exp_one_mul_le_exp
  have hmul : μ ^ k * (Real.exp 1 * (k : ℝ) * x) ≤ 1 := by
    calc
      μ ^ k * (Real.exp 1 * (k : ℝ) * x)
          = μ ^ k * (Real.exp 1 * ((k : ℝ) * x)) := by ring
      _ ≤ Real.exp (-((k : ℝ) * x)) * Real.exp ((k : ℝ) * x) :=
            mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hek_pos : 0 < Real.exp 1 * (k : ℝ) := mul_pos (Real.exp_pos 1) hk_pos
  rw [← one_div, le_div_iff₀ hek_pos]
  calc
    μ ^ k * x * (Real.exp 1 * (k : ℝ)) = μ ^ k * (Real.exp 1 * (k : ℝ) * x) := by ring
    _ ≤ 1 := hmul

private theorem pow_apply_eigenvectorBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hM_symm : (M : E →ₗ[ℝ] E).IsSymmetric) (k : ℕ) (i : Fin (Module.finrank ℝ E)) :
    (M ^ k) (hM_symm.eigenvectorBasis rfl i) =
      hM_symm.eigenvalues rfl i ^ k • hM_symm.eigenvectorBasis rfl i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : (M : E →ₗ[ℝ] E) (hM_symm.eigenvectorBasis rfl i) =
        hM_symm.eigenvalues rfl i • hM_symm.eigenvectorBasis rfl i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM_symm.apply_eigenvectorBasis rfl i
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
    change _ • (M : E →ₗ[ℝ] E) (hM_symm.eigenvectorBasis rfl i) = _
    rw [hb, smul_smul, pow_succ', mul_comm]

/-- Repaired Source Erratum 2 (i): for any finite-dimensional self-adjoint positive semidefinite
contraction `M` and `2 ≤ n`, `‖M^{n-1} - M^n‖ ≤ (e (n - 1))⁻¹`. -/
theorem norm_pow_sub_succ_le_inv_e_of_posSemidef {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E} (hM_sa : IsSelfAdjoint M)
    (hM_psd : ∀ v : E, 0 ≤ ⟪v, M v⟫_ℝ) (hM_norm : ‖M‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖M ^ (n - 1) - M ^ n‖ ≤ (Real.exp 1 * ((n : ℝ) - 1))⁻¹ := by
  let k : ℕ := n - 1
  have hk : 1 ≤ k := Nat.le_sub_of_add_le hn
  have hk_succ : k + 1 = n := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hn)
  have hk_cast : (k : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hn), Nat.cast_one]
  let hsymm : (M : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM_sa
  let b := hsymm.eigenvectorBasis rfl
  let μ := hsymm.eigenvalues rfl
  let c : ℝ := (Real.exp 1 * (k : ℝ))⁻¹
  have hc_nn : 0 ≤ c := by positivity
  have heig_le : ∀ i, |μ i ^ k - μ i ^ (k + 1)| ≤ c := fun i ↦ by
    have h0 := eigenvalue_nonneg_of_isPositive hsymm hM_psd i
    have h1 := (abs_le.mp (abs_eigenvalue_le_of_opNorm_le hsymm hM_norm i)).2
    exact scalar_pow_sub_succ_le_inv_e h0 h1 hk
  have hop : ‖M ^ k - M ^ (k + 1)‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc_nn fun v ↦ ?_
    have hv_repr : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
    have hact : (M ^ k - M ^ (k + 1)) v =
        ∑ i, ((μ i ^ k - μ i ^ (k + 1)) * ⟪b i, v⟫_ℝ) • b i := by
      conv_lhs => rw [hv_repr, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, sub_apply, pow_apply_eigenvectorBasis hsymm k i,
        pow_apply_eigenvectorBasis hsymm (k + 1) i, ← sub_smul, smul_smul, mul_comm]
    have hnorm_sq : ‖(M ^ k - M ^ (k + 1)) v‖ ^ 2 =
        ∑ i, ((μ i ^ k - μ i ^ (k + 1)) * ⟪b i, v⟫_ℝ) ^ 2 := by
      rw [hact, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    have hparseval : ∑ i, ⟪b i, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
      have hp := b.sum_inner_mul_inner v v
      simp only [real_inner_self_eq_norm_sq] at hp
      rw [← hp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm v (b i), sq]
    have hsq_le : ‖(M ^ k - M ^ (k + 1)) v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
      calc
        ‖(M ^ k - M ^ (k + 1)) v‖ ^ 2
            = ∑ i, (μ i ^ k - μ i ^ (k + 1)) ^ 2 * ⟪b i, v⟫_ℝ ^ 2 := by
              rw [hnorm_sq]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i, c ^ 2 * ⟪b i, v⟫_ℝ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have heig_sq : (μ i ^ k - μ i ^ (k + 1)) ^ 2 ≤ c ^ 2 := by
                rw [← sq_abs (μ i ^ k - μ i ^ (k + 1))]
                exact pow_le_pow_left₀ (abs_nonneg _) (heig_le i) 2
              exact mul_le_mul_of_nonneg_right heig_sq (sq_nonneg _)
        _ = c ^ 2 * ∑ i, ⟪b i, v⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (c * ‖v‖) ^ 2 := by rw [hparseval]; ring
    exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg hc_nn (norm_nonneg v))).2
  simpa only [k, hk_succ, hk_cast, c] using hop

/-- Repaired Source Erratum 2 (ii), squared operator form: for any finite-dimensional self-adjoint
contraction `M` (not necessarily PSD) and `2 ≤ n`,
`‖M^{2(n-1)} - M^{2n}‖ ≤ (e (n - 1))⁻¹`. -/
theorem norm_sq_pow_sub_succ_le_inv_e_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E} (hM_sa : IsSelfAdjoint M)
    (hM_norm : ‖M‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖M ^ (2 * (n - 1)) - M ^ (2 * n)‖ ≤ (Real.exp 1 * ((n : ℝ) - 1))⁻¹ := by
  have hM2_sa : IsSelfAdjoint (M ^ 2) := hM_sa.pow 2
  have hM2_psd : ∀ v : E, 0 ≤ ⟪v, (M ^ 2) v⟫_ℝ := fun v ↦ by
    have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM_sa
    rw [pow_two, mul_apply_eq_comp, ← hsymm.apply_clm]
    exact real_inner_self_nonneg
  have hM2_norm : ‖M ^ 2‖ ≤ 1 :=
    (norm_pow_le' M (by decide : 0 < 2)).trans (pow_le_one₀ (norm_nonneg M) hM_norm)
  have h := norm_pow_sub_succ_le_inv_e_of_posSemidef hM2_sa hM2_psd hM2_norm hn
  simpa only [← pow_mul] using h

/-- Repaired Source Erratum 2 (ii), quadratic-form decay: for any finite-dimensional self-adjoint
contraction `M`, `1 ≤ n`, and `‖u‖ ≤ 1`,
`‖M^n u‖² - ‖M^{n+1} u‖² ≤ (e n)⁻¹`. -/
theorem norm_pow_apply_sq_sub_succ_le_inv_e_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E} (hM_sa : IsSelfAdjoint M)
    (hM_norm : ‖M‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) {u : E} (hu : ‖u‖ ≤ 1) :
    ‖(M ^ n) u‖ ^ 2 - ‖(M ^ (n + 1)) u‖ ^ 2 ≤ (Real.exp 1 * (n : ℝ))⁻¹ := by
  have hpow_symm : ∀ k : ℕ, ((M ^ k : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun k ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hM_sa.pow k)
  have hsq_eq : ∀ k : ℕ, ‖(M ^ k) u‖ ^ 2 = ⟪u, (M ^ (2 * k)) u⟫_ℝ := fun k ↦ by
    rw [← real_inner_self_eq_norm_sq, two_mul, pow_add, mul_apply_eq_comp,
      ← (hpow_symm k).apply_clm, real_inner_comm]
  rw [hsq_eq n, hsq_eq (n + 1), ← inner_sub_right, ← sub_apply]
  have hcs : ⟪u, (M ^ (2 * n) - M ^ (2 * (n + 1))) u⟫_ℝ ≤
      ‖M ^ (2 * n) - M ^ (2 * (n + 1))‖ := by
    calc
      ⟪u, (M ^ (2 * n) - M ^ (2 * (n + 1))) u⟫_ℝ
          ≤ ‖u‖ * ‖(M ^ (2 * n) - M ^ (2 * (n + 1))) u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖M ^ (2 * n) - M ^ (2 * (n + 1))‖ * ‖u‖) := by
            gcongr; exact (M ^ (2 * n) - M ^ (2 * (n + 1))).le_opNorm u
      _ ≤ 1 * (‖M ^ (2 * n) - M ^ (2 * (n + 1))‖ * 1) := by gcongr
      _ = ‖M ^ (2 * n) - M ^ (2 * (n + 1))‖ := by ring
  have hbound :=
    norm_sq_pow_sub_succ_le_inv_e_of_isSelfAdjoint hM_sa hM_norm (by omega : 2 ≤ n + 1)
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by simp
  rw [Nat.add_sub_cancel, hcast] at hbound
  exact hcs.trans hbound

end SpectralBounds

/-! ### Rank-dependent contraction bound (`lem:rank_dependent_bound`) -/

section RankDependent

private theorem trace_eq_sum_inner_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (A : E →L[ℝ] E) :
    LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) = ∑ i : Fin m, ⟪b i, A (b i)⟫_ℝ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rfl

private noncomputable def gramDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : E →L[ℝ] E) (t : ℕ) : E →L[ℝ] E :=
  (M ^ t).adjoint ∘L (M ^ t) - (M ^ (t + 1)).adjoint ∘L (M ^ (t + 1))

private theorem gramDiff_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : E →L[ℝ] E) (t : ℕ) (v : E) :
    ⟪v, gramDiff M t v⟫_ℝ = ‖(M ^ t) v‖ ^ 2 - ‖(M ^ (t + 1)) v‖ ^ 2 := by
  rw [gramDiff, sub_apply, inner_sub_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private theorem isSelfAdjoint_gramDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : E →L[ℝ] E) (t : ℕ) : IsSelfAdjoint (gramDiff M t) := by
  have hterm : ∀ A : E →L[ℝ] E, IsSelfAdjoint (A.adjoint ∘L A) := fun A ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  exact (hterm (M ^ t)).sub (hterm (M ^ (t + 1)))

private theorem gramDiff_inner_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {M : E →L[ℝ] E} (hM : ‖M‖ ≤ 1) (t : ℕ) (v : E) :
    0 ≤ ⟪v, gramDiff M t v⟫_ℝ := by
  rw [gramDiff_inner_self]
  have hstep : ‖(M ^ (t + 1)) v‖ ≤ ‖(M ^ t) v‖ := by
    rw [pow_succ', mul_apply_eq_comp]
    exact (M.le_opNorm ((M ^ t) v)).trans (mul_le_of_le_one_left (norm_nonneg _) hM)
  have hsq : ‖(M ^ (t + 1)) v‖ ^ 2 ≤ ‖(M ^ t) v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hstep 2
  linarith

private theorem gramDiff_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : E →L[ℝ] E) (t : ℕ) :
    gramDiff M (t + 1) = M.adjoint ∘L gramDiff M t ∘L M := by
  dsimp [gramDiff]
  have h1 : (M ^ (t + 1)).adjoint ∘L (M ^ (t + 1)) =
      M.adjoint ∘L ((M ^ t).adjoint ∘L (M ^ t)) ∘L M := by
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_assoc]
  have h2 : (M ^ (t + 2)).adjoint ∘L (M ^ (t + 2)) =
      M.adjoint ∘L ((M ^ (t + 1)).adjoint ∘L (M ^ (t + 1))) ∘L M := by
    rw [@pow_succ (E →L[ℝ] E) _ M (t + 1), ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_assoc]
  calc
    (M ^ (t + 1)).adjoint ∘L (M ^ (t + 1)) - (M ^ (t + 2)).adjoint ∘L (M ^ (t + 2))
        = M.adjoint ∘L ((M ^ t).adjoint ∘L (M ^ t)) ∘L M -
            M.adjoint ∘L ((M ^ (t + 1)).adjoint ∘L (M ^ (t + 1))) ∘L M :=
          congrArg₂ (· - ·) h1 h2
    _ = M.adjoint ∘L ((M ^ t).adjoint ∘L (M ^ t) - (M ^ (t + 1)).adjoint ∘L (M ^ (t + 1))) ∘L
          M := by
        rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]

private theorem trace_gramDiff_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : E →L[ℝ] E} (hM : ‖M‖ ≤ 1) :
    Antitone fun t : ℕ ↦ LinearMap.trace ℝ E (gramDiff M t : E →ₗ[ℝ] E) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hsymm : (gramDiff M t : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_gramDiff M t)
  let b := hsymm.eigenvectorBasis rfl
  let μ := hsymm.eigenvalues rfl
  have hcomm :
      LinearMap.trace ℝ E (gramDiff M (t + 1) : E →ₗ[ℝ] E) =
        LinearMap.trace ℝ E ((gramDiff M t ∘L M ∘L M.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    rw [gramDiff_succ]
    have hcomp :
        ((M.adjoint ∘L gramDiff M t ∘L M : E →L[ℝ] E) : E →ₗ[ℝ] E) =
          (M.adjoint : E →ₗ[ℝ] E) ∘ₗ ((gramDiff M t ∘L M : E →L[ℝ] E) : E →ₗ[ℝ] E) := rfl
    have hcomp2 :
        ((gramDiff M t ∘L M ∘L M.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E) =
          ((gramDiff M t ∘L M : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ₗ (M.adjoint : E →ₗ[ℝ] E) := rfl
    rw [hcomp, hcomp2, LinearMap.trace_comp_comm']
  rw [hcomm, trace_eq_sum_inner_orthonormalBasis b, trace_eq_sum_inner_orthonormalBasis b]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hμ_nn : 0 ≤ μ i := eigenvalue_nonneg_of_isPositive hsymm (gramDiff_inner_nonneg hM t) i
  have hb : (gramDiff M t : E →ₗ[ℝ] E) (b i) = μ i • b i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsymm.apply_eigenvectorBasis rfl i
  have hlhs : ⟪b i, (gramDiff M t ∘L M ∘L M.adjoint) (b i)⟫_ℝ = μ i * ‖M.adjoint (b i)‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hsymm.apply_clm]
    change ⟪(gramDiff M t : E →ₗ[ℝ] E) (b i), M (M.adjoint (b i))⟫_ℝ = _
    rw [hb, real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have hrhs : ⟪b i, gramDiff M t (b i)⟫_ℝ = μ i := by
    change ⟪b i, (gramDiff M t : E →ₗ[ℝ] E) (b i)⟫_ℝ = _
    rw [hb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
  have hadj_norm : ‖M.adjoint (b i)‖ ^ 2 ≤ 1 := by
    have h1 : ‖M.adjoint (b i)‖ ≤ 1 := by
      calc
        ‖M.adjoint (b i)‖ ≤ ‖M.adjoint‖ * ‖b i‖ := M.adjoint.le_opNorm (b i)
        _ = ‖M‖ * 1 := by rw [LinearIsometryEquiv.norm_map, b.norm_eq_one]
        _ ≤ 1 := by linarith
    exact pow_le_one₀ (norm_nonneg _) h1
  rw [hlhs, hrhs]
  exact mul_le_of_le_one_right hμ_nn hadj_norm

private theorem trace_adjoint_comp_self_le_finrank_range {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E} (hM : ‖M‖ ≤ 1) :
    LinearMap.trace ℝ E ((M.adjoint ∘L M : E →L[ℝ] E) : E →ₗ[ℝ] E) ≤
      (Module.finrank ℝ (LinearMap.range (M : E →ₗ[ℝ] E)) : ℝ) := by
  let R : Submodule ℝ E := LinearMap.range (M : E →ₗ[ℝ] E)
  let P : E →L[ℝ] E := R.starProjection
  have hP_symm : (P : E →ₗ[ℝ] E).IsSymmetric := R.starProjection_isSymmetric
  let b := hP_symm.eigenvectorBasis rfl
  let μ := hP_symm.eigenvalues rfl
  have hcomm :
      LinearMap.trace ℝ E ((M.adjoint ∘L M : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        LinearMap.trace ℝ E ((M ∘L M.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    change LinearMap.trace ℝ E ((M.adjoint : E →ₗ[ℝ] E) ∘ₗ (M : E →ₗ[ℝ] E)) =
      LinearMap.trace ℝ E ((M : E →ₗ[ℝ] E) ∘ₗ (M.adjoint : E →ₗ[ℝ] E))
    exact LinearMap.trace_comp_comm' _ _
  have hP_trace : LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) = (Module.finrank ℝ R : ℝ) := by
    have hproj : LinearMap.IsProj R (P : E →ₗ[ℝ] E) :=
      ⟨fun x ↦ R.starProjection_apply_mem x, fun x hx ↦ R.starProjection_eq_self_iff.mpr hx⟩
    exact hproj.trace
  rw [hcomm, ← hP_trace, trace_eq_sum_inner_orthonormalBasis b,
    trace_eq_sum_inner_orthonormalBasis b]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlhs : ⟪b i, (M ∘L M.adjoint) (b i)⟫_ℝ = ‖M.adjoint (b i)‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have hPb : (P : E →ₗ[ℝ] E) (b i) = μ i • b i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hP_symm.apply_eigenvectorBasis rfl i
  have hrhs : ⟪b i, P (b i)⟫_ℝ = μ i := by
    change ⟪b i, (P : E →ₗ[ℝ] E) (b i)⟫_ℝ = _
    rw [hPb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
  have hidem : μ i = 0 ∨ μ i = 1 := by
    have hP_idem : P (P (b i)) = P (b i) := by
      have hid := congrArg (fun f : E →L[ℝ] E ↦ f (b i)) (starProjection_comp_starProjection R)
      simpa using hid
    have hPPb : (P : E →ₗ[ℝ] E) ((P : E →ₗ[ℝ] E) (b i)) = (μ i * μ i) • b i := by
      rw [hPb, map_smul, hPb, smul_smul]
    have heq : (μ i * μ i) • b i = μ i • b i := by
      rw [← hPPb, ← hPb]
      exact hP_idem
    have hscal : μ i * μ i = μ i := smul_left_injective ℝ (b.toBasis.ne_zero i) heq
    have hfac : μ i * (μ i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rw [hlhs, hrhs]
  rcases hidem with h0 | h1
  · rw [h0]
    have hPb0 : P (b i) = 0 := by
      change (P : E →ₗ[ℝ] E) (b i) = 0
      rw [hPb, h0, zero_smul]
    have horth : b i ∈ Rᗮ := (Submodule.starProjection_apply_eq_zero_iff R).mp hPb0
    have hadj0 : M.adjoint (b i) = 0 := by
      refine ext_inner_right ℝ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
      exact (Submodule.mem_orthogonal R (b i)).mp horth (M x) ⟨x, rfl⟩
    simp [hadj0]
  · rw [h1]
    have hle1 : ‖M.adjoint (b i)‖ ≤ 1 := by
      calc
        ‖M.adjoint (b i)‖ ≤ ‖M.adjoint‖ * ‖b i‖ := M.adjoint.le_opNorm (b i)
        _ = ‖M‖ * 1 := by rw [LinearIsometryEquiv.norm_map, b.norm_eq_one]
        _ ≤ 1 := by linarith
    exact pow_le_one₀ (norm_nonneg _) hle1

/-- Lemma `lem:rank_dependent_bound` (`93a_general_UB.tex:85–106`): for any contraction `M` on
`EuclideanSpace ℝ (Fin d)` (`‖M‖ ≤ 1`), `1 ≤ n`, and `‖u‖ ≤ 1`,
`‖M^n u‖² - ‖M^{n+1} u‖² ≤ rank(M) / n`. -/
theorem norm_pow_sub_succ_le_rank_div {d : ℕ}
    {M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hM : ‖M‖ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    ‖(M ^ n) u‖ ^ 2 - ‖(M ^ (n + 1)) u‖ ^ 2 ≤
      (Module.finrank ℝ
        (LinearMap.range (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℝ) /
        n := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsymm : (gramDiff M n : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_gramDiff M n)
  let b := hsymm.eigenvectorBasis rfl
  let μ := hsymm.eigenvalues rfl
  have hμ_nn : ∀ i, 0 ≤ μ i := eigenvalue_nonneg_of_isPositive hsymm (gramDiff_inner_nonneg hM n)
  have htr_Bn :
      LinearMap.trace ℝ E (gramDiff M n : E →ₗ[ℝ] E) = ∑ i, μ i := by
    rw [trace_eq_sum_inner_orthonormalBasis b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb : (gramDiff M n : E →ₗ[ℝ] E) (b i) = μ i • b i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsymm.apply_eigenvectorBasis rfl i
    change ⟪b i, (gramDiff M n : E →ₗ[ℝ] E) (b i)⟫_ℝ = _
    rw [hb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
  have hquad_le_tr :
      ‖(M ^ n) u‖ ^ 2 - ‖(M ^ (n + 1)) u‖ ^ 2 ≤
        LinearMap.trace ℝ E (gramDiff M n : E →ₗ[ℝ] E) := by
    rw [← gramDiff_inner_self M n u]
    have hu_repr : u = ∑ i, ⟪b i, u⟫_ℝ • b i := (b.sum_repr' u).symm
    have hBu : gramDiff M n u = ∑ i, (μ i * ⟪b i, u⟫_ℝ) • b i := by
      conv_lhs => rw [hu_repr, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb : (gramDiff M n : E →ₗ[ℝ] E) (b i) = μ i • b i := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsymm.apply_eigenvectorBasis rfl i
      rw [map_smul]
      change ⟪b i, u⟫_ℝ • (gramDiff M n : E →ₗ[ℝ] E) (b i) = _
      rw [hb, smul_smul, mul_comm]
    have hinner_eq : ⟪u, gramDiff M n u⟫_ℝ = ∑ i, μ i * ⟪b i, u⟫_ℝ ^ 2 := by
      calc
        ⟪u, gramDiff M n u⟫_ℝ
            = ⟪∑ i, ⟪b i, u⟫_ℝ • b i, ∑ i, (μ i * ⟪b i, u⟫_ℝ) • b i⟫_ℝ :=
              congrArg₂ (fun x y ↦ ⟪x, y⟫_ℝ) hu_repr hBu
        _ = ∑ i, starRingEnd ℝ ⟪b i, u⟫_ℝ * (μ i * ⟪b i, u⟫_ℝ) := b.orthonormal.inner_sum _ _ _
        _ = ∑ i, μ i * ⟪b i, u⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [conj_trivial]
            ring
    have hparseval : ∑ i, ⟪b i, u⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
      have hp := b.sum_inner_mul_inner u u
      simp only [real_inner_self_eq_norm_sq] at hp
      rw [← hp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm u (b i), sq]
    rw [hinner_eq, htr_Bn]
    calc
      ∑ i, μ i * ⟪b i, u⟫_ℝ ^ 2
          ≤ ∑ i, (∑ j, μ j) * ⟪b i, u⟫_ℝ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : μ i ≤ ∑ j, μ j :=
              Finset.single_le_sum (fun j _ ↦ hμ_nn j) (Finset.mem_univ i)
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (∑ j, μ j) * ∑ i, ⟪b i, u⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (∑ j, μ j) * ‖u‖ ^ 2 := by rw [hparseval]
      _ ≤ (∑ j, μ j) * 1 := by
            refine mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg u) hu)
              (Finset.sum_nonneg fun j _ ↦ hμ_nn j)
      _ = ∑ j, μ j := mul_one _
  have htr_sum :
      (n : ℝ) * LinearMap.trace ℝ E (gramDiff M n : E →ₗ[ℝ] E) ≤
        LinearMap.trace ℝ E ((M.adjoint ∘L M : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    have hanti := trace_gramDiff_antitone hM
    have hn_le_sum :
        (n : ℝ) * LinearMap.trace ℝ E (gramDiff M n : E →ₗ[ℝ] E) ≤
          ∑ t ∈ Finset.range n, LinearMap.trace ℝ E (gramDiff M (t + 1) : E →ₗ[ℝ] E) := by
      calc
        (n : ℝ) * LinearMap.trace ℝ E (gramDiff M n : E →ₗ[ℝ] E)
            = ∑ _ ∈ Finset.range n, LinearMap.trace ℝ E (gramDiff M n : E →ₗ[ℝ] E) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range n, LinearMap.trace ℝ E (gramDiff M (t + 1) : E →ₗ[ℝ] E) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              exact hanti (Nat.succ_le_of_lt (Finset.mem_range.mp ht))
    have hterm_tr : ∀ t : ℕ,
        LinearMap.trace ℝ E (gramDiff M t : E →ₗ[ℝ] E) =
          LinearMap.trace ℝ E (((M ^ t).adjoint ∘L (M ^ t) : E →L[ℝ] E) : E →ₗ[ℝ] E) -
            LinearMap.trace ℝ E
              (((M ^ (t + 1)).adjoint ∘L (M ^ (t + 1)) : E →L[ℝ] E) : E →ₗ[ℝ] E) := fun t ↦ by
      rw [gramDiff, ContinuousLinearMap.toLinearMap_sub, map_sub]
    have htele :
        ∑ t ∈ Finset.range n, LinearMap.trace ℝ E (gramDiff M (t + 1) : E →ₗ[ℝ] E) =
          LinearMap.trace ℝ E ((M.adjoint ∘L M : E →L[ℝ] E) : E →ₗ[ℝ] E) -
            LinearMap.trace ℝ E
              (((M ^ (n + 1)).adjoint ∘L (M ^ (n + 1)) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      simp_rw [hterm_tr]
      rw [Finset.sum_range_sub'
        (fun t ↦ LinearMap.trace ℝ E
          (((M ^ (t + 1)).adjoint ∘L (M ^ (t + 1)) : E →L[ℝ] E) : E →ₗ[ℝ] E)) n,
        zero_add, pow_one]
    have htail_nn :
        0 ≤ LinearMap.trace ℝ E
          (((M ^ (n + 1)).adjoint ∘L (M ^ (n + 1)) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      rw [trace_eq_sum_inner_orthonormalBasis (stdOrthonormalBasis ℝ E)]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      exact real_inner_self_nonneg
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have htr_rank :
      LinearMap.trace ℝ E (gramDiff M n : E →ₗ[ℝ] E) ≤
        (Module.finrank ℝ (LinearMap.range (M : E →ₗ[ℝ] E)) : ℝ) / n := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact htr_sum.trans (trace_adjoint_comp_self_le_finrank_range hM)
  exact hquad_le_tr.trans htr_rank

/-- Ambient-dimension bound from `lem:rank_dependent_bound`: for any contraction `M` on
`EuclideanSpace ℝ (Fin d)` (`‖M‖ ≤ 1`), `1 ≤ n`, and `‖u‖ ≤ 1`,
`‖M^n u‖² - ‖M^{n+1} u‖² ≤ d / n`. -/
theorem norm_pow_sub_succ_le_dim_div {d : ℕ}
    {M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hM : ‖M‖ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    ‖(M ^ n) u‖ ^ 2 - ‖(M ^ (n + 1)) u‖ ^ 2 ≤ (d : ℝ) / n := by
  have hle :
      Module.finrank ℝ
          (LinearMap.range (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) ≤
        d := by
    calc
      Module.finrank ℝ
          (LinearMap.range (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
      _ = d := finrank_euclideanSpace_fin
  have hdiv :
      (Module.finrank ℝ
          (LinearMap.range (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) :
          ℝ) / n ≤ (d : ℝ) / n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg n)
  exact (norm_pow_sub_succ_le_rank_div hM hn hu).trans hdiv

end RankDependent

end Papers.arxiv_2205_09588
