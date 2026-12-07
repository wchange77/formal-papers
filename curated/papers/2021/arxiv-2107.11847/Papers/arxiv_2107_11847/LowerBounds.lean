module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Shutty, Mary Wootters, "Low-bandwidth
   recovery of linear functions of Reed-Solomon-encoded data", arXiv:2107.11847 (v1),
   https://arxiv.org/abs/2107.11847, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.117. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MDSCoveringRadius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2107_11847.LinearSchemes

/-!
# Bandwidth Lower Bounds for Linear Evaluation Schemes

This module formalizes Appendix A (`lb.tex`) of Shutty and Wootters (*Low-bandwidth recovery of
linear functions of Reed-Solomon-encoded data*, `arXiv:2107.11847v1`), together with sharpness
counterexamples documenting boundary assumptions omitted in the paper:

1. **Non-maximality of Reed–Solomon codes (`IsMaximalMDSMatrix`, `not_isMaximalMDSMatrix_rs`)**:
   Fact 17, proving that no Reed–Solomon generator matrix `grsVandermonde α 1 k`
   (`1 ≤ k ≤ n ≤ Q`) is maximally MDS: if `n < Q` it extends by appending an unused evaluation
   point in `F`, and if `n = Q` it extends to the doubly-extended Reed–Solomon code by appending the
   column `(0, …, 0, 1)ᵀ`.
2. **General linear-code lower bound (`proposition_lb`, `proposition_lb_bandwidth`)**:
   Proposition 19, bounding the base-field symbol cost `∑ j, dim_B(V_j)` and bit bandwidth
   of any linear evaluation scheme for `(G, p)` in terms of `d^* = min_{y ∈ C^⊥} Δ(w, y)`:
   `b ≥ n * log_q(1 / (1 - (1 - 1/Q) * d^* / n))`.
3. **Lower bounds for non-maximal MDS codes (`observation_nonmax_lb_symbolCost`,
   `observation_nonmax_lb`, `observation_nonmax_lb_bandwidth`)**: Observation 18,
   proving that for `k < n` and any non-maximal MDS generator matrix `G` (in particular, any
   Reed–Solomon code with `1 ≤ k < n`), every linear evaluation scheme for all linear functions has
   bandwidth at least `max(k + t - 1, t * n / (n - k + 1), n * log_q(n / (n - k + 1)))`.

Corollary MDS / Reed–Solomon covering-radius lower bounds (Corollary 20) and boundary sharpness
counterexamples are formalized in `Papers.arxiv_2107_11847.MDSCorollaries`.

## Main declarations

* `Papers.arxiv_2107_11847.IsMaximalMDSMatrix`,
  `Papers.arxiv_2107_11847.not_isMaximalMDSMatrix_rs`: non-maximality of Reed–Solomon codes
  (Fact 17).
* `Papers.arxiv_2107_11847.proposition_lb`,
  `Papers.arxiv_2107_11847.proposition_lb_bandwidth`: general linear-code bandwidth lower bound
  (Proposition 19).
* `Papers.arxiv_2107_11847.observation_nonmax_lb_symbolCost`,
  `Papers.arxiv_2107_11847.observation_nonmax_lb`,
  `Papers.arxiv_2107_11847.observation_nonmax_lb_bandwidth`: symbol-cost and bit-bandwidth
  three-branch lower bounds for non-maximal MDS codes (Observation 18).

## Source correspondence

* `lb.tex:3-7` (Fact 17): `IsMaximalMDSMatrix`, `not_isMaximalMDSMatrix_rs`.
* `lb.tex:15-21` (Observation 18): `observation_nonmax_lb_symbolCost`,
  `observation_nonmax_lb`, `observation_nonmax_lb_bandwidth`.
* `lb.tex:26-34, 64-93` (Proposition 19): `proposition_lb`, `proposition_lb_bandwidth`.

## Formalization notes

* `lb.tex:15-21` (Observation 18): requires `k < n` (`1 ≤ k` holds automatically from `IsMDS`);
  disproved at `k = n = 5, Q = 4` (`[5, 5, 1]_4` identity code has `b = 10 < 5 * log_2 5`) in
  `Papers.arxiv_2107_11847.MDSCorollaries`.
-/

public section

open Finset Function InformationTheory Matrix Polynomial Set Submodule TauCeti
open scoped Matrix

namespace Papers.arxiv_2107_11847

/-! ### Non-Maximality of Reed–Solomon Codes (Fact 17) -/

section NonMaximalMDS

/-- An MDS generator matrix `G : Matrix (Fin k) ι F` is **maximal** if there is no column vector
`g : Fin k → F` such that extending `G` by `g` yields an MDS code on `Option ι` (`lb.tex:3`). -/
@[expose] def IsMaximalMDSMatrix {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {k : ℕ}
    (G : Matrix (Fin k) ι F) : Prop :=
  IsMDS G.generatedBy ∧
    ∀ g : Fin k → F,
      let G' : Matrix (Fin k) (Option ι) F := Matrix.of fun i j ↦ Option.elim j (g i) (G i)
      ¬ IsMDS G'.generatedBy

/-- Equivalence characterization of `IsMaximalMDSMatrix`. -/
@[simp, grind =]
theorem isMaximalMDSMatrix_iff {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {k : ℕ}
    (G : Matrix (Fin k) ι F) :
    IsMaximalMDSMatrix G ↔
      IsMDS G.generatedBy ∧
        ∀ g : Fin k → F,
          ¬ IsMDS (Matrix.of fun i (j : Option ι) ↦ Option.elim j (g i) (G i)).generatedBy :=
  Iff.rfl

/-- Helper lemma: for any `P : F[X]` with `P ≠ 0` and `P.natDegree ≤ d`, the number of elements
`j : ι` with `P.eval (α j) ≠ 0` (for injective `α : ι → F`) is at least `Fintype.card ι - d`. -/
private lemma card_sub_le_card_eval_ne_zero
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α)
    {P : F[X]} (hP0 : P ≠ 0) {d : ℕ} (hdeg : P.natDegree ≤ d) :
    Fintype.card ι - d ≤ (Finset.univ.filter fun j : ι ↦ P.eval (α j) ≠ 0).card := by
  let S₀ : Finset ι := Finset.univ.filter fun j : ι ↦ P.eval (α j) = 0
  let S₁ : Finset ι := Finset.univ.filter fun j : ι ↦ P.eval (α j) ≠ 0
  have hpart : S₀.card + S₁.card = Fintype.card ι := by
    simpa [S₀, S₁] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (p := fun j : ι ↦ P.eval (α j) = 0)
  have hroots : S₀.card ≤ P.natDegree := by
    have hinj : Set.InjOn α (S₀ : Set ι) := hα.injOn
    have hmap_card : (S₀.image α).card = S₀.card := Finset.card_image_of_injOn hinj
    have hsub : S₀.image α ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      exact (Finset.mem_filter.mp hj).2
    calc
      S₀.card = (S₀.image α).card := hmap_card.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hS₀_le : S₀.card ≤ d := hroots.trans hdeg
  change Fintype.card ι - d ≤ S₁.card
  omega

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- **Fact 17**: Reed–Solomon generator matrices `grsVandermonde α 1 k`
(`1 ≤ k ≤ n ≤ |F|`, `α` injective) are never maximal MDS matrices. -/
theorem not_isMaximalMDSMatrix_rs
    {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    ¬ IsMaximalMDSMatrix (grsVandermonde α 1 k) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro ⟨_, hnot⟩
  by_cases hlt : Fintype.card ι < Fintype.card F
  · have hrange_card : (Finset.univ.image α).card < (Finset.univ : Finset F).card := by
      rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Finset.card_univ]
      exact hlt
    obtain ⟨a, -, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hrange_card
    have ha_range : ∀ j : ι, α j ≠ a := fun j hja ↦
      ha_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hja⟩)
    let α' : Option ι → F := fun u ↦ Option.elim u a α
    have hα' : Function.Injective α' := by
      intro u v huv
      cases u with
      | none =>
          cases v with
          | none => rfl
          | some j => exact False.elim (ha_range j huv.symm)
      | some i =>
          cases v with
          | none => exact False.elim (ha_range i huv)
          | some j => exact congrArg some (hα huv)
    let g : Fin k → F := fun i ↦ a ^ (i : ℕ)
    have hG'_eq :
        (Matrix.of fun i j ↦ Option.elim j (g i) (grsVandermonde α 1 k i)) =
          grsVandermonde α' 1 k := by
      ext i u
      cases u <;> simp [α', g, grsVandermonde_apply]
    refine hnot g ?_
    rw [hG'_eq, generatedBy_grsVandermonde]
    exact isMDS_grsCode hα' 1 hk1 (by simp; omega)
  · let g : Fin k → F := Pi.single ⟨k - 1, by omega⟩ 1
    let G' : Matrix (Fin k) (Option ι) F :=
      Matrix.of fun i j ↦ Option.elim j (g i) (grsVandermonde α 1 k i)
    refine hnot g ?_
    let i₀ : Fin k := ⟨0, hk1⟩
    have hG'_ne_bot : G'.generatedBy ≠ ⊥ := by
      intro hbot
      have hrow : G'.row i₀ ∈ G'.generatedBy := by
        rw [Matrix.mem_generatedBy_iff]
        refine ⟨Pi.single i₀ 1, ?_⟩
        ext u
        simp [Matrix.vecMul_apply, dotProduct, Matrix.row_apply, Pi.single_apply]
      rw [hbot, Submodule.mem_bot] at hrow
      have h0 := congrFun hrow (some (Fintype.equivFin ι |>.symm ⟨0, by omega⟩))
      simp [G', i₀, grsVandermonde_apply] at h0
    have hG'_rank : Module.finrank F G'.generatedBy = k := by
      have hli : LinearIndependent F G'.row := by
        rw [Fintype.linearIndependent_iff]
        intro a ha r
        have hli_rs := linearIndependent_row_grsVandermonde hα 1 hkn
        refine Fintype.linearIndependent_iff.mp hli_rs a ?_ r
        ext j
        have hj := congrFun ha (some j)
        simpa [G', Finset.sum_apply] using hj
      rw [Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
        finrank_span_eq_card hli, Fintype.card_fin]
    rw [isMDS_iff_forall_ncard_support_gt hG'_ne_bot, hG'_rank, Fintype.card_option]
    intro c hc hc0
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    let P : F[X] := ∑ r : Fin k, Polynomial.C (a r) * X ^ (r : ℕ)
    have hcoeff_P : ∀ r : Fin k, P.coeff (r : ℕ) = a r := by
      intro r
      dsimp only [P]
      rw [poly_finset_sum_coeff, Finset.sum_eq_single r
        (fun s _ hsr ↦ by simp [Ne.symm (Fin.val_ne_of_ne hsr)])
        (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
      simp
    have hP0 : P ≠ 0 := by
      intro hP
      apply hc0
      have ha0 : a = 0 := funext fun r ↦ by
        rw [← hcoeff_P r, hP, Polynomial.coeff_zero, Pi.zero_apply]
      simp [ha0]
    have hdeg_P : P.natDegree ≤ k - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      dsimp only [P]
      rw [poly_finset_sum_coeff]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr_ne : n ≠ (r : ℕ) := by omega
      simp [hr_ne]
    have hval_none : (a ᵥ* G') none = a ⟨k - 1, by omega⟩ := by
      simp [Matrix.vecMul_apply, dotProduct, G', g, Pi.single_apply]
    have hval_some : ∀ j : ι, (a ᵥ* G') (some j) = P.eval (α j) := by
      intro j
      simp [Matrix.vecMul_apply, dotProduct, G', grsVandermonde_apply, P, Polynomial.eval_finsetSum]
    let S₁ : Finset ι := Finset.univ.filter fun j : ι ↦ P.eval (α j) ≠ 0
    have hsub_some : (S₁.image some : Set (Option ι)) ⊆ Function.support (a ᵥ* G') := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      rw [Function.mem_support, hval_some]
      exact (Finset.mem_filter.mp hj).2
    by_cases hak : a ⟨k - 1, by omega⟩ = 0
    · have hk2 : 2 ≤ k := by
        by_contra hk2
        have hk_eq1 : k = 1 := by omega
        subst hk_eq1
        apply hP0
        have ha0 : a = 0 := funext fun r ↦ by
          fin_cases r
          simpa using hak
        simp [P, ha0]
      have hdeg_lt : P.natDegree ≤ k - 2 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        by_cases hnk : n = k - 1
        · subst hnk
          have hidx : (⟨k - 1, by omega⟩ : Fin k).1 = k - 1 := rfl
          rw [← hidx, hcoeff_P, hak]
        · dsimp only [P]
          rw [poly_finset_sum_coeff]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hr_ne : n ≠ (r : ℕ) := by omega
          simp [hr_ne]
      have hcard_S₁ : Fintype.card ι - (k - 2) ≤ S₁.card :=
        card_sub_le_card_eval_ne_zero hα hP0 hdeg_lt
      have hcard_supp : (S₁.image some).card ≤ (Function.support (a ᵥ* G')).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub_some (Set.toFinite _)
      rw [Finset.card_image_of_injective _ (Option.some_injective ι)] at hcard_supp
      omega
    · have hmem_none : none ∈ Function.support (a ᵥ* G') := by
        rw [Function.mem_support, hval_none]; exact hak
      have hunion_sub : ((insert none (S₁.image some) : Finset (Option ι)) : Set (Option ι)) ⊆
          Function.support (a ᵥ* G') := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hmem_none
        · exact hsub_some hu'
      have hcard_S₁ : Fintype.card ι - (k - 1) ≤ S₁.card :=
        card_sub_le_card_eval_ne_zero hα hP0 hdeg_P
      have hcard_supp :
          (insert none (S₁.image some) : Finset (Option ι)).card ≤
            (Function.support (a ᵥ* G')).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hunion_sub (Set.toFinite _)
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective ι)] at hcard_supp
      omega

end NonMaximalMDS

/-! ### General Linear-Code Lower Bound (Proposition 19) -/

section GeneralLowerBound

/-- **Proposition 19 (symbol-cost form)**: for a linear code generated by `G` over
`F / B` (`|B| = q`, `[F : B] = t`, `|F| = Q = q^t`), any linear evaluation scheme `V` for
`p = G *ᵥ w` satisfies
`∑ j, dim_B(V_j) ≥ n * log_q(1 / (1 - (1 - 1/Q) * d^* / n))`,
where `d^* ≤ min_{y ∈ C^⊥} Δ(w, y)`. -/
theorem proposition_lb
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Fintype F] [Algebra B F] [DecidableEq F]
    [Fintype ι]
    {G : Matrix (Fin k) ι F} {ζ : Module.Basis τ B F}
    {p : Fin k → F} {V : ι → Submodule B F}
    (hV : IsLinearEvaluationSchemeFor B G ζ p V)
    {w : ι → F} (hw : G *ᵥ w = p)
    {dStar : ℕ} (hdStar : ∀ y ∈ G.generatedBy.euclideanDual, dStar ≤ hammingDist w y) :
    let q := Fintype.card B
    let Q := Fintype.card F
    let n := Fintype.card ι
    (n : ℝ) * Real.logb (q : ℝ)
        (1 / (1 - (1 - 1 / (Q : ℝ)) * ((dStar : ℝ) / (n : ℝ)))) ≤
      ((linearSchemeSymbolCost V : ℕ) : ℝ) := by
  classical
  have _ : Finite τ := Module.Finite.finite_basis ζ
  let _ : Fintype τ := Fintype.ofFinite τ
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := Fintype.card F
  set n : ℕ := Fintype.card ι
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have ht_eq : Fintype.card τ = t := (Module.finrank_eq_card_basis ζ).symm
  have hQ_eq : Q = q ^ t := by
    dsimp only [Q, q, t]
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := B) (V := F),
      Nat.card_eq_fintype_card]
  have ht_pos : 1 ≤ t := by
    have hQ2 : 2 ≤ Q := Nat.succ_le_of_lt Fintype.one_lt_card
    by_contra ht0
    have ht_zero : t = 0 := by omega
    rw [hQ_eq, ht_zero, pow_zero] at hQ2
    omega
  have hQ2 : 2 ≤ Q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_gt1 : (1 : ℝ) < (Q : ℝ) := Nat.one_lt_cast.mpr (by omega)
  rcases eq_or_ne n 0 with hn0 | hn_ne
  · simp [hn0]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
  obtain ⟨w₀, hw₀, hV₀⟩ := (isLinearEvaluationSchemeFor_iff B G ζ p V).mp hV
  have hw_diff_dual : w - w₀ ∈ G.generatedBy.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro x hx
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    have hdot : (a ᵥ* G) ⬝ᵥ (w - w₀) = a ⬝ᵥ (G *ᵥ (w - w₀)) := by
      simp only [Matrix.vecMul_apply, Matrix.mulVec_apply, dotProduct, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.row_apply, Matrix.col_apply]
      ring
    rw [hdot, Matrix.mulVec_sub, hw, hw₀, sub_self, dotProduct_zero]
  have hVw : ∀ i : τ,
      ζ i • w ∈ G.generatedBy.euclideanDual.restrictScalars B ⊔ Submodule.pi Set.univ V := by
    intro i
    have hdecomp : ζ i • w = ζ i • (w - w₀) + ζ i • w₀ := by rw [← smul_add, sub_add_cancel]
    rw [hdecomp]
    have hdiff_mem : ζ i • (w - w₀) ∈ G.generatedBy.euclideanDual.restrictScalars B :=
      G.generatedBy.euclideanDual.smul_mem (ζ i) hw_diff_dual
    obtain ⟨y₀, hy₀, v₀, hv₀, hzyv₀⟩ := Submodule.mem_sup.mp (hV₀ i)
    refine Submodule.mem_sup.mpr ⟨ζ i • (w - w₀) + y₀, Submodule.add_mem _ hdiff_mem hy₀,
      v₀, hv₀, ?_⟩
    rw [add_assoc, hzyv₀]
  choose y hy v hv hzyv using fun i : τ ↦ Submodule.mem_sup.mp (hVw i)
  have hy_dual : ∀ i : τ, y i ∈ G.generatedBy.euclideanDual := fun i ↦ hy i
  have hv_mem : ∀ (i : τ) (j : ι), v i j ∈ V j :=
    fun i j ↦ Submodule.mem_pi.mp (hv i) j (Set.mem_univ j)
  let ζc : (τ → B) → F := fun c ↦ ∑ i : τ, c i • ζ i
  let yc : (τ → B) → (ι → F) := fun c ↦ ∑ i : τ, c i • y i
  have hyc_dual : ∀ c : τ → B, yc c ∈ G.generatedBy.euclideanDual := by
    intro c
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← algebraMap_smul F (c i) (y i)]
    exact G.generatedBy.euclideanDual.smul_mem (algebraMap B F (c i)) (hy_dual i)
  have hζc_ne : ∀ c : τ → B, c ≠ 0 → ζc c ≠ 0 := by
    intro c hc h0
    apply hc
    ext i
    exact Fintype.linearIndependent_iff.mp ζ.linearIndependent c h0 i
  let φ : ∀ j : ι, (τ → B) →ₗ[B] V j := fun j ↦
    { toFun := fun c ↦ ⟨∑ i : τ, c i • v i j, Submodule.sum_mem _ fun i _ ↦
        (V j).smul_mem (c i) (hv_mem i j)⟩
      map_add' := fun c₁ c₂ ↦ by
        ext
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext
        simp [smul_smul, Finset.smul_sum] }
  have hφ_eq : ∀ (c : τ → B) (j : ι),
      ((φ j c : V j) : F) = ζc c * w j - yc c j := by
    intro c j
    have hsum : ∑ i : τ, c i • (y i + v i) = ∑ i : τ, c i • (ζ i • w) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hzyv i]
    have hcoord := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      at hcoord
    have hright : ∑ i : τ, c i • (ζ i • w j) = ζc c * w j := by
      simp [ζc, Algebra.smul_def, Finset.sum_mul, mul_assoc]
    rw [hright] at hcoord
    change ∑ i : τ, c i • v i j = ζc c * w j - yc c j
    have hyj : yc c j = ∑ i : τ, c i • y i j := by simp [yc, Finset.sum_apply]
    rw [hyj, ← hcoord, add_sub_cancel_left]
  have hker_card : ∀ j : ι,
      (Q : ℝ) * (q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ)) ≤
        (Fintype.card (LinearMap.ker (φ j)) : ℝ) := by
    intro j
    have hcard_dom : Fintype.card (τ → B) = Q := by
      rw [Fintype.card_fun, ht_eq, hQ_eq]
    have hquot : Fintype.card (τ → B) =
        Fintype.card ((τ → B) ⧸ LinearMap.ker (φ j)) * Fintype.card (LinearMap.ker (φ j)) := by
      have hnat := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (φ j))
      simpa only [Nat.card_eq_fintype_card, mul_comm] using hnat
    have hrange_le : Fintype.card ((τ → B) ⧸ LinearMap.ker (φ j)) ≤ Fintype.card (V j) := by
      rw [Fintype.card_congr (LinearMap.quotKerEquivRange (φ j)).toEquiv]
      exact Fintype.card_le_of_injective _ Subtype.val_injective
    have hcard_Vj : Fintype.card (V j) = q ^ Module.finrank B (V j) := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := B) (V := V j),
        Nat.card_eq_fintype_card]
    have hnat_le : Q ≤ Fintype.card (LinearMap.ker (φ j)) * q ^ Module.finrank B (V j) := by
      rw [← hcard_dom, hquot, mul_comm]
      exact Nat.mul_le_mul_left _ (hrange_le.trans (le_of_eq hcard_Vj))
    have hreal_le : (Q : ℝ) ≤
        (Fintype.card (LinearMap.ker (φ j)) : ℝ) * ((q : ℝ) ^ Module.finrank B (V j)) := by
      exact_mod_cast hnat_le
    rw [Real.rpow_neg (le_of_lt hq_pos), Real.rpow_natCast, mul_inv_le_iff₀
      (pow_pos hq_pos _)]
    exact hreal_le
  have hsum_zeros :
      ∑ c : τ → B, ((Finset.univ.filter fun j : ι ↦ ζc c * w j = yc c j).card : ℝ) =
        ∑ j : ι, (Fintype.card (LinearMap.ker (φ j)) : ℝ) := by
    have hnat :
        ∑ c : τ → B, (Finset.univ.filter fun j : ι ↦ ζc c * w j = yc c j).card =
          ∑ j : ι, Fintype.card (LinearMap.ker (φ j)) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hker_eq :
          (Finset.univ.filter fun c : τ → B ↦ ζc c * w j = yc c j).card =
            Fintype.card (LinearMap.ker (φ j)) := by
        rw [Fintype.card_of_subtype]
        intro c
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ c), LinearMap.mem_ker,
          Subtype.ext_iff, ZeroMemClass.coe_zero, hφ_eq, sub_eq_zero]
      rw [← hker_eq, Finset.card_filter]
    exact_mod_cast hnat
  set bSym : ℕ := linearSchemeSymbolCost V
  have hbSym_def : bSym = ∑ j : ι, Module.finrank B (V j) := linearSchemeSymbolCost_def V
  have ham_gm :
      (n : ℝ) * (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ))) ≤
        ∑ j : ι, (q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ)) := by
    have hsum_w : ∑ _i : ι, (1 : ℝ) / (n : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1
      exact mul_one_div_cancel (ne_of_gt hn_pos)
    have hge := Real.geom_mean_le_arith_mean (Finset.univ : Finset ι)
      (fun _ : ι ↦ (1 : ℝ) / (n : ℝ))
      (fun j : ι ↦ (q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ)))
      (fun _ _ ↦ by positivity)
      (by linarith [hsum_w])
      (fun _ _ ↦ Real.rpow_nonneg (le_of_lt hq_pos) _)
    have hprod :
        ∏ j : ι, ((q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ))) ^ ((1 : ℝ) / (n : ℝ)) =
          (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ))) := by
      have hterm : ∀ j : ι,
          ((q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ))) ^ ((1 : ℝ) / (n : ℝ)) =
            (q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ) * ((1 : ℝ) / (n : ℝ))) :=
        fun j ↦ (Real.rpow_mul (le_of_lt hq_pos) _ _).symm
      simp_rw [hterm, ← Real.rpow_sum_of_pos hq_pos, ← Finset.sum_mul]
      congr 1
      have hsum_neg :
          ∑ j : ι, -((Module.finrank B (V j) : ℕ) : ℝ) = -(bSym : ℝ) := by
        rw [Finset.sum_neg_distrib, hbSym_def, Nat.cast_sum]
      rw [hsum_neg]
      ring
    rw [hprod, ← Finset.mul_sum, hsum_w, inv_one, Real.rpow_one, div_one] at hge
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hn_pos)
    have hcancel : (n : ℝ) * ((1 : ℝ) / (n : ℝ) *
        ∑ j : ι, (q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ))) =
        ∑ j : ι, (q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hn_pos]
    rwa [hcancel] at hmul
  have hsum_lower :
      (Q : ℝ) * (n : ℝ) * (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ))) ≤
        ∑ c : τ → B, ((Finset.univ.filter fun j : ι ↦ ζc c * w j = yc c j).card : ℝ) := by
    calc
      (Q : ℝ) * (n : ℝ) * (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ)))
          = (Q : ℝ) * ((n : ℝ) * (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ)))) := by ring
      _ ≤ (Q : ℝ) * ∑ j : ι, (q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left ham_gm (le_of_lt hQ_pos)
      _ = ∑ j : ι, (Q : ℝ) * (q : ℝ) ^ (-((Module.finrank B (V j) : ℕ) : ℝ)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j : ι, (Fintype.card (LinearMap.ker (φ j)) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hker_card j
      _ = ∑ c : τ → B, ((Finset.univ.filter fun j : ι ↦ ζc c * w j = yc c j).card : ℝ) :=
          hsum_zeros.symm
  have hdist_sum :
      ∑ c : τ → B, (hammingDist (ζc c • w) (yc c) : ℝ) ≤
        (Q : ℝ) * (n : ℝ) * (1 - (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ)))) := by
    have hcomp : ∀ c : τ → B,
        (hammingDist (ζc c • w) (yc c) : ℝ) +
          ((Finset.univ.filter fun j : ι ↦ ζc c * w j = yc c j).card : ℝ) = (n : ℝ) := by
      intro c
      have hnat :
          hammingDist (ζc c • w) (yc c) +
            (Finset.univ.filter fun j : ι ↦ ζc c * w j = yc c j).card = n := by
        simpa [hammingDist] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset ι)) (p := fun j : ι ↦ ζc c * w j ≠ yc c j)
      exact_mod_cast hnat
    have htot :
        (∑ c : τ → B, (hammingDist (ζc c • w) (yc c) : ℝ)) +
          (∑ c : τ → B, ((Finset.univ.filter fun j : ι ↦ ζc c * w j = yc c j).card : ℝ)) =
          (Q : ℝ) * (n : ℝ) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hcomp]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ht_eq, ← hQ_eq, nsmul_eq_mul]
    linarith
  have hdStar_le_n : dStar ≤ n := by
    have h0 := hdStar 0 (G.generatedBy.euclideanDual.zero_mem)
    exact h0.trans (hammingDist_le_card_fintype)
  have hnonzero_sum :
      ((Q - 1 : ℕ) : ℝ) * (dStar : ℝ) ≤
        ∑ c : τ → B, (hammingDist (ζc c • w) (yc c) : ℝ) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (τ → B))
      (fun c : τ → B ↦ (hammingDist (ζc c • w) (yc c) : ℝ)) (Finset.mem_univ (0 : τ → B))
    have hzero_term : (hammingDist (ζc 0 • w) (yc 0) : ℝ) = 0 := by
      have h0 : ζc 0 • w = yc 0 := by simp [ζc, yc]
      simp [h0]
    rw [← hsplit, hzero_term, zero_add]
    have herase_card : ((Finset.univ : Finset (τ → B)).erase 0).card = Q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        ht_eq, hQ_eq]
    calc
      ((Q - 1 : ℕ) : ℝ) * (dStar : ℝ)
          = ∑ _c ∈ (Finset.univ : Finset (τ → B)).erase 0, (dStar : ℝ) := by
              rw [Finset.sum_const, herase_card, nsmul_eq_mul]
      _ ≤ ∑ c ∈ (Finset.univ : Finset (τ → B)).erase 0, (hammingDist (ζc c • w) (yc c) : ℝ) := by
              refine Finset.sum_le_sum fun c hc ↦ ?_
              have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
              have hζ_ne : ζc c ≠ 0 := hζc_ne c hc_ne
              have hscale :
                  hammingDist (ζc c • w) (yc c) = hammingDist w ((ζc c)⁻¹ • yc c) := by
                simp only [hammingDist, Pi.smul_apply, smul_eq_mul]
                refine Finset.card_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_
                · intro j hj
                  rw [Finset.mem_filter] at hj ⊢
                  refine ⟨hj.1, fun hne ↦ hj.2 ?_⟩
                  rw [hne, mul_inv_cancel_left₀ hζ_ne]
                · intro j hj
                  refine ⟨j, ?_, rfl⟩
                  rw [Finset.mem_filter] at hj ⊢
                  refine ⟨hj.1, fun hne ↦ hj.2 ?_⟩
                  rw [← hne, inv_mul_cancel_left₀ hζ_ne]
              rw [hscale]
              exact Nat.cast_le.mpr (hdStar _ (G.generatedBy.euclideanDual.smul_mem _ (hyc_dual c)))
  have hQ_sub : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hQ_sub] at hnonzero_sum
  have hQ1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by linarith
  have hkey : (dStar : ℝ) / (n : ℝ) ≤
      ((Q : ℝ) / ((Q : ℝ) - 1)) * (1 - (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ)))) := by
    rw [div_le_iff₀ hn_pos]
    have h1 : ((Q : ℝ) - 1) * (dStar : ℝ) ≤
        (Q : ℝ) * (n : ℝ) * (1 - (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ)))) :=
      le_trans hnonzero_sum hdist_sum
    have h3 : ((Q : ℝ) - 1) * (((Q : ℝ) / ((Q : ℝ) - 1)) *
        (1 - (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ)))) * (n : ℝ)) =
        (Q : ℝ) * (n : ℝ) * (1 - (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ)))) := by
      field_simp [ne_of_gt hQ1_pos]
    nlinarith
  have h1Q_nonneg : 0 ≤ 1 - 1 / (Q : ℝ) := by
    have : 1 / (Q : ℝ) ≤ 1 := (div_le_one hQ_pos).mpr (by exact_mod_cast (by omega : 1 ≤ Q))
    linarith
  have hq_pow_le : (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ))) ≤
      1 - (1 - 1 / (Q : ℝ)) * ((dStar : ℝ) / (n : ℝ)) := by
    have h1 : (1 - 1 / (Q : ℝ)) * ((dStar : ℝ) / (n : ℝ)) ≤
        1 - (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ))) := by
      have hQ_id : (1 - 1 / (Q : ℝ)) * ((Q : ℝ) / ((Q : ℝ) - 1)) = 1 := by
        field_simp [ne_of_gt hQ_pos, ne_of_gt hQ1_pos]
      calc
        (1 - 1 / (Q : ℝ)) * ((dStar : ℝ) / (n : ℝ))
            ≤ (1 - 1 / (Q : ℝ)) *
                (((Q : ℝ) / ((Q : ℝ) - 1)) * (1 - (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ))))) :=
              mul_le_mul_of_nonneg_left hkey h1Q_nonneg
        _ = ((1 - 1 / (Q : ℝ)) * ((Q : ℝ) / ((Q : ℝ) - 1))) *
              (1 - (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ)))) := by ring
        _ = 1 - (q : ℝ) ^ (-((bSym : ℝ) / (n : ℝ))) := by rw [hQ_id, one_mul]
    linarith
  have hdenom_pos : 0 < 1 - (1 - 1 / (Q : ℝ)) * ((dStar : ℝ) / (n : ℝ)) := by
    have hd_ratio : (dStar : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr hdStar_le_n)
    have hprod_le : (1 - 1 / (Q : ℝ)) * ((dStar : ℝ) / (n : ℝ)) ≤ 1 - 1 / (Q : ℝ) :=
      mul_le_of_le_one_right h1Q_nonneg hd_ratio
    linarith [show (0 : ℝ) < 1 / (Q : ℝ) from one_div_pos.mpr hQ_pos]
  have hinv_le : 1 / (1 - (1 - 1 / (Q : ℝ)) * ((dStar : ℝ) / (n : ℝ))) ≤
      (q : ℝ) ^ ((bSym : ℝ) / (n : ℝ)) := by
    have hrpow_pos : 0 < (q : ℝ) ^ ((bSym : ℝ) / (n : ℝ)) :=
      Real.rpow_pos_of_pos hq_pos ((bSym : ℝ) / (n : ℝ))
    rw [Real.rpow_neg (le_of_lt hq_pos), inv_eq_one_div, one_div_le hrpow_pos hdenom_pos]
      at hq_pow_le
    exact hq_pow_le
  have hlog_le : Real.logb (q : ℝ) (1 / (1 - (1 - 1 / (Q : ℝ)) * ((dStar : ℝ) / (n : ℝ)))) ≤
      (bSym : ℝ) / (n : ℝ) :=
    (Real.logb_le_iff_le_rpow hq_gt1 (one_div_pos.mpr hdenom_pos)).mpr hinv_le
  dsimp only
  rw [mul_comm]
  exact (le_div_iff₀ hn_pos).mp hlog_le

/-- **Proposition 19 (bit-bandwidth form)**: under the hypotheses of `proposition_lb`,
the bit bandwidth `linearSchemeBandwidth B V` also satisfies
`n * log_q(1 / (1 - (1 - 1/Q) * d^* / n)) ≤ linearSchemeBandwidth B V`. -/
theorem proposition_lb_bandwidth
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Fintype F] [Algebra B F] [DecidableEq F]
    [Fintype ι]
    {G : Matrix (Fin k) ι F} {ζ : Module.Basis τ B F}
    {p : Fin k → F} {V : ι → Submodule B F}
    (hV : IsLinearEvaluationSchemeFor B G ζ p V)
    {w : ι → F} (hw : G *ᵥ w = p)
    {dStar : ℕ} (hdStar : ∀ y ∈ G.generatedBy.euclideanDual, dStar ≤ hammingDist w y) :
    let q := Fintype.card B
    let Q := Fintype.card F
    let n := Fintype.card ι
    (n : ℝ) * Real.logb (q : ℝ)
        (1 / (1 - (1 - 1 / (Q : ℝ)) * ((dStar : ℝ) / (n : ℝ)))) ≤
      linearSchemeBandwidth B V := by
  have hsym := proposition_lb hV hw hdStar
  have hq2 : 2 ≤ Fintype.card B := Nat.succ_le_of_lt Fintype.one_lt_card
  have hclog : 1 ≤ Nat.clog 2 (Fintype.card B) := Nat.clog_pos (by decide) (by omega)
  have hle : ((linearSchemeSymbolCost V : ℕ) : ℝ) ≤ linearSchemeBandwidth B V := by
    rw [linearSchemeBandwidth_def, Nat.cast_mul]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hclog)
  exact hsym.trans hle

end GeneralLowerBound

/-! ### Lower Bounds for Non-Maximal MDS Codes (Observation 18) -/

section NonMaximalBounds

/-- For a non-maximal MDS generator matrix `G` with `1 ≤ k < n` and extending column `g`, any
vector `w` with `G *ᵥ w = g` has Hamming distance at least `k` from every `y ∈ G.generatedBy^⊥`.
-/
private lemma dist_ge_finrank_of_nonmax_mds
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {k : ℕ}
    (hkn : k < Fintype.card ι)
    {G : Matrix (Fin k) ι F} (hli : LinearIndependent F G.row)
    {g : Fin k → F}
    (hMDS' : IsMDS (Matrix.of fun i (j : Option ι) ↦ Option.elim j (g i) (G i)).generatedBy)
    {w : ι → F} (hw : G *ᵥ w = g)
    {y : ι → F} (hy : y ∈ G.generatedBy.euclideanDual) :
    k ≤ hammingDist w y := by
  classical
  let G' : Matrix (Fin k) (Option ι) F := Matrix.of fun i j ↦ Option.elim j (g i) (G i)
  let z : Option ι → F := fun u ↦ Option.elim u (-1) (w - y)
  have hz_ne : z ≠ 0 := fun hz ↦ by
    have h0 := congrFun hz none
    simp [z] at h0
  have hz_dual : z ∈ G'.generatedBy.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro x hx
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    have hsum :
        (a ᵥ* G') ⬝ᵥ z = ∑ r : Fin k, a r * (g r * (-1) + ∑ j : ι, G r j * (w j - y j)) := by
      calc
        (a ᵥ* G') ⬝ᵥ z
            = (∑ r : Fin k, a r * g r) * (-1) +
                ∑ j : ι, (∑ r : Fin k, a r * G r j) * (w j - y j) := by
                simp [Matrix.vecMul_apply, dotProduct, Fintype.sum_option, z, G']
        _ = (∑ r : Fin k, a r * (g r * (-1))) +
              ∑ r : Fin k, ∑ j : ι, a r * (G r j * (w j - y j)) := by
              rw [Finset.sum_mul, Finset.sum_comm]
              congr 1
              · refine Finset.sum_congr rfl fun r _ ↦ by ring
              · refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ r : Fin k, a r * (g r * (-1) + ∑ j : ι, G r j * (w j - y j)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_add, Finset.mul_sum]
    rw [hsum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hGrw : ∑ j : ι, G r j * w j = g r := by
      simpa [Matrix.mulVec_apply, dotProduct] using congrFun hw r
    have hGry : ∑ j : ι, G r j * y j = 0 := by
      have hrow : G.row r ∈ G.generatedBy := by
        rw [Matrix.mem_generatedBy_iff]
        refine ⟨Pi.single r 1, ?_⟩
        ext j
        simp [Matrix.vecMul_apply, dotProduct, Matrix.row_apply, Pi.single_apply]
      have hdot := Submodule.mem_euclideanDual.mp hy (G.row r) hrow
      simpa [dotProduct, Matrix.row_apply] using hdot
    have hsub : ∑ j : ι, G r j * (w j - y j) = g r := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hGrw, hGry, sub_zero]
    rw [hsub]
    ring
  have hdim' : Module.finrank F G'.generatedBy = k := by
    have hli' : LinearIndependent F G'.row := by
      rw [Fintype.linearIndependent_iff]
      intro a ha r
      refine Fintype.linearIndependent_iff.mp hli a ?_ r
      ext j
      have hj := congrFun ha (some j)
      simpa [G', Finset.sum_apply] using hj
    rw [Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
      finrank_span_eq_card hli', Fintype.card_fin]
  have htop' : G'.generatedBy ≠ ⊤ := by
    intro htop
    have hdim := congrArg (fun S : LinearCode F (Option ι) ↦ Module.finrank F S) htop
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hdim
    omega
  have hdual_mds : IsMDS G'.generatedBy.euclideanDual := hMDS'.euclideanDual htop'
  have hdual_dim : Module.finrank F G'.generatedBy.euclideanDual + Module.finrank F G'.generatedBy =
      Fintype.card (Option ι) := by
    rw [add_comm]
    simpa [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_add_finrank_euclideanDual G'.generatedBy
  have hwt_gt := (isMDS_iff_forall_ncard_support_gt hdual_mds.ne_bot).mp hdual_mds z hz_dual hz_ne
  have hsupp_z : (Function.support z).ncard = 1 + hammingDist w y := by
    let S : Finset ι := Finset.univ.filter fun j : ι ↦ w j ≠ y j
    have heq : Function.support z = insert none (S.image some : Set (Option ι)) := by
      ext u
      cases u with
      | none => simp [z]
      | some j =>
          dsimp only [S]
          simp [z, sub_eq_zero]
    rw [heq, Set.ncard_insert_of_notMem (by simp), Finset.coe_image,
      Set.ncard_image_of_injective _ (Option.some_injective (α := ι)), Set.ncard_coe_finset]
    dsimp only [S, hammingDist]
    omega
  rw [Fintype.card_option, hdim'] at hdual_dim
  rw [Fintype.card_option, hsupp_z] at hwt_gt
  omega

/-- Key cut-set lemma for non-maximal MDS codes: if every `y ∈ G.generatedBy^⊥` has
`hammingDist w y ≥ k`, then every subset `J : Finset ι` of size `k - 1` satisfies
`t ≤ ∑ j ∉ J, dim_B(V_j)`. -/
private lemma finrank_compl_ge_of_dist_ge
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Finite B] [Field F] [Finite F] [Algebra B F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] [Finite τ]
    (hk1 : 1 ≤ k)
    {G : Matrix (Fin k) ι F} {ζ : Module.Basis τ B F}
    {p : Fin k → F} {V : ι → Submodule B F}
    (hV : IsLinearEvaluationSchemeFor B G ζ p V)
    {w : ι → F} (hw : G *ᵥ w = p)
    (hdStar : ∀ y ∈ G.generatedBy.euclideanDual, k ≤ hammingDist w y)
    {J : Finset ι} (hJ : J.card ≤ k - 1) :
    Module.finrank B F ≤ ∑ j ∈ Finset.univ \ J, Module.finrank B (V j) := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype τ := Fintype.ofFinite τ
  by_contra hlt
  push Not at hlt
  obtain ⟨w₀, hw₀, hV₀⟩ := (isLinearEvaluationSchemeFor_iff B G ζ p V).mp hV
  have hw_diff_dual : w - w₀ ∈ G.generatedBy.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro x hx
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    have hdot : (a ᵥ* G) ⬝ᵥ (w - w₀) = a ⬝ᵥ (G *ᵥ (w - w₀)) := by
      simp only [Matrix.vecMul_apply, Matrix.mulVec_apply, dotProduct, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.row_apply, Matrix.col_apply]
      ring
    rw [hdot, Matrix.mulVec_sub, hw, hw₀, sub_self, dotProduct_zero]
  have hVw : ∀ i : τ,
      ζ i • w ∈ G.generatedBy.euclideanDual.restrictScalars B ⊔ Submodule.pi Set.univ V := by
    intro i
    have hdecomp : ζ i • w = ζ i • (w - w₀) + ζ i • w₀ := by rw [← smul_add, sub_add_cancel]
    rw [hdecomp]
    have hdiff_mem : ζ i • (w - w₀) ∈ G.generatedBy.euclideanDual.restrictScalars B :=
      G.generatedBy.euclideanDual.smul_mem (ζ i) hw_diff_dual
    obtain ⟨y₀, hy₀, v₀, hv₀, hzyv₀⟩ := Submodule.mem_sup.mp (hV₀ i)
    refine Submodule.mem_sup.mpr ⟨ζ i • (w - w₀) + y₀, Submodule.add_mem _ hdiff_mem hy₀,
      v₀, hv₀, ?_⟩
    rw [add_assoc, hzyv₀]
  choose y hy v hv hzyv using fun i : τ ↦ Submodule.mem_sup.mp (hVw i)
  have hy_dual : ∀ i : τ, y i ∈ G.generatedBy.euclideanDual := fun i ↦ hy i
  have hv_mem : ∀ (i : τ) (j : ι), v i j ∈ V j :=
    fun i j ↦ Submodule.mem_pi.mp (hv i) j (Set.mem_univ j)
  let W : ι → Submodule B F := fun j ↦ if j ∈ J then ⊥ else V j
  let Ψ : (τ → B) →ₗ[B] (∀ j : ι, W j) :=
    { toFun := fun c j ↦
        if hj : j ∈ J then ⟨0, (W j).zero_mem⟩
        else ⟨∑ i : τ, c i • v i j, by
          simp only [W, hj, ↓reduceIte]
          exact Submodule.sum_mem _ fun i _ ↦ (V j).smul_mem (c i) (hv_mem i j)⟩
      map_add' := fun c₁ c₂ ↦ by
        ext j
        by_cases hj : j ∈ J <;> simp [hj, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext j
        by_cases hj : j ∈ J <;> simp [hj, smul_smul, Finset.smul_sum] }
  have hker_ne : LinearMap.ker Ψ ≠ ⊥ := by
    intro hker_bot
    have hinj : Function.Injective Ψ := LinearMap.ker_eq_bot.mp hker_bot
    have hcard_le := Fintype.card_le_of_injective Ψ hinj
    have hcard_dom : Fintype.card (τ → B) = Fintype.card B ^ Module.finrank B F := by
      rw [Fintype.card_fun, Module.finrank_eq_card_basis ζ]
    have hcard_cod :
        Fintype.card (∀ j : ι, W j) =
          Fintype.card B ^ ∑ j ∈ Finset.univ \ J, Module.finrank B (V j) := by
      rw [Fintype.card_pi]
      have hterm : ∀ j : ι, Fintype.card (W j) = Fintype.card B ^ Module.finrank B (W j) := by
        intro j
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := B) (V := W j),
          Nat.card_eq_fintype_card]
      simp_rw [hterm]
      rw [Finset.prod_pow_eq_pow_sum]
      refine congrArg (fun s ↦ Fintype.card B ^ s) ?_
      have hsplit := (Finset.sum_sdiff (Finset.subset_univ J)
        (f := fun j : ι ↦ Module.finrank B (W j))).symm
      rw [hsplit]
      have hJ0 : ∑ j ∈ J, Module.finrank B (W j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp [W, hj]
      have hcompl : ∑ j ∈ Finset.univ \ J, Module.finrank B (W j) =
          ∑ j ∈ Finset.univ \ J, Module.finrank B (V j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
        have hW : W j = V j := by simp [W, hjJ]
        rw [hW]
      rw [hcompl, hJ0, add_zero]
    rw [hcard_dom, hcard_cod] at hcard_le
    have hpow_lt :
        Fintype.card B ^ ∑ j ∈ Finset.univ \ J, Module.finrank B (V j) <
          Fintype.card B ^ Module.finrank B F :=
      Nat.pow_lt_pow_right Fintype.one_lt_card hlt
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let ζc : F := ∑ i : τ, c i • ζ i
  let yc : ι → F := ∑ i : τ, c i • y i
  have hζc_ne : ζc ≠ 0 := by
    intro h0
    apply hc_ne
    ext i
    exact Fintype.linearIndependent_iff.mp ζ.linearIndependent c h0 i
  have hyc_dual : yc ∈ G.generatedBy.euclideanDual := by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← algebraMap_smul F (c i) (y i)]
    exact G.generatedBy.euclideanDual.smul_mem (algebraMap B F (c i)) (hy_dual i)
  have hagree : ∀ j : ι, j ∉ J → w j = (ζc⁻¹ • yc) j := by
    intro j hj
    have hv_zero : ∑ i : τ, c i • v i j = 0 := by
      have h0 := congrArg (fun f ↦ (f j).1) (LinearMap.mem_ker.mp hc_mem)
      simpa [Ψ, hj] using h0
    have hsum : ∑ i : τ, c i • (y i + v i) = ∑ i : τ, c i • (ζ i • w) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hzyv i]
    have hcoord := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      hv_zero, add_zero] at hcoord
    have hright : ∑ i : τ, c i • (ζ i • w j) = ζc * w j := by
      simp [ζc, Algebra.smul_def, Finset.sum_mul, mul_assoc]
    have hleft : yc j = ∑ i : τ, c i • y i j := by simp [yc, Finset.sum_apply]
    rw [hright, ← hleft] at hcoord
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hcoord, inv_mul_cancel_left₀ hζc_ne]
  have hdist_le : hammingDist w (ζc⁻¹ • yc) ≤ J.card := by
    have hsub : (Finset.univ.filter fun j : ι ↦ w j ≠ (ζc⁻¹ • yc) j) ⊆ J := by
      intro j hj
      by_contra hjJ
      exact (Finset.mem_filter.mp hj).2 (hagree j hjJ)
    exact Finset.card_le_card hsub
  have hk_le := hdStar (ζc⁻¹ • yc) (G.generatedBy.euclideanDual.smul_mem _ hyc_dual)
  omega

/-- **Observation 18 (symbol-cost form)**: let `F / B` have `q = |B|`, `t = [F : B]`,
`Q = |F| = q^t`, and let `G : Matrix (Fin k) ι F` (`k < n`) be a non-maximal MDS generator matrix.
Then for every family `φ` providing linear evaluation schemes for all `p : Fin k → F`, there exists
a target functional `g : Fin k → F` whose `B`-symbol cost `linearSchemeSymbolCost (φ g)` satisfies
all three lower bounds:
1. `k + t - 1 ≤ linearSchemeSymbolCost (φ g)`,
2. `t * n / (n - k + 1) ≤ linearSchemeSymbolCost (φ g)`, and
3. `n * log_q(n / (n - k + 1)) ≤ linearSchemeSymbolCost (φ g)`. -/
theorem observation_nonmax_lb_symbolCost
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [DecidableEq F]
    [Fintype ι]
    (hkn : k < Fintype.card ι)
    {G : Matrix (Fin k) ι F} (hli : LinearIndependent F G.row) (hMDS : IsMDS G.generatedBy)
    (hnonmax : ¬ IsMaximalMDSMatrix G)
    {ζ : Module.Basis τ B F}
    {φ : (Fin k → F) → (ι → Submodule B F)}
    (hφ : ∀ p : Fin k → F, IsLinearEvaluationSchemeFor B G ζ p (φ p)) :
    let q := Fintype.card B
    let t := Module.finrank B F
    let n := Fintype.card ι
    ∃ g : Fin k → F,
      ((k + t - 1 : ℕ) : ℝ) ≤ ((linearSchemeSymbolCost (φ g) : ℕ) : ℝ) ∧
      ((t : ℝ) * (n : ℝ)) / ((n - k + 1 : ℕ) : ℝ) ≤ ((linearSchemeSymbolCost (φ g) : ℕ) : ℝ) ∧
      (n : ℝ) * Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) ≤
        ((linearSchemeSymbolCost (φ g) : ℕ) : ℝ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have _ : Finite τ := Module.Finite.finite_basis ζ
  let _ : Fintype τ := Fintype.ofFinite τ
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    apply hMDS.ne_bot
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    rw [Submodule.mem_bot]
    ext j
    simp [Matrix.vecMul_apply, dotProduct]
  set q : ℕ := Fintype.card B
  set t : ℕ := Module.finrank B F
  set Q : ℕ := Fintype.card F
  set n : ℕ := Fintype.card ι
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hQ_eq : Q = q ^ t := by
    dsimp only [Q, q, t]
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := B) (V := F),
      Nat.card_eq_fintype_card]
  have ht_pos : 1 ≤ t := by
    have hQ2 : 2 ≤ Q := Nat.succ_le_of_lt Fintype.one_lt_card
    by_contra ht0
    have ht_zero : t = 0 := by omega
    rw [hQ_eq, ht_zero, pow_zero] at hQ2
    omega
  have hQ2 : 2 ≤ Q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk1_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hext : ∃ g : Fin k → F,
      IsMDS (Matrix.of fun i (j : Option ι) ↦ Option.elim j (g i) (G i)).generatedBy := by
    by_contra hall
    push Not at hall
    exact hnonmax ⟨hMDS, hall⟩
  obtain ⟨g, hMDS'⟩ := hext
  obtain ⟨w, hw⟩ := exists_mulVec_eq_of_linearIndependent hli g
  have hdStar : ∀ y ∈ G.generatedBy.euclideanDual, k ≤ hammingDist w y :=
    fun y hy ↦ dist_ge_finrank_of_nonmax_mds hkn hli hMDS' hw hy
  have hVg := hφ g
  refine ⟨g, ?_, ?_, ?_⟩
  · -- Bound 1: k + t - 1 ≤ linearSchemeSymbolCost (φ g)
    have hne_pc : ((Finset.univ : Finset ι).powersetCard (k - 1)).Nonempty := by
      rw [Finset.powersetCard_nonempty, Finset.card_univ]
      dsimp only [n] at hkn
      omega
    obtain ⟨J, hJ_mem, hJ_max⟩ :=
      Finset.exists_max_image (Finset.univ.powersetCard (k - 1))
        (fun S : Finset ι ↦ ∑ j ∈ S, Module.finrank B (φ g j)) hne_pc
    have hJ_card : J.card = k - 1 := (Finset.mem_powersetCard.mp hJ_mem).2
    have hcompl_ge : t ≤ ∑ j ∈ Finset.univ \ J, Module.finrank B (φ g j) :=
      finrank_compl_ge_of_dist_ge hk1 hVg hw hdStar (le_of_eq hJ_card)
    have htot_eq :
        (∑ j ∈ J, Module.finrank B (φ g j)) +
          (∑ j ∈ Finset.univ \ J, Module.finrank B (φ g j)) =
          linearSchemeSymbolCost (φ g) := by
      rw [add_comm, linearSchemeSymbolCost_def]
      exact Finset.sum_sdiff (Finset.subset_univ J)
    have hkt_le : k + t - 1 ≤ linearSchemeSymbolCost (φ g) := by
      by_cases hJ_all_pos : ∀ j ∈ J, 1 ≤ Module.finrank B (φ g j)
      · have hsum_J : k - 1 ≤ ∑ j ∈ J, Module.finrank B (φ g j) := by
          calc
            k - 1 = ∑ _j ∈ J, 1 := by simp [hJ_card]
            _ ≤ ∑ j ∈ J, Module.finrank B (φ g j) := Finset.sum_le_sum hJ_all_pos
        omega
      · push Not at hJ_all_pos
        obtain ⟨j₀, hj₀J, hj₀0⟩ := hJ_all_pos
        have hj₀_zero : Module.finrank B (φ g j₀) = 0 := by omega
        have hJ_pos : 1 ≤ J.card := Finset.card_pos.mpr ⟨j₀, hj₀J⟩
        have hcompl_zero : ∀ j ∈ Finset.univ \ J, Module.finrank B (φ g j) = 0 := by
          intro j hj_compl
          by_contra hj_ne
          let J' : Finset ι := insert j (J.erase j₀)
          have hj_not_J : j ∉ J := (Finset.mem_sdiff.mp hj_compl).2
          have hJ'_card : J'.card = k - 1 := by
            rw [Finset.card_insert_of_notMem (fun h ↦ hj_not_J (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hj₀J]
            omega
          have hJ'_mem : J' ∈ Finset.univ.powersetCard (k - 1) :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ'_card⟩
          have hsum_J' :
              ∑ u ∈ J', Module.finrank B (φ g u) =
                (∑ u ∈ J, Module.finrank B (φ g u)) + Module.finrank B (φ g j) := by
            rw [Finset.sum_insert (fun h ↦ hj_not_J (Finset.mem_of_mem_erase h))]
            have herase := Finset.add_sum_erase J (fun u ↦ Module.finrank B (φ g u)) hj₀J
            rw [hj₀_zero, zero_add] at herase
            rw [herase, add_comm]
          have hle : ∑ u ∈ J', Module.finrank B (φ g u) ≤ ∑ u ∈ J, Module.finrank B (φ g u) :=
            hJ_max J' hJ'_mem
          omega
        have hsum_compl_zero : ∑ j ∈ Finset.univ \ J, Module.finrank B (φ g j) = 0 :=
          Finset.sum_eq_zero hcompl_zero
        rw [hsum_compl_zero] at hcompl_ge
        dsimp only [t] at ht_pos
        omega
    exact Nat.cast_le.mpr hkt_le
  · -- Bound 2: t * n / (n - k + 1) ≤ linearSchemeSymbolCost (φ g)
    let m : ℕ := n - k + 1
    have hcut_all : ∀ S ∈ Finset.univ.powersetCard m,
        t ≤ ∑ j ∈ S, Module.finrank B (φ g j) := by
      intro S hS
      have hS_card : S.card = m := (Finset.mem_powersetCard.mp hS).2
      have hcompl_card : (Finset.univ \ S).card ≤ k - 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
        omega
      have hS_eq : Finset.univ \ (Finset.univ \ S) = S :=
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
      have hge := finrank_compl_ge_of_dist_ge hk1 hVg hw hdStar hcompl_card
      rwa [hS_eq] at hge
    have hsum_cuts :
        Nat.choose n m * t ≤
          ∑ S ∈ Finset.univ.powersetCard m, ∑ j ∈ S, Module.finrank B (φ g j) := by
      calc
        Nat.choose n m * t
            = ∑ _S ∈ Finset.univ.powersetCard m, t := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
                rfl
        _ ≤ ∑ S ∈ Finset.univ.powersetCard m, ∑ j ∈ S, Module.finrank B (φ g j) :=
                Finset.sum_le_sum hcut_all
    have hdouble_count :
        ∑ S ∈ Finset.univ.powersetCard m, ∑ j ∈ S, Module.finrank B (φ g j) =
          Nat.choose (n - 1) (m - 1) * linearSchemeSymbolCost (φ g) := by
      have hrewrite :
          ∑ S ∈ Finset.univ.powersetCard m, ∑ j ∈ S, Module.finrank B (φ g j) =
            ∑ S ∈ Finset.univ.powersetCard m, ∑ j : ι,
              if j ∈ S then Module.finrank B (φ g j) else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hrewrite, Finset.sum_comm, linearSchemeSymbolCost_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hbij :
          ((Finset.univ.powersetCard m).filter fun S : Finset ι ↦ j ∈ S).card =
            ((Finset.univ.erase j).powersetCard (m - 1)).card := by
        refine Finset.card_bij (fun S _ ↦ S.erase j) ?_ ?_ ?_
        · intro S hS
          obtain ⟨hS_pc, hjS⟩ := Finset.mem_filter.mp hS
          rw [Finset.mem_powersetCard] at hS_pc ⊢
          exact ⟨Finset.erase_subset_erase j hS_pc.1, by rw [Finset.card_erase_of_mem hjS, hS_pc.2]⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have hj₁ := (Finset.mem_filter.mp hS₁).2
          have hj₂ := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have hjT : j ∉ T := fun hj ↦ (Finset.notMem_erase j Finset.univ) (hT.1 hj)
          refine ⟨insert j T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjT, hT.2]; omega⟩,
            Finset.mem_insert_self j T⟩, Finset.erase_insert hjT⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      rfl
    have hchoose_id : m * Nat.choose n m = n * Nat.choose (n - 1) (m - 1) := by
      have hn1 : 1 ≤ n := by omega
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have hnm_eq : Nat.choose n m = Nat.choose ((n - 1) + 1) ((m - 1) + 1) :=
        congr_arg₂ Nat.choose (by omega) (by omega)
      have hm_eq : m = (m - 1) + 1 := by omega
      have hn_eq : n = (n - 1) + 1 := by omega
      calc
        m * Nat.choose n m
            = ((m - 1) + 1) * Nat.choose ((n - 1) + 1) ((m - 1) + 1) := by
                rw [hnm_eq, ← hm_eq]
        _ = ((n - 1) + 1) * Nat.choose (n - 1) (m - 1) := by
                rw [mul_comm ((m - 1) + 1), (Nat.add_one_mul_choose_eq (n - 1) (m - 1)).symm]
        _ = n * Nat.choose (n - 1) (m - 1) := by
                rw [← hn_eq]
    have hchoose_pos : 0 < Nat.choose (n - 1) (m - 1) :=
      Nat.choose_pos (by omega)
    have hmul_nat : t * n ≤ m * linearSchemeSymbolCost (φ g) := by
      have h1 : m * (Nat.choose n m * t) ≤
          m * (Nat.choose (n - 1) (m - 1) * linearSchemeSymbolCost (φ g)) :=
        Nat.mul_le_mul_left m (hsum_cuts.trans (le_of_eq hdouble_count))
      have h2 : Nat.choose (n - 1) (m - 1) * (t * n) ≤
          Nat.choose (n - 1) (m - 1) * (m * linearSchemeSymbolCost (φ g)) := by
        calc
          Nat.choose (n - 1) (m - 1) * (t * n)
              = (n * Nat.choose (n - 1) (m - 1)) * t := by ring
          _ = (m * Nat.choose n m) * t := by rw [hchoose_id]
          _ = m * (Nat.choose n m * t) := by ring
          _ ≤ m * (Nat.choose (n - 1) (m - 1) * linearSchemeSymbolCost (φ g)) := h1
          _ = Nat.choose (n - 1) (m - 1) * (m * linearSchemeSymbolCost (φ g)) := by ring
      exact Nat.le_of_mul_le_mul_left h2 hchoose_pos
    have hmul_real : (t : ℝ) * (n : ℝ) ≤
        ((n - k + 1 : ℕ) : ℝ) * ((linearSchemeSymbolCost (φ g) : ℕ) : ℝ) := by
      exact_mod_cast hmul_nat
    exact (div_le_iff₀ hnk1_pos).mpr (by linarith)
  · -- Bound 3: n * log_q(n / (n - k + 1)) ≤ linearSchemeSymbolCost (φ g)
    have hk_lt_Q : k < Q := by
      by_cases hk2 : 2 ≤ k
      · let G' : Matrix (Fin k) (Option ι) F := Matrix.of fun i j ↦ Option.elim j (g i) (G i)
        have hdim' : Module.finrank F G'.generatedBy = k := by
          have hli' : LinearIndependent F G'.row := by
            rw [Fintype.linearIndependent_iff]
            intro a ha r
            refine Fintype.linearIndependent_iff.mp hli a ?_ r
            ext j
            have hj := congrFun ha (some j)
            simpa [G', Finset.sum_apply] using hj
          rw [Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
            finrank_span_eq_card hli', Fintype.card_fin]
        have htop' : G'.generatedBy ≠ ⊤ := by
          intro htop
          have hdim := congrArg (fun S : LinearCode F (Option ι) ↦ Module.finrank F S) htop
          rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hdim
          omega
        have hdual_mds : IsMDS G'.generatedBy.euclideanDual := hMDS'.euclideanDual htop'
        have hdual_dim : Module.finrank F G'.generatedBy.euclideanDual = n + 1 - k := by
          have hsum := Submodule.finrank_add_finrank_euclideanDual G'.generatedBy
          rw [Fintype.card_option, hdim'] at hsum
          omega
        have hlen := TauCeti.IsMDS.card_sub_finrank_add_one_le_card_field hdual_mds
        rw [Fintype.card_option, hdual_dim] at hlen
        omega
      · omega
    have hlb := proposition_lb hVg hw hdStar
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk1_pos_real : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hdenom_le : 1 - (1 - 1 / (Q : ℝ)) * ((k : ℝ) / (n : ℝ)) ≤
        ((n - k + 1 : ℕ) : ℝ) / (n : ℝ) := by
      have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have hQ_ge : (k : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ Q)
      have h1Q : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 - 1 / (Q : ℝ) := by
        rw [div_le_iff₀ hk1_pos_real]
        have : 1 / (Q : ℝ) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hk1_pos_real hQ_ge
        calc
          (1 - 1 / (Q : ℝ)) * ((k : ℝ) + 1)
              ≥ (1 - 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hk1_pos_real)
          _ = (k : ℝ) := by field_simp [ne_of_gt hk1_pos_real]; ring
      have hprod : ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / (n : ℝ)) ≤
          (1 - 1 / (Q : ℝ)) * ((k : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h1Q (by positivity)
      have hfrac_le :
          ((k : ℝ) - 1) / (n : ℝ) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / (n : ℝ)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hn_pos (mul_pos hk1_pos_real hn_pos)]
        nlinarith
      have hsub_eq : ((n : ℝ) - (k : ℝ) + 1) / (n : ℝ) = 1 - ((k : ℝ) - 1) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
        ring
      rw [hsub_eq]
      linarith
    have h1Q_nonneg : 0 ≤ 1 - 1 / (Q : ℝ) := by
      have : 1 / (Q : ℝ) ≤ 1 := (div_le_one hQ_pos).mpr (by exact_mod_cast (by omega : 1 ≤ Q))
      linarith
    have hdenom_pos : 0 < 1 - (1 - 1 / (Q : ℝ)) * ((k : ℝ) / (n : ℝ)) := by
      have hlt : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
      have h1 : (1 - 1 / (Q : ℝ)) * ((k : ℝ) / (n : ℝ)) ≤ 1 - 1 / (Q : ℝ) :=
        mul_le_of_le_one_right h1Q_nonneg hlt
      linarith [show (0 : ℝ) < 1 / (Q : ℝ) from one_div_pos.mpr hQ_pos]
    have hinv_ge : (n : ℝ) / ((n - k + 1 : ℕ) : ℝ) ≤
        1 / (1 - (1 - 1 / (Q : ℝ)) * ((k : ℝ) / (n : ℝ))) := by
      have hrec : 1 / (((n - k + 1 : ℕ) : ℝ) / (n : ℝ)) = (n : ℝ) / ((n - k + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hnk1_pos]
      rw [← hrec]
      exact one_div_le_one_div_of_le hdenom_pos hdenom_le
    have hlog_mono :
        Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) ≤
          Real.logb (q : ℝ) (1 / (1 - (1 - 1 / (Q : ℝ)) * ((k : ℝ) / (n : ℝ)))) :=
      (Real.logb_le_logb hq_gt1 (div_pos hn_pos hnk1_pos) (one_div_pos.mpr hdenom_pos)).mpr hinv_ge
    exact (mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hn_pos)).trans hlb

/-- **Observation 18 (bit-bandwidth conjunction form)**: let `F / B` have `q = |B|`,
`t = [F : B]`, `Q = |F| = q^t`, and let `G : Matrix (Fin k) ι F` (`k < n`) be a non-maximal MDS
generator matrix (in particular, any Reed–Solomon generator matrix with `1 ≤ k < n`). Then every
linear evaluation scheme `φ` for all linear functions `Set.univ : Set (Fin k → F)` has bit
bandwidth `b` satisfying all three lower bounds:
1. `k + t - 1 ≤ b`,
2. `t * n / (n - k + 1) ≤ b`, and
3. `n * log_q(n / (n - k + 1)) ≤ b`. -/
theorem observation_nonmax_lb
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [DecidableEq F]
    [Fintype ι]
    (hkn : k < Fintype.card ι)
    {G : Matrix (Fin k) ι F} (hli : LinearIndependent F G.row) (hMDS : IsMDS G.generatedBy)
    (hnonmax : ¬ IsMaximalMDSMatrix G)
    {ζ : Module.Basis τ B F}
    {φ : (Fin k → F) → (ι → Submodule B F)} {b : ℝ}
    (hφ : ProvidesLinearEvaluationScheme B G ζ Set.univ φ b) :
    let q := Fintype.card B
    let t := Module.finrank B F
    let n := Fintype.card ι
    ((k + t - 1 : ℕ) : ℝ) ≤ b ∧
      ((t : ℝ) * (n : ℝ)) / ((n - k + 1 : ℕ) : ℝ) ≤ b ∧
      (n : ℝ) * Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) ≤ b := by
  obtain ⟨_, hsch_all⟩ := (providesLinearEvaluationScheme_iff B G ζ Set.univ φ b).mp hφ
  obtain ⟨g, h1, h2, h3⟩ :=
    observation_nonmax_lb_symbolCost hkn hli hMDS hnonmax fun p ↦ (hsch_all p (Set.mem_univ p)).1
  have hq2 : 2 ≤ Fintype.card B := Nat.succ_le_of_lt Fintype.one_lt_card
  have hclog : 1 ≤ Nat.clog 2 (Fintype.card B) := Nat.clog_pos (by decide) (by omega)
  have hsym_le_b : ((linearSchemeSymbolCost (φ g) : ℕ) : ℝ) ≤ b := by
    have hle : ((linearSchemeSymbolCost (φ g) : ℕ) : ℝ) ≤ linearSchemeBandwidth B (φ g) := by
      rw [linearSchemeBandwidth_def, Nat.cast_mul]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hclog)
    exact hle.trans (hsch_all g (Set.mem_univ g)).2
  exact ⟨h1.trans hsym_le_b, h2.trans hsym_le_b, h3.trans hsym_le_b⟩

/-- **Observation 18 (combined max form)**: under the hypotheses of
`observation_nonmax_lb`, the bandwidth `b` is at least the maximum of all three expressions. -/
theorem observation_nonmax_lb_bandwidth
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [DecidableEq F]
    [Fintype ι]
    (hkn : k < Fintype.card ι)
    {G : Matrix (Fin k) ι F} (hli : LinearIndependent F G.row) (hMDS : IsMDS G.generatedBy)
    (hnonmax : ¬ IsMaximalMDSMatrix G)
    {ζ : Module.Basis τ B F}
    {φ : (Fin k → F) → (ι → Submodule B F)} {b : ℝ}
    (hφ : ProvidesLinearEvaluationScheme B G ζ Set.univ φ b) :
    let q := Fintype.card B
    let t := Module.finrank B F
    let n := Fintype.card ι
    max (max ((k + t - 1 : ℕ) : ℝ) (((t : ℝ) * (n : ℝ)) / ((n - k + 1 : ℕ) : ℝ)))
        ((n : ℝ) * Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ))) ≤ b := by
  obtain ⟨h1, h2, h3⟩ := observation_nonmax_lb hkn hli hMDS hnonmax hφ
  exact max_le (max_le h1 h2) h3

end NonMaximalBounds

end Papers.arxiv_2107_11847
