module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Guanghua Yang,
   Nikolaos I. Miridakis, Shaodan Ma, Theodoros A. Tsiftsis, "Outage Performance of Cross-Packet
   HARQ", arXiv:2209.12785 (v1), https://arxiv.org/abs/2209.12785. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12785.GeneralTransmissions
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Compiled-Source Typographical Errata and Repaired Identities

This module documents and formalizes two typographical discrepancies in the compiled LaTeX
source of `arXiv:2209.12785v1` (`shi_WCL2022_0705.tex`), proving both the repaired identities
and explicit counterexamples on genuine canonical carriers satisfying all standing assumptions
of the paper:

1. **Index mismatch in the split multi-round integral (`\eqref{eqn:out_toxk_rew1}`, lines
   340–342)**: separating the `K`-th exponential factor out of the product over `k = 1, ..., K`
   requires `P_K` (`P (Fin.last m)`), whereas `\eqref{eqn:out_toxk_rew1}` prints lowercase `P_k`.
   `outageProb_eq_integral_orderedSimplex_split` establishes the repaired identity and
   `eq_out_toxk_rew1_counterexample` refutes the mismatched-index formula for unequal powers
   `P = ![1, 1, 2]`.
2. **Denominator offset in the Appendix B inductive step (`\eqref{eqn:h_K_k_x}`, lines
   572–576)**: integrating `x_k⁻¹ (ln x_k)^{i - 1}` yields `(ln x_k)^i / i`, whereas the final
   sum in `\eqref{eqn:h_K_k_x}` prints denominator `i + 1` instead of `i` (diverging from
   Theorem 2 `\eqref{eqn:out_h_def}`). `hbar_step_poly_log` proves the repaired recursive step
   and `eq_h_K_k_x_counterexample` refutes the `i + 1` formula at
   `(K, k, R, x) = (3, 1, ![2, 1, 1], 2)`.

## Main declarations

- `outageProb_eq_integral_orderedSimplex_split`: repaired split multi-round outage integral
  with `P (Fin.last m)` in the separated `K`-th exponential factor.
- `eq_out_toxk_rew1_counterexample`: counterexample showing inequality when `P 0` replaces
  `P (Fin.last 2)` in the separated outer exponential factor on
  `canonicalRayleighMeasure 3 ![1, 1, 2] 1`.
- `hbar_step_poly_log`: repaired recursive polynomial-logarithmic identity for `hbar R k x`
  with denominator `i` in the logarithmic sum.
- `eq_h_K_k_x_counterexample`: counterexample showing inequality at `K = 3`, `k = 1`,
  `R = ![2, 1, 1]`, `x = 2` when denominator `i + 1` is used in the logarithmic sum.

## Source correspondence

Formalizes and repairs `\eqref{eqn:out_toxk_rew1}` (Section III-B, lines 340–342) and
`\eqref{eqn:h_K_k_x}` (Appendix B, lines 572–576) of `arXiv:2209.12785v1`
(`shi_WCL2022_0705.tex`). See `README.md#formalization-notes` for full prose documentation of
both items.
-/

namespace Papers.arxiv_2209_12785

@[expose] public section

open MeasureTheory

section EqOutToxkRew1Erratum

private noncomputable def orderedSimplexBox {K : ℕ} (R : Fin K → ℝ) : Set (Fin K → ℝ) :=
  Set.univ.pi (fun k : Fin K ↦ Set.Icc (1 : ℝ) ((2 : ℝ) ^ accumRate R (k.1 + 1)))

private lemma orderedSimplex_sub_box {K : ℕ} (R : Fin K → ℝ) :
    orderedSimplex R ⊆ orderedSimplexBox R := by
  intro x hx k _
  rw [orderedSimplex_def] at hx
  have h1 : ∀ n : ℕ, ∀ hn : n < K, 1 < x ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hxk := (hx ⟨n, hn⟩).1
      by_cases hn0 : 0 < n
      · have hih := ih (n - 1) (Nat.sub_lt hn0 one_pos) ((Nat.sub_le n 1).trans_lt hn)
        simp only [hn0, ↓reduceIte] at hxk
        exact lt_trans hih hxk
      · simp only [hn0, ↓reduceIte] at hxk
        exact hxk
  exact ⟨(h1 k.1 k.isLt).le, (hx k).2.le⟩

private lemma isOpen_orderedSimplex' {K : ℕ} (R : Fin K → ℝ) : IsOpen (orderedSimplex R) := by
  have heq : orderedSimplex R =
      ⋂ k : Fin K,
        ({x : Fin K → ℝ |
          (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1) < x k} ∩
         {x : Fin K → ℝ | x k < (2 : ℝ) ^ accumRate R (k.1 + 1)}) := by
    ext x
    simp [orderedSimplex_def]
  rw [heq]
  refine isOpen_iInter_of_finite fun k ↦
    IsOpen.inter ?_ (isOpen_lt (continuous_apply k) continuous_const)
  refine isOpen_lt ?_ (continuous_apply k)
  split_ifs <;> [exact continuous_apply _; exact continuous_const]

private lemma pos_of_orderedSimplex {K : ℕ} {R : Fin K → ℝ} {x : Fin K → ℝ}
    (hx : x ∈ orderedSimplex R) (k : Fin K) : 0 < x k :=
  lt_of_lt_of_le zero_lt_one (orderedSimplex_sub_box R hx k (Set.mem_univ k)).1

private lemma continuousOn_prod_fin {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def splitOuterIntegrand (m : ℕ) (P : Fin (m + 1) → ℝ)
    (σsq P_outer : ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  Real.exp (-(σsq / P_outer) *
    (x (Fin.last m) /
      (if hm : 0 < m then x ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm one_pos)⟩ else 1))) *
    ∏ k : Fin m, (x k.castSucc)⁻¹ *
      Real.exp (-(σsq / P k.castSucc) *
        (x k.castSucc /
          (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.castSucc.isLt⟩
            else 1)))

/-- Repaired multi-round outage integral separating the `K`-th exponential factor with
`P (Fin.last m)` (`= P_K`) from the prefix product over rounds `1, ..., K - 1`
(repairing `\eqref{eqn:out_toxk_rew1}` in `shi_WCL2022_0705.tex`, lines 340–342). -/
theorem outageProb_eq_integral_orderedSimplex_split {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {γ : Fin (m + 1) → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun γ ℙ) {P : Fin (m + 1) → ℝ} (hP : ∀ k, 0 < P k)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ)
    (R : Fin (m + 1) → ℝ) :
    outageProb ℙ R γ =
      (∏ k : Fin (m + 1), (σsq / P k) * Real.exp (σsq / P k)) *
        ∫ x in orderedSimplex R,
          Real.exp (-(σsq / P (Fin.last m)) *
            (x (Fin.last m) /
              (if hm : 0 < m then x ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm one_pos)⟩
                else 1))) *
            ∏ k : Fin m, (x k.castSucc)⁻¹ *
              Real.exp (-(σsq / P k.castSucc) *
                (x k.castSucc /
                  (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.castSucc.isLt⟩
                    else 1))) := by
  rw [outageProb_eq_integral_orderedSimplex hind hP hσ hlaw R]
  congr 1
  refine setIntegral_congr_fun (isOpen_orderedSimplex' R).measurableSet fun x _ ↦ ?_
  have hinv : (∏ i : Fin (m + 1), if (i : ℕ) + 1 < m + 1 then (x i)⁻¹ else 1) =
      ∏ k : Fin m, (x k.castSucc)⁻¹ := by
    rw [Fin.prod_univ_castSucc]
    have hlast : (if ((Fin.last m : Fin (m + 1)) : ℕ) + 1 < m + 1 then
        (x (Fin.last m))⁻¹ else 1) = 1 := by simp
    rw [hlast, mul_one]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : ((k.castSucc : Fin (m + 1)) : ℕ) + 1 < m + 1 := Nat.succ_lt_succ k.isLt
    rw [ite_eq_left hk]
  have hexp : (∏ k : Fin (m + 1), Real.exp (-(σsq / P k) *
      (x k / (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1)))) =
      (∏ k : Fin m, Real.exp (-(σsq / P k.castSucc) *
        (x k.castSucc /
          (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.castSucc.isLt⟩
            else 1)))) *
      Real.exp (-(σsq / P (Fin.last m)) *
        (x (Fin.last m) /
          (if hm : 0 < m then x ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm one_pos)⟩ else 1))) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
  rw [hinv, hexp, Finset.prod_mul_distrib]
  ring

private lemma integrableOn_splitOuterIntegrand (m : ℕ) (P : Fin (m + 1) → ℝ)
    (σsq P_outer : ℝ) (R : Fin (m + 1) → ℝ) :
    IntegrableOn (splitOuterIntegrand m P σsq P_outer) (orderedSimplex R) volume := by
  have hcont : ContinuousOn (splitOuterIntegrand m P σsq P_outer) (orderedSimplexBox R) := by
    refine ContinuousOn.mul ?_ (continuousOn_prod_fin fun k _ ↦ ContinuousOn.mul ?_ ?_)
    · refine ContinuousOn.rexp (continuousOn_const.mul ((continuous_apply _).continuousOn.div ?_
        fun x hx ↦ ?_))
      · split_ifs <;> [exact (continuous_apply _).continuousOn; exact continuousOn_const]
      · split_ifs
        · exact (zero_lt_one.trans_le (hx _ (Set.mem_univ _)).1).ne'
        · exact one_ne_zero
    · exact (continuous_apply k.castSucc).continuousOn.inv₀ fun x hx ↦
        (zero_lt_one.trans_le (hx k.castSucc (Set.mem_univ k.castSucc)).1).ne'
    · refine ContinuousOn.rexp (continuousOn_const.mul ((continuous_apply _).continuousOn.div ?_
        fun x hx ↦ ?_))
      · split_ifs <;> [exact (continuous_apply _).continuousOn; exact continuousOn_const]
      · split_ifs
        · exact (zero_lt_one.trans_le (hx _ (Set.mem_univ _)).1).ne'
        · exact one_ne_zero
  exact (hcont.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (orderedSimplex_sub_box R)

/-- Counterexample refuting the mismatched-index outer exponential factor `P_k` in
`\eqref{eqn:out_toxk_rew1}` (`shi_WCL2022_0705.tex`, lines 340–342) on the canonical
three-round Rayleigh fading space with `P = ![1, 1, 2]`, `σsq = 1`, and `R = ![1, 1, 1]`. -/
theorem eq_out_toxk_rew1_counterexample :
    let P : Fin 3 → ℝ := ![1, 1, 2]
    let σsq : ℝ := 1
    let R : Fin 3 → ℝ := ![1, 1, 1]
    let ℙ := canonicalRayleighMeasure 3 P σsq
    let γ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k ω ↦ ω k
    (∀ k, 0 < P k) ∧ 0 < σsq ∧ (∀ k, 0 < R k) ∧
      ProbabilityTheory.iIndepFun γ ℙ ∧
      (∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ) ∧
      outageProb ℙ R γ ≠
        (∏ k : Fin 3, (σsq / P k) * Real.exp (σsq / P k)) *
          ∫ x in orderedSimplex R,
            Real.exp (-(σsq / P 0) *
              (x (Fin.last 2) /
                (if hm : 0 < (2 : ℕ) then
                  x ⟨2 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm one_pos)⟩
                else 1))) *
              ∏ k : Fin 2, (x k.castSucc)⁻¹ *
                Real.exp (-(σsq / P k.castSucc) *
                  (x k.castSucc /
                    (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.castSucc.isLt⟩
                      else 1))) := by
  intro P σsq R ℙ γ
  have hP : ∀ k, 0 < P k := fun k ↦ by fin_cases k <;> norm_num [P]
  have hσ : 0 < σsq := by norm_num [σsq]
  have hR : ∀ k, 0 < R k := fun k ↦ by fin_cases k <;> norm_num [R]
  have hind : ProbabilityTheory.iIndepFun γ ℙ := iIndepFun_canonicalRayleighMeasure hP hσ
  have hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ :=
    hasLaw_canonicalRayleighMeasure hP hσ
  refine ⟨hP, hσ, hR, hind, hlaw, ?_⟩
  rw [outageProb_eq_integral_orderedSimplex_split hind hP hσ hlaw R]
  change (∏ k : Fin 3, (σsq / P k) * Real.exp (σsq / P k)) *
      ∫ x in orderedSimplex R, splitOuterIntegrand 2 P σsq (P (Fin.last 2)) x ≠
    (∏ k : Fin 3, (σsq / P k) * Real.exp (σsq / P k)) *
      ∫ x in orderedSimplex R, splitOuterIntegrand 2 P σsq (P 0) x
  have hpre_pos : 0 < ∏ k : Fin 3, (σsq / P k) * Real.exp (σsq / P k) :=
    Finset.prod_pos fun k _ ↦ mul_pos (div_pos hσ (hP k)) (Real.exp_pos _)
  have hint1 : IntegrableOn (splitOuterIntegrand 2 P σsq (P (Fin.last 2)))
      (orderedSimplex R) volume :=
    integrableOn_splitOuterIntegrand 2 P σsq (P (Fin.last 2)) R
  have hint0 : IntegrableOn (splitOuterIntegrand 2 P σsq (P 0)) (orderedSimplex R) volume :=
    integrableOn_splitOuterIntegrand 2 P σsq (P 0) R
  have hdiff_pos : ∀ x ∈ orderedSimplex R,
      0 < splitOuterIntegrand 2 P σsq (P (Fin.last 2)) x -
        splitOuterIntegrand 2 P σsq (P 0) x := by
    intro x hx
    have hx1 : 0 < x 1 := pos_of_orderedSimplex hx 1
    have hx2 : 0 < x (Fin.last 2) := pos_of_orderedSimplex hx (Fin.last 2)
    have hx2_eq : x (Fin.last 2) = x 2 := rfl
    have hratio : 0 < x 2 / x 1 := hx2_eq ▸ div_pos hx2 hx1
    have hexp_lt : Real.exp (-(σsq / P 0) * (x (Fin.last 2) / x 1)) <
        Real.exp (-(σsq / P (Fin.last 2)) * (x (Fin.last 2) / x 1)) := by
      refine Real.exp_lt_exp.mpr ?_
      have hP0 : P 0 = 1 := by simp [P]
      have hP2 : P (Fin.last 2) = 2 := by simp [P]
      rw [hP0, hP2, hx2_eq]
      dsimp [σsq]
      nlinarith
    have hprod_pos : 0 < ∏ k : Fin 2, (x k.castSucc)⁻¹ *
        Real.exp (-(σsq / P k.castSucc) *
          (x k.castSucc /
            (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.castSucc.isLt⟩
              else 1))) :=
      Finset.prod_pos fun k _ ↦
        mul_pos (inv_pos.mpr (pos_of_orderedSimplex hx k.castSucc)) (Real.exp_pos _)
    dsimp [splitOuterIntegrand]
    rw [← hx2_eq, ← sub_mul]
    exact mul_pos (sub_pos.mpr hexp_lt) hprod_pos
  have hx₀ : (![3 / 2, 3, 6] : Fin 3 → ℝ) ∈ orderedSimplex R := by
    rw [orderedSimplex_def]
    intro k
    have ha1 : accumRate R 1 = 1 := by
      rw [accumRate_def, Fin.sum_univ_three]
      norm_num [R]
    have ha2 : accumRate R 2 = 2 := by
      rw [accumRate_def, Fin.sum_univ_three]
      norm_num [R]
    fin_cases k
    · simp [ha1]
      norm_num
    · simp [ha2]
      norm_num
    · simp [Fin.sum_univ_three, R]
      norm_num
  have hvol_ne : volume (orderedSimplex R) ≠ 0 :=
    ((isOpen_orderedSimplex' R).measure_pos volume ⟨![3 / 2, 3, 6], hx₀⟩).ne'
  have hint_pos : 0 < ∫ x in orderedSimplex R,
      (splitOuterIntegrand 2 P σsq (P (Fin.last 2)) x -
        splitOuterIntegrand 2 P σsq (P 0) x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem (isOpen_orderedSimplex' R).measurableSet
        fun x hx ↦ (hdiff_pos x hx).le)
      (hint1.sub hint0)]
    have hsupp : orderedSimplex R ⊆
        Function.support (fun x ↦ splitOuterIntegrand 2 P σsq (P (Fin.last 2)) x -
          splitOuterIntegrand 2 P σsq (P 0) x) ∩ orderedSimplex R :=
      fun x hx ↦ ⟨(hdiff_pos x hx).ne', hx⟩
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hvol_ne) (measure_mono hsupp)
  rw [integral_sub hint1 hint0, sub_pos] at hint_pos
  exact ne_of_gt (mul_lt_mul_of_pos_left hint_pos hpre_pos)

end EqOutToxkRew1Erratum

section EqHKKxErratum

/-- Repaired Appendix B inductive step identity for `hbar R k x` with denominator `(i : ℝ)`
in the logarithmic sum over `1 ≤ i ≤ K - k` (repairing `\eqref{eqn:h_K_k_x}` in
`shi_WCL2022_0705.tex`, lines 572–576). -/
theorem hbar_step_poly_log {K : ℕ} (R : Fin K → ℝ) {k : ℕ} (hk : k < K) {x : ℝ} (hx : 0 < x) :
    hbar R k x =
      (-1 : ℝ) ^ (K - k + 1) * x +
        (∑ i ∈ Finset.range (K - k),
          hbarCoeff R (k + 1) i *
            (Real.log ((2 : ℝ) ^ prefixRate R k)) ^ (i + 1) / (i + 1 : ℝ)) +
        (-1 : ℝ) ^ (K - k) * (2 : ℝ) ^ prefixRate R k -
        ∑ i ∈ Finset.Icc 1 (K - k),
          (hbarCoeff R (k + 1) (i - 1) / (i : ℝ)) * (Real.log x) ^ i := by
  rw [hbar_eq_poly_log R hk.le hx, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, add_comm _ (hbarCoeff R k 0)]
  rw [hbarCoeff_zero_eq R hk]
  have hpre : (∑ l : Fin K, if (l : ℕ) < k then R l else 0) = prefixRate R k := rfl
  rw [hpre]
  have hsum_eq : (∑ j ∈ Finset.range (K - k),
      hbarCoeff R k (j + 1) * (Real.log x) ^ (j + 1)) =
      -(∑ i ∈ Finset.Icc 1 (K - k),
        (hbarCoeff R (k + 1) (i - 1) / (i : ℝ)) * (Real.log x) ^ i) := by
    have hbij : (∑ j ∈ Finset.range (K - k),
        -(hbarCoeff R k (j + 1) * (Real.log x) ^ (j + 1))) =
        ∑ i ∈ Finset.Icc 1 (K - k),
          -(hbarCoeff R k i * (Real.log x) ^ i) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
          by rw [Finset.mem_Icc] at hi; omega⟩)
        (fun j _ ↦ rfl)
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc
      (∑ j ∈ Finset.range (K - k), hbarCoeff R k (j + 1) * (Real.log x) ^ (j + 1))
        = -∑ j ∈ Finset.range (K - k), -(hbarCoeff R k (j + 1) * (Real.log x) ^ (j + 1)) := by
          rw [← Finset.sum_neg_distrib]
          simp_rw [neg_neg]
      _ = -∑ i ∈ Finset.Icc 1 (K - k), -(hbarCoeff R k i * (Real.log x) ^ i) := by
          rw [hbij]
      _ = -∑ i ∈ Finset.Icc 1 (K - k),
            (hbarCoeff R (k + 1) (i - 1) / (i : ℝ)) * (Real.log x) ^ i := by
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          rw [hbarCoeff_succ_eq R hk j]
          push_cast
          ring
  rw [hsum_eq]
  ring

/-- Counterexample refuting denominator `i + 1` in the logarithmic sum of
`\eqref{eqn:h_K_k_x}` (`shi_WCL2022_0705.tex`, lines 572–576) at `K = 3`, `k = 1`,
`R = ![2, 1, 1]`, and `x = 2`. -/
theorem eq_h_K_k_x_counterexample :
    let K : ℕ := 3
    let k : ℕ := 1
    let R : Fin 3 → ℝ := ![2, 1, 1]
    let x : ℝ := 2
    0 < k ∧ k < K ∧ (∀ l, 0 < R l) ∧ 0 < x ∧ x < (2 : ℝ) ^ prefixRate R k ∧
      hbar R k x ≠
        (-1 : ℝ) ^ (K - k + 1) * x +
          (∑ i ∈ Finset.range (K - k),
            hbarCoeff R (k + 1) i *
              (Real.log ((2 : ℝ) ^ prefixRate R k)) ^ (i + 1) / (i + 1 : ℝ)) +
          (-1 : ℝ) ^ (K - k) * (2 : ℝ) ^ prefixRate R k -
          ∑ i ∈ Finset.Icc 1 (K - k),
            (hbarCoeff R (k + 1) (i - 1) / (i + 1 : ℝ)) * (Real.log x) ^ i := by
  intro K k R x
  have hR : ∀ l, 0 < R l := fun l ↦ by fin_cases l <;> norm_num [R]
  have hpre : prefixRate R 1 = 2 := by
    rw [prefixRate_def, Fin.sum_univ_three]
    norm_num [R]
  have hx_lt : x < (2 : ℝ) ^ prefixRate R k := by
    dsimp [k, x]
    rw [hpre]
    norm_num
  refine ⟨by omega, by omega, hR, by norm_num [x], hx_lt, ?_⟩
  rw [hbar_step_poly_log R (by omega) (by norm_num [x])]
  have hc20 : hbarCoeff R 2 0 = 48 * Real.log 2 - 8 := by
    rw [hbarCoeff_zero_eq R (by omega)]
    simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_zero,
      pow_one]
    rw [hbarCoeff_self]
    have hsum3 : (∑ l : Fin 3, R l) = 4 := by
      rw [Fin.sum_univ_three]
      norm_num [R]
    have hpre2 : (∑ l : Fin 3, if (l : ℕ) < 2 then R l else 0) = 3 := by
      rw [Fin.sum_univ_three]
      norm_num [R]
    rw [hsum3, hpre2, Real.log_rpow (by norm_num) 3]
    norm_num
    ring
  have hc21 : hbarCoeff R 2 1 = -16 := by
    rw [hbarCoeff_succ_eq R (by omega) 0, hbarCoeff_self]
    have hsum3 : (∑ l : Fin 3, R l) = 4 := by
      rw [Fin.sum_univ_three]
      norm_num [R]
    rw [hsum3]
    norm_num
  have hdiff :
      ((-1 : ℝ) ^ (K - k + 1) * x +
        (∑ i ∈ Finset.range (K - k),
          hbarCoeff R (k + 1) i *
            (Real.log ((2 : ℝ) ^ prefixRate R k)) ^ (i + 1) / (i + 1 : ℝ)) +
        (-1 : ℝ) ^ (K - k) * (2 : ℝ) ^ prefixRate R k -
        ∑ i ∈ Finset.Icc 1 (K - k),
          (hbarCoeff R (k + 1) (i - 1) / (i : ℝ)) * (Real.log x) ^ i) -
      ((-1 : ℝ) ^ (K - k + 1) * x +
        (∑ i ∈ Finset.range (K - k),
          hbarCoeff R (k + 1) i *
            (Real.log ((2 : ℝ) ^ prefixRate R k)) ^ (i + 1) / (i + 1 : ℝ)) +
        (-1 : ℝ) ^ (K - k) * (2 : ℝ) ^ prefixRate R k -
        ∑ i ∈ Finset.Icc 1 (K - k),
          (hbarCoeff R (k + 1) (i - 1) / (i + 1 : ℝ)) * (Real.log x) ^ i) =
      Real.log 2 * (4 - (64 / 3 : ℝ) * Real.log 2) := by
    have hIcc : Finset.Icc 1 (K - k) = {1, 2} := by decide
    dsimp [K, k, x] at hIcc ⊢
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
      Finset.sum_singleton, Nat.add_one_sub_one, Nat.cast_one, pow_one, Nat.cast_ofNat]
    rw [hc20, hc21]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_low : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hneg : Real.log 2 * (4 - (64 / 3 : ℝ) * Real.log 2) < 0 := by nlinarith
  intro heq
  rw [heq, sub_self] at hdiff
  linarith

end EqHKKxErratum

end

end Papers.arxiv_2209_12785
