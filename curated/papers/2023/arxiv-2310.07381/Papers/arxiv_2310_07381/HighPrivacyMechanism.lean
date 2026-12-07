module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias
   Oechtering, "Extremal Mechanisms for Pointwise Maximal Leakage", arXiv:2310.07381 (v1),
   https://arxiv.org/abs/2310.07381v1, DOI: https://doi.org/10.1109/TIFS.2024.3449556. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07381.BinaryMechanism
public import Papers.arxiv_2310_07381.PolytopeAndCardinality

import PaperLib.InformationTheory.DifferentialPrivacy.Basic

/-!
# Extremal Mechanisms for Pointwise Maximal Leakage: Privacy Regions and High-Privacy Mechanism

Privacy-region zero-entry disclosure limits (Lemma 2), the closed-form optimal mechanism in the
high-privacy regime $\varepsilon \in [0, \varepsilon_1(P_X))$ (Theorem 3, Example 1),
and extremal-entry / column-merging definitions for `arXiv:2310.07381v1` ("Extremal Mechanisms for
Pointwise Maximal Leakage", Leonhard Grosse, Sara Saeidian, Tobias Oechtering, 2023; IEEE TIFS
2024, DOI `10.1109/TIFS.2024.3449556`).

## Main declarations

- `Papers.arxiv_2310_07381.zero_count_le_pred_of_inPrivacyRegion`,
  `Papers.arxiv_2310_07381.pos_of_outputMarginal_pos_of_lt_threshold1`: **Lemma 2**
  (`lem:privacyregiondisclosure`), proving that when $\varepsilon$ lies in privacy region $k$, any
  column with positive output marginal contains at most $k - 1$ zero entries (hence all entries
  are strictly positive in the first privacy region $k = 1$).
- `Papers.arxiv_2310_07381.lemma2_all_zero_column_counterexample`: counterexample on `Fin 3`
  showing that the positive-marginal hypothesis $P_Y(y) > 0$ is necessary in Lemma 2 (an all-zero
  column has $3 > 0 = k - 1$ zeros).
- `Papers.arxiv_2310_07381.highPrivacyOptimalMechanism`,
  `Papers.arxiv_2310_07381.highPrivacyOptimalMechanism_mem_feasibleMechanismsN`,
  `Papers.arxiv_2310_07381.highPrivacyOptimalMechanism_binary_areColumnEquiv`,
  `Papers.arxiv_2310_07381.highPrivacyExample1_eq`: closed-form high-privacy optimal mechanism
  (`thrm:highprivacymechanism`), feasibility on $[0, \varepsilon_1(P_X)]$, binary equivalence with
  Theorem 2, and verification of Example 1 (`ex:highprivacymech`).
- `Papers.arxiv_2310_07381.IsExtremalEntry`, `Papers.arxiv_2310_07381.mergeColumnsKernel`:
  extremal-entry predicate and deterministic column-merging Markov kernel used in Lemmas 3–7.

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07381v1`):

- `sections/regions.tex` & `sections/appendix.tex`:
  `\label{lem:privacyregiondisclosure}` (`zero_count_le_pred_of_inPrivacyRegion`,
  `lemma2_all_zero_column_counterexample`).
- `sections/high_privacy.tex`: `\label{thrm:highprivacymechanism}` (`highPrivacyOptimalMechanism`)
  and `\label{ex:highprivacymech}` (`highPrivacyExample1_eq`).

## Formalization Notes

- **Lemma 2 (`lem:privacyregiondisclosure`)**: the paper states that every column of
  $\bm P \in \mathcal{M}_N(\varepsilon)$ contains at most $k - 1$ zero entries when $\varepsilon$
  is in privacy region $k$, omitting the condition $P_Y(y) > 0$. Any mechanism with an all-zero
  column (permitted in $\mathcal{M}_N(\varepsilon)$) has $N > k - 1$ zero entries in that column;
  see `lemma2_all_zero_column_counterexample`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07381

open InformationTheory ProbabilityTheory Real

section PrivacyRegionsDisclosure

/-- Helper: an order embedding `Fin l ↪o Fin N` satisfies `i.val ≤ (e i).val` for every `i`. -/
private lemma orderEmbedding_val_le {l N : ℕ} (e : Fin l ↪o Fin N) (i : Fin l) :
    i.val ≤ (e i).val := by
  obtain ⟨v, hv⟩ := i
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    have hv_lt : v < l := Nat.lt_of_succ_lt hv
    have hlt : (⟨v, hv_lt⟩ : Fin l) < ⟨v + 1, hv⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self v)
    have helt : (e ⟨v, hv_lt⟩).val < (e ⟨v + 1, hv⟩).val := e.strictMono hlt
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hv_lt) helt)

/-- **Lemma 2 (`lem:privacyregiondisclosure`)**: if $\varepsilon$ lies in privacy region $k$ and
column $y$ has positive output marginal $P_Y(y) > 0$, then column $y$ contains at most $k - 1$
zero entries. -/
theorem zero_count_le_pred_of_inPrivacyRegion {N M k : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hreg : InPrivacyRegion pX k ε)
    {P : Fin N → Fin M → ℝ} (hP : P ∈ feasibleMechanismsNM N M pX ε)
    {y : Fin M} (hy : 0 < outputMarginal pX P y) :
    (Finset.univ.filter fun x : Fin N ↦ P x y = 0).card ≤ k - 1 := by
  obtain ⟨hk1, hkN, hε_lo, hε_hi⟩ := inPrivacyRegion_iff.mp hreg
  obtain ⟨hPK, hPPML⟩ := mem_feasibleMechanismsNM_iff.mp hP
  have hε0 : 0 ≤ ε := (privacyThreshold_nonneg hpX (by omega)).trans hε_lo
  have hlin := (isEpsPML_iff_linear hpX.isProbDist.nonneg hPK.nonneg hε0).mp hPPML
  let S_nz : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ 0 < P x y
  let l : ℕ := S_nz.card
  have hl_le_N : l ≤ N := by simpa [l] using S_nz.card_le_univ
  have hmarg_nz : outputMarginal pX P y = ∑ x ∈ S_nz, pX x * P x y := by
    rw [outputMarginal_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin N ↦ 0 < P x y)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ ¬ 0 < P x y), pX x * P x y = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle : P x y ≤ 0 := not_lt.mp (Finset.mem_filter.mp hx).2
        have heq : P x y = 0 := le_antisymm hle (hPK.nonneg x y)
        simp [heq]
    rw [hzero, add_zero]
  have hexp_le_nz : Real.exp (-ε) ≤ ∑ x ∈ S_nz, pX x := by
    have h1 :
        outputMarginal pX P y ≤ (∑ x ∈ S_nz, pX x) * (Real.exp ε * outputMarginal pX P y) := by
      calc
        outputMarginal pX P y = ∑ x ∈ S_nz, pX x * P x y := hmarg_nz
        _ ≤ ∑ x ∈ S_nz, pX x * (Real.exp ε * outputMarginal pX P y) :=
              Finset.sum_le_sum fun x _ ↦
                mul_le_mul_of_nonneg_left (hlin x (hpX.pos x) y) (hpX.pos x).le
        _ = (∑ x ∈ S_nz, pX x) * (Real.exp ε * outputMarginal pX P y) :=
              (Finset.sum_mul _ _ _).symm
    have h2 : 1 ≤ (∑ x ∈ S_nz, pX x) * Real.exp ε := by
      nlinarith [hy, Real.exp_pos ε]
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos ε)).mpr h2
  have hnz_le_prefix : ∑ x ∈ S_nz, pX x ≤ ∑ x : Fin N with x.val < l, pX x := by
    let e : Fin l ↪o Fin N := S_nz.orderEmbOfFin rfl
    have hsum_e : ∑ x ∈ S_nz, pX x = ∑ i : Fin l, pX (e i) := by
      have hmap : S_nz = Finset.univ.map e.toEmbedding := by
        ext x
        simp [e, S_nz]
      rw [hmap, Finset.sum_map]
      rfl
    have hsum_pref : ∑ x : Fin N with x.val < l, pX x =
        ∑ i : Fin l, pX ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl_le_N⟩ := by
      refine Finset.sum_bij
        (fun (x : Fin N) (hx : x ∈ Finset.univ.filter fun z : Fin N ↦ z.val < l) ↦
          (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin l))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin l → ℕ) hab))
        (fun i _ ↦ ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hl_le_N⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_e, hsum_pref]
    refine Finset.sum_le_sum fun i _ ↦ hpX.antitone ?_
    exact Fin.mk_le_mk.mpr (orderEmbedding_val_le e i)
  by_contra hgt
  push Not at hgt
  have hcompl : (Finset.univ.filter fun x : Fin N ↦ P x y = 0).card + l = N := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun x : Fin N ↦ P x y = 0) (fun _ : Fin N ↦ (1 : ℕ))
    have hsame : Finset.univ.filter (fun x : Fin N ↦ ¬ P x y = 0) = S_nz := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_nz]
      exact ⟨fun hne ↦ lt_of_le_of_ne (hPK.nonneg x y) (Ne.symm hne), fun hpos ↦ hpos.ne'⟩
    rw [hsame] at hpart
    simpa [l] using hpart
  have hl_le : l ≤ N - k := by omega
  have hpref_le : ∑ x : Fin N with x.val < l, pX x ≤ ∑ x : Fin N with x.val < N - k, pX x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x _ _ ↦ (hpX.pos x).le)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  have hexp_le : Real.exp (-ε) ≤ Real.exp (-privacyThreshold pX k) := by
    rw [exp_neg_privacyThreshold hpX (by omega)]
    exact hexp_le_nz.trans (hnz_le_prefix.trans hpref_le)
  have hthresh_le : privacyThreshold pX k ≤ ε := by
    linarith [Real.exp_le_exp.mp hexp_le]
  linarith

/-- **Lemma 2 corollary (high-privacy positivity)**: when $\varepsilon \in [0, \varepsilon_1(P_X))$
and column $y$ has positive output marginal $P_Y(y) > 0$, every entry $P(x, y)$ in column $y$ is
strictly positive. -/
lemma pos_of_outputMarginal_pos_of_lt_threshold1 {N M : ℕ} (hN : 1 < N)
    {pX : Fin N → ℝ} (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < privacyThreshold pX 1) {P : Fin N → Fin M → ℝ}
    (hP : P ∈ feasibleMechanismsNM N M pX ε) {y : Fin M}
    (hy : 0 < outputMarginal pX P y) (x : Fin N) :
    0 < P x y := by
  have hreg : InPrivacyRegion pX 1 ε := by
    rw [inPrivacyRegion_iff, Nat.sub_self, privacyThreshold_zero hpX.isProbDist]
    exact ⟨le_rfl, by omega, hε0, hε1⟩
  have hcard := zero_count_le_pred_of_inPrivacyRegion hpX hreg hP hy
  rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at hcard
  obtain ⟨hPK, _⟩ := mem_feasibleMechanismsNM_iff.mp hP
  refine lt_of_le_of_ne (hPK.nonneg x y) fun hzero ↦ ?_
  have hmem : x ∈ Finset.univ.filter (fun z : Fin N ↦ P z y = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hzero.symm⟩
  rw [hcard] at hmem
  exact Finset.notMem_empty x hmem

/-- **Counterexample to Lemma 2 without $P_Y(y) > 0$**: for $N = 3$, uniform prior
$P_X = (1/3, 1/3, 1/3)$, and $\varepsilon = \log(5/4) \in [0, \varepsilon_1(P_X))$ ($k = 1$), the
constant mechanism concentrating all probability mass on column $y_0$ belongs to
$\mathcal{M}_3(\varepsilon)$ while columns $y_1, y_2$ each contain $3 > 0 = k - 1$ zeros. -/
theorem lemma2_all_zero_column_counterexample :
    let pX : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let ε : ℝ := Real.log (5 / 4)
    let P : Fin 3 → Fin 3 → ℝ := fun _ y ↦ if y = 0 then 1 else 0
    IsFullSupportOrderedPrior pX ∧ InPrivacyRegion pX 1 ε ∧
      P ∈ feasibleMechanismsN 3 pX ε ∧
      (Finset.univ.filter fun x : Fin 3 ↦ P x 1 = 0).card = 3 := by
  intro pX ε P
  have hpX : IsFullSupportOrderedPrior pX := by
    rw [isFullSupportOrderedPrior_iff, isProbDist_iff]
    refine ⟨⟨fun _ ↦ by norm_num [pX], ?_⟩, fun _ ↦ by norm_num [pX], fun _ _ _ ↦ le_rfl⟩
    simp [pX]
  have hε0 : 0 ≤ ε := Real.log_nonneg (by norm_num)
  have hε1 : ε < privacyThreshold pX 1 := by
    rw [privacyThreshold_apply]
    have hsum : (∑ i : Fin 3 with i.val < 3 - 1, pX i) = 2 / 3 := by
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 3 - 1) = {0, 1} := by
        ext i; fin_cases i <;> simp
      rw [hfilt, Finset.sum_pair (by decide)]
      norm_num [pX]
    rw [hsum, ← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hreg : InPrivacyRegion pX 1 ε := by
    rw [inPrivacyRegion_iff, Nat.sub_self, privacyThreshold_zero hpX.isProbDist]
    exact ⟨le_rfl, by omega, hε0, hε1⟩
  have hP : P ∈ feasibleMechanismsN 3 pX ε := by
    rw [feasibleMechanismsN_eq_setOf_linear hpX hε0]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases j;
      · simp [P, pX, ε, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]; norm_num
      · simp [P]
      · simp [P]
    · simp [P]
    · fin_cases j <;> simp [P]
  have hcard : (Finset.univ.filter fun x : Fin 3 ↦ P x 1 = 0).card = 3 := by
    have hall : Finset.univ.filter (fun x : Fin 3 ↦ P x 1 = 0) = Finset.univ := by
      ext x; simp [P]
    rw [hall, Finset.card_univ, Fintype.card_fin]
  exact ⟨hpX, hreg, hP, hcard⟩

end PrivacyRegionsDisclosure

section HighPrivacyOptimalMechanism

/-- Closed-form optimal mechanism in the high-privacy regime
$\varepsilon \in [0, \varepsilon_1(P_X))$ (Theorem 3, `thrm:highprivacymechanism`):
$P^*_{Y|X=x_i}(y_j) = 1 - e^\varepsilon (1 - P_X(x_i))$ for $i = j$ and $e^\varepsilon P_X(x_j)$
for $i \neq j$. -/
noncomputable def highPrivacyOptimalMechanism {N : ℕ} (pX : Fin N → ℝ) (ε : ℝ) :
    Fin N → Fin N → ℝ :=
  fun i j ↦ if i = j then 1 - Real.exp ε * (1 - pX i) else Real.exp ε * pX j

/-- Unfolding formula for `highPrivacyOptimalMechanism`. -/
lemma highPrivacyOptimalMechanism_def {N : ℕ} (pX : Fin N → ℝ) (ε : ℝ) :
    highPrivacyOptimalMechanism pX ε =
      fun i j ↦ if i = j then 1 - Real.exp ε * (1 - pX i) else Real.exp ε * pX j := by
  unfold highPrivacyOptimalMechanism; rfl

/-- Evaluation lemma for `highPrivacyOptimalMechanism`. -/
@[simp, grind =]
lemma highPrivacyOptimalMechanism_apply {N : ℕ} (pX : Fin N → ℝ) (ε : ℝ) (i j : Fin N) :
    highPrivacyOptimalMechanism pX ε i j =
      if i = j then 1 - Real.exp ε * (1 - pX i) else Real.exp ε * pX j := by
  unfold highPrivacyOptimalMechanism; rfl

/-- Every output marginal of `highPrivacyOptimalMechanism pX ε` equals the prior `pX j`. -/
lemma outputMarginal_highPrivacyOptimalMechanism {N : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX)
    (ε : ℝ) (j : Fin N) :
    outputMarginal pX (highPrivacyOptimalMechanism pX ε) j = pX j := by
  rw [outputMarginal_apply]
  have hterm (i : Fin N) :
      pX i * highPrivacyOptimalMechanism pX ε i j =
        Real.exp ε * pX j * pX i + (if i = j then pX j * (1 - Real.exp ε) else 0) := by
    rw [highPrivacyOptimalMechanism_apply]
    split_ifs with hij
    · subst hij; ring
    · ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpX.sum_eq_one, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- For any full-support ordered prior `pX` and $\varepsilon \in [0, \varepsilon_1(P_X)]$,
`highPrivacyOptimalMechanism pX ε` belongs to $\mathcal{M}_N(\varepsilon)$. -/
theorem highPrivacyOptimalMechanism_mem_feasibleMechanismsN {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ privacyThreshold pX 1) :
    highPrivacyOptimalMechanism pX ε ∈ feasibleMechanismsN N pX ε := by
  have hN_pos : 0 < N := hpX.card_pos
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  by_cases hM0 : M = 0
  · subst hM0
    have hp0 : pX 0 = 1 := by
      have := hpX.isProbDist.sum_eq_one
      simpa [Fin.sum_univ_one] using this
    rw [feasibleMechanismsN_eq_setOf_linear hpX hε0]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i; fin_cases j
      simp [highPrivacyOptimalMechanism_apply, hp0, Real.one_le_exp hε0]
    · fin_cases i
      simp [highPrivacyOptimalMechanism_apply, hp0]
    · fin_cases i; fin_cases j
      simp [highPrivacyOptimalMechanism_apply, hp0]
  have hexp_le : Real.exp ε ≤ (∑ i : Fin (M + 1) with i.val < M, pX i)⁻¹ := by
    calc
      Real.exp ε ≤ Real.exp (privacyThreshold pX 1) := Real.exp_le_exp.mpr hε1
      _ = (∑ i : Fin (M + 1) with i.val < M, pX i)⁻¹ := by
            simpa using exp_privacyThreshold hpX (by omega : 1 < M + 1)
  have hP_nn : ∀ i j : Fin (M + 1), 0 ≤ highPrivacyOptimalMechanism pX ε i j := by
    intro i j
    rw [highPrivacyOptimalMechanism_apply]
    split_ifs with hij
    · subst hij
      have h1_sub : 1 - pX i ≤ ∑ x : Fin (M + 1) with x.val < M, pX x := by
        have hcomp : 1 - pX i = ∑ k : Fin M, pX (i.succAbove k) := by
          have hsum := Fin.sum_univ_succAbove pX i
          rw [hpX.isProbDist.sum_eq_one] at hsum
          linarith
        have hpref : (∑ x : Fin (M + 1) with x.val < M, pX x) = ∑ k : Fin M, pX k.castSucc := by
          refine Finset.sum_bij
            (fun (x : Fin (M + 1)) (hx : x ∈ Finset.univ.filter fun z : Fin (M + 1) ↦ z.val < M) ↦
              (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin M))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin M → ℕ) hab))
            (fun k _ ↦ ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hcomp, hpref]
        refine Finset.sum_le_sum fun k _ ↦ hpX.antitone ?_
        dsimp [Fin.succAbove]
        split_ifs
        · exact le_rfl
        · exact Fin.castSucc_le_succ k
      have hS_pos : 0 < ∑ x : Fin (M + 1) with x.val < M, pX x := by
        simpa using prefix_sum_pos_of_lt hpX (by omega : 1 < M + 1)
      have hmul_le : Real.exp ε * (1 - pX i) ≤ 1 := by
        calc
          Real.exp ε * (1 - pX i)
              ≤ (∑ x : Fin (M + 1) with x.val < M, pX x)⁻¹ *
                  (∑ x : Fin (M + 1) with x.val < M, pX x) :=
                mul_le_mul hexp_le h1_sub (sub_nonneg.mpr (hpX.isProbDist.le_one i))
                  (inv_nonneg.mpr hS_pos.le)
          _ = 1 := inv_mul_cancel₀ hS_pos.ne'
      linarith
    · exact mul_nonneg (Real.exp_pos ε).le (hpX.pos j).le
  rw [feasibleMechanismsN_eq_setOf_linear hpX hε0]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, hP_nn⟩
  · rw [← outputMarginal_apply, outputMarginal_highPrivacyOptimalMechanism hpX.isProbDist ε j,
      highPrivacyOptimalMechanism_apply, sub_nonpos]
    split_ifs with hij
    · subst hij
      have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε0
      have hp1 : pX i ≤ 1 := hpX.isProbDist.le_one i
      nlinarith
    · exact le_of_eq (mul_comm _ _)
  · have hterm (j : Fin (M + 1)) :
        highPrivacyOptimalMechanism pX ε i j =
          Real.exp ε * pX j + (if j = i then 1 - Real.exp ε else 0) := by
      rw [highPrivacyOptimalMechanism_apply]
      split_ifs with h1 h2 h2
      · subst h1; ring
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpX.isProbDist.sum_eq_one, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

/-- For binary alphabets (`N = 2`) in the high-privacy regime $\varepsilon < \varepsilon_1(P_X)$,
`highPrivacyOptimalMechanism pX ε` is column-permutation equivalent to
`binaryOptimalMechanism pX ε`. -/
theorem highPrivacyOptimalMechanism_binary_areColumnEquiv {pX : Fin 2 → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε1 : ε < privacyThreshold pX 1) :
    AreColumnEquiv (highPrivacyOptimalMechanism pX ε) (binaryOptimalMechanism pX ε) := by
  have hsum : pX 0 + pX 1 = 1 := by
    have := hpX.isProbDist.sum_eq_one
    simpa [Fin.sum_univ_two] using this
  have hbranch : pX 0 < Real.exp (-ε) := by
    have hlt : Real.exp (-privacyThreshold pX 1) < Real.exp (-ε) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hε1)
    rw [exp_neg_privacyThreshold hpX (by omega)] at hlt
    have hpref : (∑ i : Fin 2 with i.val < 2 - 1, pX i) = pX 0 := by
      have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ i.val < 2 - 1) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hfilt, Finset.sum_singleton]
    rwa [hpref] at hlt
  refine areColumnEquiv_iff.mpr ⟨Equiv.swap 0 1, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, binaryOptimalMechanism_apply, eq_true hbranch, ite_true,
      Equiv.swap_apply_left, Equiv.swap_apply_right, highPrivacyOptimalMechanism_apply,
      one_ne_zero, zero_ne_one, ite_false]
  · linear_combination -Real.exp ε * hsum
  · linear_combination -Real.exp ε * hsum

/-- **Example 1 (`ex:highprivacymech`)**: for $P_X = (2/5, 1/5, 1/5, 1/5)$ and
$\varepsilon = \log(9/8)$, `highPrivacyOptimalMechanism pX ε` evaluates entry-for-entry to the
displayed $4 \times 4$ matrix in Example 1. -/
theorem highPrivacyExample1_eq :
    let pX : Fin 4 → ℝ := ![2 / 5, 1 / 5, 1 / 5, 1 / 5]
    let ε : ℝ := Real.log (9 / 8)
    let expected : Fin 4 → Fin 4 → ℝ :=
      ![![0.325, 0.225, 0.225, 0.225],
        ![0.45, 0.1, 0.225, 0.225],
        ![0.45, 0.225, 0.1, 0.225],
        ![0.45, 0.225, 0.225, 0.1]]
    highPrivacyOptimalMechanism pX ε = expected := by
  intro pX ε expected
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [highPrivacyOptimalMechanism_apply, pX, ε, expected,
      Real.exp_log (by norm_num : (0 : ℝ) < 9 / 8)] <;> norm_num

end HighPrivacyOptimalMechanism

section ExtremalEntriesAndMerging

/-- Entry `(i, j)` of `P` is **extremal** at level `ε` if
`P i j = Real.exp ε * outputMarginal pX P j`. -/
def IsExtremalEntry {N M : ℕ} (pX : Fin N → ℝ) (P : Fin N → Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) : Prop :=
  P i j = Real.exp ε * outputMarginal pX P j

/-- Unfolding formula for `IsExtremalEntry`. -/
lemma isExtremalEntry_def {N M : ℕ} (pX : Fin N → ℝ) (P : Fin N → Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) :
    IsExtremalEntry pX P ε i j = (P i j = Real.exp ε * outputMarginal pX P j) := by
  unfold IsExtremalEntry; rfl

/-- Characterization of `IsExtremalEntry`. -/
@[simp, grind =]
lemma isExtremalEntry_iff {N M : ℕ} {pX : Fin N → ℝ} {P : Fin N → Fin M → ℝ} {ε : ℝ}
    {i : Fin N} {j : Fin M} :
    IsExtremalEntry pX P ε i j ↔ P i j = Real.exp ε * outputMarginal pX P j := by
  unfold IsExtremalEntry; rfl

/-- Deterministic column-merging Markov kernel on `Fin N` sending column `u` into column `v` and
leaving all other columns fixed. -/
def mergeColumnsKernel (N : ℕ) (u v : Fin N) : Fin N → Fin N → ℝ :=
  fun y z ↦ if y = u then (if z = v then 1 else 0) else (if z = y then 1 else 0)

/-- Unfolding formula for `mergeColumnsKernel`. -/
lemma mergeColumnsKernel_def (N : ℕ) (u v : Fin N) :
    mergeColumnsKernel N u v =
      fun y z ↦ if y = u then (if z = v then 1 else 0) else (if z = y then 1 else 0) := by
  unfold mergeColumnsKernel; rfl

/-- Evaluation lemma for `mergeColumnsKernel`. -/
@[simp, grind =]
lemma mergeColumnsKernel_apply (N : ℕ) (u v y z : Fin N) :
    mergeColumnsKernel N u v y z =
      if y = u then (if z = v then 1 else 0) else (if z = y then 1 else 0) := by
  unfold mergeColumnsKernel; rfl

/-- `mergeColumnsKernel N u v` is a discrete Markov kernel. -/
lemma mergeColumnsKernel_isDiscreteMarkovKernel (N : ℕ) (u v : Fin N) :
    IsDiscreteMarkovKernel (mergeColumnsKernel N u v) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun y z ↦ ?_, fun y ↦ ?_⟩
  · rw [mergeColumnsKernel_apply]; split_ifs <;> norm_num
  · simp [mergeColumnsKernel_apply]

/-- Composing `P` with `mergeColumnsKernel N u v` (when `u ≠ v`) zeroes column `u`, adds column `u`
into column `v`, and leaves all other columns unchanged. -/
lemma compKernel_mergeColumnsKernel_apply {N : ℕ} (P : Fin N → Fin N → ℝ) {u v : Fin N}
    (huv : u ≠ v) (i z : Fin N) :
    compKernel P (mergeColumnsKernel N u v) i z =
      if z = u then 0 else if z = v then P i u + P i v else P i z := by
  rw [compKernel_apply]
  by_cases hzu : z = u
  · subst hzu
    simp only [ite_true]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [mergeColumnsKernel_apply]
    split_ifs with hyu huv' <;> simp_all
  · by_cases hzv : z = v
    · subst hzv
      simp only [huv.symm, ite_false, ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hrest : ∑ y ∈ Finset.univ.erase u, P i y * mergeColumnsKernel N u z y z =
          P i z := by
        rw [Finset.sum_eq_single z]
        · simp [mergeColumnsKernel_apply, huv.symm]
        · intro y hy hyz
          have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
          simp [mergeColumnsKernel_apply, hyu, hyz.symm]
        · intro hz_not
          exact False.elim (hz_not (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ z⟩))
      rw [hrest]
      simp [mergeColumnsKernel_apply]
    · simp only [hzu, hzv, ite_false]
      rw [Finset.sum_eq_single z]
      · simp [mergeColumnsKernel_apply, hzu]
      · intro y _ hyz
        rw [mergeColumnsKernel_apply]
        split_ifs with hyu hzv' <;> simp_all
      · intro hz_not
        exact False.elim (hz_not (Finset.mem_univ z))

end ExtremalEntriesAndMerging

end Papers.arxiv_2310_07381

end
