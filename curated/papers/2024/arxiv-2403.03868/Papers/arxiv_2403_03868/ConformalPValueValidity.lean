module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Zhimei Ren, "Confidence on the
   Focal: Conformal Prediction with Selection-Conditional Coverage", arXiv:2403.03868 (v3),
   https://arxiv.org/abs/2403.03868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03868.ReferenceSet
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Conformal P-Value Validity and Dominance over Jin–Candès P-Values

Formalization of Section 4.2 (`implementation.tex:182-215`) and Appendix E.2, **Lemma 2**
(`\label{lem:pvals_compare}`, `appendix.tex:2468-2574`) of Jin and Ren (`arXiv:2403.03868v3`),
under standard Lean axioms: randomized conformal and Jin–Candès (2023) baseline p-values, null
validity under conditional exchangeability, deterministic dominance when `S(x, ·)` is antitone,
repaired indicator-score equalities, and three compiling counterexamples.

## Main declarations
- `Papers.arxiv_2403_03868.conformalPValueRand`, `Papers.arxiv_2403_03868.jinCandesPValue`,
  `Papers.arxiv_2403_03868.jinCandesPValueRand`
- `Papers.arxiv_2403_03868.conformalPValue_null_le`,
  `Papers.arxiv_2403_03868.conformalPValueRand_null_le`
- `Papers.arxiv_2403_03868.conformalPValue_le_jinCandesPValue`,
  `Papers.arxiv_2403_03868.conformalPValueRand_le_jinCandesPValueRand`
- `Papers.arxiv_2403_03868.conformalPValue_eq_jinCandesPValue_of_indicator`,
  `Papers.arxiv_2403_03868.conformalPValueRand_eq_jinCandesPValueRand_of_indicator`
- `Papers.arxiv_2403_03868.exists_literal_conformalPValueRand_gt_t`,
  `Papers.arxiv_2403_03868.exists_linear_penalty_conformalPValue_lt`,
  `Papers.arxiv_2403_03868.exists_indicator_boundary_conformalPValue_lt`

## Source correspondence
- `appendix.tex:2477-2490` and **Lemma 2** (`\label{lem:pvals_compare}`,
  `implementation.tex:209-213`, `appendix.tex:2496-2574`): p-value definitions, null validity,
  dominance, and indicator scores.

## Formalization notes
1. `appendix.tex:2481-2482` (`arXiv:2403.03868v3`) misplaces `)` in `p_j^rand`, multiplying both
   sums by `U_{n+j}` (`exists_literal_conformalPValueRand_gt_t`); `appendix.tex:2545` uses the
   standard tie-broken `U_{n+j} E + G^+` (`conformalPValueRand`).
2. `appendix.tex:2507` (`arXiv:2403.03868v3`) writes `hatμ(x) - (sup 2|hatμ|)y` while
   `appendix.tex:2571` uses `hatμ(x) - (sup 2|hatμ|) 1{y > c}`, neither giving equality
   unconditionally (`exists_linear_penalty_conformalPValue_lt`,
   `exists_indicator_boundary_conformalPValue_lt`); `hatμ(x₁) - hatμ(x₂) < M` restores equality.
-/

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Finset
namespace Papers.arxiv_2403_03868
/-! ### 1. Randomized conformal p-values and Jin–Candès (2023) baseline p-values -/
section Definitions
variable {𝒳 : Type*} {n m : ℕ}
/-- **Randomized conformal p-value** `p_j^{\mathrm{rand}}` (`appendix.tex:2481-2482, 2545`). -/
noncomputable def conformalPValueRand (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (u : ℝ) : ℝ :=
  (u * (1 + (#(@Finset.filter (Fin n)
      (fun i ↦ S (dc i).1.1 (dc i).1.2 = S (dt j).1 (dt j).2 ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ) : ℝ)) +
    (#(@Finset.filter (Fin n)
      (fun i ↦ S (dt j).1 (dt j).2 < S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ) : ℝ)) / ((n : ℝ) + 1)
theorem conformalPValueRand_def (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (u : ℝ) :
    conformalPValueRand S dc dt j u =
      (u * (1 + (#(@Finset.filter (Fin n)
          (fun i ↦ S (dc i).1.1 (dc i).1.2 = S (dt j).1 (dt j).2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ)) +
        (#(@Finset.filter (Fin n)
          (fun i ↦ S (dt j).1 (dt j).2 < S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ)) / ((n : ℝ) + 1) := by rfl
private lemma card_eq_add_gt_filter {ι : Type*} [Fintype ι] (a : ι → ℝ) (b : ℝ) (Q : ι → Prop) :
    (#(@Finset.filter ι (fun i ↦ a i = b ∧ Q i) (Classical.decPred _) Finset.univ) : ℝ) +
      (#(@Finset.filter ι (fun i ↦ b < a i ∧ Q i) (Classical.decPred _) Finset.univ) : ℝ) =
      (#(@Finset.filter ι (fun i ↦ b ≤ a i ∧ Q i) (Classical.decPred _) Finset.univ) : ℝ) := by
  classical
  let Feq := @Finset.filter ι (fun i ↦ a i = b ∧ Q i) (Classical.decPred _) Finset.univ
  let Fgt := @Finset.filter ι (fun i ↦ b < a i ∧ Q i) (Classical.decPred _) Finset.univ
  have hdisj : Disjoint Feq Fgt := Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
    linarith [(@Finset.mem_filter ι _ (Classical.decPred _) _ i).mp h₁ |>.2.1,
      (@Finset.mem_filter ι _ (Classical.decPred _) _ i).mp h₂ |>.2.1]
  have hunion : Feq ∪ Fgt =
      @Finset.filter ι (fun i ↦ b ≤ a i ∧ Q i) (Classical.decPred _) Finset.univ := by
    ext i; rw [Finset.mem_union, (@Finset.mem_filter ι _ (Classical.decPred _) Finset.univ i),
      (@Finset.mem_filter ι _ (Classical.decPred _) Finset.univ i),
      (@Finset.mem_filter ι _ (Classical.decPred _) Finset.univ i)]
    exact ⟨fun h ↦ h.elim (fun ⟨u, e, q⟩ ↦ ⟨u, e.ge, q⟩) (fun ⟨u, l, q⟩ ↦ ⟨u, l.le, q⟩),
      fun ⟨u, l, q⟩ ↦ l.eq_or_lt.elim (fun e ↦ Or.inl ⟨u, e.symm, q⟩) (fun t ↦ Or.inr ⟨u, t, q⟩)⟩
  exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
/-- When `u ≤ 1`, `conformalPValueRand S dc dt j u ≤ conformalPValue S dc dt j`. -/
theorem conformalPValueRand_le_conformalPValue (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) {u : ℝ} (hu₁ : u ≤ 1) :
    conformalPValueRand S dc dt j u ≤ conformalPValue S dc dt j := by
  rw [conformalPValueRand_def, conformalPValue_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcard := card_eq_add_gt_filter (fun i : Fin n ↦ S (dc i).1.1 (dc i).1.2)
    (S (dt j).1 (dt j).2) (fun i ↦ (dc i).2 ≤ (dc i).1.2)
  have hmul : u * (1 + (#(@Finset.filter (Fin n)
      (fun i ↦ S (dc i).1.1 (dc i).1.2 = S (dt j).1 (dt j).2 ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ) : ℝ)) ≤ 1 * (1 + _) :=
    mul_le_mul_of_nonneg_right hu₁ (add_nonneg zero_le_one (Nat.cast_nonneg _))
  linarith
/-- For `u ∈ [0, 1]`, `conformalPValueRand S dc dt j u ∈ [0, 1]`. -/
theorem conformalPValueRand_mem_Icc (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    conformalPValueRand S dc dt j u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by have := hu.1; rw [conformalPValueRand_def]; positivity,
    (conformalPValueRand_le_conformalPValue S dc dt j hu.2).trans
      (conformalPValue_le_one S dc dt j)⟩
/-- **Jin–Candès (2023) deterministic conformal p-value** `\bar{p}_j` (`appendix.tex:2487`). -/
noncomputable def jinCandesPValue (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) : ℝ :=
  (1 + (#(@Finset.filter (Fin n) (fun i ↦ S (dt j).1 (dt j).2 ≤ S (dc i).1.1 (dc i).2)
      (Classical.decPred _) Finset.univ) : ℝ)) / ((n : ℝ) + 1)
theorem jinCandesPValue_def (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    jinCandesPValue S dc dt j =
      (1 + (#(@Finset.filter (Fin n) (fun i ↦ S (dt j).1 (dt j).2 ≤ S (dc i).1.1 (dc i).2)
          (Classical.decPred _) Finset.univ) : ℝ)) / ((n : ℝ) + 1) := by rfl
/-- Every `jinCandesPValue` lies in `(0, 1]`. -/
theorem jinCandesPValue_mem_Ioc (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    jinCandesPValue S dc dt j ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨by rw [jinCandesPValue_def]; positivity, ?_⟩
  rw [jinCandesPValue_def, div_le_one (by positivity)]
  have hle : (#(@Finset.filter (Fin n) (fun i ↦ S (dt j).1 (dt j).2 ≤ S (dc i).1.1 (dc i).2)
      (Classical.decPred _) Finset.univ) : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  linarith

/-- **Jin–Candès (2023) randomized p-value** `\bar{p}_j^{\mathrm{rand}}` (`appendix.tex:2488`). -/
noncomputable def jinCandesPValueRand (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (u : ℝ) : ℝ :=
  (u * (1 + (#(@Finset.filter (Fin n) (fun i ↦ S (dc i).1.1 (dc i).2 = S (dt j).1 (dt j).2)
      (Classical.decPred _) Finset.univ) : ℝ)) +
    (#(@Finset.filter (Fin n) (fun i ↦ S (dt j).1 (dt j).2 < S (dc i).1.1 (dc i).2)
      (Classical.decPred _) Finset.univ) : ℝ)) / ((n : ℝ) + 1)
theorem jinCandesPValueRand_def (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (u : ℝ) :
    jinCandesPValueRand S dc dt j u =
      (u * (1 + (#(@Finset.filter (Fin n) (fun i ↦ S (dc i).1.1 (dc i).2 = S (dt j).1 (dt j).2)
          (Classical.decPred _) Finset.univ) : ℝ)) +
        (#(@Finset.filter (Fin n) (fun i ↦ S (dt j).1 (dt j).2 < S (dc i).1.1 (dc i).2)
          (Classical.decPred _) Finset.univ) : ℝ)) / ((n : ℝ) + 1) := by rfl
/-- For `u ∈ [0, 1]`, `jinCandesPValueRand S dc dt j u ∈ [0, 1]`. -/
theorem jinCandesPValueRand_mem_Icc (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    jinCandesPValueRand S dc dt j u ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hu with ⟨hu₀, hu₁⟩
  refine ⟨by rw [jinCandesPValueRand_def]; positivity, ?_⟩
  rw [jinCandesPValueRand_def, div_le_one (by positivity)]
  have hcard := card_eq_add_gt_filter (fun i : Fin n ↦ S (dc i).1.1 (dc i).2)
    (S (dt j).1 (dt j).2) (fun _ ↦ True)
  simp only [and_true] at hcard
  have hle : (#(@Finset.filter (Fin n) (fun i ↦ S (dt j).1 (dt j).2 ≤ S (dc i).1.1 (dc i).2)
      (Classical.decPred _) Finset.univ) : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hmul : u * (1 + (#(@Finset.filter (Fin n)
      (fun i ↦ S (dc i).1.1 (dc i).2 = S (dt j).1 (dt j).2) (Classical.decPred _)
      Finset.univ) : ℝ)) ≤ 1 * (1 + _) :=
    mul_le_mul_of_nonneg_right hu₁ (add_nonneg zero_le_one (Nat.cast_nonneg _))
  linarith
end Definitions
/-! ### 2. Lemma 2 Parts 1 & 2: Type-I error validity under conditional exchangeability -/
section TypeIErrorValidity
private noncomputable def gtCount {ι : Type*} (R : Finset ι) (v : ι → ℝ) (k : ι) : ℕ :=
  #(@Finset.filter ι (fun r ↦ v k < v r) (Classical.decPred _) R)
private noncomputable def eqCount {ι : Type*} (R : Finset ι) (v : ι → ℝ) (k : ι) : ℕ :=
  #(@Finset.filter ι (fun r ↦ v r = v k) (Classical.decPred _) R)
private noncomputable def tieBreakProb {ι : Type*} (R : Finset ι) (v : ι → ℝ) (x : ℝ)
    (k : ι) : ℝ :=
  (TauCeti.Probability.uniformMeasure 0 1).real
    {u : ℝ | (gtCount R v k : ℝ) + u * (eqCount R v k : ℝ) ≤ x}
private lemma measureReal_Iic_uniform_zero_one (x : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic x) = max 0 (min 1 x) := by
  rw [← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
  split_ifs with h1 h2
  · rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
  · rw [min_eq_left h2, max_eq_right zero_le_one]
  · rw [min_eq_right (not_le.mp h2).le, max_eq_right (not_le.mp h1).le]; ring
private lemma tieBreakProb_of_mem {ι : Type*} {R : Finset ι} (v : ι → ℝ) {k : ι}
    (hk : k ∈ R) (x : ℝ) :
    tieBreakProb R v x k = max 0 (min 1 ((x - (gtCount R v k : ℝ)) / (eqCount R v k : ℝ))) := by
  have heq : (0 : ℝ) < (eqCount R v k : ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨k, (@Finset.mem_filter ι _ (Classical.decPred _) R k).mpr ⟨hk, rfl⟩⟩)
  rw [tieBreakProb, show {u : ℝ | (gtCount R v k : ℝ) + u * (eqCount R v k : ℝ) ≤ x} =
      Set.Iic ((x - (gtCount R v k : ℝ)) / (eqCount R v k : ℝ)) by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_Iic, le_div_iff₀ heq]
    constructor <;> intro h <;> linarith, measureReal_Iic_uniform_zero_one]
private lemma sum_tieBreakProb_eq_min {ι : Type*} (R : Finset ι) (v : ι → ℝ) {x : ℝ}
    (hx : 0 ≤ x) : ∑ k ∈ R, tieBreakProb R v x k = min (#R : ℝ) x := by
  classical
  generalize hc : #R = c; induction c using Nat.strong_induction_on generalizing R x with
  | ind c ih =>
    rcases R.eq_empty_or_nonempty with rfl | hR; · subst hc; simp [hx]
    let M : ℝ := R.sup' hR v
    let B := @Finset.filter ι (fun r ↦ v r = M) (Classical.decPred _) R
    let R' := @Finset.filter ι (fun r ↦ v r < M) (Classical.decPred _) R
    have hdisj : Disjoint B R' := Finset.disjoint_left.mpr fun r hrB hrR' ↦ by
      linarith [(@Finset.mem_filter ι _ (Classical.decPred _) R r).mp hrB |>.2,
        (@Finset.mem_filter ι _ (Classical.decPred _) R r).mp hrR' |>.2]
    have hunion : B ∪ R' = R := by
      ext r; simp only [B, R', Finset.mem_union,
        (@Finset.mem_filter ι _ (Classical.decPred _) R r)]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hr ↦ (Finset.le_sup' v hr).lt_or_eq.elim
        (fun hlt ↦ Or.inr ⟨hr, hlt⟩) (fun heq ↦ Or.inl ⟨hr, heq⟩)⟩
    have hB_pos : 0 < #B := by
      rcases Finset.exists_mem_eq_sup' hR v with ⟨r₀, hr₀, hs⟩
      exact Finset.card_pos.mpr ⟨r₀, (@Finset.mem_filter _ _ _ R r₀).mpr ⟨hr₀, hs.symm⟩⟩
    have hcardR : #B + #R' = #R :=
      (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
    have hsumB : ∑ k ∈ B, tieBreakProb R v x k = min (#B : ℝ) x := by
      have hterm : ∀ k ∈ B, tieBreakProb R v x k = min 1 (x / (#B : ℝ)) := fun k hkB ↦ by
        rcases (@Finset.mem_filter ι _ (Classical.decPred _) R k).mp hkB with ⟨hkR, hvk⟩
        have hgt0 : gtCount R v k = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun r hr ↦ by rw [hvk]; exact not_lt.mpr (Finset.le_sup' v hr))
        have heqB : eqCount R v k = #B := congrArg Finset.card (by
          ext r; simp only [B, (@Finset.mem_filter ι _ (Classical.decPred _) R r), hvk])
        rw [tieBreakProb_of_mem v hkR x, hgt0, heqB, Nat.cast_zero, sub_zero]
        exact max_eq_right (le_min zero_le_one (div_nonneg hx (Nat.cast_nonneg _)))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hBp : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB_pos
      rcases le_or_gt x (#B : ℝ) with hxB | hxB
      · rw [min_eq_right ((div_le_one hBp).mpr hxB), min_eq_right hxB, mul_div_cancel₀ _ hBp.ne']
      · rw [min_eq_left ((one_le_div hBp).mpr hxB.le), min_eq_left hxB.le, mul_one]
    have htermR' : ∀ k ∈ R', tieBreakProb R v x k = tieBreakProb R' v (x - (#B : ℝ)) k := by
      intro k hkR'
      rcases (@Finset.mem_filter ι _ (Classical.decPred _) R k).mp hkR' with ⟨_, hvk⟩
      have hfilt : @Finset.filter ι (fun r ↦ v k < v r) (Classical.decPred _) R =
          B ∪ @Finset.filter ι (fun r ↦ v k < v r) (Classical.decPred _) R' := by
        ext r; simp only [B, R', Finset.mem_union,
          (@Finset.mem_filter ι _ (Classical.decPred _) _ r)]
        exact ⟨fun ⟨hr, hlt⟩ ↦ (Finset.le_sup' v hr).lt_or_eq.elim
            (fun hltM ↦ Or.inr ⟨⟨hr, hltM⟩, hlt⟩) (fun heqM ↦ Or.inl ⟨hr, heqM⟩),
          fun h ↦ h.elim (fun ⟨hr, heqM⟩ ↦ ⟨hr, heqM ▸ hvk⟩) (fun ⟨⟨hr, _⟩, hlt⟩ ↦ ⟨hr, hlt⟩)⟩
      have hgt_eq : gtCount R v k = #B + gtCount R' v k := by
        rw [gtCount, hfilt, Finset.card_union_of_disjoint
          (hdisj.mono_right (Finset.filter_subset _ R')), gtCount]
      have heq_eq : eqCount R v k = eqCount R' v k := congrArg Finset.card (by
        ext r; simp only [R', (@Finset.mem_filter ι _ (Classical.decPred _) _ r)]
        exact ⟨fun ⟨hr, he⟩ ↦ ⟨⟨hr, he ▸ hvk⟩, he⟩, fun ⟨⟨hr, _⟩, he⟩ ↦ ⟨hr, he⟩⟩)
      simp only [tieBreakProb]; congr 1; ext u
      simp only [Set.mem_ofPred_eq, hgt_eq, heq_eq, Nat.cast_add]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hsplit := Finset.sum_union (f := tieBreakProb R v x) hdisj
    rw [hunion, hsumB] at hsplit; rw [hsplit, Finset.sum_congr rfl htermR']
    have hcardR_real : (c : ℝ) = (#B : ℝ) + (#R' : ℝ) := by
      exact_mod_cast hc.symm.trans hcardR.symm
    rcases le_or_gt x (#B : ℝ) with hxB | hxB
    · have hzero : ∑ k ∈ R', tieBreakProb R' v (x - (#B : ℝ)) k = 0 :=
        Finset.sum_eq_zero fun k hkR' ↦ by
          rw [tieBreakProb_of_mem v hkR']
          have hle0 : (x - (#B : ℝ) - (gtCount R' v k : ℝ)) / (eqCount R' v k : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (by linarith [Nat.cast_nonneg (α := ℝ) (gtCount R' v k)]) (Nat.cast_nonneg _)
          rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
      rw [hzero, add_zero, min_eq_right hxB, hcardR_real,
        min_eq_right (hxB.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))]
    · rw [ih #R' (by omega) R' (by linarith) rfl, min_eq_left hxB.le, hcardR_real]
      rcases le_total (#R' : ℝ) (x - (#B : ℝ)) with hle | hle
      · rw [min_eq_left hle, min_eq_left (by linarith)]
      · rw [min_eq_right hle, min_eq_right (by linarith)]; ring
private noncomputable def nullIndices {𝒳 : Type*} {n : ℕ}
    (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) : Finset (Fin (n + 1)) :=
  @Finset.filter (Fin (n + 1)) (fun k ↦ (z k).2 ≤ (z k).1.2) (Classical.decPred _) Finset.univ
private def hatScoreVec {𝒳 : Type*} {n : ℕ} (S : 𝒳 → ℝ → ℝ)
    (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (k : Fin (n + 1)) : ℝ := S (z k).1.1 (z k).1.2
private noncomputable def scoreVecCount {𝒳 : Type*} {n : ℕ} (R : ℝ → ℝ → Prop) (S : 𝒳 → ℝ → ℝ)
    (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (k : Fin (n + 1)) : ℕ :=
  #(@Finset.filter (Fin (n + 1))
    (fun r ↦ (z r).2 ≤ (z r).1.2 ∧ R (hatScoreVec S z r) (hatScoreVec S z k))
    (Classical.decPred _) Finset.univ)
private lemma scoreVecCount_eq_filter {𝒳 : Type*} {n : ℕ} (R : ℝ → ℝ → Prop) (S : 𝒳 → ℝ → ℝ)
    (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (k : Fin (n + 1)) :
    scoreVecCount R S z k = #(@Finset.filter (Fin (n + 1))
      (fun r ↦ R (hatScoreVec S z r) (hatScoreVec S z k)) (Classical.decPred _)
      (nullIndices z)) := by
  rw [scoreVecCount, nullIndices]; congr 1; ext r
  rw [(@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ r),
    (@Finset.mem_filter _ _ (Classical.decPred _) _ r),
    (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ r)]; tauto
private lemma card_filter_fin_succ {n : ℕ} (P : Fin (n + 1) → Prop) :
    #(@Finset.filter (Fin (n + 1)) P (Classical.decPred _) Finset.univ) =
      @ite ℕ (P (Fin.last n)) (Classical.propDecidable _) 1 0 +
        #(@Finset.filter (Fin n) (fun i ↦ P (Fin.castSucc i))
          (Classical.decPred _) Finset.univ) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc, add_comm]
private lemma scoreVecCount_last {𝒳 : Type*} {n m : ℕ} (R : ℝ → ℝ → Prop) (S : 𝒳 → ℝ → ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (zt : Fin m → (𝒳 × ℝ) × ℝ) (j : Fin m) :
    scoreVecCount R S (augmentedTuple dc zt j) (Fin.last n) =
      @ite ℕ ((zt j).2 ≤ (zt j).1.2 ∧ R (S (zt j).1.1 (zt j).1.2) (S (zt j).1.1 (zt j).1.2))
        (Classical.propDecidable _) 1 0 +
      #(@Finset.filter (Fin n)
        (fun i ↦ R (S (dc i).1.1 (dc i).1.2) (S (zt j).1.1 (zt j).1.2) ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) := by
  rw [scoreVecCount, card_filter_fin_succ]
  have h1 : (augmentedTuple dc zt j (Fin.last n)).2 ≤ (augmentedTuple dc zt j (Fin.last n)).1.2 ∧
      R (hatScoreVec S (augmentedTuple dc zt j) (Fin.last n))
        (hatScoreVec S (augmentedTuple dc zt j) (Fin.last n)) ↔
      (zt j).2 ≤ (zt j).1.2 ∧ R (S (zt j).1.1 (zt j).1.2) (S (zt j).1.1 (zt j).1.2) := by
    simp [hatScoreVec, augmentedTuple_last]
  congr 1
  · by_cases h : (zt j).2 ≤ (zt j).1.2 ∧ R (S (zt j).1.1 (zt j).1.2) (S (zt j).1.1 (zt j).1.2)
    · rw [ite_eq_left (h1.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt h1.mp h), ite_eq_right h]
  · congr 1; ext i; rw [(@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ i),
      (@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ i)]
    simp only [hatScoreVec, augmentedTuple_castSucc, augmentedTuple_last, and_comm]
private lemma scoreVecCount_comp_perm {𝒳 : Type*} {n : ℕ} (R : ℝ → ℝ → Prop) (S : 𝒳 → ℝ → ℝ)
    (z : Fin (n + 1) → (𝒳 × ℝ) × ℝ) (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    scoreVecCount R S (z ∘ σ) k = scoreVecCount R S z (σ k) := by
  refine Finset.card_bij (fun r _ ↦ σ r) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    fun b hb ↦ ?_
  · exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (σ r)).mpr
      ⟨Finset.mem_univ _, (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ r).mp hr |>.2⟩
  · have hP := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ b).mp hb |>.2
    exact ⟨σ.symm b, (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ _).mpr
      ⟨Finset.mem_univ _, by simpa [hatScoreVec] using hP⟩, σ.apply_symm_apply b⟩
private lemma measurable_augmentedSample {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n m : ℕ} {Zcalib : Fin n → Ω → (𝒳 × ℝ) × ℝ} {Ztest : Fin m → Ω → (𝒳 × ℝ) × ℝ}
    (hMeasC : ∀ i, Measurable (Zcalib i)) (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m) :
    Measurable (fun ω ↦ augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j) :=
  measurable_pi_iff.mpr (Fin.lastCases (by simpa [augmentedTuple_last] using hMeasT j)
    fun i ↦ by simpa [augmentedTuple_castSucc] using hMeasC i)
private lemma measurable_comp_perm {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {N : ℕ}
    {f : Ω → Fin N → α} (hf : Measurable f) (σ : Equiv.Perm (Fin N)) :
    Measurable (fun ω ↦ f ω ∘ σ) :=
  (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (σ r)).comp hf
private lemma map_augmentedSample_comp_perm {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n m : ℕ} {μ : Measure Ω} {Zcalib : Fin n → Ω → (𝒳 × ℝ) × ℝ}
    {Ztest : Fin m → Ω → (𝒳 × ℝ) × ℝ} {j : Fin m}
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    (hMeasC : ∀ i, Measurable (Zcalib i)) (hMeasT : ∀ ℓ, Measurable (Ztest ℓ))
    (σ : Equiv.Perm (Fin (n + 1))) :
    μ.map (fun ω ↦ augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j ∘ σ) =
      μ.map (fun ω ↦ augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j) := by
  have hW := measurable_augmentedSample hMeasC hMeasT j
  have hO : Measurable (fun ω ↦ otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j) :=
    measurable_pi_iff.mpr fun ℓ ↦ measurable_fst.comp (hMeasT ℓ.1)
  have hmap := congrArg (Measure.map Prod.fst) (hExch σ)
  rwa [Measure.map_map measurable_fst ((measurable_comp_perm hW σ).prodMk hO),
    Measure.map_map measurable_fst (hW.prodMk hO)] at hmap
private lemma measurable_scoreVecCount_last {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    {R : ℝ → ℝ → Prop} (hR : MeasurableSet {q : ℝ × ℝ | R q.1 q.2})
    {S : 𝒳 → ℝ → ℝ} (hMeasS : Measurable (Function.uncurry S)) :
    Measurable (fun z : Fin (n + 1) → (𝒳 × ℝ) × ℝ ↦ (scoreVecCount R S z (Fin.last n) : ℝ)) := by
  have hS : ∀ k, Measurable (fun z : Fin (n + 1) → (𝒳 × ℝ) × ℝ ↦ hatScoreVec S z k) :=
    fun k ↦ hMeasS.comp (measurable_fst.comp (measurable_pi_apply k))
  simp_rw [scoreVecCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  refine Finset.measurable_sum Finset.univ fun r _ ↦ Measurable.ite ?_
    measurable_const measurable_const
  exact (measurableSet_le (measurable_snd.comp (measurable_pi_apply r))
    (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply r)))).inter
    (hR.preimage ((hS r).prodMk (hS (Fin.last n))))

/-- **Lemma 2, Part 2 — Randomized conformal p-value validity** (`\label{lem:pvals_compare}`,
`appendix.tex:2498-2502, 2534-2562`): for all `t ≥ 0` (in particular `t ∈ [0, 1]`),
`ℙ(p_j^{\mathrm{rand}} ≤ t, Y_{n+j} ≤ c_{n+j}) ≤ t`. -/
theorem conformalPValueRand_null_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : 𝒳 → ℝ → ℝ} (hMeasS : Measurable (Function.uncurry S))
    {Zcalib : Fin n → Ω → (𝒳 × ℝ) × ℝ} {Ztest : Fin m → Ω → (𝒳 × ℝ) × ℝ}
    (hMeasC : ∀ i, Measurable (Zcalib i)) (hMeasT : ∀ ℓ, Measurable (Ztest ℓ))
    {j : Fin m} (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    {Uj : Ω → ℝ} (hU : HasLaw Uj (TauCeti.Probability.uniformMeasure 0 1) μ)
    (hIndep : IndepFun (fun ω ↦ (fun i ↦ Zcalib i ω, fun ℓ ↦ Ztest ℓ ω)) Uj μ)
    {t : ℝ} (ht₀ : 0 ≤ t) :
    μ.real {ω | conformalPValueRand S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1) j (Uj ω) ≤ t ∧
      (Ztest j ω).2 ≤ (Ztest j ω).1.2} ≤ t := by
  let ν := TauCeti.Probability.uniformMeasure 0 1
  let W : Ω → Fin (n + 1) → (𝒳 × ℝ) × ℝ :=
    fun ω ↦ augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j
  have hW : Measurable W := measurable_augmentedSample hMeasC hMeasT j
  have hAug : Measurable (fun p : (Fin n → (𝒳 × ℝ) × ℝ) × (Fin m → (𝒳 × ℝ) × ℝ) ↦
      augmentedTuple p.1 p.2 j) :=
    measurable_augmentedSample (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
      (fun ℓ ↦ (measurable_pi_apply ℓ).comp measurable_snd) j
  have hIndepW : IndepFun W Uj μ := hIndep.comp hAug measurable_id
  let A : Set ((Fin (n + 1) → (𝒳 × ℝ) × ℝ) × ℝ) :=
    {p | (p.1 (Fin.last n)).2 ≤ (p.1 (Fin.last n)).1.2 ∧
      (scoreVecCount (fun a b ↦ b < a) S p.1 (Fin.last n) : ℝ) +
        p.2 * (scoreVecCount (· = ·) S p.1 (Fin.last n) : ℝ) ≤ t * ((n : ℝ) + 1)}
  have hπlast : Measurable (fun p : (Fin (n + 1) → (𝒳 × ℝ) × ℝ) × ℝ ↦ p.1 (Fin.last n)) :=
    (measurable_pi_apply (Fin.last n)).comp measurable_fst
  have hLt : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hEq : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hA : MeasurableSet A :=
    (measurableSet_le (measurable_snd.comp hπlast)
      (measurable_snd.comp (measurable_fst.comp hπlast))).inter
      (measurableSet_le (((measurable_scoreVecCount_last hLt hMeasS).comp measurable_fst).add
        (measurable_snd.mul ((measurable_scoreVecCount_last hEq hMeasS).comp measurable_fst)))
        measurable_const)
  have hEventEq : {ω | conformalPValueRand S (fun i ↦ Zcalib i ω)
        (fun ℓ ↦ (Ztest ℓ ω).1) j (Uj ω) ≤ t ∧ (Ztest j ω).2 ≤ (Ztest j ω).1.2} =
      (fun ω ↦ (W ω, Uj ω)) ⁻¹' A := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, W, augmentedTuple_last]
    rw [and_comm]; refine and_congr_right fun hjc ↦ ?_
    rw [conformalPValueRand_def, div_le_iff₀ (by positivity), scoreVecCount_last,
      scoreVecCount_last, ite_eq_right (fun ⟨_, h⟩ ↦ lt_irrefl _ h), zero_add,
      ite_eq_left ⟨hjc, rfl⟩, Nat.cast_add, Nat.cast_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun k ↦ Equiv.swap k (Fin.last n)
  let Φ : Fin (n + 1) → (Fin (n + 1) → (𝒳 × ℝ) × ℝ) × ℝ → (Fin (n + 1) → (𝒳 × ℝ) × ℝ) × ℝ :=
    fun k p ↦ (p.1 ∘ σ k, p.2)
  have hΦ_meas : ∀ k, Measurable (Φ k) := fun k ↦
    (measurable_comp_perm measurable_fst (σ k)).prodMk measurable_snd
  have hLawProd : μ.map (fun ω ↦ (W ω, Uj ω)) = (μ.map W).prod ν := by
    rw [hIndepW.map_prod_eq_prod_map_map hW.aemeasurable hU.aemeasurable, hU.map_eq]
  have hMeasTerm : ∀ k : Fin (n + 1),
      μ ((fun ω ↦ (W ω, Uj ω)) ⁻¹' A) = ((μ.map W).prod ν) (Φ k ⁻¹' A) := fun k ↦ by
    have hWσ := measurable_comp_perm hW (σ k)
    have hIndepWσ : IndepFun (fun ω ↦ W ω ∘ σ k) Uj μ :=
      hIndepW.comp (measurable_comp_perm measurable_id (σ k)) measurable_id
    have hLawσ : μ.map (fun ω ↦ (W ω ∘ σ k, Uj ω)) = (μ.map W).prod ν := by
      rw [hIndepWσ.map_prod_eq_prod_map_map hWσ.aemeasurable hU.aemeasurable,
        map_augmentedSample_comp_perm hExch hMeasC hMeasT (σ k), hU.map_eq]
    have hpre : (fun ω ↦ (W ω ∘ σ k, Uj ω)) ⁻¹' A = (fun ω ↦ (W ω, Uj ω)) ⁻¹' (Φ k ⁻¹' A) := rfl
    rw [← Measure.map_apply_of_aemeasurable (hW.aemeasurable.prodMk hU.aemeasurable) hA, hLawProd,
      ← hLawσ, Measure.map_apply_of_aemeasurable (hWσ.aemeasurable.prodMk hU.aemeasurable) hA,
      hpre, ← Measure.map_apply_of_aemeasurable (hW.aemeasurable.prodMk hU.aemeasurable)
        (hA.preimage (hΦ_meas k)), hLawProd, hLawσ]
  have hPointwise : ∀ z : Fin (n + 1) → (𝒳 × ℝ) × ℝ,
      ∑ k : Fin (n + 1), ν (Prod.mk z ⁻¹' (Φ k ⁻¹' A)) ≤ ENNReal.ofReal (t * ((n : ℝ) + 1)) := by
    intro z
    rw [ENNReal.le_ofReal_iff_toReal_le
        (ENNReal.sum_lt_top.mpr (fun _ _ ↦ measure_lt_top ν _) |>.ne) (by positivity),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν _)]
    have hsum_eq : ∑ k : Fin (n + 1), (ν (Prod.mk z ⁻¹' (Φ k ⁻¹' A))).toReal =
        ∑ k ∈ nullIndices z,
          tieBreakProb (nullIndices z) (hatScoreVec S z) (t * ((n : ℝ) + 1)) k :=
      (Finset.sum_subset (Finset.subset_univ (nullIndices z)) fun k _ hkN ↦ by
        have hkc : ¬ ((z k).2 ≤ (z k).1.2) := fun h ↦ hkN
          ((@Finset.mem_filter (Fin (n + 1)) _ (Classical.decPred _) Finset.univ k).mpr
            ⟨Finset.mem_univ _, h⟩)
        have hemp : Prod.mk z ⁻¹' (Φ k ⁻¹' A) = ∅ := by
          ext u; simp [Φ, A, σ, Equiv.swap_apply_right, hkc]
        simp [hemp]).symm.trans (Finset.sum_congr rfl fun k hkN ↦ by
        have hkc := (@Finset.mem_filter (Fin (n + 1)) _ (Classical.decPred _) _ k).mp hkN |>.2
        rw [tieBreakProb, ← Measure.real]; congr 1; ext u
        rw [Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        dsimp only [Φ, A]; rw [scoreVecCount_comp_perm, scoreVecCount_comp_perm,
          scoreVecCount_eq_filter, scoreVecCount_eq_filter, ← gtCount, ← eqCount]
        simp [σ, Equiv.swap_apply_right, hkc])
    rw [hsum_eq, sum_tieBreakProb_eq_min _ _ (by positivity)]; exact min_le_right _ _
  have hMainENN : ((n + 1 : ℕ) : ℝ≥0∞) * μ ((fun ω ↦ (W ω, Uj ω)) ⁻¹' A) ≤
      ENNReal.ofReal (t * ((n : ℝ) + 1)) := by
    have : IsProbabilityMeasure (μ.map W) :=
      (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr ‹_›
    have hsum : ((n + 1 : ℕ) : ℝ≥0∞) * μ ((fun ω ↦ (W ω, Uj ω)) ⁻¹' A) =
        ∑ k : Fin (n + 1), ((μ.map W).prod ν) (Φ k ⁻¹' A) := by
      simp_rw [← hMeasTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]; simp_rw [Measure.prod_apply (hA.preimage (hΦ_meas _))]
    rw [← lintegral_finsetSum _ fun k _ ↦
      measurable_measure_prodMk_left (hA.preimage (hΦ_meas k))]
    exact (lintegral_mono hPointwise).trans_eq (by simp)
  rw [hEventEq, Measure.real]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMainENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one,
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (n : ℝ) + 1)

/-- **Lemma 2, Part 1 — Deterministic conformal p-value validity** (`\label{lem:pvals_compare}`,
`implementation.tex:209-213`, `appendix.tex:2498-2501, 2513-2532`): for all `t ≥ 0` (in particular
`t ∈ [0, 1]`), `ℙ(p_j ≤ t, Y_{n+j} ≤ c_{n+j}) ≤ t`. -/
theorem conformalPValue_null_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : 𝒳 → ℝ → ℝ} (hMeasS : Measurable (Function.uncurry S))
    {Zcalib : Fin n → Ω → (𝒳 × ℝ) × ℝ} {Ztest : Fin m → Ω → (𝒳 × ℝ) × ℝ}
    (hMeasC : ∀ i, Measurable (Zcalib i)) (hMeasT : ∀ ℓ, Measurable (Ztest ℓ))
    {j : Fin m} (hExch : IsCondExchangeableAt μ Zcalib Ztest j) {t : ℝ} (ht₀ : 0 ≤ t) :
    μ.real {ω | conformalPValue S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1) j ≤ t ∧
      (Ztest j ω).2 ≤ (Ztest j ω).1.2} ≤ t := by
  let ν := TauCeti.Probability.uniformMeasure 0 1; let μ' : Measure (Ω × ℝ) := μ.prod ν
  let Zc : Fin n → Ω × ℝ → (𝒳 × ℝ) × ℝ := fun i q ↦ Zcalib i q.1
  let Zt : Fin m → Ω × ℝ → (𝒳 × ℝ) × ℝ := fun ℓ q ↦ Ztest ℓ q.1
  have hExch' : IsCondExchangeableAt μ' Zc Zt j := fun σ ↦ by
    have hO : Measurable (fun z : Ω ↦ otherTestCovariates (fun ℓ ↦ Ztest ℓ z) j) :=
      measurable_pi_iff.mpr fun ℓ ↦ measurable_fst.comp (hMeasT ℓ.1)
    have hW := measurable_augmentedSample hMeasC hMeasT j
    change μ'.map ((fun z ↦ (augmentedTuple (fun i ↦ Zcalib i z) (fun ℓ ↦ Ztest ℓ z) j ∘ σ,
        otherTestCovariates (fun ℓ ↦ Ztest ℓ z) j)) ∘ Prod.fst) =
      μ'.map ((fun z ↦ (augmentedTuple (fun i ↦ Zcalib i z) (fun ℓ ↦ Ztest ℓ z) j,
        otherTestCovariates (fun ℓ ↦ Ztest ℓ z) j)) ∘ Prod.fst)
    rw [← Measure.map_map ((measurable_comp_perm hW σ).prodMk hO) measurable_fst,
      ← Measure.map_map (hW.prodMk hO) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, hExch σ]
  have hRand := conformalPValueRand_null_le hMeasS
    (fun i ↦ (hMeasC i).comp measurable_fst) (fun ℓ ↦ (hMeasT ℓ).comp measurable_fst) hExch'
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    (indepFun_prod ((Measurable.of_eval hMeasC).prodMk (Measurable.of_eval hMeasT)) measurable_id)
    ht₀
  let E : Set Ω := {ω | conformalPValue S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1) j ≤ t ∧
    (Ztest j ω).2 ≤ (Ztest j ω).1.2}
  have hSub : E ×ˢ Set.Ioc (0 : ℝ) 1 ⊆
      {q : Ω × ℝ | conformalPValueRand S (fun i ↦ Zc i q) (fun ℓ ↦ (Zt ℓ q).1) j q.2 ≤ t ∧
        (Zt j q).2 ≤ (Zt j q).1.2} := fun ⟨_, _⟩ ⟨⟨hp, hc⟩, _, hu₁⟩ ↦
    ⟨(conformalPValueRand_le_conformalPValue S _ _ j hu₁).trans hp, hc⟩
  have hν1 : ν (Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc]; norm_num
  exact (show μ'.real (E ×ˢ Set.Ioc (0 : ℝ) 1) = μ.real E by
    rw [Measure.real, Measure.prod_prod, hν1, mul_one, ← Measure.real]) ▸
    (measureReal_mono hSub).trans hRand
end TypeIErrorValidity
/-! ### 3. Lemma 2 Part 3: Deterministic dominance over Jin–Candès p-values -/
section Dominance
variable {𝒳 : Type*} {n m : ℕ}
/-- **Lemma 2, Part 3a — Deterministic dominance** (`\label{lem:pvals_compare}`,
`appendix.tex:2505-2506, 2563-2570`): when `S(x, ·)` is antitone, `p_j ≤ \bar{p}_j`. -/
theorem conformalPValue_le_jinCandesPValue {S : 𝒳 → ℝ → ℝ} (hAnti : ∀ x : 𝒳, Antitone (S x))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    conformalPValue S dc dt j ≤ jinCandesPValue S dc dt j := by
  rw [conformalPValue_def, jinCandesPValue_def]
  refine div_le_div_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr
    (Finset.card_le_card fun i hi ↦ ?_)) 1) (by positivity)
  rcases (@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ i).mp hi with ⟨_, hS, hY⟩
  exact (@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ i).mpr
    ⟨Finset.mem_univ _, hS.trans (hAnti (dc i).1.1 hY)⟩
private lemma randScore_sum_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (b u : ℝ) (Q : ι → Prop) :
    u * (1 + (#(@Finset.filter ι (fun i ↦ a i = b ∧ Q i) (Classical.decPred _)
        Finset.univ) : ℝ)) +
      (#(@Finset.filter ι (fun i ↦ b < a i ∧ Q i) (Classical.decPred _) Finset.univ) : ℝ) =
    u + ∑ i : ι, (@ite ℝ (a i = b ∧ Q i) (Classical.propDecidable _) u 0 +
      @ite ℝ (b < a i ∧ Q i) (Classical.propDecidable _) 1 0) := by
  have hsum : ∀ (P : ι → Prop) (c : ℝ),
      c * (#(@Finset.filter ι P (Classical.decPred _) Finset.univ) : ℝ) =
        ∑ i : ι, @ite ℝ (P i) (Classical.propDecidable _) c 0 := fun P c ↦ by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : P i <;> simp [h]
  rw [mul_add, mul_one, add_assoc, hsum, ← one_mul (#(@Finset.filter ι
    (fun i ↦ b < a i ∧ Q i) (Classical.decPred _) Finset.univ) : ℝ), hsum, Finset.sum_add_distrib]

/-- **Lemma 2, Part 3b — Randomized dominance** (`\label{lem:pvals_compare}`,
`appendix.tex:2505-2506, 2573`): for antitone `S(x, ·)` and `u ∈ [0, 1]`,
`p_j^{\mathrm{rand}} ≤ \bar{p}_j^{\mathrm{rand}}`. -/
theorem conformalPValueRand_le_jinCandesPValueRand {S : 𝒳 → ℝ → ℝ}
    (hAnti : ∀ x : 𝒳, Antitone (S x)) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    conformalPValueRand S dc dt j u ≤ jinCandesPValueRand S dc dt j u := by
  rw [conformalPValueRand_def, jinCandesPValueRand_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hR := randScore_sum_eq (fun i : Fin n ↦ S (dc i).1.1 (dc i).2) (S (dt j).1 (dt j).2) u
    (fun _ ↦ True)
  simp only [and_true] at hR; rw [randScore_sum_eq, hR]
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) u
  by_cases h₁ : S (dc i).1.1 (dc i).1.2 = S (dt j).1 (dt j).2 ∧ (dc i).2 ≤ (dc i).1.2
  · have hge : S (dt j).1 (dt j).2 ≤ S (dc i).1.1 (dc i).2 := h₁.1 ▸ hAnti (dc i).1.1 h₁.2
    rw [ite_eq_left h₁, ite_eq_right (fun ⟨hlt, _⟩ ↦ by linarith [h₁.1]), add_zero]
    rcases hge.eq_or_lt with heq | hlt
    · rw [ite_eq_left heq.symm, ite_eq_right (not_lt.mpr heq.ge), add_zero]
    · rw [ite_eq_right (ne_of_gt hlt), ite_eq_left hlt, zero_add]; exact hu₁
  · rw [ite_eq_right h₁, zero_add]
    by_cases h₂ : S (dt j).1 (dt j).2 < S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2
    · have hlt := h₂.1.trans_le (hAnti (dc i).1.1 h₂.2)
      rw [ite_eq_left h₂, ite_eq_right (ne_of_gt hlt), ite_eq_left hlt, zero_add]
    · rw [ite_eq_right h₂]; split_ifs <;> linarith
end Dominance
/-! ### 4. Lemma 2 Part 4: Repaired indicator-score equality and counterexamples -/
section IndicatorScoreAndCounterexamples
private lemma indicator_filter_eq {𝒳 : Type*} {n m : ℕ}
    (hatμ : 𝒳 → ℝ) (c M : ℝ) (hM : ∀ x₁ x₂ : 𝒳, hatμ x₁ - hatμ x₂ < M)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m)
    (hc_calib : ∀ i : Fin n, (dc i).1.2 = c) (hc_test : (dt j).2 = c)
    (R : ℝ → ℝ → Prop) (hR : ∀ a b : ℝ, a < b → ¬ R a b) :
    let S : 𝒳 → ℝ → ℝ := fun x y ↦ hatμ x - M * (if c < y then 1 else 0)
    @Finset.filter (Fin n)
      (fun i ↦ R (S (dc i).1.1 (dc i).1.2) (S (dt j).1 (dt j).2) ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ =
    @Finset.filter (Fin n) (fun i ↦ R (S (dc i).1.1 (dc i).2) (S (dt j).1 (dt j).2))
      (Classical.decPred _) Finset.univ := by
  intro S; ext i; rw [(@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ i),
    (@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ i)]
  have h0 : ∀ x, S x c = hatμ x := fun x ↦ by
    dsimp [S]; rw [ite_eq_right (lt_irrefl c), mul_zero, sub_zero]
  rw [hc_test, hc_calib i, h0, h0]
  by_cases hYi : (dc i).2 ≤ c
  · rw [show S (dc i).1.1 (dc i).2 = hatμ (dc i).1.1 by
      dsimp [S]; rw [ite_eq_right (not_lt.mpr hYi), mul_zero, sub_zero]]
    exact ⟨fun ⟨_, h, _⟩ ↦ ⟨Finset.mem_univ i, h⟩, fun ⟨_, h⟩ ↦ ⟨Finset.mem_univ i, h, hYi⟩⟩
  · rw [show S (dc i).1.1 (dc i).2 = hatμ (dc i).1.1 - M by
      dsimp [S]; rw [ite_eq_left (lt_of_not_ge hYi), mul_one]]
    exact ⟨fun ⟨_, _, h⟩ ↦ False.elim (hYi h),
      fun ⟨_, h⟩ ↦ False.elim (hR _ _ (by linarith [hM (dc i).1.1 (dt j).1]) h)⟩

/-- **Lemma 2, Part 4a — Repaired deterministic indicator equality** (`appendix.tex:2571`). -/
theorem conformalPValue_eq_jinCandesPValue_of_indicator {𝒳 : Type*} {n m : ℕ}
    (hatμ : 𝒳 → ℝ) (c M : ℝ) (hM : ∀ x₁ x₂ : 𝒳, hatμ x₁ - hatμ x₂ < M)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m)
    (hc_calib : ∀ i : Fin n, (dc i).1.2 = c) (hc_test : (dt j).2 = c) :
    let S : 𝒳 → ℝ → ℝ := fun x y ↦ hatμ x - M * (if c < y then 1 else 0)
    conformalPValue S dc dt j = jinCandesPValue S dc dt j := by
  intro S; rw [conformalPValue_def, jinCandesPValue_def, indicator_filter_eq hatμ c M hM dc dt j
    hc_calib hc_test (fun a b ↦ b ≤ a) (fun _ _ hlt hle ↦ not_lt_of_ge hle hlt)]
/-- **Lemma 2, Part 4b — Repaired randomized indicator-score equality** (`appendix.tex:2571`). -/
theorem conformalPValueRand_eq_jinCandesPValueRand_of_indicator {𝒳 : Type*} {n m : ℕ}
    (hatμ : 𝒳 → ℝ) (c M : ℝ) (hM : ∀ x₁ x₂ : 𝒳, hatμ x₁ - hatμ x₂ < M)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m)
    (hc_calib : ∀ i : Fin n, (dc i).1.2 = c) (hc_test : (dt j).2 = c) (u : ℝ) :
    let S : 𝒳 → ℝ → ℝ := fun x y ↦ hatμ x - M * (if c < y then 1 else 0)
    conformalPValueRand S dc dt j u = jinCandesPValueRand S dc dt j u := by
  intro S; rw [conformalPValueRand_def, jinCandesPValueRand_def,
    indicator_filter_eq hatμ c M hM dc dt j hc_calib hc_test (· = ·) (fun _ _ h ↦ ne_of_lt h),
    indicator_filter_eq hatμ c M hM dc dt j hc_calib hc_test (fun a b ↦ b < a)
      (fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂)]
/-- Bounded-predictor specialization (`|hatμ x| ≤ B` and `2 * B < M`). -/
theorem conformalPValue_eq_jinCandesPValue_of_abs_le {𝒳 : Type*} {n m : ℕ}
    (hatμ : 𝒳 → ℝ) (B M : ℝ) (hB : ∀ x : 𝒳, |hatμ x| ≤ B) (hBM : 2 * B < M) (c : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m)
    (hc_calib : ∀ i : Fin n, (dc i).1.2 = c) (hc_test : (dt j).2 = c) (u : ℝ) :
    let S : 𝒳 → ℝ → ℝ := fun x y ↦ hatμ x - M * (if c < y then 1 else 0)
    conformalPValue S dc dt j = jinCandesPValue S dc dt j ∧
      conformalPValueRand S dc dt j u = jinCandesPValueRand S dc dt j u := by
  have hM : ∀ x₁ x₂ : 𝒳, hatμ x₁ - hatμ x₂ < M := fun x₁ x₂ ↦ by
    linarith [le_abs_self (hatμ x₁) |>.trans (hB x₁), neg_le_abs (hatμ x₂) |>.trans (hB x₂)]
  exact ⟨conformalPValue_eq_jinCandesPValue_of_indicator hatμ c M hM dc dt j hc_calib hc_test,
    conformalPValueRand_eq_jinCandesPValueRand_of_indicator hatμ c M hM dc dt j
      hc_calib hc_test u⟩
/-- Positive bounded-predictor specialization (`appendix.tex:2571`, `0 < hatμ x`). -/
theorem conformalPValue_eq_jinCandesPValue_of_pos_sSup {𝒳 : Type*} {n m : ℕ}
    (hatμ : 𝒳 → ℝ) (hpos : ∀ x : 𝒳, 0 < hatμ x)
    (hbdd : BddAbove (Set.range fun x : 𝒳 ↦ 2 * |hatμ x|)) (c : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m)
    (hc_calib : ∀ i : Fin n, (dc i).1.2 = c) (hc_test : (dt j).2 = c) (u : ℝ) :
    let M := sSup (Set.range fun x : 𝒳 ↦ 2 * |hatμ x|)
    let S : 𝒳 → ℝ → ℝ := fun x y ↦ hatμ x - M * (if c < y then 1 else 0)
    conformalPValue S dc dt j = jinCandesPValue S dc dt j ∧
      conformalPValueRand S dc dt j u = jinCandesPValueRand S dc dt j u := by
  let M := sSup (Set.range fun x : 𝒳 ↦ 2 * |hatμ x|)
  have hM : ∀ x₁ x₂ : 𝒳, hatμ x₁ - hatμ x₂ < M := fun x₁ x₂ ↦ by
    have hle : 2 * |hatμ x₁| ≤ M := le_csSup hbdd ⟨x₁, rfl⟩
    rw [abs_of_pos (hpos x₁)] at hle; linarith [hpos x₁, hpos x₂]
  exact ⟨conformalPValue_eq_jinCandesPValue_of_indicator hatμ c M hM dc dt j hc_calib hc_test,
    conformalPValueRand_eq_jinCandesPValueRand_of_indicator hatμ c M hM dc dt j
      hc_calib hc_test u⟩
private lemma card_filter_fin_one (P : Fin 1 → Prop) :
    #(@Finset.filter (Fin 1) P (Classical.decPred _) Finset.univ) =
      @ite ℕ (P 0) (Classical.propDecidable _) 1 0 := by rw [card_filter_fin_succ]; simp
/-- **Formalization note 4 counterexample (`appendix.tex:2481-2482`)**: under i.i.d.
`Uniform(0, 1)` data,
the literal `(U · (1 + E + G⁺)) / (n + 1)` has null probability `3 / 4 > 1 / 2`. -/
theorem exists_literal_conformalPValueRand_gt_t :
    let ν := TauCeti.Probability.uniformMeasure 0 1
    let μ : Measure ((ℝ × ℝ) × ℝ) := (ν.prod ν).prod ν
    let Zcalib : Fin 1 → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun _ ω ↦ ((ω.1.1, 0), 0)
    let Ztest : Fin 1 → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun _ ω ↦ ((ω.1.2, 0), 0)
    let Uj : (ℝ × ℝ) × ℝ → ℝ := Prod.snd
    let S : ℝ → ℝ → ℝ := fun x y ↦ x - y
    let literalPVal : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ (Uj ω * (1 +
      (#(@Finset.filter (Fin 1)
        (fun i ↦ S (Zcalib i ω).1.1 (Zcalib i ω).1.2 = S (Ztest 0 ω).1.1 (Ztest 0 ω).1.2 ∧
          (Zcalib i ω).2 ≤ (Zcalib i ω).1.2) (Classical.decPred _) Finset.univ) : ℝ) +
      (#(@Finset.filter (Fin 1)
        (fun i ↦ S (Ztest 0 ω).1.1 (Ztest 0 ω).1.2 < S (Zcalib i ω).1.1 (Zcalib i ω).1.2 ∧
          (Zcalib i ω).2 ≤ (Zcalib i ω).1.2) (Classical.decPred _) Finset.univ) : ℝ))) / 2
    IsCondExchangeableAt μ Zcalib Ztest 0 ∧ HasLaw Uj ν μ ∧
      IndepFun (fun ω ↦ (fun i ↦ Zcalib i ω, fun ℓ ↦ Ztest ℓ ω)) Uj μ ∧
      μ.real {ω | literalPVal ω ≤ 1 / 2 ∧ (Ztest 0 ω).2 ≤ (Ztest 0 ω).1.2} = 3 / 4 ∧
      (1 / 2 : ℝ) < μ.real {ω | literalPVal ω ≤ 1 / 2 ∧ (Ztest 0 ω).2 ≤ (Ztest 0 ω).1.2} := by
  intro ν μ Zcalib Ztest Uj S literalPVal
  have : IsEmpty {ℓ : Fin 1 // ℓ ≠ 0} := ⟨fun ℓ ↦ ℓ.2 (Subsingleton.elim ℓ.1 0)⟩
  have hExch : IsCondExchangeableAt μ Zcalib Ztest 0 := fun σ ↦ by
    let g : ℝ × ℝ → (Fin 2 → (ℝ × ℝ) × ℝ) × ({ℓ : Fin 1 // ℓ ≠ 0} → ℝ × ℝ) :=
      fun p ↦ (augmentedTuple (fun _ : Fin 1 ↦ ((p.1, (0 : ℝ)), (0 : ℝ)))
        (fun _ : Fin 1 ↦ ((p.2, (0 : ℝ)), (0 : ℝ))) 0, isEmptyElim)
    have hg : Measurable g := (measurable_augmentedSample
      (fun _ ↦ (measurable_fst.prodMk measurable_const).prodMk measurable_const)
      (fun _ ↦ (measurable_snd.prodMk measurable_const).prodMk measurable_const) 0).prodMk
      (measurable_pi_iff.mpr isEmptyElim)
    have hcases : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      have := Fin.val_ne_of_ne (σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide))
      have := (σ 0).isLt; have := (σ 1).isLt; simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [show σ = Equiv.refl (Fin 2) from
        Equiv.ext (Fin.lastCases h1 fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)]; rfl
    · have hL : (fun ω : (ℝ × ℝ) × ℝ ↦ (augmentedTuple (fun i ↦ Zcalib i ω)
          (fun ℓ ↦ Ztest ℓ ω) 0 ∘ σ, otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) 0)) =
          g ∘ Prod.swap ∘ Prod.fst := funext fun ω ↦ Prod.ext (funext (Fin.lastCases
        (by dsimp [g, Prod.swap]; rw [h1]; rfl) fun i ↦ by
          rw [Subsingleton.elim i 0]; dsimp [g, Prod.swap]; rw [h0]; rfl)) (Subsingleton.elim _ _)
      have hR : (fun ω : (ℝ × ℝ) × ℝ ↦ (augmentedTuple (fun i ↦ Zcalib i ω)
          (fun ℓ ↦ Ztest ℓ ω) 0, otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) 0)) = g ∘ Prod.fst :=
        funext fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      rw [hL, hR, ← Measure.map_map hg (measurable_swap.comp measurable_fst),
        ← Measure.map_map measurable_swap measurable_fst, ← Measure.map_map hg measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, Measure.prod_swap]
  have hU : HasLaw Uj ν μ :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hIndep : IndepFun (fun ω ↦ (fun i ↦ Zcalib i ω, fun ℓ ↦ Ztest ℓ ω)) Uj μ :=
    indepFun_prod ((Measurable.of_eval fun _ : Fin 1 ↦
        (measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk
      (Measurable.of_eval fun _ : Fin 1 ↦
        (measurable_snd.prodMk measurable_const).prodMk measurable_const)) measurable_id
  let L : Set (ℝ × ℝ) := {p | p.1 < p.2}; let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hL : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hdiag : (ν.prod ν) D = 0 := (Measure.prod_apply hD).trans
    ((lintegral_eq_zero_iff (measurable_measure_prodMk_left hD)).mpr
      (Filter.Eventually.of_forall fun x ↦ by
        change ν (Prod.mk x ⁻¹' D) = 0
        rw [show Prod.mk x ⁻¹' D = {x} by ext y; simp [D, eq_comm],
          TauCeti.Probability.uniformMeasure_apply,
          measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]))
  have hlt_half : (ν.prod ν).real L = 1 / 2 := by
    have hcompl : Lᶜ = Prod.swap ⁻¹' L ∪ D := by
      ext p; simp only [L, D, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage,
        Set.mem_ofPred_eq, Prod.swap, not_lt, le_iff_lt_or_eq, eq_comm]
    have hdisj : Disjoint (Prod.swap ⁻¹' L) D :=
      Set.disjoint_left.mpr fun p (h₁ : p.2 < p.1) (h₂ : p.1 = p.2) ↦ by linarith
    have hc := probReal_compl_eq_one_sub (μ := ν.prod ν) hL
    rw [hcompl, measureReal_union hdisj hD, ← map_measureReal_apply measurable_swap hL,
      Measure.prod_swap, show (ν.prod ν).real D = 0 by simp [Measure.real, hdiag], add_zero] at hc
    linarith
  have hge_half : (ν.prod ν).real {p : ℝ × ℝ | p.2 ≤ p.1} = 1 / 2 := by
    rw [show {p : ℝ × ℝ | p.2 ≤ p.1} = Lᶜ by ext p; simp [L, not_lt],
      probReal_compl_eq_one_sub hL, hlt_half]; norm_num
  have hSetEq : {ω : (ℝ × ℝ) × ℝ | literalPVal ω ≤ 1 / 2 ∧ (Ztest 0 ω).2 ≤ (Ztest 0 ω).1.2} =
      ({p : ℝ × ℝ | p.2 ≤ p.1} ×ˢ Set.Iic (1 / 2 : ℝ)) ∪ (L ×ˢ Set.Iic (1 : ℝ)) := by
    ext ⟨⟨x₁, x₂⟩, u⟩; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Iic, L]
    dsimp only [literalPVal, Uj, Zcalib, Ztest, S]; rw [card_filter_fin_one, card_filter_fin_one]
    by_cases hle : x₂ ≤ x₁
    · have h1 : ((@ite ℕ (x₁ - 0 = x₂ - 0 ∧ (0 : ℝ) ≤ 0) (Classical.propDecidable _) 1 0 : ℝ) +
          (@ite ℕ (x₂ - 0 < x₁ - 0 ∧ (0 : ℝ) ≤ 0) (Classical.propDecidable _) 1 0 : ℝ)) = 1 := by
        rcases hle.eq_or_lt with rfl | hgt
        · rw [ite_eq_left ⟨rfl, le_rfl⟩, ite_eq_right (fun ⟨h, _⟩ ↦ lt_irrefl _ h)]; norm_num
        · rw [ite_eq_right (fun ⟨h, _⟩ ↦ ne_of_gt hgt (by linarith)),
            ite_eq_left ⟨by linarith, le_rfl⟩]; norm_num
      rw [add_assoc, h1]; simp only [hle, not_lt.mpr hle, le_refl, and_true, true_and, false_and,
        or_false]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · have hlt := not_le.mp hle
      rw [ite_eq_right (fun ⟨h, _⟩ ↦ ne_of_lt hlt (by linarith)),
        ite_eq_right (fun ⟨h, _⟩ ↦ not_lt.mpr hlt.le (by linarith))]
      simp only [Nat.cast_zero, add_zero, mul_one, le_refl, and_true, hle, hlt, false_and,
        true_and, false_or]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hProb : μ.real {ω | literalPVal ω ≤ 1 / 2 ∧ (Ztest 0 ω).2 ≤ (Ztest 0 ω).1.2} = 3 / 4 := by
    have hdisj : Disjoint ({p : ℝ × ℝ | p.2 ≤ p.1} ×ˢ Set.Iic (1 / 2 : ℝ))
        (L ×ˢ Set.Iic (1 : ℝ)) := Set.disjoint_left.mpr fun ⟨p, _⟩ h₁ h₂ ↦
      not_lt_of_ge (show p.2 ≤ p.1 from h₁.1) (show p.1 < p.2 from h₂.1)
    have hprod : ∀ (A : Set (ℝ × ℝ)) (B : Set ℝ),
        μ.real (A ×ˢ B) = (ν.prod ν).real A * ν.real B :=
      fun A B ↦ by simp [μ, Measure.real, Measure.prod_prod]
    rw [hSetEq, measureReal_union hdisj (hL.prod measurableSet_Iic), hprod, hprod, hge_half,
      hlt_half, measureReal_Iic_uniform_zero_one, measureReal_Iic_uniform_zero_one]; norm_num
  exact ⟨hExch, hU, hIndep, hProb, by linarith⟩
private lemma bool_two_abs_sSup {f : Bool → ℝ} (ht : f true = 1) (hf : |f false| ≤ 1) :
    sSup (Set.range fun x : Bool ↦ 2 * |f x|) = 2 :=
  csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨2, ⟨true, by simp [ht]⟩⟩
    (by rintro _ ⟨b, rfl⟩; cases b <;> [linarith; simp [ht]])
    fun w hw ↦ ⟨2, ⟨true, by simp [ht]⟩, hw⟩
/-- **Formalization note 5a counterexample (`appendix.tex:2507`)**:
`S(x, y) = hatμ(x) - (sSup 2|hatμ|)y`. -/
theorem exists_linear_penalty_conformalPValue_lt :
    let hatμ : Bool → ℝ := fun b ↦ if b then 1 else 0
    let M : ℝ := sSup (Set.range fun x : Bool ↦ 2 * |hatμ x|)
    let S : Bool → ℝ → ℝ := fun x y ↦ hatμ x - M * y
    let dc : Fin 1 → (Bool × ℝ) × ℝ := fun _ ↦ ((false, 0), -1)
    let dt : Fin 1 → Bool × ℝ := fun _ ↦ (true, 0)
    M = 2 ∧ (∀ x : Bool, Antitone (S x)) ∧ conformalPValue S dc dt 0 = 1 / 2 ∧
      jinCandesPValue S dc dt 0 = 1 ∧ conformalPValue S dc dt 0 < jinCandesPValue S dc dt 0 := by
  intro hatμ M S dc dt; have hM : M = 2 := bool_two_abs_sSup rfl (by norm_num [hatμ])
  have hC : conformalPValue S dc dt 0 = 1 / 2 := by
    rw [conformalPValue_def, card_filter_fin_one,
      ite_eq_right (by norm_num [S, dc, dt, hatμ, hM])]; norm_num
  have hJ : jinCandesPValue S dc dt 0 = 1 := by
    rw [jinCandesPValue_def, card_filter_fin_one, ite_eq_left (by norm_num [S, dc, dt, hatμ, hM])]
    norm_num
  exact ⟨hM, fun _ _ _ hy ↦ by dsimp [S]; rw [hM]; linarith, hC, hJ, by linarith⟩
/-- **Formalization note 5b counterexample (`appendix.tex:2571`)**:
boundary tie for `1{y > 0}` penalty. -/
theorem exists_indicator_boundary_conformalPValue_lt :
    let hatμ : Bool → ℝ := fun b ↦ if b then 1 else -1
    let M : ℝ := sSup (Set.range fun x : Bool ↦ 2 * |hatμ x|)
    let S : Bool → ℝ → ℝ := fun x y ↦ hatμ x - M * (if (0 : ℝ) < y then 1 else 0)
    let dc : Fin 1 → (Bool × ℝ) × ℝ := fun _ ↦ ((true, 0), 1)
    let dt : Fin 1 → Bool × ℝ := fun _ ↦ (false, 0)
    M = 2 ∧ (∀ x : Bool, Antitone (S x)) ∧ conformalPValue S dc dt 0 = 1 / 2 ∧
      jinCandesPValue S dc dt 0 = 1 ∧ conformalPValue S dc dt 0 < jinCandesPValue S dc dt 0 := by
  intro hatμ M S dc dt; have hM : M = 2 := bool_two_abs_sSup rfl (by norm_num [hatμ])
  have hC : conformalPValue S dc dt 0 = 1 / 2 := by
    rw [conformalPValue_def, card_filter_fin_one, ite_eq_right (by norm_num [dc])]; norm_num
  have hJ : jinCandesPValue S dc dt 0 = 1 := by
    rw [jinCandesPValue_def, card_filter_fin_one, ite_eq_left (by norm_num [S, dc, dt, hatμ, hM])]
    norm_num
  exact ⟨hM, fun _ _ _ _ ↦ by dsimp [S]; rw [hM]; split_ifs <;> linarith, hC, hJ, by linarith⟩
end IndicatorScoreAndCounterexamples
end Papers.arxiv_2403_03868
