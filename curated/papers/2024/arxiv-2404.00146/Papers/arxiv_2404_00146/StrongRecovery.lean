module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiyuan Yu, Jia He, Maggie Cheng, "Fast
   Orthogonal Matching Pursuit through Successive Regression", arXiv:2404.00146 (v1),
   https://arxiv.org/abs/2404.00146. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00146.Defs

/-!
# Strong Exact Recovery for Blocked Successive Regression

Formalization of the strong exact recovery analysis for Blocked Successive Regression (BSR) under
standard Lean axioms:

- Positivity of `stepGreedyDenominator` and single-step optimal-column progress under
  $\rho_c^{\mathrm{step}}(\boldsymbol{r}, \Gamma) < 1$.
- Strong exact recovery within $\lceil k / c \rceil$ (`k ⌈/⌉ c`) iterations under the
  step-restricted greedy ratio condition (`bsr_strong_exact_recovery` and
  `bsr_strong_exact_recovery_of_ceilDiv_mul_le`), together with exact recovery under the literal
  unrestricted ratio $\rho_c(\boldsymbol{r}) < 1$ whenever $c \mid k$
  (`bsr_strong_exact_recovery_of_dvd`).

## Main declarations

- `Papers.arxiv_2404_00146.stepGreedyDenominator_pos`
- `Papers.arxiv_2404_00146.stepGreedyRatio_lt_one_step_progress`
- `Papers.arxiv_2404_00146.bsr_strong_exact_recovery`
- `Papers.arxiv_2404_00146.bsr_strong_exact_recovery_of_ceilDiv_mul_le`
- `Papers.arxiv_2404_00146.strongGreedyRatio_lt_one_subset_of_le`
- `Papers.arxiv_2404_00146.bsr_strong_exact_recovery_of_dvd`

## Source correspondence

- Section 3.1 (`shorttheory.tex:26-49`): `thm:strong` and `eq:rho-c`.
- Appendix A (`appendix.tex:4-17`): proof of `thm:strong`.

## Formalization Notes

When $c \nmid k$, the unrestricted ratio $\rho_c(\boldsymbol{r})$ degenerates on the final
remainder step because already-selected optimal atoms in $\Gamma$ remain eligible in $\Omega_2$;
restricting candidate blocks to unselected atoms via `stepGreedyRatio` repairs `thm:strong` for
all $k, c \ge 1$, while literal `strongGreedyRatio < 1` holds directly whenever $c \mid k$.
Single-atom ($c = 1$) ratio equivalences and coherence recovery guarantees are formalized in
`StrongCoherence.lean`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00146

/-! ### Section 1: Step-Restricted Strong Greedy Ratio and Repaired `thm:strong` -/

private lemma exists_mem_sdiff_inner_ne_zero {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {Λopt Γ : Finset (Fin d)}
    (hx : signalSupport x ⊆ Λopt)
    (hr : Φ.toEuclideanLin x -
      (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)) ≠ 0) :
    ∃ jstar ∈ Λopt \ Γ,
      ⟪Φ.colEuclidean jstar, Φ.toEuclideanLin x -
        (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))⟫_ℝ ≠ 0 := by
  classical
  set y := Φ.toEuclideanLin x
  set r := y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y)
  by_contra hall
  push Not at hall
  have hyr : ⟪y, r⟫_ℝ = 0 := by
    rw [show y = ∑ j : Fin d, x j • Φ.colEuclidean j from
      toEuclideanLin_eq_sum_smul_colEuclidean Φ x, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_left]
    by_cases hjΓ : j ∈ Γ
    · rw [inner_colEuclidean_sub_pinvLeastSquares_eq_zero Φ Γ y hjΓ, mul_zero]
    · by_cases hjΛ : j ∈ Λopt
      · rw [hall j (Finset.mem_sdiff.mpr ⟨hjΛ, hjΓ⟩), mul_zero]
      · have hxj : x j = 0 := by
          by_contra hne
          exact hjΛ (hx (mem_signalSupport_iff.mpr hne))
        rw [hxj, zero_mul]
  have horth :=
    inner_toEuclideanLin_sub_pinvLeastSquares_eq_zero Φ Γ y (pinvLeastSquares Φ Γ y)
  have hrr : ⟪r, r⟫_ℝ = 0 := by
    change ⟪y - (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ y), r⟫_ℝ = 0
    rw [inner_sub_left, hyr, horth, sub_zero]
  exact hr (inner_self_eq_zero.mp hrr)

private lemma residual_eq_zero_of_subset {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {Λopt Γ : Finset (Fin d)}
    (hx : signalSupport x ⊆ Λopt) (hsub : Λopt ⊆ Γ) :
    Φ.toEuclideanLin x -
      (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)) = 0 := by
  by_contra hr
  obtain ⟨j, hj, _⟩ := exists_mem_sdiff_inner_ne_zero hx hr
  exact (Finset.mem_sdiff.mp hj).2 (hsub (Finset.mem_sdiff.mp hj).1)

private lemma blockCorrNorm_le_stepGreedyDenominator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Λopt Γ Ω₁ Ω₂ : Finset (Fin d)} {c : ℕ} (r : EuclideanSpace ℝ (Fin N))
    (hsub₁ : Ω₁ ⊆ Finset.univ \ Γ) (hsub₂ : Ω₂ ⊆ Finset.univ \ Γ)
    (h₁ : Ω₁.card = c) (h₂ : Ω₂.card = c)
    (hlt : (Ω₁ ∩ (Λopt \ Γ)).card < (Ω₂ ∩ (Λopt \ Γ)).card) :
    blockCorrNorm Φ Ω₂ r ≤ stepGreedyDenominator Φ Λopt Γ c r := by
  let S : Set ℝ := insert (0 : ℝ) {v : ℝ | ∃ A B : Finset (Fin d),
    A ⊆ Finset.univ \ Γ ∧ B ⊆ Finset.univ \ Γ ∧ A.card = c ∧ B.card = c ∧
      (A ∩ (Λopt \ Γ)).card < (B ∩ (Λopt \ Γ)).card ∧ v = blockCorrNorm Φ B r}
  have hbdd : BddAbove S := by
    classical
    refine ⟨∑ j : Fin d, |⟪Φ.colEuclidean j, r⟫_ℝ|, ?_⟩
    rintro v (rfl | ⟨A, B, -, -, -, -, -, rfl⟩)
    · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · calc
        blockCorrNorm Φ B r
          ≤ ∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ| := by
            have hsq : blockCorrNorm Φ B r ^ 2 ≤ (∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ|) ^ 2 := by
              rw [blockCorrNorm_sq]
              calc
                ∑ j ∈ B, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2
                  = ∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ| ^ 2 := by
                    refine Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
                _ ≤ (∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ|) ^ 2 :=
                    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
            nlinarith [blockCorrNorm_nonneg Φ B r,
              Finset.sum_nonneg fun j (_ : j ∈ B) ↦ abs_nonneg ⟪Φ.colEuclidean j, r⟫_ℝ]
        _ ≤ ∑ j : Fin d, |⟪Φ.colEuclidean j, r⟫_ℝ| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ ↦ abs_nonneg _
  exact le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨Ω₁, Ω₂, hsub₁, hsub₂, h₁, h₂, hlt, rfl⟩)

/-- Positivity of `stepGreedyDenominator`: when the least-squares residual $\boldsymbol{r}$ is
nonzero, $|\Gamma| + c < d$, and at least one unselected non-optimal atom exists, there is a
valid candidate pair $(\Omega_1, \Omega_2)$ in $\mathcal{J} \setminus \Gamma$ giving positive
denominator. -/
theorem stepGreedyDenominator_pos {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {Λopt Γ : Finset (Fin d)} {c : ℕ}
    (hx : signalSupport x ⊆ Λopt) (hc : 1 ≤ c) (hcard : Γ.card + c < d)
    (hrem : (Finset.univ \ (Λopt ∪ Γ)).Nonempty)
    (hr : Φ.toEuclideanLin x -
      (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)) ≠ 0) :
    0 < stepGreedyDenominator Φ Λopt Γ c
      (Φ.toEuclideanLin x -
        (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))) := by
  classical
  set r := Φ.toEuclideanLin x -
    (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))
  obtain ⟨jstar, hjstar, hinner⟩ := exists_mem_sdiff_inner_ne_zero hx hr
  set P := Λopt \ Γ
  set R := Finset.univ \ (Λopt ∪ Γ)
  have hPsub : P ⊆ Finset.univ \ Γ :=
    fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
  have hRsub : R ⊆ Finset.univ \ Γ :=
    fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
      fun hjΓ ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ hjΓ)⟩
  have hdisj : Disjoint P R :=
    Finset.disjoint_left.mpr fun j hjP hjR ↦
      (Finset.mem_sdiff.mp hjR).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hjP).1)
  have hunion : P ∪ R = Finset.univ \ Γ := by
    ext j
    simp only [P, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    tauto
  have hcard_univ_sdiff : c + 1 ≤ (Finset.univ \ Γ).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Γ), Finset.card_fin]
    omega
  suffices hpair : ∃ Ω₁ Ω₂ : Finset (Fin d),
      Ω₁ ⊆ Finset.univ \ Γ ∧ Ω₂ ⊆ Finset.univ \ Γ ∧ Ω₁.card = c ∧ Ω₂.card = c ∧
        (Ω₁ ∩ P).card < (Ω₂ ∩ P).card ∧ jstar ∈ Ω₂ by
    rcases hpair with ⟨Ω₁, Ω₂, hsub₁, hsub₂, h₁, h₂, hlt, hjΩ₂⟩
    have hinner' : ⟪Φ.colEuclidean jstar, r⟫_ℝ ≠ 0 := hinner
    have hpos_sq : 0 < ∑ j ∈ Ω₂, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hinner')
        (Finset.single_le_sum (f := fun j ↦ ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hjΩ₂)
    exact (Real.sqrt_pos.mpr hpos_sq).trans_le
      (blockCorrNorm_le_stepGreedyDenominator Φ r hsub₁ hsub₂ h₁ h₂ hlt)
  by_cases hPc : c ≤ P.card
  · have herase_card : c - 1 ≤ (P.erase jstar).card := by
      rw [Finset.card_erase_of_mem hjstar]
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq herase_card
    obtain ⟨q₀, hq₀⟩ := hrem
    have hSP : S ⊆ P := hS_sub.trans (Finset.erase_subset jstar P)
    have hj_not_S : jstar ∉ S := fun hm ↦ Finset.notMem_erase jstar P (hS_sub hm)
    have hq₀_not_P : q₀ ∉ P := fun hm ↦ Finset.disjoint_left.mp hdisj hm hq₀
    have hq₀_not_S : q₀ ∉ S := fun hm ↦ hq₀_not_P (hSP hm)
    refine ⟨insert q₀ S, insert jstar S,
      Finset.insert_subset (hRsub hq₀) (hSP.trans hPsub),
      Finset.insert_subset (hPsub hjstar) (hSP.trans hPsub),
      by rw [Finset.card_insert_of_notMem hq₀_not_S, hS_card]; omega,
      by rw [Finset.card_insert_of_notMem hj_not_S, hS_card]; omega, ?_,
      Finset.mem_insert_self jstar S⟩
    have hint₁ : insert q₀ S ∩ P = S := by
      ext j; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (fun heq ↦ hq₀_not_P (heq ▸ h2)),
        fun h ↦ ⟨Or.inr h, hSP h⟩⟩
    have hint₂ : insert jstar S ∩ P = insert jstar S :=
      Finset.inter_eq_left.mpr (Finset.insert_subset hjstar hSP)
    rw [hint₁, hint₂, Finset.card_insert_of_notMem hj_not_S, hS_card]
    omega
  · push Not at hPc
    have hRcard : c - P.card + 1 ≤ R.card := by
      have hsum : P.card + R.card = (Finset.univ \ Γ).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      omega
    obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq (by omega : c - P.card ≤ R.card)
    have hRdiff_ne : (R \ S₂).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hS₂_sub]
      omega
    obtain ⟨q₁, hq₁_mem⟩ := hRdiff_ne
    have hq₁R : q₁ ∈ R := (Finset.mem_sdiff.mp hq₁_mem).1
    have hq₁_not_S₂ : q₁ ∉ S₂ := (Finset.mem_sdiff.mp hq₁_mem).2
    have hdisj₂ : Disjoint P S₂ := hdisj.mono_right hS₂_sub
    let Ω₂ := P ∪ S₂
    have hjΩ₂ : jstar ∈ Ω₂ := Finset.mem_union_left _ hjstar
    have hΩ₂_card : Ω₂.card = c := by
      rw [Finset.card_union_of_disjoint hdisj₂, hS₂_card]
      omega
    have hq₁_not_P : q₁ ∉ P := fun hm ↦ Finset.disjoint_left.mp hdisj hm hq₁R
    have hq₁_not_Ω₂ : q₁ ∉ Ω₂ := by
      simp [Ω₂, hq₁_not_P, hq₁_not_S₂]
    have hq₁_not_erase : q₁ ∉ Ω₂.erase jstar :=
      fun hm ↦ hq₁_not_Ω₂ (Finset.erase_subset jstar Ω₂ hm)
    refine ⟨insert q₁ (Ω₂.erase jstar), Ω₂,
      Finset.insert_subset (hRsub hq₁R)
        ((Finset.erase_subset jstar Ω₂).trans (Finset.union_subset hPsub (hS₂_sub.trans hRsub))),
      Finset.union_subset hPsub (hS₂_sub.trans hRsub),
      by rw [Finset.card_insert_of_notMem hq₁_not_erase, Finset.card_erase_of_mem hjΩ₂,
           hΩ₂_card]; omega,
      hΩ₂_card, ?_, hjΩ₂⟩
    have hint₂ : Ω₂ ∩ P = P := by
      ext j; simp only [Ω₂, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h ↦ ⟨Or.inl h, h⟩⟩
    have hint₁ : insert q₁ (Ω₂.erase jstar) ∩ P = P.erase jstar := by
      ext j
      simp only [Ω₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hne, hP⟩ ↦ ⟨Or.inr ⟨hne, Or.inl hP⟩, hP⟩⟩
      rcases h1 with rfl | ⟨hne, _⟩
      · exact False.elim (hq₁_not_P h2)
      · exact ⟨hne, h2⟩
    rw [hint₁, hint₂, Finset.card_erase_of_mem hjstar]
    have hPpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨jstar, hjstar⟩
    omega

/-- Single-step optimal-column progress: under $\rho_c^{\mathrm{step}}(\boldsymbol{r}, \Gamma) < 1$
with $\boldsymbol{r} \ne 0$, $1 \le c$, and $|\Gamma| + c \le d$, every maximizing $c$-block
$\Omega^* \subseteq \mathcal{J} \setminus \Gamma$ selects $\min(c, |\Lambda_{\mathrm{opt}}
\setminus \Gamma|)$ new optimal atoms. -/
theorem stepGreedyRatio_lt_one_step_progress {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {Λopt Γ Ωstar : Finset (Fin d)} {c : ℕ}
    (hx : signalSupport x ⊆ Λopt) (hc : 1 ≤ c) (hcard : Γ.card + c ≤ d)
    (hr : Φ.toEuclideanLin x -
      (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)) ≠ 0)
    (hrho : stepGreedyRatio Φ Λopt Γ c
      (Φ.toEuclideanLin x -
        (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))) < 1)
    (hsub : Ωstar ⊆ Finset.univ \ Γ) (hcard_star : Ωstar.card = c)
    (hmax : ∀ Ω ⊆ Finset.univ \ Γ, Ω.card = c →
      blockCorrNorm Φ Ω
        (Φ.toEuclideanLin x -
          (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))) ≤
      blockCorrNorm Φ Ωstar
        (Φ.toEuclideanLin x -
          (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)))) :
    (Ωstar ∩ (Λopt \ Γ)).card = min c (Λopt \ Γ).card ∧
      (c ≤ (Λopt \ Γ).card →
        Ωstar ⊆ Λopt \ Γ ∧ (Λopt \ (Γ ∪ Ωstar)).card = (Λopt \ Γ).card - c) ∧
      ((Λopt \ Γ).card ≤ c → Λopt \ Γ ⊆ Ωstar ∧ Λopt ⊆ Γ ∪ Ωstar) := by
  classical
  have hle_min : (Ωstar ∩ (Λopt \ Γ)).card ≤ min c (Λopt \ Γ).card :=
    le_min (hcard_star ▸ Finset.card_le_card Finset.inter_subset_left)
      (Finset.card_le_card Finset.inter_subset_right)
  have hmin_le : min c (Λopt \ Γ).card ≤ (Ωstar ∩ (Λopt \ Γ)).card := by
    by_cases hcard_eq : Γ.card + c = d
    · have huniv_card : (Finset.univ \ Γ).card = c := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Γ), Finset.card_fin]
        omega
      have hΩeq : Ωstar = Finset.univ \ Γ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [huniv_card, hcard_star])
      have hPsub : Λopt \ Γ ⊆ Finset.univ \ Γ :=
        fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
      rw [hΩeq, Finset.inter_eq_right.mpr hPsub]
      exact min_le_right c _
    · by_cases hrem : (Finset.univ \ (Λopt ∪ Γ)).Nonempty
      · have hpos := stepGreedyDenominator_pos hx hc (by omega) hrem hr
        set P := Λopt \ Γ
        have hPsub : P ⊆ Finset.univ \ Γ :=
          fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
        by_cases hPc : c ≤ P.card
        · obtain ⟨Ωcand, hcand_sub, hcand_card⟩ := Finset.exists_subset_card_eq hPc
          have h := stepGreedyRatio_lt_one_imp_optimal_card hpos hrho hsub hcard_star hmax
            (hcand_sub.trans hPsub) hcand_card
          rw [Finset.inter_eq_left.mpr hcand_sub, hcand_card] at h
          exact (min_le_left c P.card).trans h
        · push Not at hPc
          have hsdiff_card : c - P.card ≤ ((Finset.univ \ Γ) \ P).card := by
            rw [Finset.card_sdiff_of_subset hPsub,
              Finset.card_sdiff_of_subset (Finset.subset_univ Γ), Finset.card_fin]
            omega
          obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hsdiff_card
          have hdisj : Disjoint P S :=
            Finset.disjoint_left.mpr fun j hjP hjS ↦ (Finset.mem_sdiff.mp (hS_sub hjS)).2 hjP
          let Ωcand := P ∪ S
          have hcand_sub : Ωcand ⊆ Finset.univ \ Γ :=
            Finset.union_subset hPsub (hS_sub.trans Finset.sdiff_subset)
          have hcand_card : Ωcand.card = c := by
            rw [Finset.card_union_of_disjoint hdisj, hS_card]
            omega
          have h := stepGreedyRatio_lt_one_imp_optimal_card hpos hrho hsub hcard_star hmax
            hcand_sub hcand_card
          have hint : Ωcand ∩ P = P := by
            ext j; simp only [Ωcand, Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨Or.inl h2, h2⟩⟩
          rw [hint] at h
          exact (min_le_right c P.card).trans h
      · rw [Finset.not_nonempty_iff_eq_empty] at hrem
        have hsub_P : Ωstar ⊆ Λopt \ Γ := fun j hj ↦ by
          have hjΓ : j ∉ Γ := (Finset.mem_sdiff.mp (hsub hj)).2
          have hj_union : j ∈ Λopt ∪ Γ := by
            by_contra hnot
            have hm : j ∈ Finset.univ \ (Λopt ∪ Γ) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩
            rw [hrem] at hm
            exact Finset.notMem_empty j hm
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hj_union).resolve_right hjΓ, hjΓ⟩
        rw [Finset.inter_eq_left.mpr hsub_P, hcard_star]
        exact min_le_left c _
  have heq : (Ωstar ∩ (Λopt \ Γ)).card = min c (Λopt \ Γ).card := le_antisymm hle_min hmin_le
  refine ⟨heq, fun hc_le ↦ ?_, fun hle_c ↦ ?_⟩
  · have hcard_inter : (Ωstar ∩ (Λopt \ Γ)).card = Ωstar.card := by
      rw [heq, min_eq_left hc_le, hcard_star]
    have hΩsub : Ωstar ⊆ Λopt \ Γ := by
      have heq_set := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_inter.ge
      exact heq_set ▸ Finset.inter_subset_right
    have hsdiff_eq : Λopt \ (Γ ∪ Ωstar) = (Λopt \ Γ) \ Ωstar := by
      ext j; simp [and_assoc]
    refine ⟨hΩsub, ?_⟩
    rw [hsdiff_eq, Finset.card_sdiff_of_subset hΩsub, hcard_star]
  · have hcard_inter : (Ωstar ∩ (Λopt \ Γ)).card = (Λopt \ Γ).card := by
      rw [heq, min_eq_right hle_c]
    have hPsub : Λopt \ Γ ⊆ Ωstar := by
      have heq_set := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard_inter.ge
      exact heq_set ▸ Finset.inter_subset_left
    refine ⟨hPsub, fun j hj ↦ ?_⟩
    by_cases hjΓ : j ∈ Γ
    · exact Finset.mem_union_left _ hjΓ
    · exact Finset.mem_union_right _ (hPsub (Finset.mem_sdiff.mpr ⟨hj, hjΓ⟩))

private lemma subset_signalSupport_of_residual_zero_of_subset {N d : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)} {Γ : Finset (Fin d)}
    (hΓsub : Γ ⊆ signalSupport x)
    (hinj : Function.Injective (submatrixCols Φ (signalSupport x)).mulVec)
    (hr : Φ.toEuclideanLin x -
      (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)) = 0) :
    signalSupport x ⊆ Γ := by
  let Λopt := signalSupport x
  let y := Φ.toEuclideanLin x
  let xhat :=
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ))
      (pinvLeastSquares Φ Γ y)
  have hxhat_supp : signalSupport xhat ⊆ Λopt :=
    (signalSupport_piLpExtendByZero_subset Γ _).trans hΓsub
  have hy_eq : Φ.toEuclideanLin xhat = y := by
    rw [toEuclideanLin_piLpExtendByZero]
    exact (sub_eq_zero.mp hr).symm
  have hsub_eq :
      (submatrixCols Φ Λopt).toEuclideanLin (restrictTo Λopt xhat) =
        (submatrixCols Φ Λopt).toEuclideanLin (restrictTo Λopt x) := by
    rw [← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset hxhat_supp, hy_eq,
      ← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset Finset.Subset.rfl]
  have hmul_eq : (submatrixCols Φ Λopt).mulVec (restrictTo Λopt xhat).ofLp =
      (submatrixCols Φ Λopt).mulVec (restrictTo Λopt x).ofLp :=
    congr_arg WithLp.ofLp hsub_eq
  have hrest_eq : restrictTo Λopt xhat = restrictTo Λopt x := by
    ext j
    exact congr_fun (hinj hmul_eq) j
  have hx_eq : xhat = x := by
    rw [← piLpExtendByZero_restrictTo_of_subset hxhat_supp, hrest_eq,
      piLpExtendByZero_restrictTo_of_subset Finset.Subset.rfl]
  rw [← hx_eq]
  exact signalSupport_piLpExtendByZero_subset Γ _

private lemma piLpExtendByZero_pinvLeastSquares_eq_of_subset {N d : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)} {Γ : Finset (Fin d)}
    (hsub : signalSupport x ⊆ Γ)
    (hinj : Function.Injective (submatrixCols Φ Γ).mulVec) :
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ))
      (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)) = x := by
  have hy : Φ.toEuclideanLin x = (submatrixCols Φ Γ).toEuclideanLin (restrictTo Γ x) := by
    rw [← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset hsub]
  rw [hy, pinvLeastSquares_self_of_mulVec_injective hinj,
    piLpExtendByZero_restrictTo_of_subset hsub]

/-- Strong exact recovery for Blocked Successive Regression: for any $k$-sparse signal
$\boldsymbol{x}$ and block size $c \ge 1$, if $\rho_c^{\mathrm{step}}(\boldsymbol{r}^t, \Gamma^t)
< 1$ holds at every active iteration $t < \lceil k / c \rceil$, then within $T = \lceil k / c
\rceil$ iterations the residual vanishes ($\boldsymbol{r}^T = 0$), the support satisfies
$\mathrm{supp}(\boldsymbol{x}) \subseteq \Gamma^T$ whenever $\Phi_{\mathrm{supp}(\boldsymbol{x})}$
has full column rank, and $\hat{\boldsymbol{x}} = \boldsymbol{x}$ whenever $\Phi_{\Gamma^T}$ also
has full column rank. -/
theorem bsr_strong_exact_recovery {N d k c : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : IsSparse k x) (hc : 1 ≤ c)
    (Γ : ℕ → Finset (Fin d)) (hΓ0 : Γ 0 = ∅)
    (hstep : ∀ t < k ⌈/⌉ c,
      (Φ.toEuclideanLin x -
          (submatrixCols Φ (Γ t)).toEuclideanLin
            (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)) = 0 ∧
        Γ (t + 1) = Γ t) ∨
      ((Γ t).card + c ≤ d ∧
        ∃ Ω ⊆ Finset.univ \ Γ t, Ω.card = c ∧
          (∀ Ω' ⊆ Finset.univ \ Γ t, Ω'.card = c →
            blockCorrNorm Φ Ω'
              (Φ.toEuclideanLin x -
                (submatrixCols Φ (Γ t)).toEuclideanLin
                  (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x))) ≤
            blockCorrNorm Φ Ω
              (Φ.toEuclideanLin x -
                (submatrixCols Φ (Γ t)).toEuclideanLin
                  (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)))) ∧
          Γ (t + 1) = Γ t ∪ Ω))
    (hrho : ∀ t < k ⌈/⌉ c,
      Φ.toEuclideanLin x -
          (submatrixCols Φ (Γ t)).toEuclideanLin
            (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)) ≠ 0 →
        stepGreedyRatio Φ (signalSupport x) (Γ t) c
          (Φ.toEuclideanLin x -
            (submatrixCols Φ (Γ t)).toEuclideanLin
              (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x))) < 1) :
    let y := Φ.toEuclideanLin x
    let T := k ⌈/⌉ c
    y - (submatrixCols Φ (Γ T)).toEuclideanLin (pinvLeastSquares Φ (Γ T) y) = 0 ∧
      (Γ T).card ≤ T * c ∧
      (Function.Injective (submatrixCols Φ (signalSupport x)).mulVec →
        signalSupport x ⊆ Γ T) ∧
      (Function.Injective (submatrixCols Φ (signalSupport x)).mulVec →
        Function.Injective (submatrixCols Φ (Γ T)).mulVec →
          LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ T))
            (pinvLeastSquares Φ (Γ T) y) = x) := by
  classical
  set y := Φ.toEuclideanLin x
  set T := k ⌈/⌉ c
  set Λopt := signalSupport x
  let res : ℕ → EuclideanSpace ℝ (Fin N) := fun t ↦
    y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
  have hinv₁ : ∀ t ≤ T,
      (Γ t).card ≤ t * c ∧ ((Λopt \ Γ t).card ≤ Λopt.card - t * c ∨ res t = 0) := by
    intro t ht
    induction t with
    | zero => simp [hΓ0]
    | succ t ih =>
      obtain ⟨hcard_t, hrem_t⟩ := ih (Nat.le_of_succ_le ht)
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      have hsub_mono : Γ t ⊆ Γ (t + 1) ∧ (Γ (t + 1)).card ≤ (t + 1) * c := by
        rcases hstep t ht_lt with ⟨_, heq⟩ | ⟨_, Ω, _, hΩcard, _, heq⟩
        · refine ⟨heq ▸ Finset.Subset.rfl, ?_⟩
          rw [heq]; nlinarith
        · refine ⟨heq ▸ Finset.subset_union_left, ?_⟩
          rw [heq]
          calc
            (Γ t ∪ Ω).card ≤ (Γ t).card + Ω.card := Finset.card_union_le _ _
            _ = (Γ t).card + c := by rw [hΩcard]
            _ ≤ t * c + c := Nat.add_le_add_right hcard_t c
            _ = (t + 1) * c := by ring
      refine ⟨hsub_mono.2, ?_⟩
      by_cases hrt : res t = 0
      · right
        have hle := norm_sub_pinvLeastSquares_antitone Φ hsub_mono.1 y
        change ‖res (t + 1)‖ ≤ ‖res t‖ at hle
        rw [hrt, norm_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      · left
        have hcard_sdiff : (Λopt \ Γ t).card ≤ Λopt.card - t * c := hrem_t.resolve_right hrt
        rcases hstep t ht_lt with ⟨hr0, _⟩ | ⟨hcard_d, Ω, hΩsub, hΩcard, hΩmax, heq⟩
        · exact False.elim (hrt hr0)
        · obtain ⟨_, hc_le_imp, hle_c_imp⟩ :=
            stepGreedyRatio_lt_one_step_progress (Λopt := Λopt) Finset.Subset.rfl hc hcard_d
              hrt (hrho t ht_lt hrt) hΩsub hΩcard hΩmax
          rw [heq]
          by_cases hc_le : c ≤ (Λopt \ Γ t).card
          · rw [(hc_le_imp hc_le).2]
            have hmul : (t + 1) * c = t * c + c := by ring
            rw [hmul]
            omega
          · have hsub_all := (hle_c_imp (by omega)).2
            rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub_all, Finset.card_empty]
            exact Nat.zero_le _
  obtain ⟨hcard_T, hrem_T⟩ := hinv₁ T le_rfl
  have hk_mul : k ≤ T * c :=
    ((ceilDiv_le_iff_le_mul (a := c) (b := k) (c := T) hc).mp le_rfl).trans_eq (Nat.mul_comm c T)
  have hΛle : Λopt.card ≤ T * c := by
    rw [isSparse_def, ← card_signalSupport_eq_l0Norm] at hx
    exact hx.trans hk_mul
  have hres_T : res T = 0 := by
    rcases hrem_T with h0 | hr0
    · have hsub : Λopt ⊆ Γ T := by
        rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]
        omega
      exact residual_eq_zero_of_subset (Λopt := Λopt) Finset.Subset.rfl hsub
    · exact hr0
  have hsupp_T : Function.Injective (submatrixCols Φ Λopt).mulVec → Λopt ⊆ Γ T := by
    intro hinj_opt
    have hinv₂ : ∀ t ≤ T,
        (Γ t ⊆ Λopt ∧ (Λopt \ Γ t).card ≤ Λopt.card - t * c) ∨ Λopt ⊆ Γ t := by
      intro t ht
      induction t with
      | zero => left; simp [hΓ0]
      | succ t ih =>
        have ht_lt : t < T := Nat.lt_of_succ_le ht
        have hmono : Γ t ⊆ Γ (t + 1) := by
          rcases hstep t ht_lt with ⟨_, heq⟩ | ⟨_, Ω, _, _, _, heq⟩
          · exact heq ▸ Finset.Subset.rfl
          · exact heq ▸ Finset.subset_union_left
        rcases ih (Nat.le_of_succ_le ht) with ⟨hΓsub, hcard_sdiff⟩ | hsup
        · by_cases hrt : res t = 0
          · exact Or.inr
              ((subset_signalSupport_of_residual_zero_of_subset hΓsub hinj_opt hrt).trans hmono)
          · rcases hstep t ht_lt with ⟨hr0, _⟩ | ⟨hcard_d, Ω, hΩsub, hΩcard, hΩmax, heq⟩
            · exact False.elim (hrt hr0)
            · obtain ⟨_, hc_le_imp, hle_c_imp⟩ :=
                stepGreedyRatio_lt_one_step_progress (Λopt := Λopt) Finset.Subset.rfl hc hcard_d
                  hrt (hrho t ht_lt hrt) hΩsub hΩcard hΩmax
              rw [heq]
              by_cases hc_le : c ≤ (Λopt \ Γ t).card
              · obtain ⟨hΩP, hcard_next⟩ := hc_le_imp hc_le
                left
                refine ⟨Finset.union_subset hΓsub (hΩP.trans Finset.sdiff_subset), ?_⟩
                rw [hcard_next, show (t + 1) * c = t * c + c by ring]
                omega
              · exact Or.inr (hle_c_imp (by omega)).2
        · exact Or.inr (hsup.trans hmono)
    rcases hinv₂ T le_rfl with ⟨_, h0⟩ | hsup
    · rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]
      omega
    · exact hsup
  exact ⟨hres_T, hcard_T, hsupp_T, fun hinj_opt hinj_T ↦
    piLpExtendByZero_pinvLeastSquares_eq_of_subset (hsupp_T hinj_opt) hinj_T⟩

/-- Strong exact recovery corollary under the ambient dimension bound $\lceil k / c \rceil \cdot c
\le d$, discharging $|\Gamma^t| + c \le d$ automatically at every step. -/
theorem bsr_strong_exact_recovery_of_ceilDiv_mul_le {N d k c : ℕ}
    (Φ : Matrix (Fin N) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hx : IsSparse k x) (hc : 1 ≤ c) (hd : (k ⌈/⌉ c) * c ≤ d)
    (Γ : ℕ → Finset (Fin d)) (hΓ0 : Γ 0 = ∅)
    (hstep : ∀ t < k ⌈/⌉ c,
      (Φ.toEuclideanLin x -
          (submatrixCols Φ (Γ t)).toEuclideanLin
            (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)) = 0 ∧
        Γ (t + 1) = Γ t) ∨
      (∃ Ω ⊆ Finset.univ \ Γ t, Ω.card = c ∧
        (∀ Ω' ⊆ Finset.univ \ Γ t, Ω'.card = c →
          blockCorrNorm Φ Ω'
            (Φ.toEuclideanLin x -
              (submatrixCols Φ (Γ t)).toEuclideanLin
                (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x))) ≤
          blockCorrNorm Φ Ω
            (Φ.toEuclideanLin x -
              (submatrixCols Φ (Γ t)).toEuclideanLin
                (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)))) ∧
        Γ (t + 1) = Γ t ∪ Ω))
    (hrho : ∀ t < k ⌈/⌉ c,
      Φ.toEuclideanLin x -
          (submatrixCols Φ (Γ t)).toEuclideanLin
            (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)) ≠ 0 →
        stepGreedyRatio Φ (signalSupport x) (Γ t) c
          (Φ.toEuclideanLin x -
            (submatrixCols Φ (Γ t)).toEuclideanLin
              (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x))) < 1) :
    let y := Φ.toEuclideanLin x
    let T := k ⌈/⌉ c
    y - (submatrixCols Φ (Γ T)).toEuclideanLin (pinvLeastSquares Φ (Γ T) y) = 0 ∧
      (Γ T).card ≤ T * c ∧
      (Function.Injective (submatrixCols Φ (signalSupport x)).mulVec →
        signalSupport x ⊆ Γ T) ∧
      (Function.Injective (submatrixCols Φ (signalSupport x)).mulVec →
        Function.Injective (submatrixCols Φ (Γ T)).mulVec →
          LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ T))
            (pinvLeastSquares Φ (Γ T) y) = x) := by
  have hcard_le : ∀ t ≤ k ⌈/⌉ c, (Γ t).card ≤ t * c := by
    intro t ht
    induction t with
    | zero => simp [hΓ0]
    | succ t ih =>
      have hcard_t := ih (Nat.le_of_succ_le ht)
      rcases hstep t (Nat.lt_of_succ_le ht) with ⟨_, heq⟩ | ⟨Ω, _, hΩcard, _, heq⟩
      · rw [heq]; nlinarith
      · rw [heq]
        calc
          (Γ t ∪ Ω).card ≤ (Γ t).card + Ω.card := Finset.card_union_le _ _
          _ = (Γ t).card + c := by rw [hΩcard]
          _ ≤ t * c + c := Nat.add_le_add_right hcard_t c
          _ = (t + 1) * c := by ring
  refine bsr_strong_exact_recovery Φ x hx hc Γ hΓ0 (fun t ht ↦ ?_) hrho
  rcases hstep t ht with h1 | h2
  · exact Or.inl h1
  · refine Or.inr ⟨?_, h2⟩
    have htc : (t + 1) * c ≤ (k ⌈/⌉ c) * c := Nat.mul_le_mul_right c ht
    have hgt := hcard_le t (Nat.le_of_lt ht)
    have hmul : (t + 1) * c = t * c + c := by ring
    omega

/-! ### Section 2: Unrestricted `strongGreedyRatio < 1` Recovery When $c \mid k$ -/

private lemma blockCorrNorm_le_greedyDenominator {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Λopt Ω₁ Ω₂ : Finset (Fin d)} {c : ℕ} (r : EuclideanSpace ℝ (Fin N))
    (h₁ : Ω₁.card = c) (h₂ : Ω₂.card = c)
    (hlt : (Ω₁ ∩ Λopt).card < (Ω₂ ∩ Λopt).card) :
    blockCorrNorm Φ Ω₂ r ≤ greedyDenominator Φ Λopt c r := by
  let S : Set ℝ := insert (0 : ℝ) {v : ℝ | ∃ A B : Finset (Fin d),
    A.card = c ∧ B.card = c ∧ (A ∩ Λopt).card < (B ∩ Λopt).card ∧ v = blockCorrNorm Φ B r}
  have hbdd : BddAbove S := by
    classical
    refine ⟨∑ j : Fin d, |⟪Φ.colEuclidean j, r⟫_ℝ|, ?_⟩
    rintro v (rfl | ⟨A, B, -, -, -, rfl⟩)
    · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · calc
        blockCorrNorm Φ B r
          ≤ ∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ| := by
            have hsq : blockCorrNorm Φ B r ^ 2 ≤ (∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ|) ^ 2 := by
              rw [blockCorrNorm_sq]
              calc
                ∑ j ∈ B, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2
                  = ∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ| ^ 2 :=
                    Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
                _ ≤ (∑ j ∈ B, |⟪Φ.colEuclidean j, r⟫_ℝ|) ^ 2 :=
                    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
            nlinarith [blockCorrNorm_nonneg Φ B r,
              Finset.sum_nonneg fun j (_ : j ∈ B) ↦ abs_nonneg ⟪Φ.colEuclidean j, r⟫_ℝ]
        _ ≤ ∑ j : Fin d, |⟪Φ.colEuclidean j, r⟫_ℝ| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ ↦ abs_nonneg _
  exact le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨Ω₁, Ω₂, h₁, h₂, hlt, rfl⟩)

/-- Whenever $c \le |\Lambda_{\mathrm{opt}} \setminus \Gamma|$ and $\boldsymbol{r}$ is the
subspace least-squares residual on $\Gamma$, the literal unrestricted condition
$\rho_c(\boldsymbol{r}) < 1$ forces every maximizing unselected $c$-block $\Omega^*$ to lie
entirely inside $\Lambda_{\mathrm{opt}} \setminus \Gamma$. -/
theorem strongGreedyRatio_lt_one_subset_of_le {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {Λopt Γ Ωstar : Finset (Fin d)} {c : ℕ}
    (hx : signalSupport x ⊆ Λopt) (hc : 1 ≤ c) (hopt : c ≤ (Λopt \ Γ).card)
    (hr : Φ.toEuclideanLin x -
      (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)) ≠ 0)
    (hrho : strongGreedyRatio Φ Λopt c
      (Φ.toEuclideanLin x -
        (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))) < 1)
    (hsub : Ωstar ⊆ Finset.univ \ Γ) (hcard_star : Ωstar.card = c)
    (hmax : ∀ Ω ⊆ Finset.univ \ Γ, Ω.card = c →
      blockCorrNorm Φ Ω
        (Φ.toEuclideanLin x -
          (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))) ≤
      blockCorrNorm Φ Ωstar
        (Φ.toEuclideanLin x -
          (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x)))) :
    Ωstar ⊆ Λopt \ Γ := by
  classical
  set r := Φ.toEuclideanLin x -
    (submatrixCols Φ Γ).toEuclideanLin (pinvLeastSquares Φ Γ (Φ.toEuclideanLin x))
  by_cases hrem : (Finset.univ \ (Λopt ∪ Γ)).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hrem
    have hq₀_not_Λ : q₀ ∉ Λopt :=
      fun hm ↦ (Finset.mem_sdiff.mp hq₀).2 (Finset.mem_union_left _ hm)
    obtain ⟨jstar, hjstar, hinner⟩ := exists_mem_sdiff_inner_ne_zero hx hr
    have herase : c - 1 ≤ ((Λopt \ Γ).erase jstar).card := by
      rw [Finset.card_erase_of_mem hjstar]; omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq herase
    have hSΛ : S ⊆ Λopt := (hS_sub.trans (Finset.erase_subset _ _)).trans Finset.sdiff_subset
    have hj_not_S : jstar ∉ S := fun hm ↦ Finset.notMem_erase jstar _ (hS_sub hm)
    have hq₀_not_S : q₀ ∉ S := fun hm ↦ hq₀_not_Λ (hSΛ hm)
    let Ω_opt := insert jstar S
    let Ω_bad := insert q₀ S
    have hopt_card : Ω_opt.card = c := by
      rw [Finset.card_insert_of_notMem hj_not_S, hS_card]; omega
    have hbad_card : Ω_bad.card = c := by
      rw [Finset.card_insert_of_notMem hq₀_not_S, hS_card]; omega
    have hopt_inter : Ω_opt ∩ Λopt = Ω_opt :=
      Finset.inter_eq_left.mpr (Finset.insert_subset (Finset.mem_sdiff.mp hjstar).1 hSΛ)
    have hbad_inter : Ω_bad ∩ Λopt = S := by
      ext j; simp only [Ω_bad, Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (fun heq ↦ hq₀_not_Λ (heq ▸ h2)),
        fun h ↦ ⟨Or.inr h, hSΛ h⟩⟩
    have hlt_pair : (Ω_bad ∩ Λopt).card < (Ω_opt ∩ Λopt).card := by
      rw [hbad_inter, hopt_inter, hS_card, hopt_card]; omega
    have hpos_den : 0 < greedyDenominator Φ Λopt c r := by
      have hinner' : ⟪Φ.colEuclidean jstar, r⟫_ℝ ≠ 0 := hinner
      have hjmem : jstar ∈ Ω_opt := Finset.mem_insert_self jstar S
      have hpos_sq : 0 < ∑ j ∈ Ω_opt, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_ne_zero hinner')
          (Finset.single_le_sum (f := fun j ↦ ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2)
            (fun _ _ ↦ sq_nonneg _) hjmem)
      exact (Real.sqrt_pos.mpr hpos_sq).trans_le
        (blockCorrNorm_le_greedyDenominator Φ r hbad_card hopt_card hlt_pair)
    have hden_le : greedyDenominator Φ Λopt c r ≤ blockCorrNorm Φ Ωstar r := by
      refine csSup_le (Set.insert_nonempty 0 _) ?_
      rintro v (rfl | ⟨Ω₁, Ω₂, -, h₂, -, rfl⟩)
      · exact blockCorrNorm_nonneg Φ Ωstar r
      · let A := Ω₂ \ Γ
        have hAsub : A ⊆ Finset.univ \ Γ :=
          fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
        have hPsub : Λopt \ Γ ⊆ Finset.univ \ Γ :=
          fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
        have hAcard : A.card ≤ c := h₂ ▸ Finset.card_le_card Finset.sdiff_subset
        have hsdiff : c - A.card ≤ ((Finset.univ \ Γ) \ A).card := by
          rw [Finset.card_sdiff_of_subset hAsub]
          have hc_univ : c ≤ (Finset.univ \ Γ).card := hopt.trans (Finset.card_le_card hPsub)
          omega
        obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hsdiff
        have hdisj : Disjoint A B :=
          Finset.disjoint_left.mpr fun j hjA hjB ↦ (Finset.mem_sdiff.mp (hB_sub hjB)).2 hjA
        let Ω₂' := A ∪ B
        have hΩ₂'sub : Ω₂' ⊆ Finset.univ \ Γ :=
          Finset.union_subset hAsub (hB_sub.trans Finset.sdiff_subset)
        have hΩ₂'card : Ω₂'.card = c := by
          rw [Finset.card_union_of_disjoint hdisj, hB_card]; omega
        have hle_corr : blockCorrNorm Φ Ω₂ r ≤ blockCorrNorm Φ Ω₂' r := by
          rw [blockCorrNorm_def, blockCorrNorm_def]
          refine Real.sqrt_le_sqrt ?_
          have hsum_eq : ∑ j ∈ Ω₂, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2 =
              ∑ j ∈ A, ⟪Φ.colEuclidean j, r⟫_ℝ ^ 2 := by
            symm
            refine Finset.sum_subset Finset.sdiff_subset fun j hjΩ₂ hjnotA ↦ ?_
            have hjΓ : j ∈ Γ := by
              by_contra hnotΓ
              exact hjnotA (Finset.mem_sdiff.mpr ⟨hjΩ₂, hnotΓ⟩)
            rw [inner_colEuclidean_sub_pinvLeastSquares_eq_zero Φ Γ (Φ.toEuclideanLin x) hjΓ]
            ring
          rw [hsum_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun _ _ _ ↦ sq_nonneg _
        exact hle_corr.trans (hmax Ω₂' hΩ₂'sub hΩ₂'card)
    by_contra hnot_sub
    have hlt_star : (Ωstar ∩ Λopt).card < (Ω_opt ∩ Λopt).card := by
      rw [hopt_inter, hopt_card]
      have hinter_eq : Ωstar ∩ Λopt = Ωstar ∩ (Λopt \ Γ) := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨hjΩ, hjΛ⟩ ↦ ⟨hjΩ, hjΛ, (Finset.mem_sdiff.mp (hsub hjΩ)).2⟩,
          fun ⟨hjΩ, hjΛ, _⟩ ↦ ⟨hjΩ, hjΛ⟩⟩
      rw [hinter_eq]
      by_contra hge
      have hcard_eq : Ωstar.card ≤ (Ωstar ∩ (Λopt \ Γ)).card := by
        rw [hcard_star]; omega
      have heq_set := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_eq
      exact hnot_sub (heq_set ▸ Finset.inter_subset_right)
    exact absurd (blockCorrNorm_lt_greedyDenominator_of_strongGreedyRatio_lt_one
      hpos_den hrho hcard_star hopt_card hlt_star) (not_lt.mpr hden_le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hrem
    intro j hj
    have hjΓ : j ∉ Γ := (Finset.mem_sdiff.mp (hsub hj)).2
    have hj_union : j ∈ Λopt ∪ Γ := by
      by_contra hnot
      have hm : j ∈ Finset.univ \ (Λopt ∪ Γ) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩
      rw [hrem] at hm
      exact Finset.notMem_empty j hm
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hj_union).resolve_right hjΓ, hjΓ⟩

/-- Exact strong recovery under the literal unrestricted ratio $\rho_c(\boldsymbol{r}^t) < 1$
whenever $\boldsymbol{x}$ is exact $k$-sparse and $c \mid k$: no remainder step occurs, so in
$T = k / c = \lceil k / c \rceil$ iterations the residual vanishes, and when
$\Phi_{\mathrm{supp}(\boldsymbol{x})}$ has full column rank, $\Gamma^{k/c} =
\mathrm{supp}(\boldsymbol{x})$ and $\hat{\boldsymbol{x}} = \boldsymbol{x}$. -/
theorem bsr_strong_exact_recovery_of_dvd {N d k c : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : IsExactSparse k x) (hc : 1 ≤ c) (hdvd : c ∣ k)
    (Γ : ℕ → Finset (Fin d)) (hΓ0 : Γ 0 = ∅)
    (hstep : ∀ t < k / c,
      (Φ.toEuclideanLin x -
          (submatrixCols Φ (Γ t)).toEuclideanLin
            (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)) = 0 ∧
        Γ (t + 1) = Γ t) ∨
      (∃ Ω ⊆ Finset.univ \ Γ t, Ω.card = c ∧
        (∀ Ω' ⊆ Finset.univ \ Γ t, Ω'.card = c →
          blockCorrNorm Φ Ω'
            (Φ.toEuclideanLin x -
              (submatrixCols Φ (Γ t)).toEuclideanLin
                (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x))) ≤
          blockCorrNorm Φ Ω
            (Φ.toEuclideanLin x -
              (submatrixCols Φ (Γ t)).toEuclideanLin
                (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)))) ∧
        Γ (t + 1) = Γ t ∪ Ω))
    (hrho : ∀ t < k / c,
      Φ.toEuclideanLin x -
          (submatrixCols Φ (Γ t)).toEuclideanLin
            (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x)) ≠ 0 →
        strongGreedyRatio Φ (signalSupport x) c
          (Φ.toEuclideanLin x -
            (submatrixCols Φ (Γ t)).toEuclideanLin
              (pinvLeastSquares Φ (Γ t) (Φ.toEuclideanLin x))) < 1) :
    let y := Φ.toEuclideanLin x
    let T := k / c
    y - (submatrixCols Φ (Γ T)).toEuclideanLin (pinvLeastSquares Φ (Γ T) y) = 0 ∧
      (Function.Injective (submatrixCols Φ (signalSupport x)).mulVec →
        Γ T = signalSupport x ∧
          LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Γ T))
            (pinvLeastSquares Φ (Γ T) y) = x) := by
  classical
  set y := Φ.toEuclideanLin x
  set m := k / c
  set Λopt := signalSupport x
  have hmc : m * c = k := Nat.div_mul_cancel hdvd
  have hΛcard : Λopt.card = m * c := by
    rw [isExactSparse_def, ← card_signalSupport_eq_l0Norm] at hx
    exact hx.trans hmc.symm
  let res : ℕ → EuclideanSpace ℝ (Fin N) := fun t ↦
    y - (submatrixCols Φ (Γ t)).toEuclideanLin (pinvLeastSquares Φ (Γ t) y)
  have hinv : ∀ t ≤ m,
      (Γ t ⊆ Λopt ∧ (Λopt \ Γ t).card = (m - t) * c) ∨ res t = 0 := by
    intro t ht
    induction t with
    | zero => left; simp [hΓ0, hΛcard]
    | succ t ih =>
      have ht_lt : t < m := Nat.lt_of_succ_le ht
      have hmono : Γ t ⊆ Γ (t + 1) := by
        rcases hstep t ht_lt with ⟨_, heq⟩ | ⟨Ω, _, _, _, heq⟩
        · exact heq ▸ Finset.Subset.rfl
        · exact heq ▸ Finset.subset_union_left
      by_cases hrt : res t = 0
      · right
        have hle := norm_sub_pinvLeastSquares_antitone Φ hmono y
        change ‖res (t + 1)‖ ≤ ‖res t‖ at hle
        rw [hrt, norm_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      · obtain ⟨hΓsub, hPcard⟩ := (ih (Nat.le_of_succ_le ht)).resolve_right hrt
        rcases hstep t ht_lt with ⟨hr0, _⟩ | ⟨Ω, hΩsub, hΩcard, hΩmax, heq⟩
        · exact False.elim (hrt hr0)
        · have hc_le : c ≤ (Λopt \ Γ t).card := by
            rw [hPcard]
            exact le_mul_of_one_le_left (Nat.zero_le c) (by omega)
          have hΩP := strongGreedyRatio_lt_one_subset_of_le (Λopt := Λopt) Finset.Subset.rfl
            hc hc_le hrt (hrho t ht_lt hrt) hΩsub hΩcard hΩmax
          left
          rw [heq]
          refine ⟨Finset.union_subset hΓsub (hΩP.trans Finset.sdiff_subset), ?_⟩
          have hsdiff_eq : Λopt \ (Γ t ∪ Ω) = (Λopt \ Γ t) \ Ω := by
            ext j; simp [and_assoc]
          rw [hsdiff_eq, Finset.card_sdiff_of_subset hΩP, hPcard, hΩcard]
          have hsub_mul : (m - t) * c - c = (m - (t + 1)) * c := by
            have h1 : m - t = (m - (t + 1)) + 1 := by omega
            rw [h1, Nat.add_mul, one_mul, Nat.add_sub_cancel]
          exact hsub_mul
  have hres_m : res m = 0 := by
    rcases hinv m le_rfl with ⟨_, h0⟩ | hr0
    · have hsub : Λopt ⊆ Γ m := by
        rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]
        simpa using h0
      exact residual_eq_zero_of_subset (Λopt := Λopt) Finset.Subset.rfl hsub
    · exact hr0
  refine ⟨hres_m, fun hinj_opt ↦ ?_⟩
  have hinv_inj : ∀ t ≤ m, Γ t ⊆ Λopt ∧ (Λopt \ Γ t).card = (m - t) * c := by
    intro t ht
    induction t with
    | zero => simp [hΓ0, hΛcard]
    | succ t ih =>
      obtain ⟨hΓsub, hPcard⟩ := ih (Nat.le_of_succ_le ht)
      have ht_lt : t < m := Nat.lt_of_succ_le ht
      have hc_le : c ≤ (Λopt \ Γ t).card := by
        rw [hPcard]
        exact le_mul_of_one_le_left (Nat.zero_le c) (by omega)
      have hrt : res t ≠ 0 := fun hr0 ↦ by
        have hsup := subset_signalSupport_of_residual_zero_of_subset hΓsub hinj_opt hr0
        have hemp : Λopt \ Γ t = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsup
        rw [hemp, Finset.card_empty] at hc_le
        omega
      rcases hstep t ht_lt with ⟨hr0, _⟩ | ⟨Ω, hΩsub, hΩcard, hΩmax, heq⟩
      · exact False.elim (hrt hr0)
      · have hΩP := strongGreedyRatio_lt_one_subset_of_le (Λopt := Λopt) Finset.Subset.rfl
          hc hc_le hrt (hrho t ht_lt hrt) hΩsub hΩcard hΩmax
        rw [heq]
        refine ⟨Finset.union_subset hΓsub (hΩP.trans Finset.sdiff_subset), ?_⟩
        have hsdiff_eq : Λopt \ (Γ t ∪ Ω) = (Λopt \ Γ t) \ Ω := by
          ext j; simp [and_assoc]
        rw [hsdiff_eq, Finset.card_sdiff_of_subset hΩP, hPcard, hΩcard]
        have h1 : m - t = (m - (t + 1)) + 1 := by omega
        rw [h1, Nat.add_mul, one_mul, Nat.add_sub_cancel]
  obtain ⟨hΓm_sub, hPm_card⟩ := hinv_inj m le_rfl
  have hΛ_sub : Λopt ⊆ Γ m := by
    rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]
    simpa using hPm_card
  have heq_supp : Γ m = Λopt := Finset.Subset.antisymm hΓm_sub hΛ_sub
  refine ⟨heq_supp, ?_⟩
  exact piLpExtendByZero_pinvLeastSquares_eq_of_subset hΛ_sub (heq_supp.symm ▸ hinj_opt)


end Papers.arxiv_2404_00146
