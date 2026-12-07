module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theo Guyard, Cédric Herzet, Clément Elvira,
   Ayşe-Nur Arslan, "A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized
   Problems", arXiv:2406.03504 (v1), https://arxiv.org/abs/2406.03504v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03504.LossPenalties

/-!
# Closed-Form Penalty Conjugates and Node Biconjugates

Closed-form Legendre–Fenchel conjugates $h^\star$, sublevel characterizations $h^\star(v) \le
\lambda$, the reverse Huber (Berhu) function $B$, and closed-form free-coordinate and full-node
biconjugate regularizers $(g^\nu)^{\star\star}$ for the three bounded perturbation penalties in
Section 4 and Appendix B.3 of Theo Guyard, Cédric Herzet, Clément Elvira, and Ayşe-Nur Arslan,
*"A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized Problems"*
(`arXiv:2406.03504v1`).

## Main declarations

* `Papers.arxiv_2406_03504.fenchelConjugate_boxPenalty`,
  `Papers.arxiv_2406_03504.fenchelConjugate_boxPenalty_le_iff`,
  `Papers.arxiv_2406_03504.nodeScalarBiconjReg_boxPenalty_of_mem_sFree`:
  conjugate $h^\star(v) = M|v|$, sublevel test $|v| \le \lambda/M$, and free-coordinate
  biconjugate $(\lambda/M)|x| + \eta(|x| \le M)$ for `boxPenalty M`.
* `Papers.arxiv_2406_03504.fenchelConjugate_boxL1Penalty`,
  `Papers.arxiv_2406_03504.fenchelConjugate_boxL1Penalty_le_iff`,
  `Papers.arxiv_2406_03504.nodeScalarBiconjReg_boxL1Penalty_of_mem_sFree`:
  conjugate $h^\star(v) = M[|v| - \alpha]_+$, sublevel test $|v| \le \alpha + \lambda/M$, and
  free-coordinate biconjugate $(\alpha + \lambda/M)|x| + \eta(|x| \le M)$ for `boxL1Penalty`.
* `Papers.arxiv_2406_03504.fenchelConjugate_boxL2Penalty`,
  `Papers.arxiv_2406_03504.fenchelConjugate_boxL2Penalty_le_iff`,
  `Papers.arxiv_2406_03504.reverseHuber`,
  `Papers.arxiv_2406_03504.nodeScalarBiconjReg_boxL2Penalty_of_mem_sFree_of_le`,
  `Papers.arxiv_2406_03504.nodeScalarBiconjReg_boxL2Penalty_of_mem_sFree_of_gt`,
  `Papers.arxiv_2406_03504.nodeScalarBiconjReg_boxL2Penalty_eq_reverseHuber`:
  conjugate, sublevel characterization, and both $M \le \sqrt{\lambda/\alpha}$ and
  $M > \sqrt{\lambda/\alpha}$ regimes (piecewise and reverse-Huber forms) for `boxL2Penalty`.

## Source correspondence

Read against `sections/supp_numerics.tex` (`arXiv:2406.03504v1`):

* `\label{eq:proof:relaxregfunc:5:1}`–`\label{eq:proof:relaxregfunc:5:4}`
  (`supp_numerics.tex:203–252`): `fenchelConjugate_boxPenalty`,
  `fenchelConjugate_boxPenalty_le_iff`, `nodeScalarBiconjReg_boxPenalty_of_mem_sFree`,
  `nodeBiconjRegFunc_boxPenalty`.
* `\label{eq:proof:relaxregfunc:6}`–`\label{eq:proof:relaxregfunc:7:5}`
  (`supp_numerics.tex:255–314`): `fenchelConjugate_boxL1Penalty`,
  `fenchelConjugate_boxL1Penalty_le_iff`, `nodeScalarBiconjReg_boxL1Penalty_of_mem_sFree`,
  `nodeBiconjRegFunc_boxL1Penalty`.
* `\label{eq:proof:relaxregfunc:square abs + interval:buf conjugate}`–%
`\label{eq:proof:relaxregfunc:14}` (`supp_numerics.tex:316–538`):
  `fenchelConjugate_boxL2Penalty`, `fenchelConjugate_boxL2Penalty_le_iff`, `reverseHuber`,
  `nodeScalarBiconjReg_boxL2Penalty_of_mem_sFree_of_le`,
  `nodeScalarBiconjReg_boxL2Penalty_of_mem_sFree_of_gt`,
  `nodeScalarBiconjReg_boxL2Penalty_eq_reverseHuber`, `nodeBiconjRegFunc_boxL2Penalty_of_le`,
  `nodeBiconjRegFunc_boxL2Penalty_of_gt`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Matrix Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

section PrivateHelpers

private lemma innerₗ_real_eq (t v : ℝ) : innerₗ ℝ t v = t * v := by
  rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma abs_ite_sign_eq (x t : ℝ) (ht : 0 ≤ t) :
    |(if 0 ≤ x then t else -t)| = t ∧ (if 0 ≤ x then t else -t) * x = t * |x| := by
  by_cases hx : 0 ≤ x <;>
    simp [hx, abs_of_nonneg, abs_of_neg, ht, lt_of_not_ge]

private lemma ereal_max_zero_coe_sub (r lam : ℝ) :
    max (0 : EReal) ((r : EReal) - (lam : EReal)) = ((max 0 (r - lam) : ℝ) : EReal) := by
  rw [← EReal.coe_zero, ← EReal.coe_sub]
  by_cases h : 0 ≤ r - lam
  · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), max_eq_right h]
  · have hle : r - lam ≤ 0 := le_of_not_ge h
    rw [max_eq_left (EReal.coe_le_coe_iff.mpr hle), max_eq_left hle]

private lemma ereal_eq_top_of_forall_coe_le {u : EReal} (h : ∀ B : ℝ, (B : EReal) ≤ u) :
    u = ⊤ := by
  induction u with
  | bot => exact absurd (h 0) (by simp)
  | coe r =>
    have h1 := EReal.coe_le_coe_iff.mp (h (r + 1))
    linarith
  | top => rfl

private lemma fenchelConjugate_hingeAbs {M V₀ : ℝ} (hM : 0 < M) (hV₀ : 0 ≤ V₀) (x : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ)
      (fun v : ℝ ↦ ((M * max 0 (|v| - V₀) : ℝ) : EReal)) x =
      ((V₀ * |x| : ℝ) : EReal) + TauCeti.erealIndicator {t : ℝ | |t| ≤ M} x := by
  by_cases hx : |x| ≤ M
  · have hmem : x ∈ {t : ℝ | |t| ≤ M} := hx
    rw [TauCeti.erealIndicator_of_mem hmem, add_zero]
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun v ↦ ?_) ?_
    · rw [innerₗ_real_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hprod : v * x ≤ |v| * |x| := by simpa [abs_mul] using le_abs_self (v * x)
      by_cases hv : |v| ≤ V₀
      · rw [max_eq_left (sub_nonpos.mpr hv), mul_zero, sub_zero]
        exact hprod.trans (mul_le_mul_of_nonneg_right hv (abs_nonneg x))
      · have hvgt : V₀ < |v| := lt_of_not_ge hv
        rw [max_eq_right (sub_nonneg.mpr hvgt.le)]
        have hMx : 0 ≤ M - |x| := sub_nonneg.mpr hx
        nlinarith
    · let v₀ : ℝ := if 0 ≤ x then V₀ else -V₀
      obtain ⟨hv₀_abs, hv₀_mul⟩ := abs_ite_sign_eq x V₀ hV₀
      refine le_trans ?_
        (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
          (fun v : ℝ ↦ ((M * max 0 (|v| - V₀) : ℝ) : EReal)) v₀ x)
      rw [innerₗ_real_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff, hv₀_abs, sub_self, max_self,
        mul_zero, sub_zero, hv₀_mul]
  · have hxgt : M < |x| := lt_of_not_ge hx
    have hnot : x ∉ {t : ℝ | |t| ≤ M} := hx
    rw [TauCeti.erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    refine ereal_eq_top_of_forall_coe_le fun B ↦ ?_
    have hdiff : 0 < |x| - M := sub_pos.mpr hxgt
    let t : ℝ := max V₀ ((|B| + 1 + M * V₀) / (|x| - M))
    have ht_ge : V₀ ≤ t := le_max_left _ _
    have ht_bd : |B| + 1 + M * V₀ ≤ t * (|x| - M) := (div_le_iff₀ hdiff).mp (le_max_right _ _)
    let v₀ : ℝ := if 0 ≤ x then t else -t
    obtain ⟨hv₀_abs, hv₀_mul⟩ := abs_ite_sign_eq x t (hV₀.trans ht_ge)
    refine le_trans ?_
      (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun v : ℝ ↦ ((M * max 0 (|v| - V₀) : ℝ) : EReal)) v₀ x)
    rw [innerₗ_real_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff, hv₀_abs,
      max_eq_right (sub_nonneg.mpr ht_ge), hv₀_mul]
    have hB_le : B ≤ |B| := le_abs_self B
    nlinarith [mul_nonneg hM.le hV₀]

end PrivateHelpers

/-! ### 1. Box penalty `boxPenalty M` -/

section BoxPenaltyBiconjugate

/-- Closed-form Fenchel conjugate of `boxPenalty M`:
$h^\star(v) = M |v|$ for $M \ge 0$. -/
theorem fenchelConjugate_boxPenalty {M : ℝ} (hM : 0 ≤ M) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (boxPenalty M) v = ((M * |v| : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun t ↦ ?_) ?_
  · by_cases ht : |t| ≤ M
    · rw [innerₗ_real_eq, boxPenalty_of_abs_le ht, sub_zero, EReal.coe_le_coe_iff]
      have htv : t * v ≤ |t| * |v| := by simpa [abs_mul] using le_abs_self (t * v)
      exact htv.trans (mul_le_mul_of_nonneg_right ht (abs_nonneg v))
    · rw [boxPenalty_of_lt_abs (lt_of_not_ge ht), EReal.sub_top]
      exact bot_le
  · let t₀ : ℝ := if 0 ≤ v then M else -M
    obtain ⟨ht₀_abs, ht₀_mul⟩ := abs_ite_sign_eq v M hM
    refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (boxPenalty M) t₀ v)
    rw [innerₗ_real_eq, boxPenalty_of_abs_le (ht₀_abs ▸ le_rfl), sub_zero, EReal.coe_le_coe_iff,
      ht₀_mul]

/-- Sublevel characterization $h^\star(v) \le \lambda \iff |v| \le \lambda / M$ for `boxPenalty M`
when $M > 0$. -/
theorem fenchelConjugate_boxPenalty_le_iff {lam M : ℝ} (hM : 0 < M) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (boxPenalty M) v ≤ (lam : EReal) ↔ |v| ≤ lam / M := by
  rw [fenchelConjugate_boxPenalty hM.le, EReal.coe_le_coe_iff, le_div_iff₀ hM, mul_comm]

/-- Free-coordinate biconjugate regularizer $(g_i^\nu)^{\star\star}$ for `boxPenalty M`:
$(g_i^\nu)^{\star\star}(x) = (\lambda / M)|x| + \eta(|x| \le M)$. -/
theorem nodeScalarBiconjReg_boxPenalty_of_mem_sFree {n : ℕ} {lam M : ℝ} (hlam : 0 ≤ lam)
    (hM : 0 < M) {ν : BnBNode n} {i : Fin n} (hi : i ∈ ν.sFree) (x : ℝ) :
    nodeScalarBiconjReg lam (boxPenalty M) ν i x =
      (((lam / M) * |x| : ℝ) : EReal) + TauCeti.erealIndicator {t : ℝ | |t| ≤ M} x := by
  rw [nodeScalarBiconjReg_of_mem_sFree lam (boxPenalty M) hi]
  have hfun : (fun v ↦ max (0 : EReal)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (boxPenalty M) v - (lam : EReal))) =
      fun v ↦ ((M * max 0 (|v| - lam / M) : ℝ) : EReal) := by
    ext v
    rw [fenchelConjugate_boxPenalty hM.le v, ereal_max_zero_coe_sub]
    congr 1
    have hmul : M * (|v| - lam / M) = M * |v| - lam := by
      rw [mul_sub, mul_div_cancel₀ _ hM.ne']
    rw [← hmul, mul_max_of_nonneg _ _ hM.le, mul_zero]
  rw [hfun]
  exact fenchelConjugate_hingeAbs hM (div_nonneg hlam hM.le) x

end BoxPenaltyBiconjugate

/-! ### 2. Box-plus-$\ell_1$ penalty `boxL1Penalty alpha M` -/

section BoxL1PenaltyBiconjugate

/-- Closed-form Fenchel conjugate of `boxL1Penalty alpha M`:
$h^\star(v) = M [|v| - \alpha]_+$ for $M \ge 0$. -/
theorem fenchelConjugate_boxL1Penalty {alpha M : ℝ} (hM : 0 ≤ M) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (boxL1Penalty alpha M) v =
      ((M * max 0 (|v| - alpha) : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun t ↦ ?_) ?_
  · by_cases ht : |t| ≤ M
    · rw [innerₗ_real_eq, boxL1Penalty_of_abs_le alpha ht, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have htv : t * v ≤ |t| * |v| := by simpa [abs_mul] using le_abs_self (t * v)
      have h1 : t * v - alpha * |t| ≤ |t| * (|v| - alpha) := by linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left (le_max_right 0 _) (abs_nonneg t)).trans
        (mul_le_mul_of_nonneg_right ht (le_max_left 0 _)))
    · rw [boxL1Penalty_of_lt_abs alpha (lt_of_not_ge ht), EReal.sub_top]
      exact bot_le
  · by_cases hval : |v| ≤ alpha
    · rw [max_eq_left (sub_nonpos.mpr hval), mul_zero]
      refine le_trans ?_
        (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (boxL1Penalty alpha M) 0 v)
      rw [innerₗ_real_eq, boxL1Penalty_zero_of_nonneg alpha hM, zero_mul, sub_zero,
        EReal.coe_zero]
    · have hgt : alpha < |v| := lt_of_not_ge hval
      let t₀ : ℝ := if 0 ≤ v then M else -M
      obtain ⟨ht₀_abs, ht₀_mul⟩ := abs_ite_sign_eq v M hM
      refine le_trans ?_
        (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (boxL1Penalty alpha M) t₀ v)
      rw [innerₗ_real_eq, boxL1Penalty_of_abs_le alpha (ht₀_abs ▸ le_rfl), ← EReal.coe_sub,
        EReal.coe_le_coe_iff, ht₀_abs, max_eq_right (sub_nonneg.mpr hgt.le), ht₀_mul]
      linarith

/-- Sublevel characterization $h^\star(v) \le \lambda \iff |v| \le \alpha + \lambda / M$ for
`boxL1Penalty alpha M` when $\lambda \ge 0$ and $M > 0$. -/
theorem fenchelConjugate_boxL1Penalty_le_iff {lam alpha M : ℝ} (hlam : 0 ≤ lam) (hM : 0 < M)
    (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (boxL1Penalty alpha M) v ≤ (lam : EReal) ↔
      |v| ≤ alpha + lam / M := by
  rw [fenchelConjugate_boxL1Penalty hM.le, EReal.coe_le_coe_iff, ← le_div_iff₀' hM, max_le_iff]
  have hnonneg : 0 ≤ lam / M := div_nonneg hlam hM.le
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hnonneg, by linarith⟩⟩

/-- Free-coordinate biconjugate regularizer $(g_i^\nu)^{\star\star}$ for `boxL1Penalty alpha M`:
$(g_i^\nu)^{\star\star}(x) = (\alpha + \lambda / M)|x| + \eta(|x| \le M)$. -/
theorem nodeScalarBiconjReg_boxL1Penalty_of_mem_sFree {n : ℕ} {lam alpha M : ℝ} (hlam : 0 ≤ lam)
    (halpha : 0 ≤ alpha) (hM : 0 < M) {ν : BnBNode n} {i : Fin n} (hi : i ∈ ν.sFree) (x : ℝ) :
    nodeScalarBiconjReg lam (boxL1Penalty alpha M) ν i x =
      (((alpha + lam / M) * |x| : ℝ) : EReal) + TauCeti.erealIndicator {t : ℝ | |t| ≤ M} x := by
  rw [nodeScalarBiconjReg_of_mem_sFree lam (boxL1Penalty alpha M) hi]
  have hfun : (fun v ↦ max (0 : EReal)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (boxL1Penalty alpha M) v - (lam : EReal))) =
      fun v ↦ ((M * max 0 (|v| - (alpha + lam / M)) : ℝ) : EReal) := by
    ext v
    rw [fenchelConjugate_boxL1Penalty hM.le v, ereal_max_zero_coe_sub]
    congr 1
    by_cases hv : |v| ≤ alpha + lam / M
    · have h1 : M * max 0 (|v| - alpha) - lam ≤ 0 := by
        rw [sub_nonpos, ← le_div_iff₀' hM]
        exact max_le (div_nonneg hlam hM.le) (by linarith)
      rw [max_eq_left h1, max_eq_left (sub_nonpos.mpr hv), mul_zero]
    · have hgt : alpha + lam / M < |v| := lt_of_not_ge hv
      have hgt_a : alpha ≤ |v| := by linarith [div_nonneg hlam hM.le]
      rw [max_eq_right (sub_nonneg.mpr hgt_a), max_eq_right (sub_nonneg.mpr hgt.le)]
      have hcalc : M * (|v| - alpha) - lam = M * (|v| - (alpha + lam / M)) := by
        field_simp [hM.ne']
        ring
      rw [hcalc, max_eq_right (mul_nonneg hM.le (sub_nonneg.mpr hgt.le))]
  rw [hfun]
  exact fenchelConjugate_hingeAbs hM (add_nonneg halpha (div_nonneg hlam hM.le)) x

end BoxL1PenaltyBiconjugate

/-! ### 3. Box-plus-$\ell_2$ penalty `boxL2Penalty alpha M` and reverse Huber -/

section BoxL2PenaltyBiconjugate

private lemma sqrt_mul_eq_mul_sqrt_div {lam alpha : ℝ} (halpha : 0 < alpha) :
    Real.sqrt (lam * alpha) = alpha * Real.sqrt (lam / alpha) := by
  calc Real.sqrt (lam * alpha) = Real.sqrt (alpha ^ 2 * (lam / alpha)) := by
        congr 1; field_simp [halpha.ne']
    _ = alpha * Real.sqrt (lam / alpha) := by
        rw [Real.sqrt_mul (sq_nonneg alpha), Real.sqrt_sq halpha.le]

private lemma lam_mul_sqrt_div_eq {lam alpha : ℝ} (hlam : 0 < lam) :
    lam * Real.sqrt (alpha / lam) = Real.sqrt (lam * alpha) := by
  calc lam * Real.sqrt (alpha / lam) = Real.sqrt (lam ^ 2) * Real.sqrt (alpha / lam) := by
        rw [Real.sqrt_sq hlam.le]
    _ = Real.sqrt (lam * alpha) := by
        rw [← Real.sqrt_mul (sq_nonneg lam)]; congr 1; field_simp [hlam.ne']

private lemma le_sqrt_div_iff_mul_sq_le {lam alpha M : ℝ} (hlam : 0 ≤ lam) (halpha : 0 < alpha)
    (hM : 0 ≤ M) : M ≤ Real.sqrt (lam / alpha) ↔ alpha * M ^ 2 ≤ lam :=
  ⟨fun h ↦ (le_div_iff₀' halpha).mp <| by
      simpa [Real.sq_sqrt (div_nonneg hlam halpha.le)] using pow_le_pow_left₀ hM h 2,
   fun h ↦ Real.le_sqrt_of_sq_le ((le_div_iff₀' halpha).mpr h)⟩

/-- Closed-form Fenchel conjugate of `boxL2Penalty alpha M`:
$h^\star(v) = v^2 / (4\alpha)$ if $|v| \le 2\alpha M$, and $M|v| - \alpha M^2$ otherwise. -/
theorem fenchelConjugate_boxL2Penalty {alpha M : ℝ} (halpha : 0 < alpha) (hM : 0 ≤ M) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (boxL2Penalty alpha M) v =
      ((if |v| ≤ 2 * alpha * M then v ^ 2 / (4 * alpha)
        else M * |v| - alpha * M ^ 2 : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun t ↦ ?_) ?_
  · by_cases ht : |t| ≤ M
    · rw [innerₗ_real_eq, boxL2Penalty_of_abs_le alpha ht, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, sq_abs]
      split_ifs with hv
      · have hsq : 0 ≤ alpha * (t - v / (2 * alpha)) ^ 2 := by positivity
        have hid : alpha * (t - v / (2 * alpha)) ^ 2 =
            v ^ 2 / (4 * alpha) - (t * v - alpha * t ^ 2) := by field_simp [halpha.ne']; ring
        linarith
      · have hvgt : 2 * alpha * M < |v| := lt_of_not_ge hv
        have htv : t * v ≤ |t| * |v| := by simpa [abs_mul] using le_abs_self (t * v)
        have hfac : 0 ≤ (M - |t|) * (|v| - alpha * (M + |t|)) :=
          mul_nonneg (sub_nonneg.mpr ht) (by nlinarith)
        have halg : (M - |t|) * (|v| - alpha * (M + |t|)) =
            M * |v| - alpha * M ^ 2 - (|t| * |v| - alpha * t ^ 2) := by nlinarith [sq_abs t]
        linarith
    · rw [boxL2Penalty_of_lt_abs alpha (lt_of_not_ge ht), EReal.sub_top]
      exact bot_le
  · split_ifs with hv
    · let t₀ : ℝ := v / (2 * alpha)
      have h2a : 0 < 2 * alpha := mul_pos two_pos halpha
      have ht₀ : |t₀| ≤ M := by
        rw [abs_div, abs_of_pos h2a, div_le_iff₀ h2a]; linarith
      refine le_trans ?_
        (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (boxL2Penalty alpha M) t₀ v)
      rw [innerₗ_real_eq, boxL2Penalty_of_abs_le alpha ht₀, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, sq_abs]
      have hcalc : t₀ * v - alpha * t₀ ^ 2 = v ^ 2 / (4 * alpha) := by
        dsimp [t₀]; field_simp [halpha.ne']; ring
      linarith
    · let t₀ : ℝ := if 0 ≤ v then M else -M
      obtain ⟨ht₀_abs, ht₀_mul⟩ := abs_ite_sign_eq v M hM
      refine le_trans ?_
        (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (boxL2Penalty alpha M) t₀ v)
      rw [innerₗ_real_eq, boxL2Penalty_of_abs_le alpha (ht₀_abs ▸ le_rfl), ← EReal.coe_sub,
        EReal.coe_le_coe_iff, ht₀_abs, ht₀_mul]

/-- Sublevel characterization of the Fenchel conjugate of `boxL2Penalty alpha M`. -/
theorem fenchelConjugate_boxL2Penalty_le_iff {lam alpha M : ℝ} (hlam : 0 < lam)
    (halpha : 0 < alpha) (hM : 0 < M) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (boxL2Penalty alpha M) v ≤ (lam : EReal) ↔
      (if M ≤ Real.sqrt (lam / alpha) then |v| ≤ alpha * M + lam / M
        else |v| ≤ 2 * Real.sqrt (lam * alpha)) := by
  rw [fenchelConjugate_boxL2Penalty halpha hM.le, EReal.coe_le_coe_iff]
  by_cases hregime : M ≤ Real.sqrt (lam / alpha)
  · rw [ite_eq_left hregime]
    have hlam_ge : alpha * M ^ 2 ≤ lam :=
      (le_sqrt_div_iff_mul_sq_le hlam.le halpha hM.le).mp hregime
    have hthresh : 2 * alpha * M ≤ alpha * M + lam / M := by
      have h1 : alpha * M ≤ lam / M := (le_div_iff₀ hM).mpr (by linarith)
      linarith
    by_cases hv : |v| ≤ 2 * alpha * M
    · rw [ite_eq_left hv]
      have hvsq : v ^ 2 / (4 * alpha) ≤ lam := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : v ^ 2 ≤ (2 * alpha * M) ^ 2 :=
          sq_abs v ▸ pow_le_pow_left₀ (abs_nonneg v) hv 2
        nlinarith
      exact ⟨fun _ ↦ hv.trans hthresh, fun _ ↦ hvsq⟩
    · rw [ite_eq_right hv, sub_le_iff_le_add, ← le_div_iff₀' hM, add_div]
      have hdiv : alpha * M ^ 2 / M = alpha * M := by field_simp [hM.ne']
      rw [hdiv, add_comm]
  · rw [ite_eq_right hregime]
    have hlam_lt : lam < alpha * M ^ 2 :=
      lt_of_not_ge ((le_sqrt_div_iff_mul_sq_le hlam.le halpha hM.le).not.mp hregime)
    have hsqrt_lt : Real.sqrt (lam * alpha) < alpha * M := by
      rw [sqrt_mul_eq_mul_sqrt_div halpha]
      exact mul_lt_mul_of_pos_left (lt_of_not_ge hregime) halpha
    by_cases hv : |v| ≤ 2 * alpha * M
    · rw [ite_eq_left hv, div_le_iff₀ (by positivity)]
      have hrhs : (2 * Real.sqrt (lam * alpha)) ^ 2 = lam * (4 * alpha) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [← sq_abs v, ← hrhs]
      exact ⟨fun h ↦ le_of_sq_le_sq h (by positivity),
        fun h ↦ pow_le_pow_left₀ (abs_nonneg v) h 2⟩
    · rw [ite_eq_right hv]
      have hvgt : 2 * alpha * M < |v| := lt_of_not_ge hv
      have hnot1 : ¬ M * |v| - alpha * M ^ 2 ≤ lam := by nlinarith
      have hnot2 : ¬ |v| ≤ 2 * Real.sqrt (lam * alpha) := by linarith
      simp [hnot1, hnot2]

/-- Reverse Huber (Berhu) scalar function $B(u) = |u|$ for $|u| \le 1$ and
$B(u) = (u^2 + 1) / 2$ for $|u| > 1$. -/
def reverseHuber (u : ℝ) : ℝ :=
  if |u| ≤ 1 then |u| else (u ^ 2 + 1) / 2

/-- Defining formula of `reverseHuber`. -/
theorem reverseHuber_def (u : ℝ) :
    reverseHuber u = if |u| ≤ 1 then |u| else (u ^ 2 + 1) / 2 := by rfl

/-- Evaluation of `reverseHuber` on `|u| ≤ 1`. -/
@[grind =]
theorem reverseHuber_of_abs_le_one {u : ℝ} (h : |u| ≤ 1) :
    reverseHuber u = |u| := by
  simp [reverseHuber_def, h]

/-- Evaluation of `reverseHuber` on `1 < |u|`. -/
@[grind =]
theorem reverseHuber_of_one_lt_abs {u : ℝ} (h : 1 < |u|) :
    reverseHuber u = (u ^ 2 + 1) / 2 := by
  simp [reverseHuber_def, not_le_of_gt h]

/-- `reverseHuber` is everywhere nonnegative. -/
theorem reverseHuber_nonneg (u : ℝ) : 0 ≤ reverseHuber u := by
  rw [reverseHuber_def]
  split_ifs <;> positivity

/-- `reverseHuber` is even. -/
@[simp]
theorem reverseHuber_neg (u : ℝ) : reverseHuber (-u) = reverseHuber u := by
  simp [reverseHuber_def]

/-- Free-coordinate biconjugate regularizer $(g_i^\nu)^{\star\star}$ for `boxL2Penalty alpha M` in
the regime $M \le \sqrt{\lambda / \alpha}$:
$(g_i^\nu)^{\star\star}(x) = (\lambda / M + \alpha M)|x| + \eta(|x| \le M)$. -/
theorem nodeScalarBiconjReg_boxL2Penalty_of_mem_sFree_of_le {n : ℕ} {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sFree) (hM_le : M ≤ Real.sqrt (lam / alpha)) (x : ℝ) :
    nodeScalarBiconjReg lam (boxL2Penalty alpha M) ν i x =
      (((lam / M + alpha * M) * |x| : ℝ) : EReal) +
        TauCeti.erealIndicator {t : ℝ | |t| ≤ M} x := by
  rw [nodeScalarBiconjReg_of_mem_sFree lam (boxL2Penalty alpha M) hi]
  let V₀ : ℝ := lam / M + alpha * M
  have hV₀ : 0 ≤ V₀ := by positivity
  have hlam_ge : alpha * M ^ 2 ≤ lam := (le_sqrt_div_iff_mul_sq_le hlam.le halpha hM.le).mp hM_le
  have hthresh : 2 * alpha * M ≤ V₀ := by
    have h1 : alpha * M ≤ lam / M := (le_div_iff₀ hM).mpr (by linarith)
    dsimp [V₀]; linarith
  have hfun : (fun v ↦ max (0 : EReal)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (boxL2Penalty alpha M) v - (lam : EReal))) =
      fun v ↦ ((M * max 0 (|v| - V₀) : ℝ) : EReal) := by
    ext v
    by_cases hv : |v| ≤ V₀
    · have hle : TauCeti.fenchelConjugate (innerₗ ℝ) (boxL2Penalty alpha M) v ≤ (lam : EReal) := by
        rw [fenchelConjugate_boxL2Penalty_le_iff hlam halpha hM, ite_eq_left hM_le]
        dsimp [V₀] at hv; linarith
      rw [max_eq_left (EReal.sub_nonpos.mpr hle), max_eq_left (sub_nonpos.mpr hv), mul_zero,
        EReal.coe_zero]
    · have hvgt : V₀ < |v| := lt_of_not_ge hv
      have hvgt2 : 2 * alpha * M < |v| := hthresh.trans_lt hvgt
      rw [fenchelConjugate_boxL2Penalty halpha hM.le v, ite_eq_right (not_le_of_gt hvgt2),
        ereal_max_zero_coe_sub]
      congr 1
      have hcalc : M * |v| - alpha * M ^ 2 - lam = M * (|v| - V₀) := by
        dsimp [V₀]; field_simp [hM.ne']; ring
      rw [hcalc, max_eq_right (sub_nonneg.mpr hvgt.le),
        max_eq_right (mul_nonneg hM.le (sub_nonneg.mpr hvgt.le))]
  rw [hfun]
  exact fenchelConjugate_hingeAbs hM hV₀ x

private lemma boxL2_dualPart_eq_of_gt {lam alpha M : ℝ} (hlam : 0 < lam) (halpha : 0 < alpha)
    (hM : 0 < M) (hM_gt : Real.sqrt (lam / alpha) < M) (v : ℝ) :
    let ψ : ℝ → ℝ := fun u ↦
      if |u| ≤ 2 * Real.sqrt (lam * alpha) then 0
      else if |u| ≤ 2 * alpha * M then u ^ 2 / (4 * alpha) - lam
      else M * |u| - alpha * M ^ 2 - lam
    max (0 : EReal)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (boxL2Penalty alpha M) v - (lam : EReal)) =
      (ψ v : EReal) := by
  intro ψ
  have hlam_lt : lam < alpha * M ^ 2 :=
    lt_of_not_ge ((le_sqrt_div_iff_mul_sq_le hlam.le halpha hM.le).not.mp (not_le_of_gt hM_gt))
  have hsqrt_lt : 2 * Real.sqrt (lam * alpha) < 2 * alpha * M := by
    rw [sqrt_mul_eq_mul_sqrt_div halpha]; nlinarith
  have hsq4 : (2 * Real.sqrt (lam * alpha)) ^ 2 = 4 * (lam * alpha) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [fenchelConjugate_boxL2Penalty halpha hM.le v, ereal_max_zero_coe_sub]
  congr 1
  by_cases hv1 : |v| ≤ 2 * Real.sqrt (lam * alpha)
  · have hv2 : |v| ≤ 2 * alpha * M := hv1.trans hsqrt_lt.le
    have hle : v ^ 2 / (4 * alpha) - lam ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ (by positivity)]
      have hsq : v ^ 2 ≤ (2 * Real.sqrt (lam * alpha)) ^ 2 :=
        sq_abs v ▸ pow_le_pow_left₀ (abs_nonneg v) hv1 2
      linarith
    simp [ψ, hv1, hv2, max_eq_left hle]
  · have hv1_gt : 2 * Real.sqrt (lam * alpha) < |v| := lt_of_not_ge hv1
    by_cases hv2 : |v| ≤ 2 * alpha * M
    · have hge : 0 ≤ v ^ 2 / (4 * alpha) - lam := by
        rw [sub_nonneg, le_div_iff₀ (by positivity)]
        have hsq : (2 * Real.sqrt (lam * alpha)) ^ 2 ≤ v ^ 2 :=
          sq_abs v ▸ pow_le_pow_left₀ (by positivity) hv1_gt.le 2
        linarith
      simp [ψ, hv1, hv2, max_eq_right hge]
    · have hv2_gt : 2 * alpha * M < |v| := lt_of_not_ge hv2
      have hge : 0 ≤ M * |v| - alpha * M ^ 2 - lam := by nlinarith
      simp [ψ, hv1, hv2, max_eq_right hge]

/-- Piecewise closed-form free-coordinate biconjugate regularizer $(g_i^\nu)^{\star\star}$ for
`boxL2Penalty alpha M` in the regime $M > \sqrt{\lambda / \alpha}$. -/
theorem nodeScalarBiconjReg_boxL2Penalty_of_mem_sFree_of_gt {n : ℕ} {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sFree) (hM_gt : Real.sqrt (lam / alpha) < M) (x : ℝ) :
    nodeScalarBiconjReg lam (boxL2Penalty alpha M) ν i x =
      if |x| ≤ Real.sqrt (lam / alpha) then ((2 * Real.sqrt (lam * alpha) * |x| : ℝ) : EReal)
      else if |x| ≤ M then ((alpha * x ^ 2 + lam : ℝ) : EReal)
      else ⊤ := by
  rw [nodeScalarBiconjReg_of_mem_sFree lam (boxL2Penalty alpha M) hi]
  let ψ : ℝ → ℝ := fun u ↦
    if |u| ≤ 2 * Real.sqrt (lam * alpha) then 0
    else if |u| ≤ 2 * alpha * M then u ^ 2 / (4 * alpha) - lam
    else M * |u| - alpha * M ^ 2 - lam
  have hfun : (fun v ↦ max (0 : EReal)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (boxL2Penalty alpha M) v - (lam : EReal))) =
      fun v ↦ (ψ v : EReal) := funext (boxL2_dualPart_eq_of_gt hlam halpha hM hM_gt)
  rw [hfun]
  have hlam_lt : lam < alpha * M ^ 2 :=
    lt_of_not_ge ((le_sqrt_div_iff_mul_sq_le hlam.le halpha hM.le).not.mp (not_le_of_gt hM_gt))
  have hsqrt_eq : Real.sqrt (lam * alpha) = alpha * Real.sqrt (lam / alpha) :=
    sqrt_mul_eq_mul_sqrt_div halpha
  have hsqrt_sq : alpha * (Real.sqrt (lam / alpha)) ^ 2 = lam := by
    rw [Real.sq_sqrt (div_nonneg hlam.le halpha.le), mul_div_cancel₀ _ halpha.ne']
  have hsqrt_lt : 2 * Real.sqrt (lam * alpha) < 2 * alpha * M := by rw [hsqrt_eq]; nlinarith
  by_cases hx1 : |x| ≤ Real.sqrt (lam / alpha)
  · rw [ite_eq_left hx1]
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun v ↦ ?_) ?_
    · rw [innerₗ_real_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hvx : v * x ≤ |v| * |x| := by simpa [abs_mul] using le_abs_self (v * x)
      by_cases hv1 : |v| ≤ 2 * Real.sqrt (lam * alpha)
      · rw [show ψ v = 0 from ite_eq_left hv1, sub_zero]
        exact hvx.trans (mul_le_mul_of_nonneg_right hv1 (abs_nonneg x))
      · have hv1_gt : 2 * Real.sqrt (lam * alpha) < |v| := lt_of_not_ge hv1
        by_cases hv2 : |v| ≤ 2 * alpha * M
        · rw [show ψ v = v ^ 2 / (4 * alpha) - lam by simp [ψ, hv1, hv2]]
          have hrem : 0 ≤ (|v| - 2 * Real.sqrt (lam * alpha)) ^ 2 +
              4 * alpha * (|v| - 2 * Real.sqrt (lam * alpha)) *
                (Real.sqrt (lam / alpha) - |x|) :=
            add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by positivity)
              (sub_nonneg.mpr hv1_gt.le)) (sub_nonneg.mpr hx1))
          have hid : (|v| - 2 * Real.sqrt (lam * alpha)) ^ 2 +
              4 * alpha * (|v| - 2 * Real.sqrt (lam * alpha)) * (Real.sqrt (lam / alpha) - |x|) =
              4 * alpha * (2 * Real.sqrt (lam * alpha) * |x| -
                (|v| * |x| - (v ^ 2 / (4 * alpha) - lam))) := by
            rw [← sq_abs v, hsqrt_eq]; field_simp [halpha.ne']
            linear_combination -4 * alpha * hsqrt_sq
          have hpos : 0 ≤ 4 * alpha * (2 * Real.sqrt (lam * alpha) * |x| -
              (|v| * |x| - (v ^ 2 / (4 * alpha) - lam))) := hid ▸ hrem
          nlinarith [mul_pos (by norm_num : (0 : ℝ) < 4) halpha]
        · have hv2_gt : 2 * alpha * M < |v| := lt_of_not_ge hv2
          rw [show ψ v = M * |v| - alpha * M ^ 2 - lam by simp [ψ, hv1, hv2]]
          have hMx : 0 < M - |x| := sub_pos.mpr (hx1.trans_lt hM_gt)
          have hid : 2 * Real.sqrt (lam * alpha) * |x| -
              (2 * alpha * M * |x| - alpha * M ^ 2 + lam) =
              alpha * (M - Real.sqrt (lam / alpha)) * (M + Real.sqrt (lam / alpha) - 2 * |x|) := by
            rw [hsqrt_eq]; linarith [hsqrt_sq]
          have hlin1 : 0 ≤ alpha * (M - Real.sqrt (lam / alpha)) *
              (M + Real.sqrt (lam / alpha) - 2 * |x|) :=
            mul_nonneg (mul_nonneg halpha.le (sub_nonneg.mpr hM_gt.le)) (by linarith)
          nlinarith
    · let s : ℝ := 2 * Real.sqrt (lam * alpha)
      let v₀ : ℝ := if 0 ≤ x then s else -s
      obtain ⟨hv₀_abs, hv₀_mul⟩ := abs_ite_sign_eq x s (by positivity)
      have hψ : ψ v₀ = 0 := ite_eq_left (hv₀_abs ▸ le_rfl)
      refine le_trans ?_
        (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun v ↦ (ψ v : EReal)) v₀ x)
      rw [innerₗ_real_eq, hψ, ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_zero, hv₀_mul]
  · rw [ite_eq_right hx1]
    have hx1_gt : Real.sqrt (lam / alpha) < |x| := lt_of_not_ge hx1
    by_cases hx2 : |x| ≤ M
    · rw [ite_eq_left hx2]
      refine le_antisymm (TauCeti.fenchelConjugate_le _ fun v ↦ ?_) ?_
      · rw [innerₗ_real_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hvx : v * x ≤ |v| * |x| := by simpa [abs_mul] using le_abs_self (v * x)
        by_cases hv1 : |v| ≤ 2 * Real.sqrt (lam * alpha)
        · rw [show ψ v = 0 from ite_eq_left hv1, sub_zero]
          have h1 : v * x ≤ 2 * Real.sqrt (lam * alpha) * |x| :=
            hvx.trans (mul_le_mul_of_nonneg_right hv1 (abs_nonneg x))
          have hsq : 0 ≤ alpha * (|x| - Real.sqrt (lam / alpha)) ^ 2 := by positivity
          have hid : alpha * (|x| - Real.sqrt (lam / alpha)) ^ 2 =
              alpha * x ^ 2 - 2 * Real.sqrt (lam * alpha) * |x| + lam := by
            rw [← sq_abs x, hsqrt_eq]; linarith [hsqrt_sq]
          linarith
        · have hv1_gt : 2 * Real.sqrt (lam * alpha) < |v| := lt_of_not_ge hv1
          by_cases hv2 : |v| ≤ 2 * alpha * M
          · rw [show ψ v = v ^ 2 / (4 * alpha) - lam by simp [ψ, hv1, hv2]]
            have hsq : 0 ≤ (v - 2 * alpha * x) ^ 2 / (4 * alpha) := by positivity
            have hid : (v - 2 * alpha * x) ^ 2 / (4 * alpha) =
                alpha * x ^ 2 + lam - (v * x - (v ^ 2 / (4 * alpha) - lam)) := by
              field_simp [halpha.ne']; ring
            linarith
          · have hv2_gt : 2 * alpha * M < |v| := lt_of_not_ge hv2
            rw [show ψ v = M * |v| - alpha * M ^ 2 - lam by simp [ψ, hv1, hv2]]
            have hsq : 0 ≤ alpha * (M - |x|) ^ 2 := by positivity
            nlinarith [sq_abs x]
      · let v₀ : ℝ := 2 * alpha * x
        have hv₀_abs : |v₀| = 2 * alpha * |x| := by
          rw [abs_mul, abs_mul, abs_two, abs_of_pos halpha]
        have hv₀_gt : 2 * Real.sqrt (lam * alpha) < |v₀| := by rw [hv₀_abs, hsqrt_eq]; nlinarith
        have hv₀_le : |v₀| ≤ 2 * alpha * M := by rw [hv₀_abs]; nlinarith
        have hψ : ψ v₀ = v₀ ^ 2 / (4 * alpha) - lam := by simp [ψ, not_le_of_gt hv₀_gt, hv₀_le]
        refine le_trans ?_
          (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun v ↦ (ψ v : EReal)) v₀ x)
        rw [innerₗ_real_eq, hψ, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hcalc : v₀ * x - (v₀ ^ 2 / (4 * alpha) - lam) = alpha * x ^ 2 + lam := by
          dsimp [v₀]; field_simp [halpha.ne']; ring
        linarith
    · rw [ite_eq_right hx2]
      have hx2_gt : M < |x| := lt_of_not_ge hx2
      refine ereal_eq_top_of_forall_coe_le fun B ↦ ?_
      have hdiff : 0 < |x| - M := sub_pos.mpr hx2_gt
      let t : ℝ := max (2 * alpha * M + 1) ((|B| + 1 + alpha * M ^ 2 + lam) / (|x| - M))
      have ht_gt : 2 * alpha * M < t := by
        linarith [le_max_left (2 * alpha * M + 1) ((|B| + 1 + alpha * M ^ 2 + lam) / (|x| - M))]
      have ht_bd : |B| + 1 + alpha * M ^ 2 + lam ≤ t * (|x| - M) :=
        (div_le_iff₀ hdiff).mp (le_max_right _ _)
      let v₀ : ℝ := if 0 ≤ x then t else -t
      obtain ⟨hv₀_abs, hv₀_mul⟩ := abs_ite_sign_eq x t ((by positivity : 0 ≤ 2 * alpha * M).trans
        ht_gt.le)
      have hv1 : ¬ |v₀| ≤ 2 * Real.sqrt (lam * alpha) :=
        not_le_of_gt (hsqrt_lt.trans (hv₀_abs ▸ ht_gt))
      have hv2 : ¬ |v₀| ≤ 2 * alpha * M := not_le_of_gt (hv₀_abs ▸ ht_gt)
      have hψ : ψ v₀ = M * t - alpha * M ^ 2 - lam := by
        dsimp [ψ]; rw [ite_eq_right hv1, ite_eq_right hv2, hv₀_abs]
      refine le_trans ?_
        (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun v ↦ (ψ v : EReal)) v₀ x)
      rw [innerₗ_real_eq, hψ, hv₀_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [le_abs_self B]

/-- Free-coordinate biconjugate regularizer $(g_i^\nu)^{\star\star}$ for `boxL2Penalty alpha M` in
the regime $M > \sqrt{\lambda / \alpha}$, expressed via `reverseHuber`:
$(g_i^\nu)^{\star\star}(x) = 2 \lambda B(|x|\sqrt{\alpha/\lambda}) + \eta(|x| \le M)$. -/
theorem nodeScalarBiconjReg_boxL2Penalty_eq_reverseHuber {n : ℕ} {lam alpha M : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (hM : 0 < M) {ν : BnBNode n} {i : Fin n}
    (hi : i ∈ ν.sFree) (hM_gt : Real.sqrt (lam / alpha) < M) (x : ℝ) :
    nodeScalarBiconjReg lam (boxL2Penalty alpha M) ν i x =
      ((2 * lam * reverseHuber (|x| * Real.sqrt (alpha / lam)) : ℝ) : EReal) +
        TauCeti.erealIndicator {t : ℝ | |t| ≤ M} x := by
  rw [nodeScalarBiconjReg_boxL2Penalty_of_mem_sFree_of_gt hlam halpha hM hi hM_gt x]
  let u : ℝ := |x| * Real.sqrt (alpha / lam)
  have hu_abs : |u| = u := abs_of_nonneg (by positivity)
  have hprod : Real.sqrt (lam / alpha) * Real.sqrt (alpha / lam) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hlam.le halpha.le)]
    have hmul : (lam / alpha) * (alpha / lam) = 1 := by field_simp [hlam.ne', halpha.ne']
    rw [hmul, Real.sqrt_one]
  have hsqrt_pos : 0 < Real.sqrt (alpha / lam) := Real.sqrt_pos.mpr (div_pos halpha hlam)
  have hu_le_iff : |u| ≤ 1 ↔ |x| ≤ Real.sqrt (lam / alpha) := by
    rw [hu_abs]; dsimp [u]
    refine ⟨fun h ↦ ?_, fun h ↦ by simpa [hprod] using mul_le_mul_of_nonneg_right h hsqrt_pos.le⟩
    have h1 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (lam / alpha))
    rwa [mul_one, ← mul_assoc, mul_comm (Real.sqrt (lam / alpha)) |x|, mul_assoc, hprod, mul_one]
      at h1
  by_cases hx1 : |x| ≤ Real.sqrt (lam / alpha)
  · have hmem : x ∈ {t : ℝ | |t| ≤ M} := hx1.trans hM_gt.le
    rw [ite_eq_left hx1, TauCeti.erealIndicator_of_mem hmem, add_zero,
      reverseHuber_of_abs_le_one (hu_le_iff.mpr hx1), hu_abs]
    congr 1; rw [show 2 * Real.sqrt (lam * alpha) * |x| =
      2 * (lam * Real.sqrt (alpha / lam)) * |x| by rw [lam_mul_sqrt_div_eq hlam]]
    dsimp [u]; ring
  · have hu1 : 1 < |u| := lt_of_not_ge (fun h ↦ hx1 (hu_le_iff.mp h))
    by_cases hxM : |x| ≤ M
    · have hmem : x ∈ {t : ℝ | |t| ≤ M} := hxM
      rw [ite_eq_right hx1, ite_eq_left hxM, TauCeti.erealIndicator_of_mem hmem, add_zero,
        reverseHuber_of_one_lt_abs hu1]
      congr 1
      have hu_sq : u ^ 2 = x ^ 2 * (alpha / lam) := by
        dsimp [u]; rw [mul_pow, sq_abs, Real.sq_sqrt (div_nonneg halpha.le hlam.le)]
      rw [hu_sq]; field_simp [hlam.ne']
    · have hnot : x ∉ {t : ℝ | |t| ≤ M} := hxM
      rw [ite_eq_right hx1, ite_eq_right hxM, TauCeti.erealIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

end BoxL2PenaltyBiconjugate

/-! ### 4. Full-node biconjugate compositions (`supp_numerics.tex`, Section B.3) -/

section NodeBiconjugates

private lemma nodeBiconjRegFunc_sum_congr {n : ℕ} (lam : ℝ) {h : ℝ → EReal}
    (hh : InGamma0 h) (hacc : AccPt (0 : ℝ) (𝓟 {t : ℝ | h t ≠ ⊤})) (hh0 : h 0 = 0)
    (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) (φ : Fin n → EReal)
    (hfree : ∀ i : Fin n, i ∈ ν.sFree → nodeScalarBiconjReg lam h ν i (x i) = φ i) :
    nodeBiconjRegFunc lam h ν x =
      ∑ i : Fin n,
        if i ∈ ν.sZero then TauCeti.erealIndicator {(0 : ℝ)} (x i)
        else if i ∈ ν.sOne then h (x i) + (lam : EReal)
        else φ i := by
  rw [nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg lam hh hacc hh0 ν x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
  · simp [hi]
  · simp [hi, ν.notMem_sZero_of_mem_sOne hi]
  · rw [hfree i hi, ite_eq_right (ν.notMem_sZero_of_mem_sFree hi),
      ite_eq_right (ν.notMem_sOne_of_mem_sFree hi)]

/-- Full-node biconjugate $(g^\nu)^{\star\star}$ for `boxPenalty M`. -/
theorem nodeBiconjRegFunc_boxPenalty {n : ℕ} {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 < M)
    (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) :
    nodeBiconjRegFunc lam (boxPenalty M) ν x =
      ∑ i : Fin n,
        if i ∈ ν.sZero then TauCeti.erealIndicator {(0 : ℝ)} (x i)
        else if i ∈ ν.sOne then boxPenalty M (x i) + (lam : EReal)
        else (((lam / M) * |x i| : ℝ) : EReal) +
          TauCeti.erealIndicator {t : ℝ | |t| ≤ M} (x i) :=
  nodeBiconjRegFunc_sum_congr lam (inGamma0_boxPenalty hM.le) (accPt_zero_dom_boxPenalty hM)
    (boxPenalty_zero_of_nonneg hM.le) ν x _ fun i hi ↦
      nodeScalarBiconjReg_boxPenalty_of_mem_sFree hlam hM hi (x i)

/-- Full-node biconjugate $(g^\nu)^{\star\star}$ for `boxL1Penalty alpha M`. -/
theorem nodeBiconjRegFunc_boxL1Penalty {n : ℕ} {lam alpha M : ℝ} (hlam : 0 ≤ lam)
    (halpha : 0 ≤ alpha) (hM : 0 < M) (ν : BnBNode n) (x : EuclideanSpace ℝ (Fin n)) :
    nodeBiconjRegFunc lam (boxL1Penalty alpha M) ν x =
      ∑ i : Fin n,
        if i ∈ ν.sZero then TauCeti.erealIndicator {(0 : ℝ)} (x i)
        else if i ∈ ν.sOne then boxL1Penalty alpha M (x i) + (lam : EReal)
        else (((alpha + lam / M) * |x i| : ℝ) : EReal) +
          TauCeti.erealIndicator {t : ℝ | |t| ≤ M} (x i) :=
  nodeBiconjRegFunc_sum_congr lam (inGamma0_boxL1Penalty halpha hM.le)
    (accPt_zero_dom_boxL1Penalty alpha hM) (boxL1Penalty_zero_of_nonneg alpha hM.le) ν x _
    fun i hi ↦ nodeScalarBiconjReg_boxL1Penalty_of_mem_sFree hlam halpha hM hi (x i)

/-- Full-node biconjugate $(g^\nu)^{\star\star}$ for `boxL2Penalty alpha M` when
$M \le \sqrt{\lambda / \alpha}$. -/
theorem nodeBiconjRegFunc_boxL2Penalty_of_le {n : ℕ} {lam alpha M : ℝ} (hlam : 0 < lam)
    (halpha : 0 < alpha) (hM : 0 < M) (hM_le : M ≤ Real.sqrt (lam / alpha)) (ν : BnBNode n)
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeBiconjRegFunc lam (boxL2Penalty alpha M) ν x =
      ∑ i : Fin n,
        if i ∈ ν.sZero then TauCeti.erealIndicator {(0 : ℝ)} (x i)
        else if i ∈ ν.sOne then boxL2Penalty alpha M (x i) + (lam : EReal)
        else (((lam / M + alpha * M) * |x i| : ℝ) : EReal) +
          TauCeti.erealIndicator {t : ℝ | |t| ≤ M} (x i) :=
  nodeBiconjRegFunc_sum_congr lam (inGamma0_boxL2Penalty halpha.le hM.le)
    (accPt_zero_dom_boxL2Penalty alpha hM) (boxL2Penalty_zero_of_nonneg alpha hM.le) ν x _
    fun i hi ↦ nodeScalarBiconjReg_boxL2Penalty_of_mem_sFree_of_le hlam halpha hM hi hM_le (x i)

/-- Full-node biconjugate $(g^\nu)^{\star\star}$ for `boxL2Penalty alpha M` when
$M > \sqrt{\lambda / \alpha}$, in reverse-Huber form. -/
theorem nodeBiconjRegFunc_boxL2Penalty_of_gt {n : ℕ} {lam alpha M : ℝ} (hlam : 0 < lam)
    (halpha : 0 < alpha) (hM : 0 < M) (hM_gt : Real.sqrt (lam / alpha) < M) (ν : BnBNode n)
    (x : EuclideanSpace ℝ (Fin n)) :
    nodeBiconjRegFunc lam (boxL2Penalty alpha M) ν x =
      ∑ i : Fin n,
        if i ∈ ν.sZero then TauCeti.erealIndicator {(0 : ℝ)} (x i)
        else if i ∈ ν.sOne then boxL2Penalty alpha M (x i) + (lam : EReal)
        else ((2 * lam * reverseHuber (|x i| * Real.sqrt (alpha / lam)) : ℝ) : EReal) +
          TauCeti.erealIndicator {t : ℝ | |t| ≤ M} (x i) :=
  nodeBiconjRegFunc_sum_congr lam (inGamma0_boxL2Penalty halpha.le hM.le)
    (accPt_zero_dom_boxL2Penalty alpha hM) (boxL2Penalty_zero_of_nonneg alpha hM.le) ν x _
    fun i hi ↦ nodeScalarBiconjReg_boxL2Penalty_eq_reverseHuber hlam halpha hM hi hM_gt (x i)

end NodeBiconjugates

end Papers.arxiv_2406_03504

end
