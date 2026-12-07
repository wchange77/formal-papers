module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Nguyen, Hassan Tavakoli, An Vuong,
   Thinh Nguyen, Bella Bose, "Cross-Domain Lossy Compression via Constrained Minimum Entropy
   Coupling", arXiv:2605.09833 (v1), https://arxiv.org/abs/2605.09833. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09833.ClassificationReduction

/-!
# Exact Closed-Form Solution for Unconditioned Bernoulli Classification MEC (Theorem 3)

Exact four-mapping reduction and closed-form solution for Definition 2 / Theorem 3's
unconditioned label-entropy-constrained Bernoulli minimum entropy coupling problem
`iMECBRC (bernPMF qX) (bernPMF qY) (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C`
with constraint $H(S \mid Y) \le C$ across all parameter regimes $0 < q_X < 1$,
$0 \le q_Y \le 1$, $0 \le q_{S_1} \le 1$, and $R, C \in \mathbb{R}$ (including the active regime
$C < H_b(m)$).

## Main declarations

- `Papers.arxiv_2605_09833.bernCondEntropySY`: exact 1-D expression
  $\mathrm{bernCondEntropySY}(q_X, q_Y, q_{S_1}, d)$ for $H(S \mid Y)$ as a function of
  $d = p_0 - p_1$.
- `Papers.arxiv_2605_09833.pmfCondEntropy_SY_bern4DetCoupling`: identity equating $H(S \mid Y)$
  of any four-mapping Bernoulli coupling to `bernCondEntropySY`.
- `Papers.arxiv_2605_09833.BernMECBRC4UncondFeasible`,
  `Papers.arxiv_2605_09833.iMECBRCBernoulli4Uncond`,
  `Papers.arxiv_2605_09833.iMECBRC_bernPMF_eq_iMECBRCBernoulli4Uncond`: exact reduction of
  Definition 2's `iMECBRC` to the four-mapping linear program with $H(S \mid Y) \le C$.
- `Papers.arxiv_2605_09833.bernCondEntropySY_antitoneOn_nonneg`,
  `Papers.arxiv_2605_09833.bernCondEntropySY_monotoneOn_nonpos`: concavity-based monotonicity of
  $H(S \mid Y)$ in $d = p_0 - p_1$ away from $d = 0$.
- `Papers.arxiv_2605_09833.bernMECBRCUncondClosedForm`,
  `Papers.arxiv_2605_09833.iMECBRC_bernPMF_eq_exactClosedForm`: exact closed form of `iMECBRC`
  across all regimes of $0 < q_X < 1$, $0 \le q_Y, q_{S_1} \le 1$, and $R, C \in \mathbb{R}$.

## Source correspondence

In `main.tex` (`arXiv:2605.09833v1`):
- Section III.B, Definition 2 (`\label{def:DRC_random_oneshot_def_classification}`,
  `\eqref{prob:oneshot_random_def_classification}`) and Section III.B.1, Theorem 3.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_09833

section BernCondEntropySY

/-- Exact unconditioned label conditional entropy $H(S \mid Y)$ for a Bernoulli four-mapping
coupling $(X, Y)$ with correlation difference $d = p_0 - p_1$, passed through
$\mathrm{BSC}(q_{S_1})$:
$$q_Y H_b\!\left(m + \frac{c d}{q_Y}\right) +
  (1 - q_Y) H_b\!\left(m - \frac{c d}{1 - q_Y}\right),$$
where $m = (1 - q_X)(1 - q_{S_1}) + q_X q_{S_1}$ and $c = q_X (1 - q_X) (2 q_{S_1} - 1)$,
guarded at $q_Y \in \{0, 1\}$. -/
@[expose] def bernCondEntropySY (qX qY qS1 d : ℝ) : ℝ :=
  let m := bernClassificationM qX qS1
  let c := qX * (1 - qX) * (2 * qS1 - 1)
  (if qY = 0 then 0 else qY * Real.binEntropy (m + c * d / qY)) +
  (if 1 - qY = 0 then 0 else (1 - qY) * Real.binEntropy (m - c * d / (1 - qY)))

/-- Definitional unfolding of `bernCondEntropySY`. -/
lemma bernCondEntropySY_def (qX qY qS1 d : ℝ) :
    bernCondEntropySY qX qY qS1 d =
      (let m := bernClassificationM qX qS1
       let c := qX * (1 - qX) * (2 * qS1 - 1)
       (if qY = 0 then 0 else qY * Real.binEntropy (m + c * d / qY)) +
       (if 1 - qY = 0 then 0 else (1 - qY) * Real.binEntropy (m - c * d / (1 - qY)))) := rfl

/-- At $d = 0$ ($X \perp Y$), `bernCondEntropySY` equals the marginal entropy $H_b(m)$ for every
$q_Y \in [0, 1]$. -/
lemma bernCondEntropySY_zero (qX qY qS1 : ℝ) :
    bernCondEntropySY qX qY qS1 0 = Real.binEntropy (bernClassificationM qX qS1) := by
  rw [bernCondEntropySY_def]
  dsimp only
  simp only [mul_zero, zero_div, add_zero, sub_zero]
  by_cases h0 : qY = 0
  · subst h0; norm_num
  · by_cases h1 : 1 - qY = 0
    · have : qY = 1 := by linarith
      subst this; norm_num
    · simp only [h0, h1, ↓reduceIte]; ring

private lemma pmf_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    p.map f b = ∑ a : α, if b = f a then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> rfl

private lemma condEntropy_bool_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b) =
      if a + b = 0 then 0 else (a + b) * Real.binEntropy (a / (a + b)) := by
  by_cases hc : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · have hcpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hc)
    simp only [hc, ↓reduceIte]
    have hone : 1 - a / (a + b) = b / (a + b) := by
      field_simp [hcpos.ne']; ring
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hone, mul_add]
    have term_eq : ∀ {x : ℝ}, 0 ≤ x →
        x * Real.log ((a + b) / x) = (a + b) * Real.negMulLog (x / (a + b)) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp
      · rw [Real.negMulLog_def]
        dsimp only
        rw [Real.log_div hxpos.ne' hcpos.ne', Real.log_div hcpos.ne' hxpos.ne']
        field_simp [hcpos.ne']
        ring
    rw [term_eq ha, term_eq hb]

private lemma extendWithLabel_map_sy_apply {U X Z Y S : Type*}
    [Fintype U] [Fintype X] [Fintype Z] [Fintype Y] [Fintype S]
    (p : PMF (U × X × Z × Y)) (K : X → PMF S) (s : S) (y : Y) :
    ((extendWithLabel p K).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) (s, y) =
      ∑ x : X, (p.map (fun t ↦ (t.2.1, t.2.2.2))) (x, y) * K x s := by
  classical
  rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, extendWithLabel_apply]
  trans (∑ x : X, (∑ u : U, ∑ z : Z, p (u, x, z, y)) * K x s)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    trans (∑ u : U, (∑ z : Z, p (u, x, z, y)) * K x s)
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single y (fun y' _ hy ↦ Finset.sum_eq_zero fun s' _ ↦ by
        have hne : (s, y) ≠ (s', y') := fun h ↦ hy (Prod.mk.inj h).2.symm
        simp [hne]) (fun h ↦ (h (Finset.mem_univ y)).elim)]
      rw [Finset.sum_eq_single s (fun s' _ hs ↦ by
        have hne : (s, y) ≠ (s', y) := fun h ↦ hs (Prod.mk.inj h).1.symm
        simp [hne]) (fun h ↦ (h (Finset.mem_univ s)).elim)]
      simp
    · rw [← Finset.sum_mul]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    symm
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single x (fun x' _ hx ↦ Finset.sum_eq_zero fun z _ ↦
      Finset.sum_eq_zero fun y' _ ↦ by
        have hne : (x, y) ≠ (x', y') := fun h ↦ hx (Prod.mk.inj h).1.symm
        simp [hne]) (fun h ↦ (h (Finset.mem_univ x)).elim)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single y (fun y' _ hy ↦ by
      have hne : (x, y) ≠ (x, y') := fun h ↦ hy (Prod.mk.inj h).2.symm
      simp [hne]) (fun h ↦ (h (Finset.mem_univ y)).elim)]
    simp

/-- Invariance of the joint $(S, Y)$ marginal (and hence of $H(S \mid Y)$) under any change of
`(U, Z)` that preserves the joint `(X, Y)` marginal. -/
lemma extendWithLabel_map_sy_eq_of_map_xy_eq {U₁ U₂ X Z₁ Z₂ Y S : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype X] [Fintype Z₁] [Fintype Z₂] [Fintype Y] [Fintype S]
    {p₁ : PMF (U₁ × X × Z₁ × Y)} {p₂ : PMF (U₂ × X × Z₂ × Y)} (K : X → PMF S)
    (hxy : p₁.map (fun t ↦ (t.2.1, t.2.2.2)) = p₂.map (fun t ↦ (t.2.1, t.2.2.2))) :
    (extendWithLabel p₁ K).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1)) =
      (extendWithLabel p₂ K).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1)) := by
  ext ⟨s, y⟩
  rw [extendWithLabel_map_sy_apply p₁ K s y, extendWithLabel_map_sy_apply p₂ K s y, hxy]

/-- Exact evaluation of $H(S \mid Y)$ for the canonical four-mapping Bernoulli coupling
`bern4DetCoupling qX p ...` through $\mathrm{BSC}(q_{S_1})$ in terms of `bernCondEntropySY`. -/
theorem pmfCondEntropy_SY_bern4DetCoupling (qX qY qS1 : unitInterval) {p : Fin 4 → ℝ}
    (hsum : p 0 + p 1 + p 2 + p 3 = 1) (hnonneg : ∀ i : Fin 4, 0 ≤ p i)
    (hmarg : (qX : ℝ) * p 0 + (1 - (qX : ℝ)) * p 1 + p 3 = (qY : ℝ)) :
    pmfCondEntropy
        ((extendWithLabel (bern4DetCoupling qX p hsum hnonneg)
            (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2)).map
          (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) =
      bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (p 0 - p 1) := by
  classical
  let pUXZY := bern4DetCoupling qX p hsum hnonneg
  let Kchan := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
  let pSY := (extendWithLabel pUXZY Kchan).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1))
  change pmfCondEntropy pSY = bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (p 0 - p 1)
  have hp0 := hnonneg 0; have hp1 := hnonneg 1; have hp2 := hnonneg 2; have hp3 := hnonneg 3
  have h13 : 0 ≤ p 1 + p 3 := add_nonneg hp1 hp3
  have h03 : 0 ≤ p 0 + p 3 := add_nonneg hp0 hp3
  have h02 : 0 ≤ p 0 + p 2 := add_nonneg hp0 hp2
  have h12 : 0 ≤ p 1 + p 2 := add_nonneg hp1 hp2
  have hqX0 : 0 ≤ (qX : ℝ) := qX.2.1
  have h1qX0 : 0 ≤ 1 - (qX : ℝ) := sub_nonneg.2 qX.2.2
  set d := p 0 - p 1
  set m := bernClassificationM (qX : ℝ) (qS1 : ℝ)
  set c := (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1)
  have htoReal_mul : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      (ENNReal.ofReal x * ENNReal.ofReal y).toReal = x * y := by
    intro x y hx hy
    rw [← ENNReal.ofReal_mul hx, ENNReal.toReal_ofReal (mul_nonneg hx hy)]
  have hp_xy : ∀ x y : Bool,
      ((pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) (x, y)).toReal =
        match x, y with
        | false, true => (1 - (qX : ℝ)) * (p 1 + p 3)
        | true, true => (qX : ℝ) * (p 0 + p 3)
        | false, false => (1 - (qX : ℝ)) * (p 0 + p 2)
        | true, false => (qX : ℝ) * (p 1 + p 2) := by
    intro x y
    rw [bern4DetCoupling_map_xy_apply, Fin.sum_univ_four]
    cases x <;> cases y <;>
      simp only [bernPMF_false, bernPMF_true, bernDetMap_zero, bernDetMap_one, bernDetMap_two,
        bernDetMap_three, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    · rw [← ENNReal.ofReal_add hp0 hp2, htoReal_mul h1qX0 h02]
    · rw [← ENNReal.ofReal_add hp1 hp3, htoReal_mul h1qX0 h13]
    · rw [← ENNReal.ofReal_add hp1 hp2, htoReal_mul hqX0 h12]
    · rw [← ENNReal.ofReal_add hp0 hp3, htoReal_mul hqX0 h03]
  have hpSY_toReal : ∀ s y : Bool,
      (pSY (s, y)).toReal =
        ((pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) (false, y)).toReal * (Kchan false s).toReal +
          ((pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) (true, y)).toReal * (Kchan true s).toReal := by
    intro s y
    rw [show pSY (s, y) = ∑ x : Bool, (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2))) (x, y) * Kchan x s
        from extendWithLabel_map_sy_apply pUXZY Kchan s y,
      Fintype.sum_bool, add_comm,
      ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hpSY_ft : (pSY (false, true)).toReal = (qY : ℝ) * m + c * d := by
    rw [hpSY_toReal, hp_xy, hp_xy]
    dsimp only [Kchan]
    rw [toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
    simp only [↓reduceIte, Bool.false_eq_true]
    simp only [m, c, d, bernClassificationM_def]
    have h1 : p 1 + p 3 = (qY : ℝ) - (qX : ℝ) * (p 0 - p 1) := by linarith
    have h2 : p 0 + p 3 = (qY : ℝ) + (1 - (qX : ℝ)) * (p 0 - p 1) := by linarith
    rw [h1, h2]; ring
  have hpSY_tt : (pSY (true, true)).toReal = (qY : ℝ) - ((qY : ℝ) * m + c * d) := by
    rw [hpSY_toReal, hp_xy, hp_xy]
    dsimp only [Kchan]
    rw [toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
    simp only [↓reduceIte, Bool.true_eq_false]
    simp only [m, c, d, bernClassificationM_def]
    have h1 : p 1 + p 3 = (qY : ℝ) - (qX : ℝ) * (p 0 - p 1) := by linarith
    have h2 : p 0 + p 3 = (qY : ℝ) + (1 - (qX : ℝ)) * (p 0 - p 1) := by linarith
    rw [h1, h2]; ring
  have hpSY_ff : (pSY (false, false)).toReal = (1 - (qY : ℝ)) * m - c * d := by
    rw [hpSY_toReal, hp_xy, hp_xy]
    dsimp only [Kchan]
    rw [toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
    simp only [↓reduceIte, Bool.false_eq_true]
    simp only [m, c, d, bernClassificationM_def]
    have h1 : p 0 + p 2 = 1 - (qY : ℝ) + (qX : ℝ) * (p 0 - p 1) := by linarith
    have h2 : p 1 + p 2 = 1 - (qY : ℝ) - (1 - (qX : ℝ)) * (p 0 - p 1) := by linarith
    rw [h1, h2]; ring
  have hpSY_tf : (pSY (true, false)).toReal = (1 - (qY : ℝ)) - ((1 - (qY : ℝ)) * m - c * d) := by
    rw [hpSY_toReal, hp_xy, hp_xy]
    dsimp only [Kchan]
    rw [toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
    simp only [↓reduceIte, Bool.true_eq_false]
    simp only [m, c, d, bernClassificationM_def]
    have h1 : p 0 + p 2 = 1 - (qY : ℝ) + (qX : ℝ) * (p 0 - p 1) := by linarith
    have h2 : p 1 + p 2 = 1 - (qY : ℝ) - (1 - (qX : ℝ)) * (p 0 - p 1) := by linarith
    rw [h1, h2]; ring
  have hsnd_eq : ∀ y : Bool, (pSY.map Prod.snd y).toReal =
      (pSY (false, y)).toReal + (pSY (true, y)).toReal := by
    intro y
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    cases y
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [add_comm, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
      rw [add_comm, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [pmfCondEntropy_def, Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, hsnd_eq]
  have hterm_t := condEntropy_bool_pair (a := (pSY (false, true)).toReal)
    (b := (pSY (true, true)).toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hterm_f := condEntropy_bool_pair (a := (pSY (false, false)).toReal)
    (b := (pSY (true, false)).toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsum_t : (pSY (false, true)).toReal + (pSY (true, true)).toReal = (qY : ℝ) := by
    rw [hpSY_ft, hpSY_tt]; ring
  have hsum_f : (pSY (false, false)).toReal + (pSY (true, false)).toReal = 1 - (qY : ℝ) := by
    rw [hpSY_ff, hpSY_tf]; ring
  rw [hsum_t] at hterm_t
  rw [hsum_f] at hterm_f
  have hswap_t : (pSY (true, true)).toReal *
      Real.log (((pSY (false, true)).toReal + (pSY (true, true)).toReal) /
        (pSY (true, true)).toReal) +
      (pSY (false, true)).toReal *
      Real.log (((pSY (false, true)).toReal + (pSY (true, true)).toReal) /
        (pSY (false, true)).toReal) =
      (pSY (false, true)).toReal * Real.log ((qY : ℝ) / (pSY (false, true)).toReal) +
      (pSY (true, true)).toReal * Real.log ((qY : ℝ) / (pSY (true, true)).toReal) := by
    rw [hsum_t]; ring
  have hswap_f : (pSY (true, false)).toReal *
      Real.log (((pSY (false, false)).toReal + (pSY (true, false)).toReal) /
        (pSY (true, false)).toReal) +
      (pSY (false, false)).toReal *
      Real.log (((pSY (false, false)).toReal + (pSY (true, false)).toReal) /
        (pSY (false, false)).toReal) =
      (pSY (false, false)).toReal * Real.log ((1 - (qY : ℝ)) / (pSY (false, false)).toReal) +
      (pSY (true, false)).toReal * Real.log ((1 - (qY : ℝ)) / (pSY (true, false)).toReal) := by
    rw [hsum_f]; ring
  rw [hswap_t, hswap_f, hterm_t, hterm_f, hpSY_ft, hpSY_ff, bernCondEntropySY_def]
  dsimp only [m, c, d]
  congr 1
  · split_ifs with hqY
    · rfl
    · congr 2; field_simp [hqY]
  · split_ifs with h1qY
    · rfl
    · congr 2; field_simp [h1qY]

end BernCondEntropySY

section UncondFourMappingReduction

/-- Feasibility predicate for the four-mapping Bernoulli optimization problem under Definition 2's
unconditioned constraint $H(S \mid Y) \le C$. -/
@[expose] def BernMECBRC4UncondFeasible (qX qY qS1 R C : ℝ) (p : Fin 4 → ℝ) : Prop :=
  Real.binEntropy qX * (p 0 + p 1) ≤ R ∧
  qX * p 0 + (1 - qX) * p 1 + p 3 = qY ∧
  bernCondEntropySY qX qY qS1 (p 0 - p 1) ≤ C ∧
  p 0 + p 1 + p 2 + p 3 = 1 ∧
  ∀ i : Fin 4, 0 ≤ p i

/-- Definitional unfolding of `BernMECBRC4UncondFeasible`. -/
lemma bernMECBRC4UncondFeasible_def (qX qY qS1 R C : ℝ) (p : Fin 4 → ℝ) :
    BernMECBRC4UncondFeasible qX qY qS1 R C p =
      (Real.binEntropy qX * (p 0 + p 1) ≤ R ∧
        qX * p 0 + (1 - qX) * p 1 + p 3 = qY ∧
        bernCondEntropySY qX qY qS1 (p 0 - p 1) ≤ C ∧
        p 0 + p 1 + p 2 + p 3 = 1 ∧
        ∀ i : Fin 4, 0 ≤ p i) := rfl

/-- Four-mapping supremum objective for Definition 2's unconditioned classification problem
$H(S \mid Y) \le C$. -/
@[expose] def iMECBRCBernoulli4Uncond (qX qY qS1 R C : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4UncondFeasible qX qY qS1 R C p ∧
    v = bernMECBR4Obj qX qY p}

/-- Definitional unfolding of `iMECBRCBernoulli4Uncond`. -/
lemma iMECBRCBernoulli4Uncond_def (qX qY qS1 R C : ℝ) :
    iMECBRCBernoulli4Uncond qX qY qS1 R C =
      sSup {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4UncondFeasible qX qY qS1 R C p ∧
        v = bernMECBR4Obj qX qY p} := rfl

/-- Upper bound `Real.binEntropy qY` on feasible objective values of `iMECBRCBernoulli4Uncond`. -/
lemma iMECBRCBernoulli4Uncond_bddAbove {qX qY qS1 R C : ℝ}
    (hqX0 : 0 ≤ qX) (hqX1 : qX ≤ 1) :
    BddAbove {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4UncondFeasible qX qY qS1 R C p ∧
      v = bernMECBR4Obj qX qY p} := by
  refine ⟨Real.binEntropy qY, ?_⟩
  rintro v ⟨p, ⟨_, _, _, hsum, hnonneg⟩, rfl⟩
  have hp0 := hnonneg 0; have hp1 := hnonneg 1; have hp2 := hnonneg 2; have hp3 := hnonneg 3
  have h13 : Real.binEntropy (p 1 + p 3) ≥ 0 :=
    Real.binEntropy_nonneg (by linarith) (by linarith)
  have h03 : Real.binEntropy (p 0 + p 3) ≥ 0 :=
    Real.binEntropy_nonneg (by linarith) (by linarith)
  rw [bernMECBR4Obj_def]
  nlinarith [sub_nonneg.2 hqX1]

/-- Exact equivalence between Definition 2's `iMECBRC` (with unconditioned constraint
$H(S \mid Y) \le C$) and the four-mapping linear program `iMECBRCBernoulli4Uncond` for
$0 < q_X < 1$. -/
theorem iMECBRC_bernPMF_eq_iMECBRCBernoulli4Uncond
    (qX qY qS1 : unitInterval) (hqX0 : 0 < (qX : ℝ)) (hqX1 : (qX : ℝ) < 1) (R C : ℝ) :
    iMECBRC (bernPMF qX) (bernPMF qY)
        (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C =
      iMECBRCBernoulli4Uncond (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C := by
  classical
  let Kchan := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
  have _ := hqX0; have _ := hqX1
  refine le_antisymm ?_ ?_
  · rw [iMECBRC_def]
    set S := {v : ℝ | ∃ (U : Type) (_ : Fintype U) (Z : Type) (_ : Fintype Z)
      (pUXZY : PMF (U × Bool × Z × Bool)),
      MECBRCFeasible (bernPMF qX) (bernPMF qY) Kchan R C pUXZY ∧
      v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))}
    by_cases hS : S.Nonempty
    · refine csSup_le hS ?_
      rintro v ⟨U, hU, Z, hZ, pUXZY, hfeas, rfl⟩
      obtain ⟨p, hp4, _, ⟨hsum, hnonneg, hxy⟩, hmi⟩ :=
        @bern_mecbr_reduce_to_four U Z hU hZ qX qY qS1 R pUXZY hfeas.1
      have hsy_eq := extendWithLabel_map_sy_eq_of_map_xy_eq Kchan hxy
      have hC_p : bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (p 0 - p 1) ≤ C := by
        rw [← pmfCondEntropy_SY_bern4DetCoupling qX qY qS1 hsum hnonneg hp4.2.1, ← hsy_eq]
        exact hfeas.2
      have hp_uncond : BernMECBRC4UncondFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C p :=
        ⟨hp4.1, hp4.2.1, hC_p, hp4.2.2.1, hp4.2.2.2⟩
      rw [hmi, iMECBRCBernoulli4Uncond_def]
      exact le_csSup (iMECBRCBernoulli4Uncond_bddAbove qX.2.1 qX.2.2) ⟨p, hp_uncond, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hS, Real.sSup_empty, iMECBRCBernoulli4Uncond_def]
      set T := {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4UncondFeasible qX qY qS1 R C p ∧
        v = bernMECBR4Obj qX qY p}
      by_cases hT : T.Nonempty
      · obtain ⟨v, p, hp, rfl⟩ := hT
        have hp0 := hp.2.2.2.2 0; have hp1 := hp.2.2.2.2 1
        have hp2 := hp.2.2.2.2 2; have hp3 := hp.2.2.2.2 3
        have hsum := hp.2.2.2.1; have hmarg := hp.2.1
        have hconc := Real.strictConcave_binEntropy.concaveOn
        have h13 : p 1 + p 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h03 : p 0 + p 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hjen := hconc.2 h13 h03 (sub_nonneg.2 qX.2.2) qX.2.1 (by ring)
        simp only [smul_eq_mul] at hjen
        have hcomb : (1 - (qX : ℝ)) * (p 1 + p 3) + (qX : ℝ) * (p 0 + p 3) = (qY : ℝ) := by
          linarith
        rw [hcomb] at hjen
        have hv0 : 0 ≤ bernMECBR4Obj (qX : ℝ) (qY : ℝ) p := by
          rw [bernMECBR4Obj_def]; linarith
        exact hv0.trans (le_csSup (iMECBRCBernoulli4Uncond_bddAbove qX.2.1 qX.2.2) ⟨p, hp, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty.1 hT, Real.sSup_empty]
  · rw [iMECBRCBernoulli4Uncond_def]
    set T := {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4UncondFeasible qX qY qS1 R C p ∧
      v = bernMECBR4Obj qX qY p}
    by_cases hT : T.Nonempty
    · refine csSup_le hT ?_
      rintro v ⟨p, hp, rfl⟩
      have hp4 : BernMECBR4Feasible (qX : ℝ) (qY : ℝ) R p :=
        ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
      obtain ⟨hmec, hmi⟩ := bern4DetCoupling_mecbrFeasible qX qY hp4
      have hsy_le : pmfCondEntropy
          ((extendWithLabel (bern4DetCoupling qX p hp4.2.2.1 hp4.2.2.2) Kchan).map
            (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) ≤ C := by
        rw [pmfCondEntropy_SY_bern4DetCoupling qX qY qS1 hp4.2.2.1 hp4.2.2.2 hp4.2.1]
        exact hp.2.2.1
      rw [← hmi, iMECBRC_def]
      exact le_csSup (iMECBRC_bddAbove _ _ _ _ _)
        ⟨Fin 4, inferInstance, Bool, inferInstance, _, ⟨hmec, hsy_le⟩, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hT, Real.sSup_empty, iMECBRC_def]
      set S := {v : ℝ | ∃ (U : Type) (_ : Fintype U) (Z : Type) (_ : Fintype Z)
        (pUXZY : PMF (U × Bool × Z × Bool)),
        MECBRCFeasible (bernPMF qX) (bernPMF qY) Kchan R C pUXZY ∧
        v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))}
      by_cases hS : S.Nonempty
      · obtain ⟨v, hv⟩ := hS
        have hv0 : 0 ≤ v := by
          rcases hv with ⟨_, _, _, _, pUXZY, _, rfl⟩
          exact pmfMutualInfo_nonneg _
        exact hv0.trans (le_csSup (iMECBRC_bddAbove _ _ _ _ _) hv)
      · rw [Set.not_nonempty_iff_eq_empty.1 hS, Real.sSup_empty]

end UncondFourMappingReduction

section CondEntropySYMonotonicity

private lemma bernCondEntropySY_arg1_mem {qX qY qS1 d : ℝ}
    (hqX0 : 0 ≤ qX) (hqX1 : qX ≤ 1) (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (hqY_pos : 0 < qY) (h1 : qY - qX * d ∈ Set.Icc (0 : ℝ) 1)
    (h2 : qY + (1 - qX) * d ∈ Set.Icc (0 : ℝ) 1) :
    bernClassificationM qX qS1 + qX * (1 - qX) * (2 * qS1 - 1) * d / qY ∈ Set.Icc (0 : ℝ) 1 := by
  have hnum0 : 0 ≤ qY * bernClassificationM qX qS1 + qX * (1 - qX) * (2 * qS1 - 1) * d := by
    have hid : qY * bernClassificationM qX qS1 + qX * (1 - qX) * (2 * qS1 - 1) * d =
        (1 - qX) * (1 - qS1) * (qY - qX * d) + qX * qS1 * (qY + (1 - qX) * d) := by
      simp only [bernClassificationM_def]; ring
    rw [hid]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.2 hqX1) (sub_nonneg.2 hqS1)) h1.1)
      (mul_nonneg (mul_nonneg hqX0 hqS0) h2.1)
  have hnum1 : qY * bernClassificationM qX qS1 + qX * (1 - qX) * (2 * qS1 - 1) * d ≤ qY := by
    have hid : qY - (qY * bernClassificationM qX qS1 + qX * (1 - qX) * (2 * qS1 - 1) * d) =
        (1 - qX) * qS1 * (qY - qX * d) + qX * (1 - qS1) * (qY + (1 - qX) * d) := by
      simp only [bernClassificationM_def]; ring
    have hnn : 0 ≤ (1 - qX) * qS1 * (qY - qX * d) + qX * (1 - qS1) * (qY + (1 - qX) * d) :=
      add_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.2 hqX1) hqS0) h1.1)
        (mul_nonneg (mul_nonneg hqX0 (sub_nonneg.2 hqS1)) h2.1)
    linarith
  have hrew : bernClassificationM qX qS1 + qX * (1 - qX) * (2 * qS1 - 1) * d / qY =
      (qY * bernClassificationM qX qS1 + qX * (1 - qX) * (2 * qS1 - 1) * d) / qY := by
    field_simp [hqY_pos.ne']
  rw [hrew]
  exact ⟨div_nonneg hnum0 hqY_pos.le, (div_le_one hqY_pos).2 hnum1⟩

private lemma bernCondEntropySY_arg2_mem {qX qY qS1 d : ℝ}
    (hqX0 : 0 ≤ qX) (hqX1 : qX ≤ 1) (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (h1qY_pos : 0 < 1 - qY) (h1 : qY - qX * d ∈ Set.Icc (0 : ℝ) 1)
    (h2 : qY + (1 - qX) * d ∈ Set.Icc (0 : ℝ) 1) :
    bernClassificationM qX qS1 - qX * (1 - qX) * (2 * qS1 - 1) * d / (1 - qY) ∈
      Set.Icc (0 : ℝ) 1 := by
  have hnum0 : 0 ≤ (1 - qY) * bernClassificationM qX qS1 -
      qX * (1 - qX) * (2 * qS1 - 1) * d := by
    have hid : (1 - qY) * bernClassificationM qX qS1 - qX * (1 - qX) * (2 * qS1 - 1) * d =
        (1 - qX) * (1 - qS1) * (1 - (qY - qX * d)) +
          qX * qS1 * (1 - (qY + (1 - qX) * d)) := by
      simp only [bernClassificationM_def]; ring
    rw [hid]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.2 hqX1) (sub_nonneg.2 hqS1)) (sub_nonneg.2 h1.2))
      (mul_nonneg (mul_nonneg hqX0 hqS0) (sub_nonneg.2 h2.2))
  have hnum1 : (1 - qY) * bernClassificationM qX qS1 -
      qX * (1 - qX) * (2 * qS1 - 1) * d ≤ 1 - qY := by
    have hid : (1 - qY) - ((1 - qY) * bernClassificationM qX qS1 -
        qX * (1 - qX) * (2 * qS1 - 1) * d) =
        (1 - qX) * qS1 * (1 - (qY - qX * d)) +
          qX * (1 - qS1) * (1 - (qY + (1 - qX) * d)) := by
      simp only [bernClassificationM_def]; ring
    have hnn : 0 ≤ (1 - qX) * qS1 * (1 - (qY - qX * d)) +
        qX * (1 - qS1) * (1 - (qY + (1 - qX) * d)) :=
      add_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.2 hqX1) hqS0) (sub_nonneg.2 h1.2))
        (mul_nonneg (mul_nonneg hqX0 (sub_nonneg.2 hqS1)) (sub_nonneg.2 h2.2))
    linarith
  have hrew : bernClassificationM qX qS1 - qX * (1 - qX) * (2 * qS1 - 1) * d / (1 - qY) =
      ((1 - qY) * bernClassificationM qX qS1 - qX * (1 - qX) * (2 * qS1 - 1) * d) / (1 - qY) := by
    field_simp [h1qY_pos.ne']
  rw [hrew]
  exact ⟨div_nonneg hnum0 h1qY_pos.le, (div_le_one h1qY_pos).2 hnum1⟩

private lemma bernCondEntropySY_le_binEntropy_m {qX qY qS1 d : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (h1 : qY - qX * d ∈ Set.Icc (0 : ℝ) 1) (h2 : qY + (1 - qX) * d ∈ Set.Icc (0 : ℝ) 1) :
    bernCondEntropySY qX qY qS1 d ≤ Real.binEntropy (bernClassificationM qX qS1) := by
  rcases eq_or_lt_of_le hqY0 with rfl | hqY_pos
  · have hd_le0 : d ≤ 0 := le_of_mul_le_mul_left (by linarith [h1.1] : qX * d ≤ qX * 0) hqX0
    have hd_ge0 : 0 ≤ d :=
      le_of_mul_le_mul_left (by linarith [h2.1] : (1 - qX) * 0 ≤ (1 - qX) * d) (sub_pos.2 hqX1)
    have hd0 : d = 0 := le_antisymm hd_le0 hd_ge0
    rw [hd0, bernCondEntropySY_zero]
  · rcases eq_or_lt_of_le hqY1 with rfl | hqY_lt1
    · have hd_ge0 : 0 ≤ d := le_of_mul_le_mul_left (by linarith [h1.2] : qX * 0 ≤ qX * d) hqX0
      have hd_le0 : d ≤ 0 :=
        le_of_mul_le_mul_left (by linarith [h2.2] : (1 - qX) * d ≤ (1 - qX) * 0) (sub_pos.2 hqX1)
      have hd0 : d = 0 := le_antisymm hd_le0 hd_ge0
      rw [hd0, bernCondEntropySY_zero]
    · have h1qY_pos : 0 < 1 - qY := sub_pos.2 hqY_lt1
      have ha1 := bernCondEntropySY_arg1_mem hqX0.le hqX1.le hqS0 hqS1 hqY_pos h1 h2
      have ha2 := bernCondEntropySY_arg2_mem hqX0.le hqX1.le hqS0 hqS1 h1qY_pos h1 h2
      have hc := Real.strictConcave_binEntropy.concaveOn.2 ha1 ha2 hqY0 h1qY_pos.le (by ring)
      have hcomb : qY • (bernClassificationM qX qS1 + qX * (1 - qX) * (2 * qS1 - 1) * d / qY) +
          (1 - qY) • (bernClassificationM qX qS1 -
            qX * (1 - qX) * (2 * qS1 - 1) * d / (1 - qY)) = bernClassificationM qX qS1 := by
        simp only [smul_eq_mul]
        field_simp [hqY_pos.ne', h1qY_pos.ne']
        ring
      rw [hcomb] at hc
      rw [bernCondEntropySY_def]
      dsimp only
      simp only [hqY_pos.ne', h1qY_pos.ne', ↓reduceIte]
      simpa [smul_eq_mul] using hc

/-- For $0 < q_X < 1$ and $q_Y, q_{S_1} \in [0, 1]$, `bernCondEntropySY` is antitone on
$\{d \ge 0 \mid q_Y - q_X d \in [0, 1],\, q_Y + (1 - q_X) d \in [0, 1]\}$ (by concavity of
`Real.binEntropy` and global maximum at $d = 0$). -/
theorem bernCondEntropySY_antitoneOn_nonneg {qX qY qS1 : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1) :
    AntitoneOn (bernCondEntropySY qX qY qS1)
      {d : ℝ | 0 ≤ d ∧ qY - qX * d ∈ Set.Icc 0 1 ∧ qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
  rintro d₁ ⟨hd₁, _, _⟩ d₂ ⟨_, h2a, h2b⟩ hd₁₂
  rcases eq_or_lt_of_le (hd₁.trans hd₁₂) with hd₂0 | hd₂pos
  · have : d₁ = d₂ := le_antisymm hd₁₂ (hd₂0 ▸ hd₁)
    subst this; exact le_rfl
  · rcases eq_or_lt_of_le hqY0 with rfl | hqY_pos
    · have : d₂ ≤ 0 := le_of_mul_le_mul_left (by linarith [h2a.1] : qX * d₂ ≤ qX * 0) hqX0
      linarith
    · rcases eq_or_lt_of_le hqY1 with rfl | hqY_lt1
      · have : d₂ ≤ 0 :=
          le_of_mul_le_mul_left (by linarith [h2b.2] : (1 - qX) * d₂ ≤ (1 - qX) * 0)
            (sub_pos.2 hqX1)
        linarith
      · have h1qY_pos : 0 < 1 - qY := sub_pos.2 hqY_lt1
        set t := d₁ / d₂
        have ht0 : 0 ≤ t := div_nonneg hd₁ hd₂pos.le
        have ht1 : t ≤ 1 := (div_le_one hd₂pos).2 hd₁₂
        have hm_mem := bernClassificationM_mem_Icc hqX0.le hqX1.le hqS0 hqS1
        have ha1 := bernCondEntropySY_arg1_mem hqX0.le hqX1.le hqS0 hqS1 hqY_pos h2a h2b
        have ha2 := bernCondEntropySY_arg2_mem hqX0.le hqX1.le hqS0 hqS1 h1qY_pos h2a h2b
        have hc1 := Real.strictConcave_binEntropy.concaveOn.2 hm_mem ha1 (sub_nonneg.2 ht1) ht0
          (by ring)
        have hc2 := Real.strictConcave_binEntropy.concaveOn.2 hm_mem ha2 (sub_nonneg.2 ht1) ht0
          (by ring)
        set m := bernClassificationM qX qS1
        set c := qX * (1 - qX) * (2 * qS1 - 1)
        have hcomb1 : (1 - t) • m + t • (m + c * d₂ / qY) = m + c * d₁ / qY := by
          simp only [smul_eq_mul, t]
          field_simp [hd₂pos.ne', hqY_pos.ne']; ring
        have hcomb2 : (1 - t) • m + t • (m - c * d₂ / (1 - qY)) = m - c * d₁ / (1 - qY) := by
          simp only [smul_eq_mul, t]
          field_simp [hd₂pos.ne', h1qY_pos.ne']; ring
        rw [hcomb1] at hc1
        rw [hcomb2] at hc2
        simp only [smul_eq_mul] at hc1 hc2
        have hg_le := bernCondEntropySY_le_binEntropy_m hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 h2a h2b
        simp_rw [bernCondEntropySY_def] at hg_le ⊢
        simp only [hqY_pos.ne', h1qY_pos.ne', ↓reduceIte] at hg_le ⊢
        have hmul1 := mul_le_mul_of_nonneg_left hc1 hqY0
        have hmul2 := mul_le_mul_of_nonneg_left hc2 h1qY_pos.le
        have hstep := mul_le_mul_of_nonneg_left hg_le (sub_nonneg.2 ht1)
        linarith

/-- Symmetric concavity monotonicity for $d \le 0$: for $0 < q_X < 1$ and
$q_Y, q_{S_1} \in [0, 1]$, `bernCondEntropySY` is monotone on
$\{d \le 0 \mid q_Y - q_X d \in [0, 1],\, q_Y + (1 - q_X) d \in [0, 1]\}$. -/
theorem bernCondEntropySY_monotoneOn_nonpos {qX qY qS1 : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1) :
    MonotoneOn (bernCondEntropySY qX qY qS1)
      {d : ℝ | d ≤ 0 ∧ qY - qX * d ∈ Set.Icc 0 1 ∧ qY + (1 - qX) * d ∈ Set.Icc 0 1} := by
  rintro d₁ ⟨_, h1a, h1b⟩ d₂ ⟨hd₂, _, _⟩ hd₁₂
  rcases eq_or_lt_of_le (hd₁₂.trans hd₂) with hd₁0 | hd₁neg
  · have : d₁ = d₂ := le_antisymm hd₁₂ (hd₁0.symm ▸ hd₂)
    subst this; exact le_rfl
  · rcases eq_or_lt_of_le hqY0 with rfl | hqY_pos
    · have : 0 ≤ d₁ :=
        le_of_mul_le_mul_left (by linarith [h1b.1] : (1 - qX) * 0 ≤ (1 - qX) * d₁)
          (sub_pos.2 hqX1)
      linarith
    · rcases eq_or_lt_of_le hqY1 with rfl | hqY_lt1
      · have : 0 ≤ d₁ := le_of_mul_le_mul_left (by linarith [h1a.2] : qX * 0 ≤ qX * d₁) hqX0
        linarith
      · have h1qY_pos : 0 < 1 - qY := sub_pos.2 hqY_lt1
        set t := d₂ / d₁
        have ht0 : 0 ≤ t := div_nonneg_of_nonpos hd₂ hd₁neg.le
        have ht1 : t ≤ 1 := (div_le_one_of_neg hd₁neg).2 hd₁₂
        have hm_mem := bernClassificationM_mem_Icc hqX0.le hqX1.le hqS0 hqS1
        have ha1 := bernCondEntropySY_arg1_mem hqX0.le hqX1.le hqS0 hqS1 hqY_pos h1a h1b
        have ha2 := bernCondEntropySY_arg2_mem hqX0.le hqX1.le hqS0 hqS1 h1qY_pos h1a h1b
        have hc1 := Real.strictConcave_binEntropy.concaveOn.2 hm_mem ha1 (sub_nonneg.2 ht1) ht0
          (by ring)
        have hc2 := Real.strictConcave_binEntropy.concaveOn.2 hm_mem ha2 (sub_nonneg.2 ht1) ht0
          (by ring)
        set m := bernClassificationM qX qS1
        set c := qX * (1 - qX) * (2 * qS1 - 1)
        have hcomb1 : (1 - t) • m + t • (m + c * d₁ / qY) = m + c * d₂ / qY := by
          simp only [smul_eq_mul, t]
          field_simp [hd₁neg.ne, hqY_pos.ne']; ring
        have hcomb2 : (1 - t) • m + t • (m - c * d₁ / (1 - qY)) = m - c * d₂ / (1 - qY) := by
          simp only [smul_eq_mul, t]
          field_simp [hd₁neg.ne, h1qY_pos.ne']; ring
        rw [hcomb1] at hc1
        rw [hcomb2] at hc2
        simp only [smul_eq_mul] at hc1 hc2
        have hg_le := bernCondEntropySY_le_binEntropy_m hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 h1a h1b
        simp_rw [bernCondEntropySY_def] at hg_le ⊢
        simp only [hqY_pos.ne', h1qY_pos.ne', ↓reduceIte] at hg_le ⊢
        have hmul1 := mul_le_mul_of_nonneg_left hc1 hqY0
        have hmul2 := mul_le_mul_of_nonneg_left hc2 h1qY_pos.le
        have hstep := mul_le_mul_of_nonneg_left hg_le (sub_nonneg.2 ht1)
        linarith

end CondEntropySYMonotonicity

section ExactUncondClosedForm

/-- Positive-branch feasibility condition for Definition 2's unconditioned problem (`p 1 ≤ p 0`):
both $0 \le R$ and the maximal positive-shift coupling $d = \alpha_+(q_X, q_Y, R)$ satisfy
$H(S \mid Y) \le C$. -/
@[expose] def bernMECBRCUncondPosFeasible (qX qY qS1 R C : ℝ) : Prop :=
  0 ≤ R ∧ bernCondEntropySY qX qY qS1 (bernAlphaPos qX qY R) ≤ C

/-- Definitional unfolding of `bernMECBRCUncondPosFeasible`. -/
lemma bernMECBRCUncondPosFeasible_def (qX qY qS1 R C : ℝ) :
    bernMECBRCUncondPosFeasible qX qY qS1 R C =
      (0 ≤ R ∧ bernCondEntropySY qX qY qS1 (bernAlphaPos qX qY R) ≤ C) := rfl

/-- Negative-branch feasibility condition for Definition 2's unconditioned problem (`p 0 ≤ p 1`):
both $0 \le R$ and the maximal negative-shift coupling $d = -\alpha_-(q_X, q_Y, R)$ satisfy
$H(S \mid Y) \le C$. -/
@[expose] def bernMECBRCUncondNegFeasible (qX qY qS1 R C : ℝ) : Prop :=
  0 ≤ R ∧ bernCondEntropySY qX qY qS1 (-bernAlphaNeg qX qY R) ≤ C

/-- Definitional unfolding of `bernMECBRCUncondNegFeasible`. -/
lemma bernMECBRCUncondNegFeasible_def (qX qY qS1 R C : ℝ) :
    bernMECBRCUncondNegFeasible qX qY qS1 R C =
      (0 ≤ R ∧ bernCondEntropySY qX qY qS1 (-bernAlphaNeg qX qY R) ≤ C) := rfl

/-- Exact closed-form solution for Definition 2's unconditioned Bernoulli classification problem
`iMECBRC` across all parameter regimes $0 < q_X < 1$, $0 \le q_Y, q_{S_1} \le 1$, and
$R, C \in \mathbb{R}$: maximizes `bernMECBRPosClosedForm` and `bernMECBRNegClosedForm` over the
feasible branches, returning `0` when neither branch satisfies $H(S \mid Y) \le C$. -/
@[expose] def bernMECBRCUncondClosedForm (qX qY qS1 R C : ℝ) : ℝ := by
  classical
  exact
    let posFeas := bernMECBRCUncondPosFeasible qX qY qS1 R C
    let negFeas := bernMECBRCUncondNegFeasible qX qY qS1 R C
    let valPos := bernMECBRPosClosedForm qX qY R
    let valNeg := bernMECBRNegClosedForm qX qY R
    if posFeas ∧ negFeas then max valPos valNeg
    else if posFeas then valPos
    else if negFeas then valNeg
    else 0

/-- Evaluation of `bernMECBRCUncondClosedForm` when both branches are feasible. -/
lemma bernMECBRCUncondClosedForm_of_pos_neg {qX qY qS1 R C : ℝ}
    (hpos : bernMECBRCUncondPosFeasible qX qY qS1 R C)
    (hneg : bernMECBRCUncondNegFeasible qX qY qS1 R C) :
    bernMECBRCUncondClosedForm qX qY qS1 R C =
      max (bernMECBRPosClosedForm qX qY R) (bernMECBRNegClosedForm qX qY R) := by
  dsimp only [bernMECBRCUncondClosedForm]
  simp only [hpos, hneg, and_self, ↓reduceIte]

/-- Evaluation of `bernMECBRCUncondClosedForm` when only the positive branch is feasible. -/
lemma bernMECBRCUncondClosedForm_of_pos_only {qX qY qS1 R C : ℝ}
    (hpos : bernMECBRCUncondPosFeasible qX qY qS1 R C)
    (hneg : ¬bernMECBRCUncondNegFeasible qX qY qS1 R C) :
    bernMECBRCUncondClosedForm qX qY qS1 R C = bernMECBRPosClosedForm qX qY R := by
  dsimp only [bernMECBRCUncondClosedForm]
  simp only [hpos, hneg, and_false, ↓reduceIte]

/-- Evaluation of `bernMECBRCUncondClosedForm` when only the negative branch is feasible. -/
lemma bernMECBRCUncondClosedForm_of_neg_only {qX qY qS1 R C : ℝ}
    (hpos : ¬bernMECBRCUncondPosFeasible qX qY qS1 R C)
    (hneg : bernMECBRCUncondNegFeasible qX qY qS1 R C) :
    bernMECBRCUncondClosedForm qX qY qS1 R C = bernMECBRNegClosedForm qX qY R := by
  dsimp only [bernMECBRCUncondClosedForm]
  simp only [hpos, hneg, false_and, ↓reduceIte]

/-- Evaluation of `bernMECBRCUncondClosedForm` when neither branch is feasible. -/
lemma bernMECBRCUncondClosedForm_of_not_feas {qX qY qS1 R C : ℝ}
    (hpos : ¬bernMECBRCUncondPosFeasible qX qY qS1 R C)
    (hneg : ¬bernMECBRCUncondNegFeasible qX qY qS1 R C) :
    bernMECBRCUncondClosedForm qX qY qS1 R C = 0 := by
  dsimp only [bernMECBRCUncondClosedForm]
  simp only [hpos, hneg, false_and, ↓reduceIte]

private lemma uncond_pos_witness {qX qY qS1 R C : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hpos : bernMECBRCUncondPosFeasible qX qY qS1 R C) :
    ∃ p : Fin 4 → ℝ, BernMECBRC4UncondFeasible qX qY qS1 R C p ∧
      bernMECBR4Obj qX qY p = bernMECBRPosClosedForm qX qY R := by
  rcases hpos with ⟨hR, hC⟩
  have hHb_pos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX0 hqX1
  set α := bernAlphaPos qX qY R
  have hα_nonneg : 0 ≤ α := by
    refine le_min (div_nonneg hR hHb_pos.le) (le_min ?_ ?_)
    · exact div_nonneg hqY0 hqX0.le
    · exact div_nonneg (sub_nonneg.2 hqY1) (sub_pos.2 hqX1).le
  have hα_rate : Real.binEntropy qX * α ≤ R := (le_div_iff₀' hHb_pos).1 (min_le_left _ _)
  have hα_qY : qX * α ≤ qY := (le_div_iff₀' hqX0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hα_1qY : (1 - qX) * α ≤ 1 - qY :=
    (le_div_iff₀' (sub_pos.2 hqX1)).1 ((min_le_right _ _).trans (min_le_right _ _))
  let p : Fin 4 → ℝ := ![α, 0, 1 - qY - (1 - qX) * α, qY - qX * α]
  have hp0 : p 0 = α := rfl
  have hp1 : p 1 = 0 := rfl
  have hp2 : p 2 = 1 - qY - (1 - qX) * α := rfl
  have hp3 : p 3 = qY - qX * α := rfl
  refine ⟨p, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hp0, hp1, add_zero]; exact hα_rate
  · rw [hp0, hp1, hp3]; ring
  · rw [hp0, hp1, sub_zero]; exact hC
  · rw [hp0, hp1, hp2, hp3]; ring
  · intro i
    fin_cases i <;> simp [p, hα_nonneg, sub_nonneg.2 hα_1qY, sub_nonneg.2 hα_qY]
  · rw [bernMECBR4Obj_eq_sub_bernF (by rw [hp0, hp1, hp3]; ring), bernMECBRPosClosedForm_def,
      hp0, hp1, sub_zero]

private lemma uncond_neg_witness {qX qY qS1 R C : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hneg : bernMECBRCUncondNegFeasible qX qY qS1 R C) :
    ∃ p : Fin 4 → ℝ, BernMECBRC4UncondFeasible qX qY qS1 R C p ∧
      bernMECBR4Obj qX qY p = bernMECBRNegClosedForm qX qY R := by
  rcases hneg with ⟨hR, hC⟩
  have hHb_pos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX0 hqX1
  set β := bernAlphaNeg qX qY R
  have hβ_nonneg : 0 ≤ β := by
    refine le_min (div_nonneg hR hHb_pos.le) (le_min ?_ ?_)
    · exact div_nonneg hqY0 (sub_pos.2 hqX1).le
    · exact div_nonneg (sub_nonneg.2 hqY1) hqX0.le
  have hβ_rate : Real.binEntropy qX * β ≤ R := (le_div_iff₀' hHb_pos).1 (min_le_left _ _)
  have hβ_qY : (1 - qX) * β ≤ qY :=
    (le_div_iff₀' (sub_pos.2 hqX1)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_1qY : qX * β ≤ 1 - qY :=
    (le_div_iff₀' hqX0).1 ((min_le_right _ _).trans (min_le_right _ _))
  let p : Fin 4 → ℝ := ![0, β, 1 - qY - qX * β, qY - (1 - qX) * β]
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = β := rfl
  have hp2 : p 2 = 1 - qY - qX * β := rfl
  have hp3 : p 3 = qY - (1 - qX) * β := rfl
  refine ⟨p, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hp0, hp1, zero_add]; exact hβ_rate
  · rw [hp0, hp1, hp3]; ring
  · rw [hp0, hp1, zero_sub]; exact hC
  · rw [hp0, hp1, hp2, hp3]; ring
  · intro i
    fin_cases i <;> simp [p, hβ_nonneg, sub_nonneg.2 hβ_1qY, sub_nonneg.2 hβ_qY]
  · rw [bernMECBR4Obj_eq_sub_bernF (by rw [hp0, hp1, hp3]; ring), bernMECBRNegClosedForm_def,
      hp0, hp1, zero_sub]

private lemma uncond_pos_branch_upper {qX qY qS1 R C : ℝ} {p : Fin 4 → ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (hfeas : BernMECBRC4UncondFeasible qX qY qS1 R C p) (hp10 : p 1 ≤ p 0) :
    bernMECBRCUncondPosFeasible qX qY qS1 R C ∧
      bernMECBR4Obj qX qY p ≤ bernMECBRPosClosedForm qX qY R := by
  rcases hfeas with ⟨hrate, hmarg, hC, hsum, hnonneg⟩
  have hp0 := hnonneg 0; have hp1 := hnonneg 1; have hp2 := hnonneg 2; have hp3 := hnonneg 3
  have hHb_pos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX0 hqX1
  have hR_nonneg : 0 ≤ R :=
    (mul_nonneg hHb_pos.le (add_nonneg hp0 hp1)).trans hrate
  set d := p 0 - p 1
  set α := bernAlphaPos qX qY R
  have hd0 : 0 ≤ d := sub_nonneg.2 hp10
  have hd_rate : Real.binEntropy qX * d ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith) hHb_pos.le).trans hrate
  have hd_le_α : d ≤ α := by
    refine le_min ((le_div_iff₀' hHb_pos).2 hd_rate) (le_min ?_ ?_)
    · exact (le_div_iff₀' hqX0).2 (by nlinarith)
    · exact (le_div_iff₀' (sub_pos.2 hqX1)).2 (by nlinarith)
  have hα0 : 0 ≤ α := hd0.trans hd_le_α
  have hα_qY : qX * α ≤ qY :=
    (le_div_iff₀' hqX0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hα_1qY : (1 - qX) * α ≤ 1 - qY :=
    (le_div_iff₀' (sub_pos.2 hqX1)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hd_mem : d ∈ {x : ℝ | 0 ≤ x ∧ qY - qX * x ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * x ∈ Set.Icc 0 1} := by
    have h1 : qY - qX * d = p 1 + p 3 := by linarith
    have h2 : qY + (1 - qX) * d = p 0 + p 3 := by linarith
    exact ⟨hd0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hα_mem : α ∈ {x : ℝ | 0 ≤ x ∧ qY - qX * x ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * x ∈ Set.Icc 0 1} :=
    ⟨hα0, ⟨sub_nonneg.2 hα_qY, by linarith [mul_nonneg hqX0.le hα0]⟩,
      ⟨by linarith [mul_nonneg (sub_pos.2 hqX1).le hα0], by linarith⟩⟩
  have hF_mono := bernF_antitoneOn_nonneg hqX0.le hqX1.le hqY0 hqY1 hd_mem hα_mem hd_le_α
  have hSY_mono :=
    bernCondEntropySY_antitoneOn_nonneg hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hd_mem hα_mem hd_le_α
  rw [bernMECBR4Obj_eq_sub_bernF hmarg, bernMECBRPosClosedForm_def]
  exact ⟨⟨hR_nonneg, hSY_mono.trans hC⟩, by linarith⟩

private lemma uncond_neg_branch_upper {qX qY qS1 R C : ℝ} {p : Fin 4 → ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1)
    (hfeas : BernMECBRC4UncondFeasible qX qY qS1 R C p) (hp01 : p 0 ≤ p 1) :
    bernMECBRCUncondNegFeasible qX qY qS1 R C ∧
      bernMECBR4Obj qX qY p ≤ bernMECBRNegClosedForm qX qY R := by
  rcases hfeas with ⟨hrate, hmarg, hC, hsum, hnonneg⟩
  have hp0 := hnonneg 0; have hp1 := hnonneg 1; have hp2 := hnonneg 2; have hp3 := hnonneg 3
  have hHb_pos : 0 < Real.binEntropy qX := Real.binEntropy_pos hqX0 hqX1
  have hR_nonneg : 0 ≤ R :=
    (mul_nonneg hHb_pos.le (add_nonneg hp0 hp1)).trans hrate
  set e := p 1 - p 0
  set β := bernAlphaNeg qX qY R
  have he0 : 0 ≤ e := sub_nonneg.2 hp01
  have he_rate : Real.binEntropy qX * e ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith) hHb_pos.le).trans hrate
  have he_le_β : e ≤ β := by
    refine le_min ((le_div_iff₀' hHb_pos).2 he_rate) (le_min ?_ ?_)
    · exact (le_div_iff₀' (sub_pos.2 hqX1)).2 (by nlinarith)
    · exact (le_div_iff₀' hqX0).2 (by nlinarith)
  have hβ0 : 0 ≤ β := he0.trans he_le_β
  have hβ_qY : (1 - qX) * β ≤ qY :=
    (le_div_iff₀' (sub_pos.2 hqX1)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_1qY : qX * β ≤ 1 - qY :=
    (le_div_iff₀' hqX0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have he_mem : (-e) ∈ {x : ℝ | x ≤ 0 ∧ qY - qX * x ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * x ∈ Set.Icc 0 1} := by
    have h1 : qY - qX * (-e) = p 1 + p 3 := by linarith
    have h2 : qY + (1 - qX) * (-e) = p 0 + p 3 := by linarith
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hβ_mem : (-β) ∈ {x : ℝ | x ≤ 0 ∧ qY - qX * x ∈ Set.Icc 0 1 ∧
      qY + (1 - qX) * x ∈ Set.Icc 0 1} :=
    ⟨neg_nonpos.2 hβ0, ⟨by linarith [mul_nonneg hqX0.le hβ0], by linarith⟩,
      ⟨by linarith, by linarith [mul_nonneg (sub_pos.2 hqX1).le hβ0]⟩⟩
  have hF_mono := bernF_monotoneOn_nonpos hqX0.le hqX1.le hqY0 hqY1 hβ_mem he_mem (by linarith)
  have hSY_mono := bernCondEntropySY_monotoneOn_nonpos hqX0 hqX1 hqY0 hqY1 hqS0 hqS1
    hβ_mem he_mem (by linarith)
  rw [bernMECBR4Obj_eq_sub_bernF hmarg, bernMECBRNegClosedForm_def]
  have hd_eq : p 0 - p 1 = -e := by ring
  rw [hd_eq] at hC ⊢
  exact ⟨⟨hR_nonneg, hSY_mono.trans hC⟩, by linarith⟩

/-- Exact closed-form evaluation of `iMECBRCBernoulli4Uncond` for all $0 < q_X < 1$,
$0 \le q_Y, q_{S_1} \le 1$, and $R, C \in \mathbb{R}$. -/
theorem iMECBRCBernoulli4Uncond_eq_closedForm {qX qY qS1 : ℝ}
    (hqX0 : 0 < qX) (hqX1 : qX < 1) (hqY0 : 0 ≤ qY) (hqY1 : qY ≤ 1)
    (hqS0 : 0 ≤ qS1) (hqS1 : qS1 ≤ 1) (R C : ℝ) :
    iMECBRCBernoulli4Uncond qX qY qS1 R C = bernMECBRCUncondClosedForm qX qY qS1 R C := by
  classical
  rw [iMECBRCBernoulli4Uncond_def]
  set T := {v : ℝ | ∃ p : Fin 4 → ℝ, BernMECBRC4UncondFeasible qX qY qS1 R C p ∧
    v = bernMECBR4Obj qX qY p}
  have hbdd : BddAbove T := iMECBRCBernoulli4Uncond_bddAbove hqX0.le hqX1.le
  by_cases hpos : bernMECBRCUncondPosFeasible qX qY qS1 R C
  · obtain ⟨p_pos, hp_pos, hobj_pos⟩ := uncond_pos_witness hqX0 hqX1 hqY0 hqY1 hpos
    by_cases hneg : bernMECBRCUncondNegFeasible qX qY qS1 R C
    · obtain ⟨p_neg, hp_neg, hobj_neg⟩ := uncond_neg_witness hqX0 hqX1 hqY0 hqY1 hneg
      rw [bernMECBRCUncondClosedForm_of_pos_neg hpos hneg]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, p_pos, hp_pos, rfl⟩ ?_
        rintro v ⟨p, hp, rfl⟩
        rcases le_total (p 1) (p 0) with h10 | h01
        · exact (uncond_pos_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h10).2.trans
            (le_max_left _ _)
        · exact (uncond_neg_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h01).2.trans
            (le_max_right _ _)
      · refine max_le ?_ ?_
        · exact le_csSup hbdd ⟨p_pos, hp_pos, hobj_pos.symm⟩
        · exact le_csSup hbdd ⟨p_neg, hp_neg, hobj_neg.symm⟩
    · rw [bernMECBRCUncondClosedForm_of_pos_only hpos hneg]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, p_pos, hp_pos, rfl⟩ ?_
        rintro v ⟨p, hp, rfl⟩
        rcases le_total (p 1) (p 0) with h10 | h01
        · exact (uncond_pos_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h10).2
        · exact (hneg (uncond_neg_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h01).1).elim
      · exact le_csSup hbdd ⟨p_pos, hp_pos, hobj_pos.symm⟩
  · by_cases hneg : bernMECBRCUncondNegFeasible qX qY qS1 R C
    · obtain ⟨p_neg, hp_neg, hobj_neg⟩ := uncond_neg_witness hqX0 hqX1 hqY0 hqY1 hneg
      rw [bernMECBRCUncondClosedForm_of_neg_only hpos hneg]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, p_neg, hp_neg, rfl⟩ ?_
        rintro v ⟨p, hp, rfl⟩
        rcases le_total (p 1) (p 0) with h10 | h01
        · exact (hpos (uncond_pos_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h10).1).elim
        · exact (uncond_neg_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h01).2
      · exact le_csSup hbdd ⟨p_neg, hp_neg, hobj_neg.symm⟩
    · rw [bernMECBRCUncondClosedForm_of_not_feas hpos hneg]
      have hemp : T = ∅ := by
        ext v
        simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro p hp _
        rcases le_total (p 1) (p 0) with h10 | h01
        · exact hpos (uncond_pos_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h10).1
        · exact hneg (uncond_neg_branch_upper hqX0 hqX1 hqY0 hqY1 hqS0 hqS1 hp h01).1
      rw [hemp, Real.sSup_empty]

/-- Exact closed-form evaluation of Definition 2 / Theorem 3's unconditioned Bernoulli
classification problem `iMECBRC` ($H(S \mid Y) \le C$) across all parameter regimes
$0 < q_X < 1$, $0 \le q_Y, q_{S_1} \le 1$, and $R, C \in \mathbb{R}$. -/
theorem iMECBRC_bernPMF_eq_exactClosedForm
    (qX qY qS1 : unitInterval) (hqX0 : 0 < (qX : ℝ)) (hqX1 : (qX : ℝ) < 1) (R C : ℝ) :
    iMECBRC (bernPMF qX) (bernPMF qY)
        (binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2) R C =
      bernMECBRCUncondClosedForm (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C :=
  (iMECBRC_bernPMF_eq_iMECBRCBernoulli4Uncond qX qY qS1 hqX0 hqX1 R C).trans
    (iMECBRCBernoulli4Uncond_eq_closedForm hqX0 hqX1 qY.2.1 qY.2.2 qS1.2.1 qS1.2.2 R C)

end ExactUncondClosedForm

end Papers.arxiv_2605_09833
