module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, "Topological Content
   Delivery with Feedback and Random Receiver Cache", arXiv:2104.13556 (v1),
   https://arxiv.org/abs/2104.13556, DOI: https://doi.org/10.1109/JSAIT.2021.3126209. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13556.ChannelModel

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Base-2 Conditional Entropy Calculus, Fano's Inequality, and Block-Code Identities

Formalizes the information-theoretic chain rules, conditioning-reduces-entropy inequalities,
Fano's inequality, product-distribution decompositions, exact message/cache-splitting identities,
and delayed-CSIT causal block-code entropy identities underlying Sections II and IV of Alireza
Vahid, *Topological Content Delivery with Feedback and Random Receiver Cache*
(`arXiv:2104.13556v1`):
- Base-$2$ conditional Shannon entropy chain rule, subadditivity, data-processing inequality,
  $n$-letter trajectory chain rule, and independent product factorization on `PMF`.
- Fano's inequality `rvCondEntropy2_le_one_add_mul_log2_card` backed by
  `PaperLib.InformationTheory.Entropy.Conditional`, and its specialization to
  `DelayedCSITBlockCode`.
- Exact message and Bernoulli erasure cache-splitting entropy identities for `codeJointPMF`.
- Deterministic received trajectory vanishing, side-information removal bound, and slot-$t$
  independent product decomposition of `codeJointPMF`.

## Main declarations

- `Papers.arxiv_2104_13556.rvCondEntropy2_prod_left`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_le_rvEntropy2`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_prod_right_le`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_le_comp_right`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_pi_fin`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_of_prod_equiv`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_snd_given_fst_of_prod_equiv`.
- `Papers.arxiv_2104_13556.rvCondEntropy2_le_one_add_mul_log2_card`,
  `Papers.arxiv_2104_13556.DelayedCSITBlockCode.rvCondEntropy2_msg_given_rx_le_one_add_error_mul`.
- `Papers.arxiv_2104_13556.codeJointPMF_apply`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_msg_given_other_masks_channel`,
  `Papers.arxiv_2104_13556.rvEntropy2_msg`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_otherMsg_given_cache_mask_channel`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_cacheSideInfo_given_mask`,
  `Papers.arxiv_2104_13556.rvCondEntropy2_msg_given_cache_other_mask_channel`.
- `Papers.arxiv_2104_13556.DelayedCSITBlockCode.rvCondEntropy2_rxTrajectory_given_all_eq_zero`,
  `Papers.arxiv_2104_13556.DelayedCSITBlockCode.rvCondEntropy2_rxTrajectory_le_msgLen`,
  `Papers.arxiv_2104_13556.DelayedCSITBlockCode.removing_side_info_bound`,
  `Papers.arxiv_2104_13556.CodeSampleExcept`,
  `Papers.arxiv_2104_13556.splitSlotEquiv`,
  `Papers.arxiv_2104_13556.codeJointPMFExcept`,
  `Papers.arxiv_2104_13556.codeJointPMF_splitSlotEquiv`.

## Source correspondence

In `main.tex`:
- `` (line 187): `rvCondEntropy2_cacheSideInfo_given_mask`,
  `rvCondEntropy2_msg_given_cache_other_mask_channel`.
- Step (a) of Eq. (25) (line 408) and Fano's inequality (Eq. (31), line 462):
  `rvCondEntropy2_msg_given_other_masks_channel`,
  `rvCondEntropy2_otherMsg_given_cache_mask_channel`,
  `DelayedCSITBlockCode.rvCondEntropy2_msg_given_rx_le_one_add_error_mul`.
- Eq. (30) / `` (line 457) and Eq. (32) / ``
  (lines 465–473):
  `DelayedCSITBlockCode.rvCondEntropy2_rxTrajectory_given_all_eq_zero`,
  `DelayedCSITBlockCode.rvCondEntropy2_rxTrajectory_le_msgLen`,
  `DelayedCSITBlockCode.removing_side_info_bound`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2104_13556

/-! ### Base-2 conditional entropy chain rule, monotonicity, and product factorization -/

section Base2CondEntropyCalculus

variable {Ω Ω₀ Ω₁ X Y Z X' Y' : Type*}

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma pmf_sum_toReal_eq_one [Fintype X] (q : PMF X) :
    ∑ x : X, (q x).toReal = 1 := by
  have h := PMF.tsum_coe q
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun x _ ↦ q.apply_ne_top x, h, ENNReal.toReal_one]

private lemma rvEntropy2_comp_injective [Fintype X] [Fintype X'] (p : PMF Ω) (U : Ω → X)
    {f : X → X'} (hf : Function.Injective f) :
    rvEntropy2 p (fun ω ↦ f (U ω)) = rvEntropy2 p U := by
  rw [rvEntropy2_def, rvEntropy2_def,
    show (fun ω ↦ f (U ω)) = f ∘ U from rfl, ← PMF.map_comp,
    pmfEntropy2_map_of_injective _ hf]

private lemma rvCondEntropy2_comp_injective_left [Fintype X] [Fintype X'] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) {f : X → X'} (hf : Function.Injective f) :
    rvCondEntropy2 p (fun ω ↦ f (U ω)) V = rvCondEntropy2 p U V := by
  have hprod : Function.Injective (fun xy : X × Y ↦ (f xy.1, xy.2)) :=
    fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ Prod.ext (hf (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  rw [rvCondEntropy2_def, rvCondEntropy2_def,
    ← rvEntropy2_comp_injective p (fun ω ↦ (U ω, V ω)) hprod]

private lemma rvCondEntropy2_comp_injective_right [Fintype X] [Fintype Y] [Fintype Y']
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) {f : Y → Y'} (hf : Function.Injective f) :
    rvCondEntropy2 p U (fun ω ↦ f (V ω)) = rvCondEntropy2 p U V := by
  have hprod : Function.Injective (fun xy : X × Y ↦ (xy.1, f xy.2)) :=
    fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ Prod.ext (Prod.ext_iff.1 h).1 (hf (Prod.ext_iff.1 h).2)
  rw [rvCondEntropy2_def, rvCondEntropy2_def,
    ← rvEntropy2_comp_injective p (fun ω ↦ (U ω, V ω)) hprod,
    ← rvEntropy2_comp_injective p V hf]

/-- Invariance of `rvEntropy2` under post-composition with an equivalence. -/
theorem rvEntropy2_comp_equiv [Fintype X] [Fintype X'] (p : PMF Ω) (U : Ω → X) (e : X ≃ X') :
    rvEntropy2 p (fun ω ↦ e (U ω)) = rvEntropy2 p U :=
  rvEntropy2_comp_injective p U e.injective

/-- Invariance of `rvCondEntropy2` under an equivalence on the first variable. -/
theorem rvCondEntropy2_comp_equiv_left [Fintype X] [Fintype X'] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (e : X ≃ X') :
    rvCondEntropy2 p (fun ω ↦ e (U ω)) V = rvCondEntropy2 p U V :=
  rvCondEntropy2_comp_injective_left p U V e.injective

/-- Invariance of `rvCondEntropy2` under an equivalence on the conditioning variable. -/
theorem rvCondEntropy2_comp_equiv_right [Fintype X] [Fintype Y] [Fintype Y']
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (e : Y ≃ Y') :
    rvCondEntropy2 p U (fun ω ↦ e (V ω)) = rvCondEntropy2 p U V :=
  rvCondEntropy2_comp_injective_right p U V e.injective

/-- Conditional chain rule for base-$2$ Shannon entropy:
$H_2(U, V \mid W) = H_2(V \mid W) + H_2(U \mid V, W)$. -/
theorem rvCondEntropy2_prod_left [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    rvCondEntropy2 p (fun ω ↦ (U ω, V ω)) W =
      rvCondEntropy2 p V W + rvCondEntropy2 p U (fun ω ↦ (V ω, W ω)) := by
  have hassoc : rvEntropy2 p (fun ω ↦ ((U ω, V ω), W ω)) =
      rvEntropy2 p (fun ω ↦ (U ω, (V ω, W ω))) :=
    (rvEntropy2_comp_equiv p (fun ω ↦ ((U ω, V ω), W ω)) (Equiv.prodAssoc X Y Z)).symm
  rw [rvCondEntropy2_def, rvCondEntropy2_def, rvCondEntropy2_def, hassoc]
  ring

/-- Monotonicity of conditional entropy in the first argument:
$H_2(V \mid W) \le H_2(U, V \mid W)$. -/
theorem rvCondEntropy2_le_prod_left_snd [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    rvCondEntropy2 p V W ≤ rvCondEntropy2 p (fun ω ↦ (U ω, V ω)) W := by
  rw [rvCondEntropy2_prod_left]
  linarith [rvCondEntropy2_nonneg p U (fun ω ↦ (V ω, W ω))]

/-- Monotonicity of conditional entropy in the first argument:
$H_2(U \mid W) \le H_2(U, V \mid W)$. -/
theorem rvCondEntropy2_le_prod_left_fst [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    rvCondEntropy2 p U W ≤ rvCondEntropy2 p (fun ω ↦ (U ω, V ω)) W := by
  rw [← rvCondEntropy2_comp_equiv_left p (fun ω ↦ (U ω, V ω)) W (Equiv.prodComm X Y)]
  exact rvCondEntropy2_le_prod_left_snd p V U W

/-- A deterministic function of the conditioning variable has zero conditional entropy:
$H_2(g \circ V \mid V) = 0$. -/
theorem rvCondEntropy2_comp_self [Fintype X] [Fintype Y]
    (p : PMF Ω) (V : Ω → Y) (g : Y → X) :
    rvCondEntropy2 p (fun ω ↦ g (V ω)) V = 0 := by
  have hinj : Function.Injective (fun y : Y ↦ (g y, y)) := fun y₁ y₂ h ↦ (Prod.ext_iff.1 h).2
  have hmap : p.map (fun ω ↦ (g (V ω), V ω)) = (p.map V).map (fun y ↦ (g y, y)) := by
    rw [PMF.map_comp]; rfl
  rw [rvCondEntropy2_def, rvEntropy2_def, rvEntropy2_def, hmap,
    pmfEntropy2_map_of_injective _ hinj, sub_self]

/-- Any random variable $U$ that is a deterministic function of $V$ satisfies
$H_2(U \mid V) = 0$. -/
theorem rvCondEntropy2_eq_zero_of_factor [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (g : Y → X) (hUV : ∀ ω, U ω = g (V ω)) :
    rvCondEntropy2 p U V = 0 := by
  have hfun : U = fun ω ↦ g (V ω) := funext hUV
  rw [hfun, rvCondEntropy2_comp_self]

/-- Any random variable $U$ that agrees with a deterministic function of $V$ on the support of `p`
satisfies $H_2(U \mid V) = 0$. -/
theorem rvCondEntropy2_eq_zero_of_factor_support [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (g : Y → X)
    (hUV : ∀ ω ∈ p.support, U ω = g (V ω)) :
    rvCondEntropy2 p U V = 0 := by
  have hmap : p.map (fun ω ↦ (U ω, V ω)) = p.map (fun ω ↦ (g (V ω), V ω)) := by
    ext z
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : ω ∈ p.support
    · rw [hUV ω hω]
    · have hp0 : p ω = 0 := by simpa [PMF.mem_support_iff] using hω
      simp [hp0]
  rw [rvCondEntropy2_def, rvEntropy2_def, hmap, ← rvEntropy2_def, ← rvCondEntropy2_def,
    rvCondEntropy2_comp_self]

/-! #### Bridge to measure-theoretic conditional entropy -/

private lemma rvEntropy2_eq_shannonEntropyRVReal_div_log_two
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF Ω) {U : Ω → X} (hU : Measurable U) :
    rvEntropy2 p U = shannonEntropyRVReal U p.toMeasure / Real.log 2 := by
  rw [rvEntropy2_def, pmfEntropy2_eq_div_log_two, shannonEntropyRVReal_def,
    PMF.toMeasure_map (f := U) p hU, shannonEntropyReal_toMeasure]

private lemma rvCondEntropy2_eq_condEntropyRVReal_div_log_two
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF Ω) {U : Ω → X} {V : Ω → Y} (hU : Measurable U) (hV : Measurable V) :
    rvCondEntropy2 p U V = condEntropyRVReal U V p.toMeasure / Real.log 2 := by
  have hprod := shannonEntropyRVReal_prod_eq_right (P := p.toMeasure)
    hU.aemeasurable hV.aemeasurable
  rw [rvCondEntropy2_def,
    rvEntropy2_eq_shannonEntropyRVReal_div_log_two p (hU.prodMk hV),
    rvEntropy2_eq_shannonEntropyRVReal_div_log_two p hV,
    hprod, add_div, add_sub_cancel_left]

/-- Conditioning reduces base-$2$ Shannon entropy: $H_2(U \mid V) \le H_2(U)$. -/
theorem rvCondEntropy2_le_rvEntropy2 [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    rvCondEntropy2 p U V ≤ rvEntropy2 p U := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  rw [rvCondEntropy2_eq_condEntropyRVReal_div_log_two p Measurable.of_discrete
      Measurable.of_discrete,
    rvEntropy2_eq_shannonEntropyRVReal_div_log_two p Measurable.of_discrete]
  exact div_le_div_of_nonneg_right
    (condEntropyRVReal_le_shannonEntropyRVReal (P := p.toMeasure)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
    log_two_pos.le

/-- Adding an observation to the conditioning variable cannot increase base-$2$ conditional
entropy: $H_2(U \mid V, W) \le H_2(U \mid W)$. -/
theorem rvCondEntropy2_prod_right_le [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    rvCondEntropy2 p U (fun ω ↦ (V ω, W ω)) ≤ rvCondEntropy2 p U W := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Z := ⟨fun _ ↦ trivial⟩
  rw [rvCondEntropy2_eq_condEntropyRVReal_div_log_two p Measurable.of_discrete
      (Measurable.of_discrete.prodMk Measurable.of_discrete),
    rvCondEntropy2_eq_condEntropyRVReal_div_log_two p Measurable.of_discrete
      Measurable.of_discrete]
  exact div_le_div_of_nonneg_right
    (condEntropyRVReal_prod_right_le (P := p.toMeasure)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable)
    log_two_pos.le

/-- Conditional data-processing inequality: $H_2(U \mid V) \le H_2(U \mid h \circ V)$. -/
theorem rvCondEntropy2_le_comp_right [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (h : Y → Z) :
    rvCondEntropy2 p U V ≤ rvCondEntropy2 p U (fun ω ↦ h (V ω)) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Z := ⟨fun _ ↦ trivial⟩
  rw [rvCondEntropy2_eq_condEntropyRVReal_div_log_two p Measurable.of_discrete
      Measurable.of_discrete,
    rvCondEntropy2_eq_condEntropyRVReal_div_log_two p Measurable.of_discrete
      Measurable.of_discrete]
  exact div_le_div_of_nonneg_right
    (condEntropyRVReal_le_comp_right (P := p.toMeasure)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (h := h) Measurable.of_discrete)
    log_two_pos.le

/-- **$n$-step conditional chain rule** for a trajectory of finite random variables conditioned on
$W$: $H_2(U_0, \dots, U_{n-1} \mid W) = \sum_{t=0}^{n-1} H_2(U_t \mid U^{t-1}, W)$. -/
theorem rvCondEntropy2_pi_fin {n : ℕ} {α : Fin n → Type*} [∀ t, Fintype (α t)] [Fintype Z]
    (p : PMF Ω) (U : ∀ t : Fin n, Ω → α t) (W : Ω → Z) :
    rvCondEntropy2 p (fun ω (t : Fin n) ↦ U t ω) W =
      ∑ t : Fin n,
        rvCondEntropy2 p (U t)
          (fun ω ↦ (fun s : Fin t.val ↦ U ⟨s.val, s.isLt.trans t.isLt⟩ ω, W ω)) := by
  induction n with
  | zero =>
    have h0 : rvCondEntropy2 p (fun ω (t : Fin 0) ↦ U t ω) W = 0 :=
      rvCondEntropy2_eq_zero_of_factor p _ W (fun _ t ↦ Fin.elim0 t)
        (fun _ ↦ Subsingleton.elim _ _)
    simp [h0]
  | succ m ih =>
    let e : (∀ t : Fin (m + 1), α t) ≃ α (Fin.last m) × (∀ s : Fin m, α s.castSucc) :=
      (Fin.snocEquiv α).symm
    have he : rvCondEntropy2 p (fun ω (t : Fin (m + 1)) ↦ U t ω) W =
        rvCondEntropy2 p (fun ω ↦ (U (Fin.last m) ω, fun s : Fin m ↦ U s.castSucc ω)) W := by
      rw [← rvCondEntropy2_comp_equiv_left p (fun ω (t : Fin (m + 1)) ↦ U t ω) W e]
      rfl
    rw [he, rvCondEntropy2_prod_left, ih (fun s ↦ U s.castSucc), Fin.sum_univ_castSucc]
    rfl

/-- **$n$-step conditional subadditivity**:
$H_2(U_0, \dots, U_{n-1} \mid W) \le \sum_{t=0}^{n-1} H_2(U_t \mid W)$. -/
theorem rvCondEntropy2_pi_fin_le_sum {n : ℕ} {α : Fin n → Type*} [∀ t, Fintype (α t)] [Fintype Z]
    (p : PMF Ω) (U : ∀ t : Fin n, Ω → α t) (W : Ω → Z) :
    rvCondEntropy2 p (fun ω (t : Fin n) ↦ U t ω) W ≤
      ∑ t : Fin n, rvCondEntropy2 p (U t) W := by
  rw [rvCondEntropy2_pi_fin]
  exact Finset.sum_le_sum fun t _ ↦ rvCondEntropy2_prod_right_le p (U t) _ W

private lemma negMulLog_mul' (u v : ℝ) :
    Real.negMulLog (u * v) = v * Real.negMulLog u + u * Real.negMulLog v := by
  by_cases hu : u = 0
  · simp [hu]
  · by_cases hv : v = 0
    · simp [hv]
    · simp only [Real.negMulLog, Real.log_mul hu hv]
      ring

/-- If $p$ factors through an equivalence $e : \Omega_0 \times \Omega_1 \simeq \Omega$ as the
independent product of $q_0 : \mathrm{PMF}\,\Omega_0$ and $q_1 : \mathrm{PMF}\,\Omega_1$, then for
any $A : \Omega_0 \times \Omega_1 \to X$,
$H_{2, p}(A(e^{-1}\omega), (e^{-1}\omega).2) = H_2(q_1) + \sum_{y \in \Omega_1} q_1(y)
H_{2, q_0}(A(\cdot, y))$. -/
theorem rvEntropy2_of_prod_equiv [Finite Ω₀] [Fintype Ω₁] [Fintype X]
    (p : PMF Ω) (q₀ : PMF Ω₀) (q₁ : PMF Ω₁) (e : Ω₀ × Ω₁ ≃ Ω)
    (hprod : ∀ x y, p (e (x, y)) = q₀ x * q₁ y) (A : Ω₀ × Ω₁ → X) :
    rvEntropy2 p (fun ω ↦ (A (e.symm ω), (e.symm ω).2)) =
      pmfEntropy2 q₁ +
        ∑ y : Ω₁, (q₁ y).toReal * rvEntropy2 q₀ (fun x ↦ A (x, y)) := by
  classical
  cases nonempty_fintype Ω₀
  let _ : Fintype Ω := Fintype.ofEquiv (Ω₀ × Ω₁) e
  let f : Ω → X × Ω₁ := fun ω ↦ (A (e.symm ω), (e.symm ω).2)
  have hmap : ∀ (a : X) (y : Ω₁),
      (p.map f (a, y)).toReal =
        (q₀.map (fun x ↦ A (x, y)) a).toReal * (q₁ y).toReal := fun a y ↦ by
    have h1 : p.map f (a, y) = q₀.map (fun x ↦ A (x, y)) a * q₁ y := by
      rw [PMF.map_apply, tsum_fintype, ← e.sum_comp, Fintype.sum_prod_type]
      simp only [f, Equiv.symm_apply_apply]
      conv_rhs => rw [PMF.map_apply, tsum_fintype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · by_cases ha : a = A (x, y)
        · simp [ha, hprod]
        · simp [ha]
      · intro y' _ hy'
        have hne : (a, y) ≠ (A (x, y'), y') := fun h ↦ hy' (Prod.ext_iff.1 h).2.symm
        simp [hne]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    rw [h1, ENNReal.toReal_mul]
  have hsum_q0 : ∀ y : Ω₁,
      (∑ a : X, (q₀.map (fun x ↦ A (x, y)) a).toReal) = 1 := fun y ↦
    pmf_sum_toReal_eq_one (q₀.map fun x ↦ A (x, y))
  have hinner : ∀ y : Ω₁,
      (∑ a : X, Real.negMulLog ((p.map f (a, y)).toReal)) =
        (q₁ y).toReal * pmfShannonEntropyReal (q₀.map fun x ↦ A (x, y)) +
          Real.negMulLog (q₁ y).toReal := fun y ↦ by
    simp_rw [hmap, negMulLog_mul']
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_q0 y, one_mul,
      pmfShannonEntropyReal_def]
  change rvEntropy2 p f = _
  rw [rvEntropy2_def, pmfEntropy2_eq_div_log_two, pmfShannonEntropyReal_def,
    Fintype.sum_prod_type_right]
  simp_rw [hinner, Finset.sum_add_distrib]
  simp only [add_div, pmfEntropy2_eq_div_log_two, pmfShannonEntropyReal_def,
    rvEntropy2_def, Finset.sum_div, mul_div_assoc]
  ring

/-- Conditional entropy decomposition under an independent product factorization
$p(e(x, y)) = q_0(x) q_1(y)$:
$H_{2, p}(F(e^{-1}\omega) \mid Z((e^{-1}\omega).1), (e^{-1}\omega).2) =
\sum_{y \in \Omega_1} q_1(y) H_{2, q_0}(F(\cdot, y) \mid Z)$. -/
theorem rvCondEntropy2_of_prod_equiv [Finite Ω₀] [Fintype Ω₁] [Fintype X] [Fintype Y]
    (p : PMF Ω) (q₀ : PMF Ω₀) (q₁ : PMF Ω₁) (e : Ω₀ × Ω₁ ≃ Ω)
    (hprod : ∀ x y, p (e (x, y)) = q₀ x * q₁ y) (F : Ω₀ × Ω₁ → X) (Z : Ω₀ → Y) :
    rvCondEntropy2 p (fun ω ↦ F (e.symm ω))
        (fun ω ↦ (Z (e.symm ω).1, (e.symm ω).2)) =
      ∑ y : Ω₁, (q₁ y).toReal * rvCondEntropy2 q₀ (fun x ↦ F (x, y)) Z := by
  have h1 := rvEntropy2_of_prod_equiv p q₀ q₁ e hprod (fun xy ↦ (F xy, Z xy.1))
  have h2 := rvEntropy2_of_prod_equiv p q₀ q₁ e hprod (fun xy ↦ Z xy.1)
  have hassoc : rvEntropy2 p (fun ω ↦ (F (e.symm ω), (Z (e.symm ω).1, (e.symm ω).2))) =
      rvEntropy2 p (fun ω ↦ ((F (e.symm ω), Z (e.symm ω).1), (e.symm ω).2)) :=
    rvEntropy2_comp_equiv p (fun ω ↦ ((F (e.symm ω), Z (e.symm ω).1), (e.symm ω).2))
      (Equiv.prodAssoc X Y Ω₁)
  rw [rvCondEntropy2_def, hassoc, h1, h2]
  simp_rw [rvCondEntropy2_def, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Under an independent product factorization $p(e(x, y)) = q_0(x) q_1(y)$, the conditional
entropy of the second factor $(e^{-1}\omega).2$ given the first factor $(e^{-1}\omega).1$ equals
$H_2(q_1)$. -/
theorem rvCondEntropy2_snd_given_fst_of_prod_equiv [Fintype Ω₀] [Fintype Ω₁]
    (p : PMF Ω) (q₀ : PMF Ω₀) (q₁ : PMF Ω₁) (e : Ω₀ × Ω₁ ≃ Ω)
    (hprod : ∀ x y, p (e (x, y)) = q₀ x * q₁ y) :
    rvCondEntropy2 p (fun ω ↦ (e.symm ω).2) (fun ω ↦ (e.symm ω).1) =
      pmfEntropy2 q₁ := by
  classical
  let _ : Fintype Ω := Fintype.ofEquiv (Ω₀ × Ω₁) e
  have h1 := rvEntropy2_of_prod_equiv p q₀ q₁ e hprod Prod.fst
  have hid0 : rvEntropy2 q₀ (fun x : Ω₀ ↦ x) = pmfEntropy2 q₀ := by
    rw [rvEntropy2_def, show (fun x : Ω₀ ↦ x) = id from rfl, PMF.map_id]
  have hsum_q1 : (∑ y : Ω₁, (q₁ y).toReal) = 1 := pmf_sum_toReal_eq_one q₁
  simp only [hid0, ← Finset.sum_mul, hsum_q1, one_mul] at h1
  have hswap : rvEntropy2 p (fun ω ↦ ((e.symm ω).2, (e.symm ω).1)) =
      rvEntropy2 p (fun ω ↦ ((e.symm ω).1, (e.symm ω).2)) :=
    rvEntropy2_comp_equiv p (fun ω ↦ ((e.symm ω).1, (e.symm ω).2)) (Equiv.prodComm Ω₀ Ω₁)
  have hmarg0 : p.map (fun ω ↦ (e.symm ω).1) = q₀ := by
    ext x
    rw [PMF.map_apply, tsum_fintype, ← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, hprod, ← Finset.mul_sum]
      have h := PMF.tsum_coe q₁
      rw [tsum_fintype] at h
      rw [h, mul_one]
    · intro x' _ hx'
      exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx']
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  have heq0 : rvEntropy2 p (fun ω ↦ (e.symm ω).1) = pmfEntropy2 q₀ := by
    rw [rvEntropy2_def, hmarg0]
  rw [rvCondEntropy2_def, hswap, h1, heq0, add_sub_cancel_right]

private lemma rvEntropy2_prod_indep [Finite Ω₀] [Finite Ω₁] [Fintype X] [Fintype Y]
    (p : PMF Ω) (q₀ : PMF Ω₀) (q₁ : PMF Ω₁) (e : Ω₀ × Ω₁ ≃ Ω)
    (hprod : ∀ x y, p (e (x, y)) = q₀ x * q₁ y) (U₀ : Ω₀ → X) (U₁ : Ω₁ → Y) :
    rvEntropy2 p (fun ω ↦ (U₀ (e.symm ω).1, U₁ (e.symm ω).2)) =
      rvEntropy2 q₀ U₀ + rvEntropy2 q₁ U₁ := by
  classical
  cases nonempty_fintype Ω₀
  cases nonempty_fintype Ω₁
  let _ : Fintype Ω := Fintype.ofEquiv (Ω₀ × Ω₁) e
  let q : PMF (X × Y) := p.map fun ω ↦ (U₀ (e.symm ω).1, U₁ (e.symm ω).2)
  have hq : ∀ (a : X) (b : Y), q (a, b) = q₀.map U₀ a * q₁.map U₁ b := fun a b ↦ by
    dsimp [q]
    rw [PMF.map_apply, tsum_fintype, ← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, hprod]
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases ha : a = U₀ x <;> by_cases hb : b = U₁ y <;> simp [ha, hb]
  have h1 := rvEntropy2_of_prod_equiv q (q₀.map U₀) (q₁.map U₁) (Equiv.refl (X × Y)) hq Prod.fst
  have hidq : rvEntropy2 q (fun xy : X × Y ↦ (xy.1, xy.2)) =
      rvEntropy2 p (fun ω ↦ (U₀ (e.symm ω).1, U₁ (e.symm ω).2)) := by
    rw [rvEntropy2_def, rvEntropy2_def, show (fun xy : X × Y ↦ (xy.1, xy.2)) = id from rfl,
      PMF.map_id]
  have hid0 : rvEntropy2 (q₀.map U₀) (fun a : X ↦ a) = rvEntropy2 q₀ U₀ := by
    rw [rvEntropy2_def, rvEntropy2_def, show (fun a : X ↦ a) = id from rfl, PMF.map_id]
  have hsum1 : ∑ b : Y, (q₁.map U₁ b).toReal = 1 := pmf_sum_toReal_eq_one (q₁.map U₁)
  change rvEntropy2 q (fun xy : X × Y ↦ (xy.1, xy.2)) =
    pmfEntropy2 (q₁.map U₁) +
      ∑ b : Y, (q₁.map U₁ b).toReal * rvEntropy2 (q₀.map U₀) (fun a : X ↦ a) at h1
  rw [hidq, hid0, ← Finset.sum_mul, hsum1, one_mul, ← rvEntropy2_def, add_comm] at h1
  exact h1

private lemma rvCondEntropy2_prod_indep [Finite Ω₀] [Finite Ω₁]
    [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    (p : PMF Ω) (q₀ : PMF Ω₀) (q₁ : PMF Ω₁) (e : Ω₀ × Ω₁ ≃ Ω)
    (hprod : ∀ x y, p (e (x, y)) = q₀ x * q₁ y)
    (U₀ : Ω₀ → X) (U₁ : Ω₁ → X') (V₀ : Ω₀ → Y) (V₁ : Ω₁ → Y') :
    rvCondEntropy2 p (fun ω ↦ (U₀ (e.symm ω).1, U₁ (e.symm ω).2))
      (fun ω ↦ (V₀ (e.symm ω).1, V₁ (e.symm ω).2)) =
      rvCondEntropy2 q₀ U₀ V₀ + rvCondEntropy2 q₁ U₁ V₁ := by
  let sw : (X × X') × (Y × Y') ≃ (X × Y) × (X' × Y') :=
    { toFun := fun ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ ↦ ((x, y), (x', y'))
      invFun := fun ⟨⟨x, y⟩, ⟨x', y'⟩⟩ ↦ ((x, x'), (y, y'))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hjoint : rvEntropy2 p
      (fun ω ↦ ((U₀ (e.symm ω).1, U₁ (e.symm ω).2), (V₀ (e.symm ω).1, V₁ (e.symm ω).2))) =
      rvEntropy2 q₀ (fun x ↦ (U₀ x, V₀ x)) + rvEntropy2 q₁ (fun y ↦ (U₁ y, V₁ y)) := by
    rw [← rvEntropy2_comp_equiv p _ sw]
    exact rvEntropy2_prod_indep p q₀ q₁ e hprod (fun x ↦ (U₀ x, V₀ x)) (fun y ↦ (U₁ y, V₁ y))
  have hcond := rvEntropy2_prod_indep p q₀ q₁ e hprod V₀ V₁
  rw [rvCondEntropy2_def, rvCondEntropy2_def, rvCondEntropy2_def, hjoint, hcond]
  ring

private lemma rvCondEntropy2_snd_indep [Finite Ω₀] [Finite Ω₁] [Fintype X'] [Fintype Y]
    [Fintype Y']
    (p : PMF Ω) (q₀ : PMF Ω₀) (q₁ : PMF Ω₁) (e : Ω₀ × Ω₁ ≃ Ω)
    (hprod : ∀ x y, p (e (x, y)) = q₀ x * q₁ y)
    (U₁ : Ω₁ → X') (V₀ : Ω₀ → Y) (V₁ : Ω₁ → Y') :
    rvCondEntropy2 p (fun ω ↦ U₁ (e.symm ω).2)
      (fun ω ↦ (V₁ (e.symm ω).2, V₀ (e.symm ω).1)) =
      rvCondEntropy2 q₁ U₁ V₁ := by
  have h := rvCondEntropy2_prod_indep p q₀ q₁ e hprod (fun _ : Ω₀ ↦ ()) U₁ V₀ V₁
  have h0 : rvCondEntropy2 q₀ (fun _ : Ω₀ ↦ ()) V₀ = 0 :=
    rvCondEntropy2_eq_zero_of_factor q₀ _ V₀ (fun _ ↦ ()) (fun _ ↦ rfl)
  rw [h0, zero_add] at h
  rw [← h]
  have hL : rvCondEntropy2 p (fun ω ↦ U₁ (e.symm ω).2)
      (fun ω ↦ (V₁ (e.symm ω).2, V₀ (e.symm ω).1)) =
      rvCondEntropy2 p (fun ω ↦ ((), U₁ (e.symm ω).2))
        (fun ω ↦ (V₁ (e.symm ω).2, V₀ (e.symm ω).1)) :=
    (rvCondEntropy2_comp_equiv_left p (fun ω ↦ U₁ (e.symm ω).2) _ (Equiv.punitProd X').symm).symm
  rw [hL]
  exact rvCondEntropy2_comp_equiv_right p (fun ω ↦ ((), U₁ (e.symm ω).2))
    (fun ω ↦ (V₀ (e.symm ω).1, V₁ (e.symm ω).2)) (Equiv.prodComm Y Y')

private lemma rvCondEntropy2_pi_const {k : ℕ} {A : Type*} [Finite A] [Fintype X] [Fintype Y]
    (p : PMF A) (U : A → X) (V : A → Y) :
    rvCondEntropy2 (PMF.pi fun _ : Fin k ↦ p)
      (fun f ↦ fun ℓ : Fin k ↦ U (f ℓ))
      (fun f ↦ fun ℓ : Fin k ↦ V (f ℓ)) =
      (k : ℝ) * rvCondEntropy2 p U V := by
  induction k with
  | zero =>
    have h0 : rvCondEntropy2 (PMF.pi fun _ : Fin 0 ↦ p)
        (fun f ↦ fun ℓ : Fin 0 ↦ U (f ℓ))
        (fun f ↦ fun ℓ : Fin 0 ↦ V (f ℓ)) = 0 :=
      rvCondEntropy2_eq_zero_of_factor _ _ _ (fun _ ℓ ↦ Fin.elim0 ℓ)
        (fun _ ↦ Subsingleton.elim _ _)
    simp [h0]
  | succ k ih =>
    let e : (Fin k → A) × A ≃ (Fin (k + 1) → A) :=
      (Equiv.prodComm (Fin k → A) A).trans (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ A))
    have hprod : ∀ (x : Fin k → A) (y : A),
        (PMF.pi fun _ : Fin (k + 1) ↦ p) (e (x, y)) =
          (PMF.pi fun _ : Fin k ↦ p) x * p y := fun x y ↦ by
      rw [PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_castSucc]
      simp [e]
    let eX : (Fin (k + 1) → X) ≃ (Fin k → X) × X :=
      (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ X)).symm.trans (Equiv.prodComm X (Fin k → X))
    let eY : (Fin (k + 1) → Y) ≃ (Fin k → Y) × Y :=
      (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Y)).symm.trans (Equiv.prodComm Y (Fin k → Y))
    have h1 := rvCondEntropy2_prod_indep (PMF.pi fun _ : Fin (k + 1) ↦ p)
      (PMF.pi fun _ : Fin k ↦ p) p e hprod
      (fun x ℓ ↦ U (x ℓ)) U (fun x ℓ ↦ V (x ℓ)) V
    have hL : rvCondEntropy2 (PMF.pi fun _ : Fin (k + 1) ↦ p)
        (fun f ℓ ↦ U (f ℓ)) (fun f ℓ ↦ V (f ℓ)) =
        rvCondEntropy2 (PMF.pi fun _ : Fin (k + 1) ↦ p)
          (fun f ↦ (fun ℓ : Fin k ↦ U ((e.symm f).1 ℓ), U (e.symm f).2))
          (fun f ↦ (fun ℓ : Fin k ↦ V ((e.symm f).1 ℓ), V (e.symm f).2)) := by
      rw [← rvCondEntropy2_comp_equiv_left _ _ _ eX,
        ← rvCondEntropy2_comp_equiv_right _ _ _ eY]
      rfl
    rw [hL, h1, ih, Nat.cast_succ]
    ring

end Base2CondEntropyCalculus

/-! ### Fano's inequality for base-2 conditional entropy -/

section FanoInequality

/-- **Fano's inequality** for base-$2$ discrete conditional Shannon entropy on finite types with
$|X| \ge 2$: for any estimator $\hat{g} : Y \to X$,
$H_2(U \mid V) \le 1 + \Pr(\hat{g}(V) \ne U) \log_2 |X|$. -/
theorem rvCondEntropy2_le_one_add_mul_log2_card {Ω X Y : Type*}
    [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X]
    (hcard : 2 ≤ Fintype.card X) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (gHat : Y → X) :
    rvCondEntropy2 p U V ≤
      1 + (∑ ω : Ω with gHat (V ω) ≠ U ω, (p ω).toReal) *
        Real.logb 2 (Fintype.card X) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := p.toMeasure) hcard
    (U := U) (V := V) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    (gHat := gHat) Measurable.of_discrete
  have herr : p.toMeasure.real {ω | gHat (V ω) ≠ U ω} =
      ∑ ω : Ω with gHat (V ω) ≠ U ω, (p ω).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_fintype p {ω | gHat (V ω) ≠ U ω},
      ENNReal.toReal_sum fun ω _ ↦ by
        by_cases hω : gHat (V ω) ≠ U ω <;> simp [hω, p.apply_ne_top]]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : gHat (V ω) ≠ U ω <;> simp [hω]
  have herr_nn : 0 ≤ ∑ ω : Ω with gHat (V ω) ≠ U ω, (p ω).toReal :=
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hcard_real : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hcard
  have hlog_le : Real.log ((Fintype.card X : ℝ) - 1) ≤ Real.log (Fintype.card X : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmul_le : (∑ ω : Ω with gHat (V ω) ≠ U ω, (p ω).toReal) *
      Real.log ((Fintype.card X : ℝ) - 1) ≤
      (∑ ω : Ω with gHat (V ω) ≠ U ω, (p ω).toReal) * Real.log (Fintype.card X : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le herr_nn
  rw [herr] at hfano
  have hbound : condEntropyRVReal U V p.toMeasure ≤
      Real.log 2 + (∑ ω : Ω with gHat (V ω) ≠ U ω, (p ω).toReal) *
        Real.log (Fintype.card X : ℝ) := by linarith
  rw [rvCondEntropy2_eq_condEntropyRVReal_div_log_two p Measurable.of_discrete
      Measurable.of_discrete,
    Real.logb, ← mul_div_assoc]
  have hdiv := div_le_div_of_nonneg_right hbound log_two_pos.le
  rw [add_div, div_self log_two_pos.ne'] at hdiv
  exact hdiv

/-- **Fano's inequality for delayed-CSIT block codes**: for any block code `code`,
$H_2(W_i \mid Y_i^n, W_{\bar{i}|i}, E_{\bar{i}}, G^n) \le 1 + \lambda_{i,n} m_i$. -/
theorem DelayedCSITBlockCode.rvCondEntropy2_msg_given_rx_le_one_add_error_mul
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    {n : ℕ} {m : Fin 2 → ℕ} (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ ω.1 i)
      (fun ω ↦ (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2)) ≤
      1 + code.decodingErrorProb P_G ε hε0 hε1 i * (m i : ℝ) := by
  by_cases hm : m i = 0
  · have hzero : rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ ω.1 i)
        (fun ω ↦ (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2)) = 0 :=
      rvCondEntropy2_eq_zero_of_factor _ _ _ (fun _ _ ↦ 0) fun ω ↦ by
        funext ℓ; exact False.elim (Nat.not_lt_zero ℓ.val (hm ▸ ℓ.isLt))
    rw [hzero, hm, Nat.cast_zero, mul_zero, add_zero]
    norm_num
  · have hm_pos : 1 ≤ m i := Nat.pos_of_ne_zero hm
    have hcard : 2 ≤ Fintype.card (Fin (m i) → ZMod 2) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m i := Nat.pow_le_pow_right (by norm_num) hm_pos
    let gHat : (Fin n → ZMod 2) × (Fin (m (otherUser i)) → Option (ZMod 2)) ×
        (Fin (m i) → ZMod 2) × (Fin n → ChannelState) → (Fin (m i) → ZMod 2) :=
      fun z ↦ code.decode i z.1 z.2.2.2 z.2.1 z.2.2.1
    have hfano := rvCondEntropy2_le_one_add_mul_log2_card hcard
      (codeJointPMF P_G ε hε0 hε1 n m) (fun ω ↦ ω.1 i)
      (fun ω ↦ (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2)) gHat
    have hlog : Real.logb 2 (Fintype.card (Fin (m i) → ZMod 2) : ℝ) = (m i : ℝ) := by
      have hcard_eq : (Fintype.card (Fin (m i) → ZMod 2) : ℝ) = (2 : ℝ) ^ (m i) := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_cast
      rw [hcard_eq, Real.logb, Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']
    have herr : (∑ ω : CodeSample n m with
        gHat (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2) ≠ ω.1 i,
        (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) =
        code.decodingErrorProb P_G ε hε0 hε1 i := by
      rw [DelayedCSITBlockCode.decodingErrorProb_def]
      simp_rw [DelayedCSITBlockCode.decodedMsg_def]
      rfl
    rw [hlog, herr] at hfano
    exact hfano

end FanoInequality

/-! ### Exact message and cache-splitting entropy identities -/

section CodeJointPMFIdentities

private def fin2PairEquiv (α : Fin 2 → Type*) : (α 0 × α 1) ≃ (∀ k : Fin 2, α k) where
  toFun := fun ⟨x0, x1⟩ k ↦ match k with
    | ⟨0, _⟩ => x0
    | ⟨1, _⟩ => x1
  invFun := fun f ↦ (f 0, f 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun f ↦ funext fun k ↦ by fin_cases k <;> rfl

private def pmfProd {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun x ↦ q.map fun y ↦ (x, y)

private lemma pmfProd_apply {α β : Type*} (p : PMF α) (q : PMF β) (a : α) (b : β) :
    pmfProd p q (a, b) = p a * q b := by
  rw [pmfProd, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    rw [PMF.map_apply, tsum_eq_zero_iff.2 fun b' ↦ by simp [ha'.symm], mul_zero]

/-- Evaluation of `codeJointPMF` at a single sample $\omega = (W, E, G^n)$ as the product of
uniform message probabilities, i.i.d. Bernoulli cache mask probabilities, and per-slot channel
state probabilities. -/
theorem codeJointPMF_apply (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) (n : ℕ) (m : Fin 2 → ℕ)
    (ω : CodeSample n m) :
    codeJointPMF P_G ε hε0 hε1 n m ω =
      (∏ i : Fin 2, PMF.uniformFintype (Fin (m i) → ZMod 2) (ω.1 i)) *
      (∏ i : Fin 2, ∏ ℓ : Fin (m i),
        bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i)) (ω.2.1 i ℓ)) *
      (∏ t : Fin n, P_G (ω.2.2 t)) := by
  rcases ω with ⟨W, E, G⟩
  rw [codeJointPMF_def, PMF.bind_apply, tsum_eq_single W]
  · rw [PMF.bind_apply, tsum_eq_single E]
    · rw [PMF.map_apply, tsum_eq_single G]
      · simp [PMF.pi_apply, mul_assoc]
      · intro G' hG'; simp [hG'.symm]
    · intro E' hE'
      rw [PMF.map_apply, tsum_eq_zero_iff.2 fun G' ↦ by simp [hE'.symm], mul_zero]
  · intro W' hW'
    rw [PMF.bind_apply, tsum_eq_zero_iff.2 fun E' ↦ ?_, mul_zero]
    rw [PMF.map_apply, tsum_eq_zero_iff.2 fun G' ↦ by simp [hW'.symm], mul_zero]

/-- Conditional entropy of user $i$'s message $W_i$ given $(W_{\bar{i}}, E_2, E_1, G^n)$ equals
its full length $m_i$ bits. -/
theorem rvCondEntropy2_msg_given_other_masks_channel (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1) (n : ℕ) (m : Fin 2 → ℕ) (i : Fin 2) :
    rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ ω.1 i)
      (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2)) = (m i : ℝ) := by
  let pmfE : ∀ j : Fin 2, PMF (Fin (m j) → ZMod 2) := fun j ↦
    PMF.pi fun _ : Fin (m j) ↦
      bernoulliBitPMF (ε (otherUser j)) (hε0 (otherUser j)) (hε1 (otherUser j))
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · generalize hj : otherUser 0 = j
    rw [otherUser_zero] at hj; subst hj
    let q₀ := pmfProd (PMF.uniformFintype (Fin (m 1) → ZMod 2))
      (pmfProd (pmfE 0) (pmfProd (pmfE 1) (PMF.pi fun _ : Fin n ↦ P_G)))
    let q₁ := PMF.uniformFintype (Fin (m 0) → ZMod 2)
    let e : ((Fin (m 1) → ZMod 2) × (Fin (m 0) → ZMod 2) × (Fin (m 1) → ZMod 2) ×
        (Fin n → ChannelState)) × (Fin (m 0) → ZMod 2) ≃ CodeSample n m :=
      { toFun := fun ⟨⟨w1, e0, e1, G⟩, w0⟩ ↦
          (fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (w0, w1),
           fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (e0, e1), G)
        invFun := fun ω ↦ ((ω.1 1, ω.2.1 0, ω.2.1 1, ω.2.2), ω.1 0)
        left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨W, E, G⟩ ↦
          Prod.ext ((fin2PairEquiv _).right_inv W)
            (Prod.ext ((fin2PairEquiv _).right_inv E) rfl) }
    have hprod : ∀ x y, codeJointPMF P_G ε hε0 hε1 n m (e (x, y)) = q₀ x * q₁ y :=
      fun ⟨w1, e0, e1, G⟩ w0 ↦ by
        rw [codeJointPMF_apply, Fin.prod_univ_two, Fin.prod_univ_two]
        dsimp only [e, q₀, q₁, pmfE, fin2PairEquiv]
        simp only [Equiv.coe_fn_mk, pmfProd_apply, PMF.pi_apply]
        ring
    exact (rvCondEntropy2_snd_given_fst_of_prod_equiv
      (codeJointPMF P_G ε hε0 hε1 n m) q₀ q₁ e hprod).trans
      (pmfEntropy2_uniformFintype_bitVec (m 0))
  · generalize hj : otherUser 1 = j
    rw [otherUser_one] at hj; subst hj
    let q₀ := pmfProd (PMF.uniformFintype (Fin (m 0) → ZMod 2))
      (pmfProd (pmfE 0) (pmfProd (pmfE 1) (PMF.pi fun _ : Fin n ↦ P_G)))
    let q₁ := PMF.uniformFintype (Fin (m 1) → ZMod 2)
    let e : ((Fin (m 0) → ZMod 2) × (Fin (m 0) → ZMod 2) × (Fin (m 1) → ZMod 2) ×
        (Fin n → ChannelState)) × (Fin (m 1) → ZMod 2) ≃ CodeSample n m :=
      { toFun := fun ⟨⟨w0, e0, e1, G⟩, w1⟩ ↦
          (fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (w0, w1),
           fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (e0, e1), G)
        invFun := fun ω ↦ ((ω.1 0, ω.2.1 0, ω.2.1 1, ω.2.2), ω.1 1)
        left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨W, E, G⟩ ↦
          Prod.ext ((fin2PairEquiv _).right_inv W)
            (Prod.ext ((fin2PairEquiv _).right_inv E) rfl) }
    have hprod : ∀ x y, codeJointPMF P_G ε hε0 hε1 n m (e (x, y)) = q₀ x * q₁ y :=
      fun ⟨w0, e0, e1, G⟩ w1 ↦ by
        rw [codeJointPMF_apply, Fin.prod_univ_two, Fin.prod_univ_two]
        dsimp only [e, q₀, q₁, pmfE, fin2PairEquiv]
        simp only [Equiv.coe_fn_mk, pmfProd_apply, PMF.pi_apply]
        ring
    exact (rvCondEntropy2_snd_given_fst_of_prod_equiv
      (codeJointPMF P_G ε hε0 hε1 n m) q₀ q₁ e hprod).trans
      (pmfEntropy2_uniformFintype_bitVec (m 1))

/-- Marginal base-$2$ Shannon entropy of user $i$'s message $W_i$ under `codeJointPMF` equals
$m_i$ bits. -/
theorem rvEntropy2_msg (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1) (n : ℕ) (m : Fin 2 → ℕ) (i : Fin 2) :
    rvEntropy2 (codeJointPMF P_G ε hε0 hε1 n m) (fun ω ↦ ω.1 i) = (m i : ℝ) := by
  have hlo : (m i : ℝ) ≤ rvEntropy2 (codeJointPMF P_G ε hε0 hε1 n m) (fun ω ↦ ω.1 i) := by
    rw [← rvCondEntropy2_msg_given_other_masks_channel P_G ε hε0 hε1 n m i]
    exact rvCondEntropy2_le_rvEntropy2 _ _ _
  have hhi : rvEntropy2 (codeJointPMF P_G ε hε0 hε1 n m) (fun ω ↦ ω.1 i) ≤ (m i : ℝ) := by
    rw [rvEntropy2_def]
    refine (pmfEntropy2_le_logb_card _).trans_eq ?_
    have hcard : (Fintype.card (Fin (m i) → ZMod 2) : ℝ) = (2 : ℝ) ^ (m i) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_cast
    rw [hcard, Real.logb, Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']
  exact le_antisymm hhi hlo

/-- Conditioned on $(W_{i|\bar{i}}, E_i, G^n)$, user $\bar{i}$'s message $W_{\bar{i}}$ retains
its full entropy $m_{\bar{i}}$ bits. -/
theorem rvCondEntropy2_otherMsg_given_cache_mask_channel (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1) (n : ℕ) (m : Fin 2 → ℕ) (i : Fin 2) :
    rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ ω.1 (otherUser i))
      (fun ω ↦ (cacheSideInfo ω i, ω.2.1 (otherUser i), ω.2.2)) = (m (otherUser i) : ℝ) := by
  have hhi : rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ ω.1 (otherUser i))
      (fun ω ↦ (cacheSideInfo ω i, ω.2.1 (otherUser i), ω.2.2)) ≤ (m (otherUser i) : ℝ) :=
    (rvCondEntropy2_le_rvEntropy2 _ _ _).trans
      (rvEntropy2_msg P_G ε hε0 hε1 n m (otherUser i)).le
  have hlo : (m (otherUser i) : ℝ) ≤
      rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ ω.1 (otherUser i))
        (fun ω ↦ (cacheSideInfo ω i, ω.2.1 (otherUser i), ω.2.2)) := by
    have h1 := rvCondEntropy2_msg_given_other_masks_channel P_G ε hε0 hε1 n m (otherUser i)
    rw [otherUser_otherUser] at h1
    rw [← h1]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · generalize hj : otherUser 0 = j
      rw [otherUser_zero] at hj; subst hj
      have hcomp : (fun ω : CodeSample n m ↦
          (cacheOutput (ω.2.1 0) (ω.1 0), ω.2.1 1, ω.2.2)) =
          (fun ω ↦ (cacheSideInfo ω 0, ω.2.1 1, ω.2.2)) := by
        funext ω; rw [cacheSideInfo_def]
      rw [← hcomp]
      exact rvCondEntropy2_le_comp_right (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ ω.1 1) (fun ω ↦ (ω.1 0, ω.2.1 0, ω.2.1 1, ω.2.2))
        (fun ⟨w0, e0, e1, G⟩ ↦ (cacheOutput e0 w0, e1, G))
    · generalize hj : otherUser 1 = j
      rw [otherUser_one] at hj; subst hj
      have hcomp : (fun ω : CodeSample n m ↦
          (cacheOutput (ω.2.1 1) (ω.1 1), ω.2.1 0, ω.2.2)) =
          (fun ω ↦ (cacheSideInfo ω 1, ω.2.1 0, ω.2.2)) := by
        funext ω; rw [cacheSideInfo_def]
      rw [← hcomp]
      exact rvCondEntropy2_le_comp_right (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ ω.1 0) (fun ω ↦ (ω.1 1, ω.2.1 0, ω.2.1 1, ω.2.2))
        (fun ⟨w1, e0, e1, G⟩ ↦ (cacheOutput e1 w1, e0, G))
  exact le_antisymm hhi hlo

private def optToPair : Option (ZMod 2) → ZMod 2 × ZMod 2
  | none => (0, 0)
  | some w => (w, 1)

private lemma optToPair_injective : Function.Injective optToPair := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some w => simp [optToPair] at h
  | some w₁ =>
    cases b with
    | none => simp [optToPair] at h
    | some w₂ =>
      have hw : w₁ = w₂ := by simpa [optToPair] using h
      rw [hw]

private lemma optToPair_cacheBit (e w : ZMod 2) :
    optToPair (if e = 1 then some w else none) = (e * w, e) := by
  fin_cases e <;> fin_cases w <;> decide

private lemma singleBitSideChannelPMF_apply' (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (z : ZMod 2 × ZMod 2) :
    singleBitSideChannelPMF ε hε0 hε1 z =
      bernoulliBitPMF ε hε0 hε1 z.1 * (2 : ℝ≥0∞)⁻¹ := by
  rcases z with ⟨e, w⟩
  rw [singleBitSideChannelPMF_def, PMF.bind_apply, tsum_eq_single e]
  · rw [PMF.map_apply, tsum_eq_single w]
    · simp [PMF.uniformFintype_apply, ZMod.card]
    · intro w' hw'; simp [hw'.symm]
  · intro e' he'
    rw [PMF.map_apply, tsum_eq_zero_iff.2 fun w' ↦ by simp [he'.symm], mul_zero]

private lemma pi_singleBitSideChannelPMF_apply (k : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ew : Fin k → ZMod 2 × ZMod 2) :
    (PMF.pi fun _ : Fin k ↦ singleBitSideChannelPMF ε hε0 hε1) ew =
      (∏ ℓ : Fin k, bernoulliBitPMF ε hε0 hε1 (ew ℓ).1) *
      PMF.uniformFintype (Fin k → ZMod 2) (fun ℓ ↦ (ew ℓ).2) := by
  rw [PMF.pi_apply]
  simp_rw [singleBitSideChannelPMF_apply']
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [PMF.uniformFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

private lemma codeJointPMF_splitUser (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1) (n : ℕ) (m : Fin 2 → ℕ) (i : Fin 2) :
    ∃ (q₀ : PMF ((Fin (m (otherUser i)) → ZMod 2) × (Fin (m (otherUser i)) → ZMod 2) ×
        (Fin n → ChannelState)))
      (e : ((Fin (m (otherUser i)) → ZMod 2) × (Fin (m (otherUser i)) → ZMod 2) ×
          (Fin n → ChannelState)) × (Fin (m i) → ZMod 2 × ZMod 2) ≃ CodeSample n m),
      (∀ ω, e.symm ω = ((ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2),
        fun ℓ ↦ (ω.2.1 i ℓ, ω.1 i ℓ))) ∧
      (∀ x y, codeJointPMF P_G ε hε0 hε1 n m (e (x, y)) =
        q₀ x * (PMF.pi fun _ : Fin (m i) ↦
          singleBitSideChannelPMF (ε (otherUser i))
            (hε0 (otherUser i)) (hε1 (otherUser i))) y) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · generalize hj : otherUser 0 = j
    rw [otherUser_zero] at hj; subst hj
    let q₀ := pmfProd (PMF.uniformFintype (Fin (m 1) → ZMod 2))
      (pmfProd (PMF.pi fun _ : Fin (m 1) ↦ bernoulliBitPMF (ε 0) (hε0 0) (hε1 0))
        (PMF.pi fun _ : Fin n ↦ P_G))
    let e : ((Fin (m 1) → ZMod 2) × (Fin (m 1) → ZMod 2) × (Fin n → ChannelState)) ×
        (Fin (m 0) → ZMod 2 × ZMod 2) ≃ CodeSample n m :=
      { toFun := fun ⟨⟨w1, e1, G⟩, ew0⟩ ↦
          (fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (fun ℓ ↦ (ew0 ℓ).2, w1),
           fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (fun ℓ ↦ (ew0 ℓ).1, e1), G)
        invFun := fun ω ↦ ((ω.1 1, ω.2.1 1, ω.2.2), fun ℓ ↦ (ω.2.1 0 ℓ, ω.1 0 ℓ))
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨W, E, G⟩ ↦
          Prod.ext ((fin2PairEquiv _).right_inv W)
            (Prod.ext ((fin2PairEquiv _).right_inv E) rfl) }
    refine ⟨q₀, e, fun _ ↦ rfl, fun ⟨w1, e1, G⟩ ew0 ↦ ?_⟩
    rw [codeJointPMF_apply, pi_singleBitSideChannelPMF_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    dsimp only [e, q₀, fin2PairEquiv]
    simp only [Equiv.coe_fn_mk, pmfProd_apply, PMF.pi_apply, otherUser_zero, otherUser_one]
    ring
  · generalize hj : otherUser 1 = j
    rw [otherUser_one] at hj; subst hj
    let q₀ := pmfProd (PMF.uniformFintype (Fin (m 0) → ZMod 2))
      (pmfProd (PMF.pi fun _ : Fin (m 0) ↦ bernoulliBitPMF (ε 1) (hε0 1) (hε1 1))
        (PMF.pi fun _ : Fin n ↦ P_G))
    let e : ((Fin (m 0) → ZMod 2) × (Fin (m 0) → ZMod 2) × (Fin n → ChannelState)) ×
        (Fin (m 1) → ZMod 2 × ZMod 2) ≃ CodeSample n m :=
      { toFun := fun ⟨⟨w0, e0, G⟩, ew1⟩ ↦
          (fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (w0, fun ℓ ↦ (ew1 ℓ).2),
           fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (e0, fun ℓ ↦ (ew1 ℓ).1), G)
        invFun := fun ω ↦ ((ω.1 0, ω.2.1 0, ω.2.2), fun ℓ ↦ (ω.2.1 1 ℓ, ω.1 1 ℓ))
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨W, E, G⟩ ↦
          Prod.ext ((fin2PairEquiv _).right_inv W)
            (Prod.ext ((fin2PairEquiv _).right_inv E) rfl) }
    refine ⟨q₀, e, fun _ ↦ rfl, fun ⟨w0, e0, G⟩ ew1 ↦ ?_⟩
    rw [codeJointPMF_apply, pi_singleBitSideChannelPMF_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    dsimp only [e, q₀, fin2PairEquiv]
    simp only [Equiv.coe_fn_mk, pmfProd_apply, PMF.pi_apply, otherUser_zero, otherUser_one]
    ring

/-- **Message-splitting cache entropy identity**: conditioned on the erasure mask $E_{\bar{i}}$,
the cached side-information $W_{i|\bar{i}}$ has base-$2$ conditional entropy
$(1 - \epsilon_{\bar{i}}) m_i$. -/
theorem rvCondEntropy2_cacheSideInfo_given_mask (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1) (n : ℕ) (m : Fin 2 → ℕ) (i : Fin 2) :
    rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ cacheSideInfo ω i) (fun ω ↦ ω.2.1 i) = (1 - ε (otherUser i)) * (m i : ℝ) := by
  obtain ⟨q₀, e, he_symm, hprod⟩ := codeJointPMF_splitUser P_G ε hε0 hε1 n m i
  let q₁ := PMF.pi fun _ : Fin (m i) ↦
    singleBitSideChannelPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))
  have h1 := rvCondEntropy2_snd_indep (codeJointPMF P_G ε hε0 hε1 n m) q₀ q₁ e hprod
    (fun f ℓ ↦ if (f ℓ).1 = 1 then some (f ℓ).2 else none)
    (fun _ ↦ ()) (fun f ℓ ↦ (f ℓ).1)
  have hLHS : rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ cacheSideInfo ω i) (fun ω ↦ ω.2.1 i) =
      rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ fun ℓ ↦ if ((e.symm ω).2 ℓ).1 = 1 then some ((e.symm ω).2 ℓ).2 else none)
        (fun ω ↦ (fun ℓ ↦ ((e.symm ω).2 ℓ).1, ())) := by
    rw [← rvCondEntropy2_comp_equiv_right _ _ _ (Equiv.prodPUnit (Fin (m i) → ZMod 2)).symm]
    simp_rw [he_symm, cacheSideInfo_def, cacheOutput_def]
    rfl
  rw [hLHS, h1]
  have hinj : Function.Injective
      (fun y : Fin (m i) → Option (ZMod 2) ↦ fun ℓ ↦ optToPair (y ℓ)) :=
    fun y₁ y₂ h ↦ funext fun ℓ ↦ optToPair_injective (congrFun h ℓ)
  rw [← rvCondEntropy2_comp_injective_left q₁ _ _ hinj]
  simp_rw [optToPair_cacheBit]
  rw [rvCondEntropy2_pi_const (U := fun z : ZMod 2 × ZMod 2 ↦ (z.1 * z.2, z.1)) (V := Prod.fst)]
  have hbit : rvCondEntropy2
      (singleBitSideChannelPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i)))
      (fun z : ZMod 2 × ZMod 2 ↦ (z.1 * z.2, z.1)) Prod.fst =
      rvCondEntropy2
        (singleBitSideChannelPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i)))
        (fun z : ZMod 2 × ZMod 2 ↦ z.1 * z.2) Prod.fst := by
    have hinj_bit : Function.Injective (fun ab : ZMod 2 × ZMod 2 ↦ ((ab.1, ab.2), ab.2)) :=
      fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
        Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1 (Prod.ext_iff.1 h).2
    rw [rvCondEntropy2_def, rvCondEntropy2_def,
      ← rvEntropy2_comp_injective _ (fun z : ZMod 2 × ZMod 2 ↦ (z.1 * z.2, z.1)) hinj_bit]
  rw [hbit, rvCondEntropy2_singleBitSideChannel_output_given_mask,
    rvEntropy2_singleBitSideChannel_message, mul_one, mul_comm]

/-- **Remaining message entropy given cache side-information**: conditioned on
$(W_{i|\bar{i}}, W_{\bar{i}}, E_i, G^n)$, user $i$'s message $W_i$ has base-$2$ conditional
entropy $\epsilon_{\bar{i}} m_i$. -/
theorem rvCondEntropy2_msg_given_cache_other_mask_channel (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1) (n : ℕ) (m : Fin 2 → ℕ) (i : Fin 2) :
    rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ ω.1 i)
      (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) =
      ε (otherUser i) * (m i : ℝ) := by
  obtain ⟨q₀, e, he_symm, hprod⟩ := codeJointPMF_splitUser P_G ε hε0 hε1 n m i
  let q₁ := PMF.pi fun _ : Fin (m i) ↦
    singleBitSideChannelPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))
  have h1 := rvCondEntropy2_snd_indep (codeJointPMF P_G ε hε0 hε1 n m) q₀ q₁ e hprod
    (fun f ℓ ↦ (f ℓ).2) (fun x ↦ x) (fun f ℓ ↦ if (f ℓ).1 = 1 then some (f ℓ).2 else none)
  have hLHS : rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ ω.1 i)
      (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) =
      rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ fun ℓ ↦ ((e.symm ω).2 ℓ).2)
        (fun ω ↦ (fun ℓ ↦ if ((e.symm ω).2 ℓ).1 = 1 then some ((e.symm ω).2 ℓ).2 else none,
          (e.symm ω).1)) := by
    simp_rw [he_symm, cacheSideInfo_def, cacheOutput_def]
  rw [hLHS, h1]
  have hinj : Function.Injective
      (fun y : Fin (m i) → Option (ZMod 2) ↦ fun ℓ ↦ optToPair (y ℓ)) :=
    fun y₁ y₂ h ↦ funext fun ℓ ↦ optToPair_injective (congrFun h ℓ)
  rw [← rvCondEntropy2_comp_injective_right q₁ _ _ hinj]
  simp_rw [optToPair_cacheBit]
  rw [rvCondEntropy2_pi_const (U := Prod.snd) (V := fun z : ZMod 2 × ZMod 2 ↦ (z.1 * z.2, z.1)),
    rvCondEntropy2_singleBitSideChannel_message_given_output,
    rvEntropy2_singleBitSideChannel_message, mul_one, mul_comm]

end CodeJointPMFIdentities

/-! ### Delayed-CSIT deterministic trajectory, side-info removal, and slot-$t$ decomposition -/

section SlotDecomposition

/-- Sample space of messages, cache masks, and channel states at all time slots $s \ne t$. -/
abbrev CodeSampleExcept (n : ℕ) (t : Fin n) (m : Fin 2 → ℕ) : Type :=
  (∀ i : Fin 2, Fin (m i) → ZMod 2) ×
  (∀ i : Fin 2, Fin (m i) → ZMod 2) ×
  ({s : Fin n // s ≠ t} → ChannelState)

/-- Equivalence splitting `CodeSample n m` into the sample components outside slot $t$ and the
slot-$t$ channel state $G[t] \in \mathrm{ChannelState}$. -/
def splitSlotEquiv {n : ℕ} {m : Fin 2 → ℕ} (t : Fin n) :
    CodeSampleExcept n t m × ChannelState ≃ CodeSample n m where
  toFun := fun ⟨⟨W, E, G_ne⟩, g_t⟩ ↦
    (W, E, fun s ↦ if h : s = t then g_t else G_ne ⟨s, h⟩)
  invFun := fun ⟨W, E, G⟩ ↦
    ((W, E, fun s ↦ G s.1), G t)
  left_inv := fun ⟨⟨W, E, G_ne⟩, g_t⟩ ↦ by
    ext1
    · ext1
      · rfl
      · ext1
        · rfl
        · funext ⟨s, hs⟩; simp [hs]
    · simp
  right_inv := fun ⟨W, E, G⟩ ↦ by
    ext1
    · rfl
    · ext1
      · rfl
      · funext s
        by_cases hs : s = t
        · subst hs; simp
        · simp [hs]

@[simp, grind =] lemma splitSlotEquiv_apply {n : ℕ} {m : Fin 2 → ℕ} (t : Fin n)
    (ω₀ : CodeSampleExcept n t m) (g : ChannelState) :
    splitSlotEquiv t (ω₀, g) =
      (ω₀.1, ω₀.2.1, fun s ↦ if h : s = t then g else ω₀.2.2 ⟨s, h⟩) := by rfl

@[simp, grind =] lemma splitSlotEquiv_symm_apply {n : ℕ} {m : Fin 2 → ℕ} (t : Fin n)
    (ω : CodeSample n m) :
    (splitSlotEquiv t).symm ω = ((ω.1, ω.2.1, fun s ↦ ω.2.2 s.1), ω.2.2 t) := by rfl

/-- Joint probability mass function on `CodeSampleExcept n t m` excluding slot $t$'s channel
state $G[t]$. -/
def codeJointPMFExcept (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) {n : ℕ} (t : Fin n) (m : Fin 2 → ℕ) :
    PMF (CodeSampleExcept n t m) :=
  (PMF.pi fun i : Fin 2 ↦ PMF.uniformFintype (Fin (m i) → ZMod 2)).bind fun W ↦
    (PMF.pi fun i : Fin 2 ↦
      PMF.pi fun _ : Fin (m i) ↦
        bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))).bind fun E ↦
      (PMF.pi fun _ : {s : Fin n // s ≠ t} ↦ P_G).map fun G_ne ↦ (W, E, G_ne)

/-- Definitional unfolding of `codeJointPMFExcept`. -/
lemma codeJointPMFExcept_def (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) {n : ℕ} (t : Fin n) (m : Fin 2 → ℕ) :
    codeJointPMFExcept P_G ε hε0 hε1 t m =
      (PMF.pi fun i : Fin 2 ↦ PMF.uniformFintype (Fin (m i) → ZMod 2)).bind fun W ↦
        (PMF.pi fun i : Fin 2 ↦
          PMF.pi fun _ : Fin (m i) ↦
            bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))).bind
          fun E ↦
          (PMF.pi fun _ : {s : Fin n // s ≠ t} ↦ P_G).map fun G_ne ↦ (W, E, G_ne) := by rfl

/-- Evaluation of `codeJointPMFExcept` at a single sample $\omega_0$. -/
lemma codeJointPMFExcept_apply (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) {n : ℕ} (t : Fin n) (m : Fin 2 → ℕ)
    (ω₀ : CodeSampleExcept n t m) :
    codeJointPMFExcept P_G ε hε0 hε1 t m ω₀ =
      (∏ i : Fin 2, PMF.uniformFintype (Fin (m i) → ZMod 2) (ω₀.1 i)) *
      (∏ i : Fin 2, ∏ ℓ : Fin (m i),
        bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i)) (ω₀.2.1 i ℓ)) *
      (∏ s : {s : Fin n // s ≠ t}, P_G (ω₀.2.2 s)) := by
  rcases ω₀ with ⟨W, E, G_ne⟩
  rw [codeJointPMFExcept_def, PMF.bind_apply, tsum_eq_single W]
  · rw [PMF.bind_apply, tsum_eq_single E]
    · rw [PMF.map_apply, tsum_eq_single G_ne]
      · simp [PMF.pi_apply, mul_assoc]
      · intro G' hG'; simp [hG'.symm]
    · intro E' hE'
      rw [PMF.map_apply, tsum_eq_zero_iff.2 fun G' ↦ by simp [hE'.symm], mul_zero]
  · intro W' hW'
    rw [PMF.bind_apply, tsum_eq_zero_iff.2 fun E' ↦ ?_, mul_zero]
    rw [PMF.map_apply, tsum_eq_zero_iff.2 fun G' ↦ by simp [hW'.symm], mul_zero]

/-- Product factorization of `codeJointPMF` along `splitSlotEquiv t`. -/
theorem codeJointPMF_splitSlotEquiv (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) {n : ℕ} (t : Fin n) (m : Fin 2 → ℕ)
    (ω₀ : CodeSampleExcept n t m) (g : ChannelState) :
    codeJointPMF P_G ε hε0 hε1 n m (splitSlotEquiv t (ω₀, g)) =
      codeJointPMFExcept P_G ε hε0 hε1 t m ω₀ * P_G g := by
  rw [codeJointPMF_apply, codeJointPMFExcept_apply]
  conv_rhs => rw [mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), mul_comm (P_G _)]
  congr 1
  · symm
    refine Finset.prod_bij (fun (s : {s : Fin n // s ≠ t}) _ ↦ s.1)
      (fun s _ ↦ Finset.mem_erase.2 ⟨s.2, Finset.mem_univ s.1⟩)
      (fun s₁ _ s₂ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, (Finset.mem_erase.1 hs).1⟩, Finset.mem_univ _, rfl⟩)
      (fun ⟨s, hs⟩ _ ↦ by simp [hs])
  · simp

/-- For any slot $s \le t$, the causal channel prefix `causalPrefix G s` depends only on
$\omega_0 \in \mathrm{CodeSampleExcept}\,n\,t\,m$ and is independent of the slot-$t$ channel state
$g \in \mathrm{ChannelState}$. -/
def causalPrefixExcept {n : ℕ} {m : Fin 2 → ℕ} {t : Fin n} (ω₀ : CodeSampleExcept n t m)
    (s : Fin n) (hst : s.val ≤ t.val) : Fin s.val → ChannelState :=
  fun r ↦ ω₀.2.2 ⟨⟨r.val, r.isLt.trans s.isLt⟩,
    Fin.ne_of_lt (lt_of_lt_of_le r.isLt hst)⟩

/-- Definitional unfolding of `causalPrefixExcept`. -/
lemma causalPrefixExcept_def {n : ℕ} {m : Fin 2 → ℕ} {t : Fin n} (ω₀ : CodeSampleExcept n t m)
    (s : Fin n) (hst : s.val ≤ t.val) :
    causalPrefixExcept ω₀ s hst =
      fun r ↦ ω₀.2.2 ⟨⟨r.val, r.isLt.trans s.isLt⟩,
        Fin.ne_of_lt (lt_of_lt_of_le r.isLt hst)⟩ := by rfl

/-- Evaluating `causalPrefix` after `splitSlotEquiv t` at any slot $s \le t$ recovers
`causalPrefixExcept`. -/
lemma causalPrefix_splitSlotEquiv {n : ℕ} {m : Fin 2 → ℕ} {t : Fin n}
    (ω₀ : CodeSampleExcept n t m) (g : ChannelState)
    (s : Fin n) (hst : s.val ≤ t.val) :
    causalPrefix (splitSlotEquiv t (ω₀, g)).2.2 s = causalPrefixExcept ω₀ s hst := by
  funext r
  have hne : (⟨r.val, r.isLt.trans s.isLt⟩ : Fin n) ≠ t :=
    Fin.ne_of_lt (lt_of_lt_of_le r.isLt hst)
  rw [causalPrefix_def, causalPrefixExcept_def]
  simp [hne]

end SlotDecomposition

namespace DelayedCSITBlockCode

section BlockCodeEntropyIdentities

variable {n : ℕ} {m : Fin 2 → ℕ}

/-- Conditioned on both messages $(W_1, W_2)$, both cache masks $(E_2, E_1)$, and the channel
state sequence $G^n$, the received signal trajectory $Y_i^n$ is deterministic, so
$H_2(Y_i^n \mid W_1, W_2, E_2, E_1, G^n) = 0$. -/
theorem rvCondEntropy2_rxTrajectory_given_all_eq_zero
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ code.rxTrajectory ω i)
      (fun ω ↦ (ω.1 0, ω.1 1, ω.2.1 0, ω.2.1 1, ω.2.2)) = 0 := by
  let e : (Fin (m 0) → ZMod 2) × (Fin (m 1) → ZMod 2) × (Fin (m 0) → ZMod 2) ×
      (Fin (m 1) → ZMod 2) × (Fin n → ChannelState) ≃ CodeSample n m :=
    { toFun := fun ⟨w0, w1, e0, e1, G⟩ ↦
        (fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (w0, w1),
         fin2PairEquiv (fun k ↦ Fin (m k) → ZMod 2) (e0, e1), G)
      invFun := fun ω ↦ (ω.1 0, ω.1 1, ω.2.1 0, ω.2.1 1, ω.2.2)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨W, E, G⟩ ↦
        Prod.ext ((fin2PairEquiv _).right_inv W)
          (Prod.ext ((fin2PairEquiv _).right_inv E) rfl) }
  exact rvCondEntropy2_eq_zero_of_factor (codeJointPMF P_G ε hε0 hε1 n m)
    (fun ω ↦ code.rxTrajectory ω i)
    (fun ω ↦ (ω.1 0, ω.1 1, ω.2.1 0, ω.2.1 1, ω.2.2))
    (fun z ↦ code.rxTrajectory (e z) i)
    (fun ω ↦ by rw [show e (ω.1 0, ω.1 1, ω.2.1 0, ω.2.1 1, ω.2.2) = ω from e.right_inv ω])

/-- Since $H_2(Y_i^n \mid W_1, W_2, E_2, E_1, G^n) = 0$, the conditional entropy of receiver $i$'s
received trajectory given $(W_{\bar{i}}, E_2, E_1, G^n)$ is at most $m_i$ bits. -/
theorem rvCondEntropy2_rxTrajectory_le_msgLen
    (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ code.rxTrajectory ω i)
      (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2)) ≤ (m i : ℝ) := by
  have hle := rvCondEntropy2_le_prod_left_fst (codeJointPMF P_G ε hε0 hε1 n m)
    (fun ω ↦ code.rxTrajectory ω i) (fun ω ↦ ω.1 i)
    (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2))
  have hprod := rvCondEntropy2_prod_left (codeJointPMF P_G ε hε0 hε1 n m)
    (fun ω ↦ code.rxTrajectory ω i) (fun ω ↦ ω.1 i)
    (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2))
  have hmsg := rvCondEntropy2_msg_given_other_masks_channel P_G ε hε0 hε1 n m i
  have hzero : rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ code.rxTrajectory ω i)
      (fun ω ↦ (ω.1 i, (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2))) = 0 := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · generalize hj : otherUser 0 = j
      rw [otherUser_zero] at hj; subst hj
      exact code.rvCondEntropy2_rxTrajectory_given_all_eq_zero P_G ε hε0 hε1 0
    · generalize hj : otherUser 1 = j
      rw [otherUser_one] at hj; subst hj
      have h1 := rvCondEntropy2_le_comp_right (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ code.rxTrajectory ω 1)
        (fun ω ↦ (ω.1 1, ω.1 0, ω.2.1 0, ω.2.1 1, ω.2.2))
        (fun ⟨w1, w0, e0, e1, G⟩ ↦ (w0, w1, e0, e1, G))
      rw [code.rvCondEntropy2_rxTrajectory_given_all_eq_zero P_G ε hε0 hε1 1] at h1
      exact le_antisymm h1 (rvCondEntropy2_nonneg _ _ _)
  linarith

/-- **Side-information removal bound**:
$\epsilon_{\bar{i}} H_2(Y_i^n \mid W_{\bar{i}}, E_2, E_1, G^n) \le
H_2(Y_i^n \mid W_{i|\bar{i}}, W_{\bar{i}}, E_i, G^n) +
H_2(W_i \mid Y_i^n, W_{\bar{i}|i}, E_{\bar{i}}, G^n)$. -/
theorem removing_side_info_bound (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    ε (otherUser i) *
        rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
          (fun ω ↦ code.rxTrajectory ω i)
          (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2)) ≤
      rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ code.rxTrajectory ω i)
        (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) +
      rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ ω.1 i)
        (fun ω ↦ (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2)) := by
  let p := codeJointPMF P_G ε hε0 hε1 n m
  let C := fun ω : CodeSample n m ↦
    (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)
  have hchain1 := rvCondEntropy2_prod_left p (fun ω ↦ code.rxTrajectory ω i) (fun ω ↦ ω.1 i) C
  have hchain2 := rvCondEntropy2_prod_left p (fun ω ↦ ω.1 i) (fun ω ↦ code.rxTrajectory ω i) C
  have hcomm := rvCondEntropy2_comp_equiv_left p
    (fun ω ↦ (code.rxTrajectory ω i, ω.1 i)) C (Equiv.prodComm _ _)
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk] at hcomm
  have hnn := rvCondEntropy2_nonneg p (fun ω ↦ code.rxTrajectory ω i) (fun ω ↦ (ω.1 i, C ω))
  have hrem := rvCondEntropy2_msg_given_cache_other_mask_channel P_G ε hε0 hε1 n m i
  have hfano_drop : rvCondEntropy2 p (fun ω ↦ ω.1 i)
      (fun ω ↦ (code.rxTrajectory ω i, C ω)) ≤
      rvCondEntropy2 p (fun ω ↦ ω.1 i)
        (fun ω ↦ (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2)) := by
    have hcomp : (fun ω : CodeSample n m ↦
        (code.rxTrajectory ω i, cacheOutput (C ω).2.2.1 (C ω).2.1,
          cacheMaskOfOutput (C ω).1, (C ω).2.2.2)) =
        (fun ω ↦ (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2)) := by
      funext ω
      dsimp only [C]
      rw [cacheSideInfo_def, cacheSideInfo_def, cacheMaskOfOutput_cacheOutput]
    rw [← hcomp]
    exact rvCondEntropy2_le_comp_right p (fun ω ↦ ω.1 i)
      (fun ω ↦ (code.rxTrajectory ω i, C ω))
      (fun z ↦ (z.1, cacheOutput z.2.2.2.1 z.2.2.1, cacheMaskOfOutput z.2.1, z.2.2.2.2))
  have hle_msg := mul_le_mul_of_nonneg_left
    (code.rvCondEntropy2_rxTrajectory_le_msgLen P_G ε hε0 hε1 i) (hε0 (otherUser i))
  linarith

/-- For any slot $s \le t$, the transmitted symbol $X_j[s]$ depends only on
$\omega_0 \in \mathrm{CodeSampleExcept}\,n\,t\,m$ and is independent of $G[t]$. -/
def txSignalExcept (code : DelayedCSITBlockCode n m) {t : Fin n}
    (ω₀ : CodeSampleExcept n t m) (j : Fin 2)
    (s : Fin n) (hst : s.val ≤ t.val) : ZMod 2 :=
  code.encode j s (ω₀.1 j) (ω₀.2.1 j) (causalPrefixExcept ω₀ s hst)

/-- Definitional unfolding of `txSignalExcept`. -/
lemma txSignalExcept_def (code : DelayedCSITBlockCode n m) {t : Fin n}
    (ω₀ : CodeSampleExcept n t m) (j : Fin 2)
    (s : Fin n) (hst : s.val ≤ t.val) :
    code.txSignalExcept ω₀ j s hst =
      code.encode j s (ω₀.1 j) (ω₀.2.1 j) (causalPrefixExcept ω₀ s hst) := by rfl

/-- Evaluating `txSignal` after `splitSlotEquiv t` at any slot $s \le t$ recovers
`txSignalExcept`. -/
lemma txSignal_splitSlotEquiv (code : DelayedCSITBlockCode n m) {t : Fin n}
    (ω₀ : CodeSampleExcept n t m) (g : ChannelState) (j : Fin 2)
    (s : Fin n) (hst : s.val ≤ t.val) :
    code.txSignal (splitSlotEquiv t (ω₀, g)) j s = code.txSignalExcept ω₀ j s hst := by
  rw [txSignal_def, txSignalExcept_def, causalPrefix_splitSlotEquiv ω₀ g s hst]
  rfl

/-- For any strictly prior slot $s < t$, the received symbol $Y_j[s]$ depends only on
$\omega_0 \in \mathrm{CodeSampleExcept}\,n\,t\,m$ and is independent of $G[t]$. -/
def rxSignalExcept (code : DelayedCSITBlockCode n m) {t : Fin n}
    (ω₀ : CodeSampleExcept n t m) (j : Fin 2)
    (s : Fin t.val) : ZMod 2 :=
  let s' : Fin n := ⟨s.val, s.isLt.trans t.isLt⟩
  receivedSignal (ω₀.2.2 ⟨s', Fin.ne_of_lt s.isLt⟩)
    (fun k ↦ code.txSignalExcept ω₀ k s' s.isLt.le) j

/-- Definitional unfolding of `rxSignalExcept`. -/
lemma rxSignalExcept_def (code : DelayedCSITBlockCode n m) {t : Fin n}
    (ω₀ : CodeSampleExcept n t m) (j : Fin 2)
    (s : Fin t.val) :
    code.rxSignalExcept ω₀ j s =
      receivedSignal (ω₀.2.2 ⟨⟨s.val, s.isLt.trans t.isLt⟩, Fin.ne_of_lt s.isLt⟩)
        (fun k ↦ code.txSignalExcept ω₀ k ⟨s.val, s.isLt.trans t.isLt⟩ s.isLt.le) j := by rfl

/-- Evaluating `rxSignal` after `splitSlotEquiv t` at any strictly prior slot $s < t$ recovers
`rxSignalExcept`. -/
lemma rxSignal_splitSlotEquiv_lt (code : DelayedCSITBlockCode n m) {t : Fin n}
    (ω₀ : CodeSampleExcept n t m) (g : ChannelState) (j : Fin 2)
    (s : Fin t.val) :
    code.rxSignal (splitSlotEquiv t (ω₀, g)) j ⟨s.val, s.isLt.trans t.isLt⟩ =
      code.rxSignalExcept ω₀ j s := by
  have hne : (⟨s.val, s.isLt.trans t.isLt⟩ : Fin n) ≠ t := Fin.ne_of_lt s.isLt
  rw [rxSignal_def, rxSignalExcept_def]
  simp only [txSignal_splitSlotEquiv code ω₀ g _ ⟨s.val, s.isLt.trans t.isLt⟩ s.isLt.le]
  simp [hne]

/-- Evaluating `rxSignal` after `splitSlotEquiv t` at slot $t$ expresses $Y_j[t]$ directly in
terms of $g = G[t]$ and the $G[t]$-independent transmitted symbols `txSignalExcept`. -/
lemma rxSignal_splitSlotEquiv_self (code : DelayedCSITBlockCode n m) (t : Fin n)
    (ω₀ : CodeSampleExcept n t m) (g : ChannelState) (j : Fin 2) :
    code.rxSignal (splitSlotEquiv t (ω₀, g)) j t =
      receivedSignal g (fun k ↦ code.txSignalExcept ω₀ k t le_rfl) j := by
  rw [rxSignal_def]
  simp only [txSignal_splitSlotEquiv code ω₀ g _ t le_rfl]
  simp

end BlockCodeEntropyIdentities

end DelayedCSITBlockCode

end Papers.arxiv_2104_13556

end
