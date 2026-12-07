module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelaziz Bounhar, Mireille Sarkiss,
   Michèle Wigger, "Distributed Detection under Stringent Resource Constraints",
   arXiv:2601.07989 (v1), https://arxiv.org/abs/2601.07989. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07989.ZeroRateConverse

import PaperLib.InformationTheory.Entropy.StrongTypicality
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.BlowingUp
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.Statistics.HypothesisTesting.SteinLemma
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Converse Proofs for Expected Cost Constraints (Theorem 3)

Converse bounds (`expCostH0_le_exponentE1`, `expCostBoth_case2_le_exponentE3`,
`expCostH0_case2_le_exponentE2`) for
`ResourceLimited_Detection_v5.tex` (`arXiv:2601.07989v1`,
Section IV `\label{thm:expected}`, Section V / Appendix E `\label{sec:converse}`).
See `Papers/arxiv_2601_07989/ErrataCounterexamples.lean` and `README.md#formalization-notes`
for the five verified compiled-source discrepancy counterexamples.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Statistics
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_07989

/-! ### 1. Low-weight threshold, Markov cost bound, and general helpers -/

private noncomputable def kPrime (C : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌊Real.sqrt ((n : ℝ) * max (C n) 1)⌋₊

private lemma kPrime_pos (C : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ kPrime C n :=
  Nat.floor_pos.mpr <| Real.one_le_sqrt.mpr <|
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (le_max_right _ _)

private lemma tendsto_cost_div_kPrime {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) :
    Tendsto (fun n : ℕ ↦ C n / (kPrime C n : ℝ)) atTop (𝓝 0) := by
  rw [isSublinearCostSeq_def] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [Real.sqrt_zero, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul hC.2.2.sqrt)
    (Eventually.of_forall fun n ↦ div_nonneg (hC.1 n) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1, hC.2.1.eventually (Ici_mem_atTop 1)] with n hn1 hCn1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; have hC0 : 0 < C n := by linarith
  have hk1 : (1 : ℝ) ≤ kPrime C n := by exact_mod_cast kPrime_pos C hn1
  have hlt : √((n : ℝ) * C n) < (kPrime C n : ℝ) + 1 :=
    max_eq_left hCn1 ▸ Nat.lt_floor_add_one _
  have hsq : 0 < √((n : ℝ) * C n) := Real.sqrt_pos.mpr (mul_pos hn hC0)
  refine (div_le_div_of_nonneg_left hC0.le (by positivity)
    (by linarith : √((n : ℝ) * C n) / 2 ≤ (kPrime C n : ℝ))).trans_eq ?_
  rw [div_div_eq_mul_div, mul_comm (C n) 2, mul_div_assoc]; congr 1
  rw [div_eq_iff hsq.ne', ← Real.sqrt_mul (div_nonneg hC0.le hn.le),
    show (C n / (n : ℝ)) * ((n : ℝ) * C n) = (C n) ^ 2 by field_simp [hn.ne'],
    Real.sqrt_sq hC0.le]

private lemma tendsto_kPrime_div {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) :
    Tendsto (fun n : ℕ ↦ (kPrime C n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [isSublinearCostSeq_def] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [add_zero, div_zero, Real.sqrt_zero, ← add_div] using (hC.2.2.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).sqrt)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; rw [div_le_iff₀ hn]
  refine (Nat.floor_le (Real.sqrt_nonneg _)).trans <| (Real.sqrt_le_sqrt <|
    mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right zero_le_one)
      (by linarith [hC.1 n])) hn.le).trans_eq ?_
  rw [show (n : ℝ) * (C n + 1) = ((C n + 1) / (n : ℝ)) * (n : ℝ) ^ 2 by field_simp [hn.ne'],
    Real.sqrt_mul (div_nonneg (by linarith [hC.1 n]) hn.le), Real.sqrt_sq hn.le]

private lemma exists_min_nonzero_cost {X : Type*} [Finite X] [Zero X] [Nontrivial X]
    {c : X → ℝ} (hc : IsZeroCostFn c) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∀ x : X, x ≠ 0 → c_min ≤ c x := by
  classical
  have _ := Fintype.ofFinite X; rw [isZeroCostFn_def] at hc
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hS : (Finset.univ.erase (0 : X)).Nonempty := ⟨x₀, Finset.mem_erase.mpr ⟨hx₀, by simp⟩⟩
  obtain ⟨x, hxS, hxeq⟩ := Finset.exists_mem_eq_inf' hS c
  exact ⟨_, hxeq ▸ lt_of_le_of_ne (hc.1 x) (Ne.symm (mt (hc.2 x).mp (Finset.mem_erase.mp hxS).1)),
    fun _ hy ↦ Finset.inf'_le c (Finset.mem_erase.mpr ⟨hy, by simp⟩)⟩

private lemma mul_hammingNorm_le_blockCost {X : Type*} [DecidableEq X] [Zero X]
    {c : X → ℝ} (hc : IsZeroCostFn c) {c_min : ℝ} (hcmin : ∀ x : X, x ≠ 0 → c_min ≤ c x)
    {n : ℕ} (x : Fin n → X) : c_min * (hammingNorm x : ℝ) ≤ blockCost c x := by
  rw [isZeroCostFn_def] at hc; rw [blockCost_def]
  exact ((show c_min * (hammingNorm x : ℝ) = ∑ _i ∈ Finset.univ.filter (fun i ↦ x i ≠ 0), c_min
      by simp [hammingNorm, mul_comm]).trans_le (Finset.sum_le_sum fun i hi ↦
        hcmin (x i) (Finset.mem_filter.mp hi).2)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hc.1 _)

private lemma one_sub_sum_pmf_eq_compl {α : Type*} [Fintype α] [DecidableEq α] (μ : PMF α)
    (S : Finset α) : 1 - ∑ a ∈ S, (μ a).toReal = ∑ a ∈ Sᶜ, (μ a).toReal := by
  linarith [Finset.sum_add_sum_compl S (fun a ↦ (μ a).toReal), μ.sum_toReal_eq_one]

private lemma tendsto_one_sub_lowWeight {U V X : Type*} [Fintype U] [Finite X] [DecidableEq X]
    [Zero X] [Nontrivial X] (R : PMF (U × V)) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) (enc : ∀ n : ℕ, (Fin n → U) → (Fin n → X))
    (hcost : ∀ n : ℕ, expectedCost R c (enc n) ≤ C n) :
    Tendsto (fun n : ℕ ↦ 1 - ∑ u ∈ Finset.univ.filter
        (fun u : Fin n → U ↦ hammingNorm (enc n u) ≤ kPrime C n),
      (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal) atTop (𝓝 0) := by
  classical
  obtain ⟨c_min, hcmin0, hcmin⟩ := exists_min_nonzero_cost hc
  have hc1 := ((isZeroCostFn_def c).mp hc).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_cost_div_kPrime hC).div_const c_min) (Eventually.of_forall fun _ ↦
      sub_nonneg.mpr <| (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (PMF.pi _).sum_toReal_eq_one) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [one_sub_sum_pmf_eq_compl, div_div, mul_comm (kPrime C n : ℝ) c_min,
    le_div_iff₀ (mul_pos hcmin0 (Nat.cast_pos.mpr (kPrime_pos C hn1))),
    mul_comm _ (c_min * (kPrime C n : ℝ))]
  refine le_trans ?_ (hcost n); rw [Finset.mul_sum, expectedCost_def]
  refine (Finset.sum_le_sum fun u hu ↦ ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
    mul_nonneg ENNReal.toReal_nonneg ((blockCost_def c _).symm ▸
      Finset.sum_nonneg fun _ _ ↦ hc1 _))
  rw [mul_comm _ (blockCost c (enc n u))]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (by exact_mod_cast (by simpa using hu : kPrime C n < hammingNorm (enc n u)).le)
    hcmin0.le).trans (mul_hammingNorm_le_blockCost hc hcmin (enc n u))) ENNReal.toReal_nonneg

private lemma pmf_map_snd_pos {U V : Type*} [Finite U] {P Q : PMF (U × V)}
    (hQ : ∀ uv : U × V, 0 < Q uv) (v : V) : 0 < Q.map Prod.snd v := by
  have _ := Fintype.ofFinite U
  obtain ⟨u₀⟩ := (P.map Prod.fst).support_nonempty; rw [PMF.map_snd_apply_fintype]
  exact lt_of_lt_of_le (hQ (u₀, v))
    (Finset.single_le_sum (f := fun u : U ↦ Q (u, v)) (fun _ _ ↦ bot_le) (Finset.mem_univ u₀))

private lemma sum_pi_prod_fst {U V : Type*} [Fintype V] (μ : PMF (U × V)) (n : ℕ)
    (u : Fin n → U) : ∑ v : Fin n → V, (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal =
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) u).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, ← Fintype.prod_sum fun i b ↦ (μ (u i, b)).toReal,
    PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _]

private lemma sum_pi_prod_snd {U V : Type*} [Fintype U] (μ : PMF (U × V)) (n : ℕ)
    (v : Fin n → V) : ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal =
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, ← Fintype.prod_sum fun i a ↦ (μ (a, v i)).toReal,
    PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _]

private lemma sum_subset_pi_prod_snd_le {U V : Type*} [Finite U] [Finite V]
    (μ : PMF (U × V)) {n : ℕ} (s : Finset (Fin n → U)) (v : Fin n → V) :
    ∑ u ∈ s, (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal ≤
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal := by
  have _ := Fintype.ofFinite U; have _ := Fintype.ofFinite V
  exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
    (sum_pi_prod_snd μ n v)

private lemma sum_pi_prod_eq_one {U V : Type*} [Fintype U] [Fintype V] (μ : PMF (U × V)) (n : ℕ) :
    ∑ uv : (Fin n → U) × (Fin n → V),
      (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (uv.1 i, uv.2 i)).toReal = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [sum_pi_prod_fst]; exact (PMF.pi _).sum_toReal_eq_one

private lemma pmf_measureReal_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (s : Finset α) :
    p.toMeasure.real (s : Set α) = ∑ a ∈ s, (p a).toReal := by
  rw [measureReal_def, ← MeasureTheory.sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private noncomputable def accProb {V Z M : Type*} [Fintype Z]
    (K : DiscreteChannel M Z) (dec : V → Z → Fin 2) (v : V) (m : M) : ℝ :=
  ∑ z : Z, if dec v z = 0 then (K m z).toReal else 0

private lemma accProb_nonneg {V Z M : Type*} [Fintype Z] (K : DiscreteChannel M Z)
    (dec : V → Z → Fin 2) (v : V) (m : M) : 0 ≤ accProb K dec v m :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma accProb_le_one {V Z M : Type*} [Fintype Z] (K : DiscreteChannel M Z)
    (dec : V → Z → Fin 2) (v : V) (m : M) : accProb K dec v m ≤ 1 :=
  (Finset.sum_le_sum fun _ _ ↦ by
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans_eq (K m).sum_toReal_eq_one

private lemma jointErrorProb_zero_eq_sum_accProb {U V X Y : Type*} [Fintype U] [Fintype V]
    [Fintype Y] (R : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ}
    (S : DetectionScheme U V X Y n m) :
    jointErrorProb R Γ S 0 = ∑ u : Fin n → U, ∑ v : Fin n → V,
      (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal *
        accProb (dmcExtend m Γ) S.decode v (S.encode u) := by
  rw [jointErrorProb_def]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [accProb, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp

private lemma le_ofReal_of_forall_ofReal_lt {θ : ℝ≥0∞} {D : ℝ}
    (h : ∀ θ' : ℝ, ENNReal.ofReal θ' < θ → θ' ≤ D) : θ ≤ ENNReal.ofReal D := by
  by_contra hnot; push Not at hnot
  by_cases hθ_top : θ = ⊤
  · exact (not_le_of_gt (by linarith : D < D + 1)) (h (D + 1) (hθ_top ▸ ENNReal.ofReal_lt_top))
  have hθ_pos := ENNReal.toReal_pos (zero_le.trans_lt hnot).ne' hθ_top
  have hθ_eq := ENNReal.ofReal_toReal hθ_top
  have hD_lt : D < θ.toReal := (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp (by rwa [hθ_eq])
  linarith [h ((D + θ.toReal) / 2)
    (((ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr (by linarith)).trans_eq hθ_eq)]

private lemma le_ofReal_of_eventually_neg_log_le {β : ℕ → ℝ} {θ : ℝ≥0∞} {D : ℝ}
    (hexp : ∀ θ' : ℝ, ENNReal.ofReal θ' < θ → ∀ᶠ n : ℕ in atTop, β n ≤ Real.exp (-(n : ℝ) * θ'))
    {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hlb : ∀ᶠ n : ℕ in atTop, 0 < β n ∧ -Real.log (β n) ≤ (n : ℝ) * (D + err n)) :
    θ ≤ ENNReal.ofReal D :=
  le_ofReal_of_forall_ofReal_lt fun θ' hθ' ↦ by_contra fun hnot ↦ by
    push Not at hnot
    obtain ⟨n, hn1, hnβ, ⟨hβ0, hnlb⟩, herr_lt⟩ := ((eventually_ge_atTop 1).and ((hexp θ' hθ').and
      (hlb.and (herr.eventually (gt_mem_nhds (by linarith : 0 < θ' - D)))))).exists
    have hlog : (n : ℝ) * θ' ≤ -Real.log (β n) := by
      linarith [(Real.log_le_iff_le_exp hβ0).mpr hnβ]
    linarith [(mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hn1)).mp (hlog.trans hnlb)]

private lemma subsingleton_input_converse_snd
    {U V X Y : Type*} [Fintype U] [Fintype V] [Zero X] [Subsingleton X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (S : ∀ n : ℕ, DetectionScheme U V X Y n n) {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞}
    (hach : IsRateAchieved (fun n ↦ typeIError P Γ (S n))
      (fun n ↦ typeIIError Q Γ (S n)) ε θ) :
    θ ≤ (let _ : MeasurableSpace V := ⊤
         InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) := by
  classical
  let _ : MeasurableSpace V := ⊤; let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ : ∀ n, MeasurableSpace (Fin n → Y) := fun _ ↦ ⊤
  let _ : ∀ n, MeasurableSingletonClass (Fin n → Y) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let K0 (n : ℕ) : DiscreteChannel (Fin n → V) (Fin n → Y) := fun _ ↦ dmcExtend n Γ (fun _ ↦ 0)
  let A (n : ℕ) : Set ((Fin n → V) × (Fin n → Y)) := {zy | (S n).decode zy.1 zy.2 = 0}
  have hfin := klDiv_pmf_ne_top (P.map Prod.snd) (Q.map Prod.snd) (pmf_map_snd_pos (P := P) hQ)
  have hjoint (R : PMF (U × V)) n t :
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ R.map Prod.snd) (K0 n)).toMeasure.real
        {zy | (S n).decode zy.1 zy.2 = t} = jointErrorProb R Γ (S n) t := by
    rw [show {zy : (Fin n → V) × (Fin n → Y) | (S n).decode zy.1 zy.2 = t} =
        ((Finset.univ.filter fun zy : (Fin n → V) × (Fin n → Y) ↦
          (S n).decode zy.1 zy.2 = t : Finset _) : Set _) from by ext ⟨_, _⟩; simp,
      pmf_measureReal_finset, Finset.sum_filter, Fintype.sum_prod_type, jointErrorProb_def]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext v; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases ht : (S n).decode v y = t
    · simp only [ht, ↓reduceIte, channelJointPMF_apply, ENNReal.toReal_mul, ← sum_pi_prod_snd,
        Finset.sum_mul, K0]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [Subsingleton.elim ((S n).encode u) (fun _ ↦ 0)]
    · simp [ht]
  have hach_iff := (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
    (fun n ↦ typeIIError_le_one Q Γ (S n))).mp hach
  have hlevel : limsup (fun n ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ P.map Prod.snd)
      (K0 n)).toMeasure.real (A n)ᶜ) atTop ≤ ε := by
    convert hach_iff.1 using 2; ext n
    rw [show (A n)ᶜ = {zy | (S n).decode zy.1 zy.2 = 1} from by
      ext ⟨v, y⟩; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq]
      generalize (S n).decode v y = d; fin_cases d <;> simp, hjoint P n 1, typeIError_def]
  rw [← ENNReal.ofReal_toReal hfin]
  refine le_ofReal_of_forall_ofReal_lt fun θ' hθ' ↦
    Statistics.stein_randomized_converse_exponent (P.map Prod.snd) (Q.map Prod.snd) K0
      hfin A (fun _ ↦ (Set.toFinite _).measurableSet) hε hlevel ?_
  filter_upwards [hach_iff.2 θ' hθ'] with n hn; rwa [hjoint Q n 0, ← typeIIError_def]

/-! ### 2. Converse for `E₁` under expected cost under `H = 0` (Theorem 3, Case 1 & 2) -/

/-- **Converse for `E₁` under expected cost under `H = 0`** (`eq:IIIa` and `eq:IIIb` upper bound):
regardless of whether `Γ` has a zero-error input pair,
`steinExponentExpCostH0 P Q Γ c C ε ≤ exponentE1 P Q` for any `ε < 1`. -/
theorem expCostH0_le_exponentE1
    {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC : IsSublinearCostSeq C)
    {ε : ℝ} (hε : ε < 1) :
    steinExponentExpCostH0 P Q Γ c C ε ≤ exponentE1 P Q := by
  classical
  have _ := Fintype.ofFinite X; rw [steinExponentExpCostH0_def]; refine sSup_le fun θ hach ↦ ?_
  rw [Set.mem_ofPred_eq, isExpCostH0Achievable_def] at hach; obtain ⟨_, S, hcost, hrate⟩ := hach
  by_cases hX : Subsingleton X
  · exact subexp_highProb_factor_converse P Q hQ Γ (fun n ↦ n) (fun _ ↦ Finset.univ)
      (by simp_rw [(PMF.pi _).sum_toReal_eq_one, sub_self]; exact tendsto_const_nhds)
      (fun _ ↦ {fun _ ↦ 0}) (fun _ ↦ Finset.singleton_nonempty _) (by simp) S
      (fun _ _ _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim _ _)) hε hrate
  have _ : Nontrivial X := not_subsingleton_iff_nontrivial.mp hX
  have hX2 : 2 ≤ Fintype.card X := Fintype.one_lt_card
  let C_set (n : ℕ) : Finset (Fin n → X) := Finset.univ.filter fun x ↦ hammingNorm x ≤ kPrime C n
  have hC_ne (n : ℕ) : (C_set n).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hC_growth : Tendsto (fun n : ℕ ↦ Real.log ((C_set n).card : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      rw [← Real.qaryEntropy_zero (Fintype.card X)]
      exact (Real.qaryEntropy_continuous.tendsto 0).comp (tendsto_kPrime_div hC))
      (Eventually.of_forall fun n ↦ div_nonneg (Real.log_nonneg <|
        by exact_mod_cast Finset.card_pos.mpr (hC_ne n)) (Nat.cast_nonneg n)) ?_
    have hthr : (0 : ℝ) < 1 - 1 / (Fintype.card X : ℝ) := by
      have : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX2
      linarith [one_div_le_one_div_of_le (by norm_num) this]
    filter_upwards [eventually_ge_atTop 1, (tendsto_kPrime_div hC).eventually (ge_mem_nhds hthr)]
      with n hn1 hratio
    have hpos : (0 : ℝ) < ((C_set n).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hC_ne n)
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn1)).mpr <| by
      simpa [mul_comm] using
        (Real.log_le_iff_le_exp hpos).mpr (card_hammingNorm_le_exp_qaryEntropy X hX2 hn1 hratio)
  exact subexp_highProb_factor_converse P Q hQ Γ (fun n ↦ n)
    (fun n ↦ Finset.univ.filter fun u ↦ hammingNorm ((S n).encode u) ≤ kPrime C n)
    (tendsto_one_sub_lowWeight P hc hC (fun n ↦ (S n).encode) hcost) C_set hC_ne hC_growth S
    (fun n u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩) hε hrate

/-! ### 3. Typicality sequence `μ_n`, reachable outputs, and KL bounds -/

private noncomputable def muSeq (n : ℕ) : ℝ := ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1)⁻¹

private lemma muSeq_pos (n : ℕ) : 0 < muSeq n := by dsimp [muSeq]; positivity

private lemma tendsto_muSeq_zero : Tendsto muSeq atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp <| tendsto_atTop_add_const_right _ _ <|
    tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_atTop.mpr fun b ↦
      ⟨(b ^ 2) ^ 2, fun _ hn ↦ Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by nlinarith))⟩

private lemma sqrt4_pow4_le (n : ℕ) : (Nat.sqrt (Nat.sqrt n) : ℝ) ^ 4 ≤ (n : ℝ) := by
  exact_mod_cast calc (Nat.sqrt (Nat.sqrt n)) ^ 4 = ((Nat.sqrt (Nat.sqrt n)) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (by simpa [sq] using Nat.sqrt_le _) 2
    _ ≤ n := by simpa [sq] using Nat.sqrt_le n

private lemma sqrt4_add_one_sq_le (n : ℕ) :
    ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) ^ 2 ≤ 2 * Real.sqrt n + 2 := by
  have hm2 : (Nat.sqrt (Nat.sqrt n) : ℝ) ^ 2 ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (sq_nonneg _), ← pow_mul]; exact Real.sqrt_le_sqrt (sqrt4_pow4_le n)
  nlinarith [sq_nonneg ((Nat.sqrt (Nat.sqrt n) : ℝ) - 1)]

private lemma tendsto_sqrt_div_nat : Tendsto (fun n : ℕ ↦ Real.sqrt n / (n : ℝ)) atTop (𝓝 0) := by
  refine (by simpa only [div_zero, Real.sqrt_zero] using
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sqrt :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0)).congr'
    (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
    div_eq_div_iff (Real.sqrt_pos.mpr hn).ne' hn.ne', one_mul, Real.mul_self_sqrt hn.le]

private lemma tendsto_inv_muSeq_sq_div :
    Tendsto (fun n : ℕ ↦ ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [mul_zero, add_zero, div_zero] using ((tendsto_const_nhds (x := (2 : ℝ))).mul
      tendsto_sqrt_div_nat).add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop)) (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  exact (div_le_div_of_nonneg_right (sqrt4_add_one_sq_le n) (Nat.cast_pos.mpr hn1).le).trans_eq
    (by ring)

private lemma tendsto_const_div_muSeq_sq_mul (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (4 * (muSeq n) ^ 2 * (n : ℝ))) atTop (𝓝 0) :=
  (by simpa using (tendsto_const_nhds (x := c / 4)).mul tendsto_inv_muSeq_sq_div :
    Tendsto (fun n : ℕ ↦ (c / 4) * (((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) ^ 2 / (n : ℝ)))
      atTop (𝓝 0)).congr fun n ↦ by rw [muSeq, inv_pow]; field_simp

private lemma tendsto_mu_kPrime_div {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) (a b d : ℝ) :
    Tendsto (fun n : ℕ ↦ a * muSeq n + ((kPrime C n : ℝ) * b + d) / (n : ℝ)) atTop (𝓝 0) := by
  refine (by simpa only [mul_zero, zero_mul, add_zero] using ((tendsto_const_nhds (x := a)).mul
      tendsto_muSeq_zero).add (((tendsto_kPrime_div hC).mul (tendsto_const_nhds (x := b))).add
        ((tendsto_const_nhds (x := d)).div_atTop tendsto_natCast_atTop_atTop)) :
    Tendsto (fun n : ℕ ↦ a * muSeq n + (((kPrime C n : ℝ) / (n : ℝ)) * b + d / (n : ℝ)))
      atTop (𝓝 0)).congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; field_simp [hn.ne']

private noncomputable def reachOutputs {X Y : Type*} [Finite Y] (Γ : DiscreteChannel X Y) :
    Finset Y := by
  classical
  have _ := Fintype.ofFinite Y; exact Finset.univ.filter fun y : Y ↦ ∀ x : X, 0 < Γ x y

private lemma mem_reachOutputs_iff {X Y : Type*} [Finite Y] (Γ : DiscreteChannel X Y) (y : Y) :
    y ∈ reachOutputs Γ ↔ ∀ x : X, 0 < Γ x y := by
  classical
  have _ := Fintype.ofFinite Y; simp [reachOutputs]

private lemma reachOutputs_nonempty {X Y : Type*} [Zero X] [Finite Y] {Γ : DiscreteChannel X Y}
    (hconn : ¬ HasZeroErrorInputPair Γ) : (reachOutputs Γ).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := (Γ 0).support_nonempty; rw [PMF.mem_support_iff] at hy₀
  exact ⟨y₀, (mem_reachOutputs_iff Γ y₀).mpr fun x ↦
    ((not_hasZeroErrorInputPair_iff Γ).mp hconn y₀).elim (· x) fun hz ↦ absurd (hz 0) hy₀⟩

private lemma eq_zero_of_notMem_reachOutputs {X Y : Type*} [Finite Y] {Γ : DiscreteChannel X Y}
    (hconn : ¬ HasZeroErrorInputPair Γ) {y : Y} (hy : y ∉ reachOutputs Γ) (x : X) : Γ x y = 0 :=
  ((not_hasZeroErrorInputPair_iff Γ).mp hconn y).elim
    (fun h ↦ absurd h ((mem_reachOutputs_iff Γ y).not.mp hy)) (· x)

private lemma exists_min_channel_ratio {X Y : Type*} [Finite X] [DecidableEq X] [Zero X]
    [Finite Y] {Γ : DiscreteChannel X Y} (hconn : ¬ HasZeroErrorInputPair Γ) :
    ∃ γ_Q : ℝ, 0 < γ_Q ∧ γ_Q ≤ 1 ∧ ∀ (n k : ℕ) (x₁ x₂ : Fin n → X) (y : Fin n → Y),
      hammingNorm x₁ ≤ k → hammingNorm x₂ ≤ k →
      γ_Q ^ (2 * k) * (dmcExtend n Γ x₂ y).toReal ≤ (dmcExtend n Γ x₁ y).toReal := by
  have _ := Fintype.ofFinite X; have _ := Fintype.ofFinite Y
  obtain ⟨y₀, hy₀⟩ := reachOutputs_nonempty hconn
  let S : Finset (Y × X × X) := reachOutputs Γ ×ˢ Finset.univ ×ˢ Finset.univ
  have hS : S.Nonempty := ⟨(y₀, 0, 0), Finset.mem_product.mpr
    ⟨hy₀, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  let γ_Q : ℝ := S.inf' hS fun z ↦ (Γ z.2.1 z.1).toReal / (Γ z.2.2 z.1).toReal
  have hγ_pos : 0 < γ_Q := by
    obtain ⟨z, hzS, hzeq⟩ := Finset.exists_mem_eq_inf' hS
      fun z ↦ (Γ z.2.1 z.1).toReal / (Γ z.2.2 z.1).toReal
    have hyz := (mem_reachOutputs_iff Γ z.1).mp (Finset.mem_product.mp hzS).1
    dsimp only [γ_Q]; rw [hzeq]
    exact div_pos (ENNReal.toReal_pos (hyz z.2.1).ne' ((Γ _).apply_ne_top _))
      (ENNReal.toReal_pos (hyz z.2.2).ne' ((Γ _).apply_ne_top _))
  have hγ_le1 : γ_Q ≤ 1 := (Finset.inf'_le (s := S) (b := (y₀, 0, 0)) _ (Finset.mem_product.mpr
    ⟨hy₀, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)).trans_eq <|
    div_self (ENNReal.toReal_pos (((mem_reachOutputs_iff Γ y₀).mp hy₀) 0).ne'
      ((Γ 0).apply_ne_top y₀)).ne'
  refine ⟨γ_Q, hγ_pos, hγ_le1, fun n k x₁ x₂ y hx₁ hx₂ ↦ ?_⟩
  by_cases hy : ∀ i : Fin n, y i ∈ reachOutputs Γ; swap
  · push Not at hy; obtain ⟨i₀, hi₀⟩ := hy
    have hz (x : Fin n → X) : (dmcExtend n Γ x y).toReal = 0 := by
      rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_eq_zero
        (Finset.mem_univ i₀) (by simp [eq_zero_of_notMem_reachOutputs hconn hi₀ (x i₀)])]
    rw [hz x₁, hz x₂, mul_zero]
  let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ x₂ i
  have hD_card : D.card ≤ 2 * k := by
    have hc := (Finset.card_le_card (fun i hi ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, D] at hi ⊢
      by_cases h1 : x₁ i = 0; · right; exact fun h2 ↦ hi (h1.trans h2.symm)
      · left; exact h1 : D ⊆ (Finset.univ.filter fun i ↦ x₁ i ≠ 0) ∪
        (Finset.univ.filter fun i ↦ x₂ i ≠ 0))).trans (Finset.card_union_le _ _)
    simp only [hammingNorm] at hx₁ hx₂; omega
  rw [dmcExtend_apply, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod,
    ENNReal.toReal_prod]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ_pos.le hγ_le1 hD_card)
    (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans ((by
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const] :
      γ_Q ^ D.card * ∏ i : Fin n, (Γ (x₂ i) (y i)).toReal =
        ∏ i : Fin n, ((if i ∈ D then γ_Q else 1) * (Γ (x₂ i) (y i)).toReal)).trans_le <|
      Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by split_ifs <;> linarith)
        ENNReal.toReal_nonneg) fun i _ ↦ ?_)
  by_cases hi : i ∈ D
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    exact (le_div_iff₀ (ENNReal.toReal_pos (((mem_reachOutputs_iff Γ (y i)).mp (hy i))
      (x₂ i)).ne' ((Γ _).apply_ne_top _))).mp <| Finset.inf'_le (s := S)
      (b := (y i, x₁ i, x₂ i)) _ (Finset.mem_product.mpr ⟨hy i,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, one_mul, show x₁ i = x₂ i from by
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)]

private lemma exists_min_channel_reach_prob {X Y : Type*} [Finite X] [Zero X] [Finite Y]
    {Γ : DiscreteChannel X Y} (hconn : ¬ HasZeroErrorInputPair Γ) :
    ∃ γ_min : ℝ, 0 < γ_min ∧ γ_min ≤ 1 ∧
      ∀ (x : X) (y : Y), y ∈ reachOutputs Γ → γ_min ≤ (Γ x y).toReal := by
  classical
  have _ := Fintype.ofFinite X; have _ := Fintype.ofFinite Y
  obtain ⟨y₀, hy₀⟩ := reachOutputs_nonempty hconn
  let S : Finset (X × Y) := Finset.univ ×ˢ reachOutputs Γ
  have hS : S.Nonempty := ⟨(0, y₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hy₀⟩⟩
  refine ⟨S.inf' hS fun xy ↦ (Γ xy.1 xy.2).toReal, ?_, ?_, fun x y hy ↦
    Finset.inf'_le (s := S) (b := (x, y)) _ (Finset.mem_product.mpr ⟨Finset.mem_univ x, hy⟩)⟩
  · obtain ⟨xy, hxyS, hxyeq⟩ := Finset.exists_mem_eq_inf' hS fun xy ↦ (Γ xy.1 xy.2).toReal
    exact hxyeq ▸ ENNReal.toReal_pos
      ((mem_reachOutputs_iff Γ xy.2).mp (Finset.mem_product.mp hxyS).2 xy.1).ne'
      ((Γ xy.1).apply_ne_top xy.2)
  · exact (Finset.inf'_le (s := S) (b := ((0 : X), y₀)) (fun xy : X × Y ↦ (Γ xy.1 xy.2).toReal)
      (Finset.mem_product.mpr ⟨Finset.mem_univ 0, hy₀⟩)).trans
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (Γ 0) y₀))

private lemma log_pi_ratio_le_of_strongTypical {α : Type*} [Fintype α]
    (μ R : PMF α) (hR : ∀ a : α, 0 < R a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {δ : ℝ}, 0 ≤ δ → ∀ {w : Fin n → α},
      w ∈ strongTypicalFinset n μ δ →
      Real.log ((PMF.pi (fun _ : Fin n ↦ μ) w).toReal /
          (PMF.pi (fun _ : Fin n ↦ R) w).toReal) ≤
        (n : ℝ) * (discreteKLDiv μ.toProbDist R.toProbDist + (Fintype.card α : ℝ) * M * δ) := by
  classical
  let M : ℝ := ∑ a : α, if μ a = 0 then 0 else |Real.log ((μ a).toReal / (R a).toReal)|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  refine ⟨M, hM0, fun {n} hn {δ} hδ {w} hw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ_pos (i : Fin n) : 0 < (μ (w i)).toReal := ENNReal.toReal_pos (fun h0 ↦ by
    have hcard := ((mem_strongTypicalFinset_iff hn).mp hw).1 (w i) h0
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ w j = w i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    rw [Finset.card_eq_zero.mp hcard] at hmem; simp at hmem) (μ.apply_ne_top _)
  have hlog : Real.log ((PMF.pi (fun _ : Fin n ↦ μ) w).toReal /
      (PMF.pi (fun _ : Fin n ↦ R) w).toReal) = (n : ℝ) * ∑ a : α,
      (empiricalTypePMF hn w a).toReal * Real.log ((μ a).toReal / (R a).toReal) := by
    rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.prod_div_distrib, Real.log_prod fun i _ ↦ (div_pos (hμ_pos i)
        (ENNReal.toReal_pos (hR _).ne' (R.apply_ne_top _))).ne',
      Finset.mul_sum, ← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) w]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul, toReal_empiricalTypePMF_apply]
    ring_nf; rw [mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
  have hmem_typ := (mem_strongTypicalFinset_iff_empiricalTypePMF hn).mp hw
  rw [hlog]; refine mul_le_mul_of_nonneg_left ?_ hn_pos.le; rw [discreteKLDiv_eq_sum]
  refine (Finset.sum_le_sum (g := fun a ↦ μ.toProbDist a *
      Real.log (μ.toProbDist a / R.toProbDist a) + M * δ) fun a _ ↦ ?_).trans_eq ?_
  · by_cases ha : μ a = 0; · simp [PMF.toProbDist_apply, ha, mul_nonneg hM0 hδ]
    have hMb : |Real.log ((μ a).toReal / (R a).toReal)| ≤ M := by
      simpa [ha] using Finset.single_le_sum (f := fun b : α ↦
        if μ b = 0 then 0 else |Real.log ((μ b).toReal / (R b).toReal)|)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ a)
    have hsub : ((empiricalTypePMF hn w a).toReal - (μ a).toReal) *
        Real.log ((μ a).toReal / (R a).toReal) ≤ M * δ := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact (mul_le_mul (hmem_typ.2 a ha) hMb (abs_nonneg _) hδ).trans_eq (mul_comm _ _)
    simp only [PMF.toProbDist_apply]; linarith
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma klDiv_le_of_support_log_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Ptilde Q : PMF α) (hsupp : Ptilde.support ⊆ Q.support)
    {B : ℝ} (hB : ∀ a : α, Ptilde a ≠ 0 → Real.log ((Ptilde a).toReal / (Q a).toReal) ≤ B) :
    klDiv Ptilde.toMeasure Q.toMeasure ≤ ENNReal.ofReal B := by
  have _ := Fintype.ofFinite α
  rw [(klDiv_pmf_eq_ofReal_discreteKLDiv_of_support hsupp).1, discreteKLDiv_eq_sum]
  refine ENNReal.ofReal_le_ofReal <| (Finset.sum_le_sum (g := fun a ↦ Ptilde.toProbDist a * B)
    fun a _ ↦ ?_).trans_eq ?_
  · by_cases ha : Ptilde a = 0; · simp [PMF.toProbDist_apply, ha]
    exact mul_le_mul_of_nonneg_left (hB a ha) (Ptilde.toProbDist_nonneg a)
  · simp only [PMF.toProbDist_apply]; rw [← Finset.sum_mul, Ptilde.sum_toReal_eq_one, one_mul]

private noncomputable def condPMF {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    {S : ℝ} (hS : 0 < S) (hsum : ∑ a : α, w a = S) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a / S)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (hw0 a) hS.le,
      ← Finset.sum_div, hsum, div_self hS.ne', ENNReal.ofReal_one]

private lemma condPMF_toReal {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    {S : ℝ} (hS : 0 < S) (hsum : ∑ a : α, w a = S) (a : α) :
    (condPMF w hw0 hS hsum a).toReal = w a / S := by
  simp [condPMF, ENNReal.toReal_ofReal (div_nonneg (hw0 a) hS.le)]

/-! ### 4. Converse for `E₃` under expected cost under both hypotheses (Case 2) -/

/-- **Converse for `E₃` under expected cost under both hypotheses in Case 2** (`eq:IIId` upper
bound): when `¬ HasZeroErrorInputPair Γ`, `Q` has full support, `hc : IsZeroCostFn c`,
`hC : IsSublinearCostSeq C`, and `ε < 1`, `steinExponentExpCostBoth P Q Γ c C ε ≤ exponentE3 P Q`.
-/
theorem expCostBoth_case2_le_exponentE3
    {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c)
    {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ} (hε : ε < 1) :
    steinExponentExpCostBoth P Q Γ c C ε ≤ exponentE3 P Q := by
  classical
  have _ := Fintype.ofFinite X; rw [steinExponentExpCostBoth_def]; refine sSup_le fun θ hach ↦ ?_
  rw [Set.mem_ofPred_eq, isExpCostBothAchievable_def] at hach
  obtain ⟨_, S, hcostP, hcostQ, hrate⟩ := hach
  by_cases hX : Subsingleton X
  · exact (subsingleton_input_converse_snd P Q hQ Γ S hε hrate).trans
      (klDiv_snd_le_exponentE3 P Q)
  have _ : Nontrivial X := not_subsingleton_iff_nontrivial.mp hX
  obtain ⟨μ, hμ_fst, hμ_snd, _, hE3_real, hD_nn⟩ := exists_isMin_exponentE3 P Q hQ
  set D : ℝ := discreteKLDiv μ.toProbDist Q.toProbDist
  obtain ⟨γ_Q, hγQ_pos, _, hγQ_bound⟩ := exists_min_channel_ratio hconn
  obtain ⟨M_KL, hM_nn, hM_bound⟩ := log_pi_ratio_le_of_strongTypical μ Q hQ
  have hach_iff := (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
    (fun n ↦ typeIIError_le_one Q Γ (S n))).mp hrate
  let ε' : ℝ := (max ε 0 + 1) / 2; let η : ℝ := (1 - ε') / 2
  have hε_lt_ε' : ε < ε' := by dsimp [ε']; linarith [le_max_left ε 0, max_lt hε zero_lt_one]
  have hη_pos : 0 < η := by dsimp [η, ε']; linarith [max_lt hε zero_lt_one]
  let U_tilde (n : ℕ) :=
    Finset.univ.filter fun u : Fin n → U ↦ hammingNorm ((S n).encode u) ≤ kPrime C n
  let W (n : ℕ) := strongTypicalFinset n μ (muSeq n)
  let δ_P (n : ℕ) := 1 - ∑ u ∈ U_tilde n, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal
  let δ_Q (n : ℕ) := 1 - ∑ u ∈ U_tilde n, (PMF.pi (fun _ : Fin n ↦ Q.map Prod.fst) u).toReal
  let δ_typ (n : ℕ) := (Fintype.card (U × V) : ℝ) / (4 * (muSeq n) ^ 2 * (n : ℝ))
  have hδ_lim : Tendsto (fun n ↦ δ_P n + δ_Q n + δ_typ n) atTop (𝓝 0) := by
    simpa only [add_zero] using ((tendsto_one_sub_lowWeight P hc hC (fun n ↦ (S n).encode)
      hcostP).add (tendsto_one_sub_lowWeight Q hc hC (fun n ↦ (S n).encode) hcostQ)).add
      (tendsto_const_div_muSeq_sq_mul (Fintype.card (U × V) : ℝ))
  let F_n (n : ℕ) : Finset (((Fin n → U) × (Fin n → V)) × (Fin n → Y)) := Finset.univ.filter
    fun z ↦ z.1.1 ∈ U_tilde n ∧ (fun i ↦ (z.1.1 i, z.1.2 i)) ∈ W n ∧ (S n).decode z.1.2 z.2 = 0
  let Δ (n : ℕ) : ℝ := ∑ z ∈ F_n n, (schemeJointPMF μ Γ (S n) z).toReal
  have hΔ_ge {n : ℕ} (hn1 : 1 ≤ n) :
      γ_Q ^ (2 * kPrime C n) * (1 - typeIError P Γ (S n) - δ_P n - δ_Q n - δ_typ n) ≤ Δ n := by
    let pV (v : Fin n → V) := (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) v).toReal
    let t (u : Fin n → U) (v : Fin n → V) := if (fun i ↦ (u i, v i)) ∈ W n then
      (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal else 0
    let q (u : Fin n → U) (v : Fin n → V) :=
      (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal
    let g (v : Fin n → V) (u : Fin n → U) :=
      accProb (dmcExtend n Γ) (S n).decode v ((S n).encode u)
    let P_acc (v : Fin n → V) := ∑ u' ∈ U_tilde n, q u' v * g v u'
    let M_μ (v : Fin n → V) := ∑ u ∈ U_tilde n, t u v
    let Δ_μ (v : Fin n → V) := ∑ u ∈ U_tilde n, t u v * g v u
    have hΔ_eq : Δ n = ∑ v : Fin n → V, Δ_μ v := by
      dsimp only [Δ, Δ_μ, g, t]
      rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [← Finset.univ_inter (U_tilde n), ← Finset.sum_ite_mem]
        exact Finset.sum_congr rfl fun u _ ↦ by
          by_cases hu : u ∈ U_tilde n <;> by_cases hw : (fun i ↦ (u i, v i)) ∈ W n <;>
            simp [hu, hw, accProb, Finset.mul_sum, schemeJointPMF_apply, mul_ite]
    have hP_acc_le v : P_acc v ≤ pV v := (Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_right
      ENNReal.toReal_nonneg (accProb_le_one _ _ _ _)).trans
      (sum_subset_pi_prod_snd_le P (U_tilde n) v)
    have hM_le v : M_μ v ≤ pV v := ((Finset.sum_le_sum fun _ _ ↦ by
      dsimp [t]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans
      (sum_subset_pi_prod_snd_le μ (U_tilde n) v)).trans_eq (by dsimp [pV]; rw [hμ_snd])
    have hpoint_v v : γ_Q ^ (2 * kPrime C n) * (M_μ v + P_acc v - pV v) ≤ Δ_μ v := by
      have ht_nn u : 0 ≤ t u v := by dsimp [t]; split_ifs <;> positivity
      have hΔnn : 0 ≤ Δ_μ v :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (ht_nn _) (accProb_nonneg _ _ _ _)
      by_cases h0 : pV v = 0
      · have := h0 ▸ hM_le v; have := h0 ▸ hP_acc_le v
        exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hγQ_pos.le _) (by linarith)).trans hΔnn
      have hmul_le : γ_Q ^ (2 * kPrime C n) * (M_μ v * P_acc v) ≤ pV v * Δ_μ v := by
        rw [show M_μ v * P_acc v = ∑ u ∈ U_tilde n, ∑ u' ∈ U_tilde n, t u v * q u' v * g v u' by
          dsimp only [M_μ, P_acc]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
          Finset.mul_sum]
        refine (Finset.sum_le_sum (g := fun u ↦ ∑ u' ∈ U_tilde n, t u v * q u' v * g v u)
          fun u hu ↦ ?_).trans ?_
        · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u' hu' ↦ ?_
          have hγg : γ_Q ^ (2 * kPrime C n) * g v u' ≤ g v u := by
            simp only [g, accProb, Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
            split_ifs
            · exact hγQ_bound n (kPrime C n) _ _ y (Finset.mem_filter.mp hu).2
                (Finset.mem_filter.mp hu').2
            · rw [mul_zero]
          exact (mul_le_mul_of_nonneg_left hγg (mul_nonneg (ht_nn u)
            ENNReal.toReal_nonneg)).trans_eq' (by ring)
        · refine (Eq.le ?_).trans
            (mul_le_mul_of_nonneg_right (sum_subset_pi_prod_snd_le P (U_tilde n) v) hΔnn)
          simp only [Δ_μ, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsq : pV v * (M_μ v + P_acc v - pV v) ≤ M_μ v * P_acc v := by
        nlinarith [hM_le v, hP_acc_le v]
      exact (mul_le_mul_iff_of_pos_left (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))).mp <|
        ((mul_le_mul_of_nonneg_left hsq (pow_nonneg hγQ_pos.le _)).trans_eq' (by ring)).trans
          hmul_le
    have hsum_Pacc : 1 - typeIError P Γ (S n) - δ_P n ≤ ∑ v : Fin n → V, P_acc v := by
      have htot := Finset.sum_add_sum_compl (U_tilde n) fun u ↦ ∑ v : Fin n → V, q u v * g v u
      rw [← jointErrorProb_zero_eq_sum_accProb, ← one_sub_typeIError] at htot
      have hc : ∑ u ∈ (U_tilde n)ᶜ, ∑ v : Fin n → V, q u v * g v u ≤ δ_P n :=
        (Finset.sum_le_sum fun u _ ↦ (Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_right
          ENNReal.toReal_nonneg (accProb_le_one _ _ _ _)).trans_eq
          (sum_pi_prod_fst P n u)).trans_eq (one_sub_sum_pmf_eq_compl _ _).symm
      rw [show ∑ v, P_acc v = ∑ u ∈ U_tilde n, ∑ v, q u v * g v u from Finset.sum_comm]; linarith
    have hsum_M : 1 - δ_Q n - δ_typ n ≤ ∑ v : Fin n → V, M_μ v := by
      let qμ (u : Fin n → U) (v : Fin n → V) :=
        (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal
      have htot : ∑ u, ∑ v, qμ u v = 1 := by
        simp_rw [qμ, sum_pi_prod_fst, hμ_fst]; exact (PMF.pi _).sum_toReal_eq_one
      have hA : ∑ u ∈ (U_tilde n)ᶜ, ∑ v, qμ u v = δ_Q n := by
        simp_rw [qμ, sum_pi_prod_fst, hμ_fst]; exact (one_sub_sum_pmf_eq_compl _ _).symm
      let eqv : ((Fin n → U) × (Fin n → V)) ≃ (Fin n → U × V) :=
        ⟨fun uv i ↦ (uv.1 i, uv.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
          fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      have hB : ∑ u ∈ U_tilde n, ∑ v, (qμ u v - t u v) ≤ δ_typ n :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by dsimp [t, qμ]; split_ifs <;>
            [rw [sub_self]; exact ENNReal.toReal_nonneg.trans_eq (sub_zero _).symm]).trans <|
          (show ∑ u, ∑ v, (qμ u v - t u v) = ∑ w : Fin n → U × V,
              if w ∉ W n then (PMF.pi (fun _ : Fin n ↦ μ) w).toReal else 0 from by
            symm; rw [← eqv.sum_comp, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              dsimp [qμ, t, eqv]; split_ifs <;> ring) ▸ sum_notMem_strongTypicalFinset_le hn1 μ
                (muSeq_pos n)
      rw [← Finset.sum_add_sum_compl (U_tilde n) fun u ↦ ∑ v, qμ u v] at htot
      simp only [Finset.sum_sub_distrib] at hB
      rw [show ∑ v, M_μ v = ∑ u ∈ U_tilde n, ∑ v, t u v from Finset.sum_comm]; linarith
    have hpV_sum : ∑ v : Fin n → V, pV v = 1 := (PMF.pi _).sum_toReal_eq_one
    rw [hΔ_eq]; refine (mul_le_mul_of_nonneg_left (by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith)
      (pow_nonneg hγQ_pos.le _)).trans
      ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun v _ ↦ hpoint_v v))
  let err_E3 (n : ℕ) : ℝ := (Fintype.card (U × V) : ℝ) * M_KL * muSeq n +
    ((kPrime C n : ℝ) * (2 * -Real.log γ_Q) + (-Real.log η + Real.log 2)) / (n : ℝ)
  have herr_tendsto : Tendsto err_E3 atTop (𝓝 0) := by
    simpa only [err_E3] using tendsto_mu_kPrime_div hC ((Fintype.card (U × V) : ℝ) * M_KL)
      (2 * -Real.log γ_Q) (-Real.log η + Real.log 2)
  have hβ_bound : ∀ᶠ n : ℕ in atTop, 0 < typeIIError Q Γ (S n) ∧
      -Real.log (typeIIError Q Γ (S n)) ≤ (n : ℝ) * (D + err_E3 n) := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_lt_of_limsup_lt (hach_iff.1.trans_lt hε_lt_ε')
        (isBoundedUnder_of ⟨1, fun n ↦ typeIError_le_one P Γ (S n)⟩),
      hδ_lim.eventually (gt_mem_nhds hη_pos)] with n hn1 hnα hnδ
    let _ : MeasurableSpace (((Fin n → U) × (Fin n → V)) × (Fin n → Y)) := ⊤
    let _ : MeasurableSingletonClass (((Fin n → U) × (Fin n → V)) × (Fin n → Y)) :=
      ⟨fun _ ↦ trivial⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hΔ_lb : γ_Q ^ (2 * kPrime C n) * η ≤ Δ n := (mul_le_mul_of_nonneg_left
      (by dsimp [η] at hnα hnδ ⊢; linarith) (pow_nonneg hγQ_pos.le _)).trans (hΔ_ge hn1)
    have hΔ_pos : 0 < Δ n := lt_of_lt_of_le (mul_pos (pow_pos hγQ_pos _) hη_pos) hΔ_lb
    let Ptilde := condPMF (fun z ↦ if z ∈ F_n n then (schemeJointPMF μ Γ (S n) z).toReal else 0)
      (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hΔ_pos
      (by rw [Finset.sum_ite_mem, Finset.univ_inter])
    let Qjoint := schemeJointPMF Q Γ (S n)
    have hsupp : Ptilde.support ⊆ Qjoint.support := fun z hz ↦ by
      rw [PMF.mem_support_iff] at hz ⊢; rw [schemeJointPMF_apply, mul_ne_zero_iff]
      by_cases hzF : z ∈ F_n n
      · have hμ_nz : schemeJointPMF μ Γ (S n) z ≠ 0 :=
          fun h0 ↦ hz <| by simp [Ptilde, condPMF, hzF, h0]
        rw [schemeJointPMF_apply, mul_ne_zero_iff] at hμ_nz
        exact ⟨by rw [PMF.pi_apply, Finset.prod_ne_zero_iff]; exact fun _ _ ↦ (hQ _).ne', hμ_nz.2⟩
      exact absurd (by simp [Ptilde, condPMF, hzF]) hz
    have hkl_bound : klDiv Ptilde.toMeasure Qjoint.toMeasure ≤ ENNReal.ofReal
        ((n : ℝ) * (D + (Fintype.card (U × V) : ℝ) * M_KL * muSeq n) - Real.log (Δ n)) := by
      refine klDiv_le_of_support_log_le Ptilde Qjoint hsupp fun ⟨⟨u, v⟩, y⟩ hz ↦ ?_
      have hzF : ((u, v), y) ∈ F_n n := by by_contra h; exact hz (by simp [Ptilde, condPMF, h])
      have hμ_nz : schemeJointPMF μ Γ (S n) ((u, v), y) ≠ 0 :=
        fun h0 ↦ hz <| by simp [Ptilde, condPMF, hzF, h0]
      rw [schemeJointPMF_apply, mul_ne_zero_iff] at hμ_nz
      have hK_pos := ENNReal.toReal_pos hμ_nz.2 ((dmcExtend n Γ _).apply_ne_top _)
      have hQ_pi_pos := ENNReal.toReal_pos
        (by rw [PMF.pi_apply, Finset.prod_ne_zero_iff]; exact fun _ _ ↦ (hQ _).ne')
        ((PMF.pi (fun _ : Fin n ↦ Q)).apply_ne_top fun i ↦ (u i, v i))
      have hμ_pi_pos := ENNReal.toReal_pos hμ_nz.1 ((PMF.pi _).apply_ne_top _)
      rw [show (Ptilde ((u, v), y)).toReal / (Qjoint ((u, v), y)).toReal =
          ((PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal /
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal) / Δ n by
          rw [condPMF_toReal]; simp only [hzF, ↓reduceIte, Qjoint, schemeJointPMF_apply,
            ENNReal.toReal_mul]; field_simp [hK_pos.ne', hQ_pi_pos.ne', hΔ_pos.ne'],
        Real.log_div (div_pos hμ_pi_pos hQ_pi_pos).ne' hΔ_pos.ne']
      exact sub_le_sub_right (hM_bound hn1 (muSeq_pos n).le (Finset.mem_filter.mp hzF).2.2.1) _
    have hPtilde_F : Ptilde.toMeasure.real (F_n n : Set _) = 1 := by
      rw [pmf_measureReal_finset]; simp_rw [Ptilde, condPMF_toReal]
      rw [← Finset.sum_div, Finset.sum_ite_mem, Finset.inter_self, div_self hΔ_pos.ne']
    have hstein := Statistics.stein_converse_nonasymptotic Ptilde.toMeasure Qjoint.toMeasure
      (Set.toFinite _).measurableSet (klDiv_pmf_ne_top_of_support hsupp)
      (by rw [hPtilde_F]; exact zero_lt_one)
    have hQ_F_le : Qjoint.toMeasure.real (F_n n : Set _) ≤ typeIIError Q Γ (S n) := by
      rw [typeIIError_def, jointErrorProb_eq_measureReal]
      exact measureReal_mono fun _ hz ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2.2.2
    have hlogΔ_le : -Real.log (Δ n) ≤ (2 * kPrime C n : ℝ) * (-Real.log γ_Q) - Real.log η := by
      have h1 := Real.log_le_log (mul_pos (pow_pos hγQ_pos _) hη_pos) hΔ_lb
      rw [Real.log_mul (pow_pos hγQ_pos _).ne' hη_pos.ne', Real.log_pow] at h1
      push_cast at h1; linarith
    have hΔ_le1 : Δ n ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      ENNReal.toReal_nonneg).trans_eq (schemeJointPMF μ Γ (S n)).sum_toReal_eq_one
    have hkl_toReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_bound).trans_eq
      (ENNReal.toReal_ofReal <| sub_nonneg.mpr <| (Real.log_nonpos hΔ_pos.le hΔ_le1).trans <|
        mul_nonneg hn_pos.le (add_nonneg hD_nn (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM_nn)
          (muSeq_pos n).le)))
    refine ⟨lt_of_lt_of_le hstein.1 hQ_F_le, ?_⟩
    have hlogQ := neg_le_neg (Real.log_le_log hstein.1 hQ_F_le)
    have hst := hstein.2; rw [hPtilde_F, one_mul] at hst
    rw [show (n : ℝ) * (D + err_E3 n) = (n : ℝ) * (D + (Fintype.card (U × V) : ℝ) * M_KL *
        muSeq n) + ((2 * kPrime C n : ℝ) * (-Real.log γ_Q) - Real.log η) + Real.log 2 by
      dsimp [err_E3]; field_simp [hn_pos.ne']; ring]; linarith
  rw [hE3_real]; exact le_ofReal_of_eventually_neg_log_le (hach_iff.2) herr_tendsto hβ_bound

/-! ### 5. Converse for `E₂` under expected cost under `H = 0` (Theorem 3, Case 2) -/

private lemma toMeasure_pmf_pi {ι α : Type*} [Fintype ι] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : ι → PMF α) :
    (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := Measure.ext_of_singleton fun _ ↦
  by simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.pi_singleton,
    PMF.pi_apply]

private lemma klDiv_channelJointPMF_eq {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ₁ μ₂ : PMF α) (κ₁ κ₂ : DiscreteChannel α β) :
    klDiv (channelJointPMF μ₁ κ₁).toMeasure (channelJointPMF μ₂ κ₂).toMeasure =
      klDiv μ₁.toMeasure μ₂.toMeasure +
        ∫⁻ a, klDiv (κ₁ a).toMeasure (κ₂ a).toMeasure ∂μ₁.toMeasure := by
  have _ := Fintype.ofFinite α
  let mkK (κ : DiscreteChannel α β) : Kernel α β := ⟨fun a ↦ (κ a).toMeasure, .of_discrete⟩
  have hMK (κ) : IsMarkovKernel (mkK κ) :=
    ⟨fun _ ↦ by change IsProbabilityMeasure (κ _).toMeasure; infer_instance⟩
  have hcomp (μ : PMF α) (κ : DiscreteChannel α β) :
      (channelJointPMF μ κ).toMeasure = μ.toMeasure ⊗ₘ mkK κ := Measure.ext_of_singleton
    fun ⟨a, b⟩ ↦ by
      have _ := hMK κ
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), channelJointPMF_apply,
        Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype, Finset.sum_eq_single
          a (fun x _ ha' ↦ by simp [show Prod.mk x ⁻¹' {(a, b)} = ∅ from by ext; simp [ha']])
          (fun h ↦ absurd (Finset.mem_univ a) h)]
      simp [mkK, show Prod.mk a ⁻¹' {(a, b)} = ({b} : Set β) from by ext; simp,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
  have _ := hMK κ₁; have _ := hMK κ₂
  rw [hcomp μ₁ κ₁, hcomp μ₂ κ₂]; exact TauCeti.klDiv_compProd_eq_add_lintegral

private lemma pmf_sum_toNNReal {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∑ i : ι, (p i).toNNReal = 1 := by
  rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]; exact p.sum_toReal_eq_one

private lemma pmf_bind_toMeasure {ι β : Type*} [Fintype ι] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF ι) (K : ι → PMF β) :
    (p.bind K).toMeasure = ∑ i : ι, (p i).toNNReal • (K i).toMeasure := Measure.ext_of_singleton
  fun _ ↦ by simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bind_apply,
    tsum_fintype, ENNReal.coe_toNNReal (p.apply_ne_top _), ENNReal.smul_def]

private lemma klDiv_pmf_weighted_le {ι β : Type*} [Fintype ι] [MeasurableSpace β]
    (p : PMF ι) (μ ν : ι → Measure β) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    {B : ℝ≥0∞} (h : ∀ i, p i ≠ 0 → klDiv (μ i) (ν i) ≤ B) :
    klDiv (∑ i : ι, (p i).toNNReal • μ i) (∑ i : ι, (p i).toNNReal • ν i) ≤ B :=
  (klDiv_finset_sum_le (pmf_sum_toNNReal p)).trans <|
    (Finset.sum_le_sum (g := fun i ↦ (p i : ℝ≥0∞) * B) fun i _ ↦ by
      rw [ENNReal.coe_toNNReal (p.apply_ne_top i)]
      by_cases hi : p i = 0; · simp [hi]
      exact mul_le_mul_of_nonneg_left (h i hi) bot_le).trans_eq <| by
    rw [← Finset.sum_mul, show ∑ i : ι, p i = 1 from by simpa [tsum_fintype] using p.tsum_coe,
      one_mul]

private lemma klDiv_bind_bind_le {ι₁ ι₂ β : Type*} [Finite ι₁] [Finite ι₂] [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p₁ : PMF ι₁) (p₂ : PMF ι₂)
    (K₁ : ι₁ → PMF β) (K₂ : ι₂ → PMF β) {B : ℝ≥0∞}
    (hB : ∀ i j, p₁ i ≠ 0 → p₂ j ≠ 0 → klDiv (K₁ i).toMeasure (K₂ j).toMeasure ≤ B) :
    klDiv (p₁.bind K₁).toMeasure (p₂.bind K₂).toMeasure ≤ B := by
  classical
  have _ := Fintype.ofFinite ι₁; have _ := Fintype.ofFinite ι₂
  rw [pmf_bind_toMeasure, ← one_smul ℝ≥0 (p₂.bind K₂).toMeasure, ← pmf_sum_toNNReal p₁,
    Finset.sum_smul]
  refine klDiv_pmf_weighted_le p₁ _ _ fun i hi ↦ ?_
  rw [← one_smul ℝ≥0 (K₁ i).toMeasure, ← pmf_sum_toNNReal p₂, Finset.sum_smul, pmf_bind_toMeasure]
  exact klDiv_pmf_weighted_le p₂ _ _ fun j hj ↦ hB i j hi hj

private lemma klDiv_dmcExtend_le_of_hammingNorm {X Y : Type*} [Zero X] [DecidableEq X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) {D_ch γ_min : ℝ} (hDch_nn : 0 ≤ D_ch)
    (hγ_pos : 0 < γ_min) (hγ_le1 : γ_min ≤ 1)
    (hch_all : ∀ xHat : X, klDiv (Γ 0).toMeasure (Γ xHat).toMeasure ≤ ENNReal.ofReal D_ch)
    (hγ_bound : ∀ x y, y ∈ reachOutputs Γ → γ_min ≤ (Γ x y).toReal)
    {n k : ℕ} (x₁ x₂ : Fin n → X) (hx : hammingNorm x₁ ≤ k) :
    klDiv (dmcExtend n Γ x₁).toMeasure (dmcExtend n Γ x₂).toMeasure ≤
      ENNReal.ofReal ((n : ℝ) * D_ch + (k : ℝ) * (-Real.log γ_min)) := by
  rw [dmcExtend_apply, dmcExtend_apply, toMeasure_pmf_pi, toMeasure_pmf_pi,
    InformationTheory.klDiv_pi_eq_sum]
  refine (Finset.sum_le_sum (g := fun i ↦ ENNReal.ofReal D_ch +
      if x₁ i ≠ 0 then ENNReal.ofReal (-Real.log γ_min) else 0) fun i _ ↦ ?_).trans ?_
  · by_cases hi : x₁ i = 0; · simpa [hi] using hch_all (x₂ i)
    simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]
    have hsup := support_subset_of_not_hasZeroErrorInputPair hconn (x₁ i) (x₂ i)
    refine (klDiv_le_of_support_log_le _ _ hsup fun y hy ↦ ?_).trans le_add_self
    have hy' := (PMF.mem_support_iff _ _).mp (hsup hy)
    have h2 := hγ_bound (x₂ i) y ((mem_reachOutputs_iff Γ y).mpr fun x ↦
      ((not_hasZeroErrorInputPair_iff Γ).mp hconn y).elim (· x) fun hz ↦ absurd (hz _) hy')
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (div_pos (ENNReal.toReal_pos (by rwa [← PMF.mem_support_iff])
      ((Γ _).apply_ne_top y)) (hγ_pos.trans_le h2)) (div_le_div₀ zero_le_one (by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)) hγ_pos h2)
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) bot_le)).trans_eq
      ?_
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (Nat.cast_nonneg k), ← ENNReal.ofReal_add
      (mul_nonneg (Nat.cast_nonneg n) hDch_nn) (mul_nonneg (Nat.cast_nonneg k) (neg_nonneg.mpr
        (Real.log_nonpos hγ_pos.le hγ_le1)))]

private lemma expCostH0_D_set_mass_lb {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) {n : ℕ} (hn1 : 1 ≤ n)
    (S : DetectionScheme U V X Y n n) (U_tilde : Finset (Fin n → U)) {μ_n η : ℝ}
    (hμ : 0 < μ_n) (hη1 : η < 1) (D_n : Finset ((Fin n → U) × (Fin n → V)))
    (hDn : ∀ uv, uv ∈ D_n ↔ uv.1 ∈ U_tilde ∧ uv.2 ∈ strongTypicalFinset n (P.map Prod.snd) μ_n ∧
      η ≤ accProb (dmcExtend n Γ) S.decode uv.2 (S.encode uv.1)) :
    1 - (1 - ∑ u ∈ U_tilde, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) -
        (Fintype.card V : ℝ) / (4 * μ_n ^ 2 * (n : ℝ)) - typeIError P Γ S / (1 - η) ≤
      ∑ uv ∈ D_n, (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (uv.1 i, uv.2 i)).toReal := by
  classical
  let qP (uv : (Fin n → U) × (Fin n → V)) :=
    (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (uv.1 i, uv.2 i)).toReal
  let g (uv : (Fin n → U) × (Fin n → V)) := accProb (dmcExtend n Γ) S.decode uv.2 (S.encode uv.1)
  let T := strongTypicalFinset n (P.map Prod.snd) μ_n
  have hB1 : (∑ uv : (Fin n → U) × (Fin n → V), if uv.1 ∉ U_tilde then qP uv else 0) =
      1 - ∑ u ∈ U_tilde, (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl (g := fun u ↦ if u ∈ U_tildeᶜ then ∑ v, qP (u, v) else 0)
      fun u _ ↦ by by_cases h : u ∈ U_tilde <;> simp [h]).trans ?_
    simp_rw [qP, sum_pi_prod_fst]; rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact (one_sub_sum_pmf_eq_compl _ _).symm
  have hB2 : (∑ uv : (Fin n → U) × (Fin n → V), if uv.2 ∉ T then qP uv else 0) ≤
      (Fintype.card V : ℝ) / (4 * μ_n ^ 2 * (n : ℝ)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_congr rfl (g := fun v ↦ if v ∉ T then ∑ u, qP (u, v) else 0)
      fun v _ ↦ by by_cases h : v ∈ T <;> simp [h]).trans_le ?_
    simp_rw [qP, sum_pi_prod_snd]; exact sum_notMem_strongTypicalFinset_le hn1 (P.map Prod.snd) hμ
  have hB3 : ∑ uv, qP uv * (1 - g uv) / (1 - η) = typeIError P Γ S / (1 - η) := by
    rw [← Finset.sum_div]; congr 1
    simp_rw [mul_sub, mul_one, Fintype.sum_prod_type, Finset.sum_sub_distrib]
    rw [show ∑ u, ∑ v, qP (u, v) = 1 from (Fintype.sum_prod_type qP).symm.trans
      (sum_pi_prod_eq_one P n), ← jointErrorProb_zero_eq_sum_accProb, ← one_sub_typeIError]
    ring
  have hterm (uv) : 0 ≤ qP uv * (1 - g uv) / (1 - η) := div_nonneg (mul_nonneg
    ENNReal.toReal_nonneg (sub_nonneg.mpr (accProb_le_one _ _ _ _))) (sub_pos.mpr hη1).le
  have hcompl : ∑ uv ∈ D_nᶜ, qP uv ≤ (∑ uv, if uv.1 ∉ U_tilde then qP uv else 0) +
      (∑ uv, if uv.2 ∉ T then qP uv else 0) + ∑ uv, qP uv * (1 - g uv) / (1 - η) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun uv huv ↦ ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun uv ↦
      by have := hterm uv; split_ifs <;> linarith [show 0 ≤ qP uv from ENNReal.toReal_nonneg])
    by_cases h1 : uv.1 ∈ U_tilde <;> by_cases h2 : uv.2 ∈ T
    · have h3 : g uv < η :=
        not_le.mp fun h3 ↦ (hDn uv).not.mp (Finset.mem_compl.mp huv) ⟨h1, h2, h3⟩
      have h4 : qP uv ≤ qP uv * (1 - g uv) / (1 - η) := (le_div_iff₀ (sub_pos.mpr hη1)).mpr
        (mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg)
      simp [h1, h2, h4]
    all_goals simp [h1, h2]; linarith [hterm uv, show 0 ≤ qP uv from ENNReal.toReal_nonneg]
  linarith [Finset.sum_add_sum_compl D_n qP, sum_pi_prod_eq_one P n]

private lemma expCostH0_case2_block_bound
    {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X] [DecidableEq X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ_snd : ∀ v : V, 0 < Q.map Prod.snd v) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) {n k ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : 0 < ℓ) (h2l : 2 * ℓ ≤ n)
    (S : DetectionScheme U V X Y n n) {B_V D_ch γ_min μ_n η δ₀ : ℝ}
    (hBV_nn : 0 ≤ B_V) (hDch_nn : 0 ≤ D_ch)
    (hBV_bound : ∀ {v : Fin n → V}, v ∈ strongTypicalFinset n (P.map Prod.snd) μ_n →
      Real.log ((PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) v).toReal /
        (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal) ≤ (n : ℝ) * B_V)
    (hch_all : ∀ xHat : X, (let _ : MeasurableSpace Y := ⊤
      klDiv (Γ 0).toMeasure (Γ xHat).toMeasure ≤ ENNReal.ofReal D_ch))
    (hγ_pos : 0 < γ_min) (hγ_le1 : γ_min ≤ 1)
    (hγ_bound : ∀ (x : X) (y : Y), y ∈ reachOutputs Γ → γ_min ≤ (Γ x y).toReal)
    (hη0 : 0 < η) (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hlam_half : Real.sqrt ((n : ℝ) * (-Real.log η)) / (ℓ : ℝ) ≤ 1 / 2)
    (D_n : Finset ((Fin n → U) × (Fin n → V)))
    (hDn : ∀ uv ∈ D_n, hammingNorm (S.encode uv.1) ≤ k ∧
      uv.2 ∈ strongTypicalFinset n (P.map Prod.snd) μ_n ∧
      η ≤ accProb (dmcExtend n Γ) S.decode uv.2 (S.encode uv.1))
    (hΔ_lb : δ₀ ≤ ∑ uv ∈ D_n, (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (uv.1 i, uv.2 i)).toReal) :
    0 < typeIIError Q Γ S ∧ -Real.log (typeIIError Q Γ S) ≤
      ((n : ℝ) * (B_V + D_ch) + (k : ℝ) * (-Real.log γ_min) - Real.log δ₀ + Real.log 2) /
        (1 - Real.sqrt ((n : ℝ) * (-Real.log η)) / (ℓ : ℝ)) +
      (ℓ : ℝ) * Real.log ((Fintype.card Y : ℝ) / γ_min) +
      (n : ℝ) * Real.binEntropy ((ℓ : ℝ) / (n : ℝ)) := by
  classical
  have _ := Fintype.ofFinite X
  let _ : MeasurableSpace V := ⊤; let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let qP (uv : (Fin n → U) × (Fin n → V)) : ℝ :=
    (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (uv.1 i, uv.2 i)).toReal
  let Δ : ℝ := ∑ uv ∈ D_n, qP uv
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le hδ₀0 hΔ_lb
  let D_u (v : Fin n → V) : Finset (Fin n → U) := Finset.univ.filter fun u ↦ (u, v) ∈ D_n
  let m_P (v : Fin n → V) : ℝ := ∑ u ∈ D_u v, qP (u, v)
  have hmP_nn v : 0 ≤ m_P v := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hmP_sum : ∑ v : Fin n → V, m_P v = Δ := by
    simp only [m_P, D_u, Finset.sum_filter]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
  let Ptilde_V := condPMF m_P hmP_nn hΔ_pos hmP_sum
  obtain ⟨u₀⟩ := (P.map Prod.fst).support_nonempty
  let Ptilde_U_cond (v : Fin n → V) : PMF (Fin n → U) :=
    if hv : 0 < m_P v then condPMF (fun u ↦ if u ∈ D_u v then qP (u, v) else 0)
      (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hv
      (by rw [Finset.sum_ite_mem, Finset.univ_inter]) else PMF.pure (fun _ ↦ u₀)
  let Q_V : PMF (Fin n → V) := PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd)
  let Q_cond (v₁ : V) : PMF U := PMF.ofFintype (fun u₁ ↦ Q (u₁, v₁) / Q.map Prod.snd v₁) (by
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← PMF.map_snd_apply_fintype, ← div_eq_mul_inv]
    exact ENNReal.div_self (hQ_snd v₁).ne' ((Q.map Prod.snd).apply_ne_top v₁))
  let Ptilde_VY := channelJointPMF Ptilde_V
    (fun v ↦ (Ptilde_U_cond v).bind fun u ↦ dmcExtend n Γ (S.encode u))
  let Q_VY := channelJointPMF Q_V
    (fun v ↦ (PMF.pi (fun i ↦ Q_cond (v i))).bind fun u' ↦ dmcExtend n Γ (S.encode u'))
  have hQV_pos v : 0 < Q_V v := pos_iff_ne_zero.mpr <| by
    rw [PMF.pi_apply, Finset.prod_ne_zero_iff]; exact fun _ _ ↦ (hQ_snd _).ne'
  have hmP_pos_of {v} (hv : Ptilde_V v ≠ 0) : 0 < m_P v :=
    lt_of_le_of_ne (hmP_nn v) fun h0 ↦ hv (by simp [Ptilde_V, condPMF, ← h0])
  have hkl_V : klDiv Ptilde_V.toMeasure Q_V.toMeasure ≤
      ENNReal.ofReal ((n : ℝ) * B_V - Real.log Δ) := by
    refine klDiv_le_of_support_log_le Ptilde_V Q_V
      (fun v _ ↦ (PMF.mem_support_iff _ _).mpr (hQV_pos v).ne') fun v hv ↦ ?_
    obtain ⟨u, hu⟩ : (D_u v).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
      have := hmP_pos_of hv; simp [m_P, h] at this
    have hQV_r := ENNReal.toReal_pos (hQV_pos v).ne' (Q_V.apply_ne_top v)
    have hm_le := sum_subset_pi_prod_snd_le P (D_u v) v
    have hle := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hm_le hQV_r.le) hΔ_pos.le
    rw [← div_right_comm, ← condPMF_toReal m_P hmP_nn hΔ_pos hmP_sum] at hle
    refine (Real.log_le_log (div_pos (ENNReal.toReal_pos hv (Ptilde_V.apply_ne_top v)) hQV_r)
      hle).trans ?_
    rw [Real.log_div (div_pos ((hmP_pos_of hv).trans_le hm_le) hQV_r).ne' hΔ_pos.ne']
    exact sub_le_sub_right (hBV_bound (hDn (u, v) (Finset.mem_filter.mp hu).2).2.1) _
  have hkl_cond : ∫⁻ v,
      klDiv ((Ptilde_U_cond v).bind fun u ↦ dmcExtend n Γ (S.encode u)).toMeasure
        ((PMF.pi (fun i ↦ Q_cond (v i))).bind fun u' ↦ dmcExtend n Γ (S.encode u')).toMeasure
        ∂Ptilde_V.toMeasure ≤ ENNReal.ofReal ((n : ℝ) * D_ch + (k : ℝ) * (-Real.log γ_min)) := by
    rw [lintegral_fintype]; simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    refine (Finset.sum_le_sum (g := fun v ↦ ENNReal.ofReal ((n : ℝ) * D_ch + (k : ℝ) *
        (-Real.log γ_min)) * Ptilde_V v) fun v _ ↦ ?_).trans_eq <| by
      rw [← Finset.mul_sum, show ∑ v : Fin n → V, Ptilde_V v = 1 from by
        simpa [tsum_fintype] using Ptilde_V.tsum_coe, mul_one]
    by_cases hv : Ptilde_V v = 0; · simp [hv]
    refine mul_le_mul_of_nonneg_right (klDiv_bind_bind_le (Ptilde_U_cond v)
      (PMF.pi (fun i ↦ Q_cond (v i))) _ _ fun u _ hu _ ↦ ?_) bot_le
    have huD : u ∈ D_u v := by
      by_contra h; exact hu (by simp [Ptilde_U_cond, condPMF, hmP_pos_of hv, h])
    exact klDiv_dmcExtend_le_of_hammingNorm Γ hconn hDch_nn hγ_pos hγ_le1 hch_all hγ_bound
      (S.encode u) (S.encode _) (hDn (u, v) (Finset.mem_filter.mp huD).2).1
  have hkl_tot : klDiv Ptilde_VY.toMeasure Q_VY.toMeasure ≤
      ENNReal.ofReal ((n : ℝ) * (B_V + D_ch) + (k : ℝ) * (-Real.log γ_min) - Real.log δ₀) := by
    have hΔ_le1 : Δ ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      ENNReal.toReal_nonneg).trans_eq (sum_pi_prod_eq_one P n)
    rw [klDiv_channelJointPMF_eq]; refine (add_le_add hkl_V hkl_cond).trans ?_
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr <| (Real.log_nonpos hΔ_pos.le hΔ_le1).trans (by
      positivity)) (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hDch_nn) (mul_nonneg
      (Nat.cast_nonneg _) (neg_nonneg.mpr (Real.log_nonpos hγ_pos.le hγ_le1))))]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_neg (Real.log_le_log hδ₀0 hΔ_lb)])
  have hkl_fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_tot
  let A_dec (v : Fin n → V) : Finset (Fin n → Y) :=
    (Finset.univ.filter fun y ↦ S.decode v y = 0) ∩
      Finset.univ.filter fun y ↦ ∀ i, y i ∈ reachOutputs Γ
  let E_n : Finset ((Fin n → V) × (Fin n → Y)) :=
    Finset.univ.filter fun vy ↦ vy.2 ∈ hammingThickening (A_dec vy.1) ℓ
  have hacc_eq v x : accProb (dmcExtend n Γ) S.decode v x =
      ∑ y ∈ A_dec v, (dmcExtend n Γ x y).toReal := by
    rw [accProb, ← Finset.univ_inter (A_dec v), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : S.decode v y = 0; swap; · simp [A_dec, hy]
    by_cases hyr : ∀ i, y i ∈ reachOutputs Γ; · simp [A_dec, hy, hyr]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp hyr
    rw [show dmcExtend n Γ x y = 0 by rw [dmcExtend_apply, PMF.pi_apply,
      Finset.prod_eq_zero (Finset.mem_univ i₀) (eq_zero_of_notMem_reachOutputs hconn hi₀ (x i₀))]]
    simp [A_dec, hy, hyr]
  have hPtilde_apply v y : (Ptilde_VY (v, y)).toReal =
      ∑ u ∈ D_u v, (qP (u, v) / Δ) * (dmcExtend n Γ (S.encode u) y).toReal := by
    rw [channelJointPMF_apply, PMF.bind_apply, tsum_fintype, ENNReal.toReal_mul,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    by_cases hv : 0 < m_P v
    · rw [condPMF_toReal, Finset.mul_sum, ← Finset.univ_inter (D_u v), ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [ENNReal.toReal_mul]
      by_cases hu : u ∈ D_u v
      · simp only [hu, ↓reduceIte, Ptilde_U_cond, hv, ↓reduceDIte, condPMF_toReal]
        field_simp [hv.ne']
      · simp [Ptilde_U_cond, hv, condPMF_toReal, hu]
    · have hm0 : m_P v = 0 := le_antisymm (not_lt.mp hv) (hmP_nn v)
      have hq0 u (hu : u ∈ D_u v) : qP (u, v) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hm0 u hu
      simp only [Ptilde_V, condPMF_toReal, hm0, zero_div, zero_mul]
      exact (Finset.sum_eq_zero fun u hu ↦ by simp [hq0 u hu]).symm
  let lam := Real.sqrt ((n : ℝ) * (-Real.log η)) / (ℓ : ℝ)
  have hPtilde_E : 1 - lam ≤ Ptilde_VY.toMeasure.real (E_n : Set _) := by
    rw [pmf_measureReal_finset, Finset.sum_filter, Fintype.sum_prod_type]
    refine (show 1 - lam = ∑ v : Fin n → V, (m_P v / Δ) * (1 - lam) by
      rw [← Finset.sum_mul, ← Finset.sum_div, hmP_sum, div_self hΔ_pos.ne', one_mul]).trans_le
      (Finset.sum_le_sum fun v _ ↦ ?_)
    dsimp only; rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hPtilde_apply]; rw [Finset.sum_comm]
    refine (show (m_P v / Δ) * (1 - lam) = ∑ u ∈ D_u v, (qP (u, v) / Δ) * (1 - lam) by
      dsimp [m_P]; rw [Finset.sum_div, Finset.sum_mul]).trans_le <| (Finset.sum_le_sum fun u hu ↦
        mul_le_mul_of_nonneg_left (by
          have hη : η ≤ ∑ y ∈ A_dec v, (dmcExtend n Γ (S.encode u) y).toReal := by
            rw [← hacc_eq]; exact (hDn (u, v) (Finset.mem_filter.mp hu).2).2.2
          simpa [dmcExtend_apply, lam] using marton_blowing_up_sqrt (fun i ↦ Γ (S.encode u i))
            (A_dec v) hη0 (by simpa [dmcExtend_apply] using hη) hℓ)
          (div_nonneg ENNReal.toReal_nonneg hΔ_pos.le)).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)
  have hQ_apply v y : (Q_VY (v, y)).toReal =
      ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
        (dmcExtend n Γ (S.encode u) y).toReal := by
    rw [channelJointPMF_apply, PMF.bind_apply, tsum_fintype, ENNReal.toReal_mul,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ENNReal.toReal_mul, ← mul_assoc, ← ENNReal.toReal_mul]
    congr 2; dsimp only [Q_V]
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.prod_mul_distrib, PMF.pi_apply]
    exact Finset.prod_congr rfl fun i _ ↦
      ENNReal.mul_div_cancel (hQ_snd (v i)).ne' ((Q.map Prod.snd).apply_ne_top (v i))
  have hY_pos : 1 ≤ Fintype.card Y :=
    Fintype.card_pos_iff.mpr ⟨(reachOutputs_nonempty hconn).choose⟩
  have hQ_E : Q_VY.toMeasure.real (E_n : Set _) ≤
      ((Fintype.card Y : ℝ) ^ ℓ * Real.exp ((n : ℝ) * Real.binEntropy ((ℓ : ℝ) / (n : ℝ)))) *
        γ_min⁻¹ ^ ℓ * typeIIError Q Γ S := by
    rw [pmf_measureReal_finset, Finset.sum_filter, Fintype.sum_prod_type]
    refine ((Finset.sum_le_sum fun v _ ↦ (show (∑ y : Fin n → Y,
        if y ∈ hammingThickening (A_dec v) ℓ then (Q_VY (v, y)).toReal else 0) ≤
        (TauCeti.hammingBallVolume (Fintype.card Y) n ℓ : ℝ) * γ_min⁻¹ ^ ℓ *
          ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
            accProb (dmcExtend n Γ) S.decode v (S.encode u) from by
      rw [Finset.sum_ite_mem, Finset.univ_inter]; simp_rw [hQ_apply]
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
      have hthick : ∑ y ∈ hammingThickening (A_dec v) ℓ, (dmcExtend n Γ (S.encode u) y).toReal ≤
          (TauCeti.hammingBallVolume (Fintype.card Y) n ℓ : ℝ) * γ_min⁻¹ ^ ℓ *
            ∑ y ∈ A_dec v, (dmcExtend n Γ (S.encode u) y).toReal := by
        simpa [dmcExtend_apply] using pi_hammingThickening_le_of_support
          (fun i ↦ Γ (S.encode u i)) (A_dec v) (reachOutputs Γ) hγ_pos hγ_le1
          (fun _ y hy ↦ eq_zero_of_notMem_reachOutputs hconn hy _)
          (fun y hy i ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2 i)
          (fun i y₁ y₂ _ hy₂ ↦ (show (Γ (S.encode u i) y₁).toReal ≤ 1 by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans
            ((inv_mul_cancel₀ hγ_pos.ne').symm.trans_le
              (mul_le_mul_of_nonneg_left (hγ_bound _ y₂ hy₂) (inv_nonneg.mpr hγ_pos.le)))) ℓ
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hthick ENNReal.toReal_nonneg).trans_eq
        (by rw [← hacc_eq]; ring))).trans_eq ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hammingBallVolume_le_pow_mul_exp_binEntropy
        (q := Fintype.card Y) hY_pos hn1 h2l) (by positivity)) (typeIIError_nonneg Q Γ S))
    rw [← Finset.mul_sum, Finset.sum_comm, typeIIError_def, jointErrorProb_zero_eq_sum_accProb]
  have hstein := Statistics.stein_converse_nonasymptotic Ptilde_VY.toMeasure Q_VY.toMeasure
    (Set.toFinite _).measurableSet hkl_fin (by linarith)
  have hβ_pos : 0 < typeIIError Q Γ S := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (typeIIError_nonneg Q Γ S), mul_zero] at hQ_E; linarith [hstein.1]
  have hlog_Q : -Real.log (typeIIError Q Γ S) ≤ -Real.log (Q_VY.toMeasure.real (E_n : Set _)) +
      (ℓ : ℝ) * Real.log ((Fintype.card Y : ℝ) / γ_min) +
      (n : ℝ) * Real.binEntropy ((ℓ : ℝ) / (n : ℝ)) := by
    have h := Real.log_le_log hstein.1 hQ_E
    rw [Real.log_mul (by positivity) hβ_pos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_pow,
      Real.log_inv] at h
    rw [Real.log_div (by exact_mod_cast hY_pos : (0 : ℝ) < Fintype.card Y).ne' hγ_pos.ne']
    linarith
  have hkl_nn : 0 ≤ (n : ℝ) * (B_V + D_ch) + (k : ℝ) * (-Real.log γ_min) - Real.log δ₀ := by
    have : 0 ≤ (n : ℝ) * (B_V + D_ch) := by positivity
    linarith [mul_nonneg (Nat.cast_nonneg k) (neg_nonneg.mpr (Real.log_nonpos hγ_pos.le hγ_le1)),
      neg_nonneg.mpr (Real.log_nonpos hδ₀0.le hδ₀1)]
  have hstein_div := ((Statistics.stein_converse_nonasymptotic_div Ptilde_VY.toMeasure
    Q_VY.toMeasure (Set.toFinite _).measurableSet hkl_fin (by linarith)).trans
    (div_le_div_of_nonneg_left (add_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num)))
      (by linarith) hPtilde_E)).trans (div_le_div_of_nonneg_right (add_le_add
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_tot).trans_eq
        (ENNReal.toReal_ofReal hkl_nn)) le_rfl) (by linarith))
  dsimp only [lam] at hstein_div; exact ⟨hβ_pos, by linarith⟩

/-- **Converse for `E₂` under expected cost under `H = 0` in Case 2** (`eq:IIIb` upper bound):
when `¬ HasZeroErrorInputPair Γ`, `Q` has full support, `hc : IsZeroCostFn c`,
`hC : IsSublinearCostSeq C`, and `ε < 1`, `steinExponentExpCostH0 P Q Γ c C ε ≤ exponentE2 P Q Γ`.
-/
theorem expCostH0_case2_le_exponentE2
    {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Zero X] [DecidableEq X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c)
    {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {ε : ℝ} (hε : ε < 1) :
    steinExponentExpCostH0 P Q Γ c C ε ≤ exponentE2 P Q Γ := by
  classical
  let _ : MeasurableSpace V := ⊤; let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [steinExponentExpCostH0_def]; refine sSup_le fun θ hach ↦ ?_
  rw [Set.mem_ofPred_eq, isExpCostH0Achievable_def] at hach; obtain ⟨_, S, hcostP, hrate⟩ := hach
  by_cases hX : Subsingleton X
  · exact (subsingleton_input_converse_snd P Q hQ Γ S hε hrate).trans
      (by rw [exponentE2_def]; exact le_self_add)
  have _ : Nontrivial X := not_subsingleton_iff_nontrivial.mp hX
  have hQ_snd := pmf_map_snd_pos (P := P) hQ
  have hklV := klDiv_pmf_eq_ofReal_discreteKLDiv (P.map Prod.snd) (Q.map Prod.snd) hQ_snd
  set D_V : ℝ := discreteKLDiv (P.map Prod.snd).toProbDist (Q.map Prod.snd).toProbDist
  let S_ch : Finset X := Finset.univ.erase 0
  have hS_ch : S_ch.Nonempty := ⟨_, Finset.mem_erase.mpr ⟨(exists_ne 0).choose_spec, by simp⟩⟩
  let D_ch : ℝ := S_ch.sup' hS_ch fun xHat ↦ discreteKLDiv (Γ 0).toProbDist (Γ xHat).toProbDist
  have hDch_nn : 0 ≤ D_ch := (klDiv_pmf_eq_ofReal_discreteKLDiv_of_support
    (support_subset_of_not_hasZeroErrorInputPair hconn 0 _)).2.trans (Finset.le_sup'
      (fun xHat ↦ discreteKLDiv (Γ 0).toProbDist (Γ xHat).toProbDist) hS_ch.choose_spec)
  have hch_all (xHat : X) : klDiv (Γ 0).toMeasure (Γ xHat).toMeasure ≤ ENNReal.ofReal D_ch := by
    by_cases hx : xHat = 0; · simp [hx]
    rw [(klDiv_pmf_eq_ofReal_discreteKLDiv_of_support
      (support_subset_of_not_hasZeroErrorInputPair hconn 0 xHat)).1]
    exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun x ↦
      discreteKLDiv (Γ 0).toProbDist (Γ x).toProbDist)
      (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩))
  have hE2_eq : exponentE2 P Q Γ = ENNReal.ofReal (D_V + D_ch) := by
    obtain ⟨x₀, hx₀, hxeq⟩ := Finset.exists_mem_eq_sup' hS_ch
      fun xHat ↦ discreteKLDiv (Γ 0).toProbDist (Γ xHat).toProbDist
    have hsup : S_ch.sup (fun xHat ↦ klDiv (Γ 0).toMeasure (Γ xHat).toMeasure) =
        ENNReal.ofReal D_ch := le_antisymm (Finset.sup_le fun xHat _ ↦ hch_all xHat) <| by
      dsimp only [D_ch]; rw [hxeq, ← (klDiv_pmf_eq_ofReal_discreteKLDiv_of_support
        (support_subset_of_not_hasZeroErrorInputPair hconn 0 x₀)).1]
      exact Finset.le_sup (f := fun xHat ↦ klDiv (Γ 0).toMeasure (Γ xHat).toMeasure) hx₀
    rw [exponentE2_def]; dsimp only; rw [hklV.1, hsup, ← ENNReal.ofReal_add hklV.2 hDch_nn]
  obtain ⟨M_V, hMV_nn, hMV_bound⟩ :=
    log_pi_ratio_le_of_strongTypical (P.map Prod.snd) (Q.map Prod.snd) hQ_snd
  obtain ⟨γ_min, hγ_pos, hγ_le1, hγ_bound⟩ := exists_min_channel_reach_prob hconn
  have hach_iff := (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
    (fun n ↦ typeIIError_le_one Q Γ (S n))).mp hrate
  let ε' : ℝ := (max ε 0 + 1) / 2; let η : ℝ := (1 - ε') / 2; let δ₀ : ℝ := η / 2
  have hε_lt_ε' : ε < ε' := by dsimp [ε']; linarith [le_max_left ε 0, max_lt hε zero_lt_one]
  have hη_pos : 0 < η := by dsimp [η, ε']; linarith [max_lt hε zero_lt_one]
  have hη_lt_one : η < 1 := by dsimp [η, ε']; linarith [le_max_right ε 0]
  have hδ₀_pos : 0 < δ₀ := by positivity
  let ℓ (n : ℕ) : ℕ :=
    Nat.ceil (√((n : ℝ) * (-Real.log η)) * ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1)) + 1
  let lam (n : ℕ) : ℝ := √((n : ℝ) * (-Real.log η)) / (ℓ n : ℝ)
  have hℓ_pos (n : ℕ) : 0 < ℓ n := Nat.succ_pos _
  have hlam_tendsto : Tendsto lam atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_muSeq_zero
      (Eventually.of_forall fun _ ↦ by dsimp [lam]; positivity) (Eventually.of_forall fun n ↦ by
        have hceil : √((n : ℝ) * (-Real.log η)) * ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) ≤ (ℓ n : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp [ℓ]; push_cast; linarith)
        dsimp [lam, muSeq]; rw [inv_eq_one_div]
        exact (div_le_div_iff₀ (Nat.cast_pos.mpr (hℓ_pos n)) (by positivity)).mpr
          (by simpa [mul_comm] using hceil))
  have hℓ_div_tendsto : Tendsto (fun n : ℕ ↦ (ℓ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [mul_zero, add_zero, div_zero, Real.sqrt_zero] using
        ((tendsto_const_nhds (x := √(-Real.log η))).mul tendsto_inv_muSeq_sq_div.sqrt).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hceil_lt : (ℓ n : ℝ) ≤ √((n : ℝ) * (-Real.log η)) *
        ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) + 2 := by
      have := Nat.ceil_lt_add_one (a := √((n : ℝ) * (-Real.log η)) *
        ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1)) (by positivity)
      dsimp [ℓ]; push_cast; linarith
    refine (div_le_div_of_nonneg_right hceil_lt hn_pos.le).trans_eq ?_
    rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), add_div]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [show √(n : ℝ) * (√(n : ℝ) * √(-Real.log η) * ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) + 2) =
      √(-Real.log η) * ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) * (√(n : ℝ) * √(n : ℝ)) +
        √(n : ℝ) * 2 by ring, Real.mul_self_sqrt hn_pos.le]
  let U_tilde (n : ℕ) : Finset (Fin n → U) :=
    Finset.univ.filter fun u ↦ hammingNorm ((S n).encode u) ≤ kPrime C n
  let R_seq (n : ℕ) : ℝ := (Fintype.card V : ℝ) * M_V * muSeq n +
    ((kPrime C n : ℝ) * (-Real.log γ_min) + (-Real.log δ₀ + Real.log 2)) / (n : ℝ)
  let err_E2 (n : ℕ) : ℝ := (lam n / (1 - lam n)) * (D_V + D_ch) + R_seq n / (1 - lam n) +
    ((ℓ n : ℝ) / (n : ℝ)) * Real.log ((Fintype.card Y : ℝ) / γ_min) +
    Real.binEntropy ((ℓ n : ℝ) / (n : ℝ))
  have herr_tendsto : Tendsto err_E2 atTop (𝓝 0) := by
    have h1m : Tendsto (fun n ↦ 1 - lam n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlam_tendsto
    have hbin : Tendsto (fun n ↦ Real.binEntropy ((ℓ n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      rw [← Real.binEntropy_zero]; exact (Real.binEntropy_continuous.tendsto 0).comp hℓ_div_tendsto
    simpa only [err_E2, Pi.div_apply, zero_div, zero_mul, add_zero, add_assoc] using
      (((hlam_tendsto.div h1m one_ne_zero).mul (tendsto_const_nhds (x := D_V + D_ch))).add
        ((tendsto_mu_kPrime_div hC ((Fintype.card V : ℝ) * M_V) (-Real.log γ_min)
          (-Real.log δ₀ + Real.log 2)).div h1m one_ne_zero)).add
        ((hℓ_div_tendsto.mul
          (tendsto_const_nhds (x := Real.log ((Fintype.card Y : ℝ) / γ_min)))).add hbin)
  have hδ_lim : Tendsto (fun n ↦ (1 - ∑ u ∈ U_tilde n,
      (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal) +
      (Fintype.card V : ℝ) / (4 * (muSeq n) ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_one_sub_lowWeight P hc hC (fun n ↦ (S n).encode)
      hcostP).add (tendsto_const_div_muSeq_sq_mul (Fintype.card V : ℝ))
  have h2l_lim : Tendsto (fun n : ℕ ↦ (2 * ℓ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_mul, mul_div_assoc] using (tendsto_const_nhds (x := (2 : ℝ))).mul hℓ_div_tendsto
  have hβ_bound : ∀ᶠ n : ℕ in atTop, 0 < typeIIError Q Γ (S n) ∧
      -Real.log (typeIIError Q Γ (S n)) ≤ (n : ℝ) * (D_V + D_ch + err_E2 n) := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_lt_of_limsup_lt (hach_iff.1.trans_lt hε_lt_ε')
        (isBoundedUnder_of ⟨1, fun n ↦ typeIError_le_one P Γ (S n)⟩),
      hδ_lim.eventually (gt_mem_nhds hδ₀_pos),
      hlam_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h2l_lim.eventually (ge_mem_nhds zero_lt_one)] with n hn1 hnα hnδ hnlam hn2l
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let D_n : Finset ((Fin n → U) × (Fin n → V)) := Finset.univ.filter fun uv ↦
      uv.1 ∈ U_tilde n ∧ uv.2 ∈ strongTypicalFinset n (P.map Prod.snd) (muSeq n) ∧
        η ≤ accProb (dmcExtend n Γ) (S n).decode uv.2 ((S n).encode uv.1)
    have hΔ_lb :
        δ₀ ≤ ∑ uv ∈ D_n, (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (uv.1 i, uv.2 i)).toReal := by
      have hsub := expCostH0_D_set_mass_lb P Γ hn1 (S n) (U_tilde n) (muSeq_pos n) hη_lt_one D_n
        fun uv ↦ by simp [D_n]
      have h1mη : 0 < 1 - η := by linarith
      have hα_div := div_lt_div_of_pos_right hnα h1mη
      have hε_frac : η < 1 - ε' / (1 - η) := by
        rw [show 1 - ε' / (1 - η) = η / (1 - η) by field_simp [h1mη.ne']; dsimp [η]; ring]
        exact (lt_div_iff₀ h1mη).mpr (by nlinarith)
      dsimp [δ₀] at hnδ hsub ⊢; linarith
    have hBV_nn : 0 ≤ D_V + (Fintype.card V : ℝ) * M_V * muSeq n :=
      add_nonneg hklV.2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMV_nn) (muSeq_pos n).le)
    have hstep := expCostH0_case2_block_bound P Q hQ_snd Γ hconn hn1 (hℓ_pos n)
      (by exact_mod_cast (div_le_one hn_pos).mp hn2l) (S n) hBV_nn hDch_nn
      (fun hv ↦ hMV_bound hn1 (muSeq_pos n).le hv) hch_all hγ_pos hγ_le1 hγ_bound
      hη_pos hδ₀_pos (by dsimp [δ₀]; linarith) hnlam D_n
      (fun uv huv ↦ ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp huv).2.1).2,
        (Finset.mem_filter.mp huv).2.2.1, (Finset.mem_filter.mp huv).2.2.2⟩) hΔ_lb
    refine ⟨hstep.1, hstep.2.trans_eq ?_⟩
    have h1mlam : 0 < 1 - lam n := by linarith
    rw [show √((n : ℝ) * (-Real.log η)) / (ℓ n : ℝ) = lam n from rfl,
      show (n : ℝ) * (D_V + (Fintype.card V : ℝ) * M_V * muSeq n + D_ch) +
        (kPrime C n : ℝ) * (-Real.log γ_min) - Real.log δ₀ + Real.log 2 =
        (n : ℝ) * (D_V + D_ch) + (n : ℝ) * R_seq n by
        dsimp only [R_seq]; field_simp [hn_pos.ne']; ring]
    dsimp only [err_E2]; field_simp [hn_pos.ne', h1mlam.ne']; ring
  rw [hE2_eq]; exact le_ofReal_of_eventually_neg_log_le (hach_iff.2) herr_tendsto hβ_bound

end Papers.arxiv_2601_07989

end
