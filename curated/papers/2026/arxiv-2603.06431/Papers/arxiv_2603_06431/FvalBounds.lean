module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Gründler, Moritz Maibaum, Philipp
   Petersen, "Certified and accurate computation of function space norms of deep neural
   networks", arXiv:2603.06431v2, https://arxiv.org/abs/2603.06431. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.BoxEnclosure
public import PaperLib.NumericalAnalysis.NeuralNetwork.ActivationRegions
public import Papers.arxiv_2603_06431.AdaptiveQuadrature
public import Papers.arxiv_2603_06431.BoxPartitionAndQuadrature
public import Papers.arxiv_2603_06431.IntegrandEnclosures
public import Papers.arxiv_2603_06431.RefinementStrategies
public import Papers.arxiv_2603_06431.SobolevAndBoxes

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neural Network Function Value Bounds and $L^p$-Norm Convergence

Formalizes Subsection 4.1 (Algorithms and Theorems up to `corr:LpNormsconvergenceOfQuadratureRule`)
of Gründler–Maibaum–Petersen (`arXiv:2603.06431` v2, `main.tex:1044–1156`):
1. Reusable nonnegativity and `(·)^(1/p)` adaptive quadrature error helpers
   (`sobolevIntervalEnclosure_fst_nonneg`, `adaQuad_fst_nonneg_of_fst_nonneg`,
   `adaQuad_rpow_error_bound`, `isInSobolev_zero_of_continuous`).
2. Univariate interval extension (`isGlobalIntervalExtension₁_iff`), inclusion monotonicity
   (`isGlobalInclusionMonotonic₁_iff`), enclosure (`isGlobalIntervalEnclosure₁_iff`), Moore's
   1D theorem, endpoint enclosures for monotone activations (`rem:monotonicSigma`), and global
   Hölder continuity (`IsGlobalIntervalHolder₁`, `isGlobalIntervalHolder₁_iff`).
3. Algorithm 6 (`alg: nn fval bounds`): `affineLayerBoxEval`, `fvalActChain`, `fvalPreChain`,
   `fvalAct`, `fvalPre`, and `fvalOut`, with recurrence lemmas (`fvalPre_succ_eq`,
   `fvalAct_succ_eq`).
4. Propositions `prop: fval interval extension`, `prop: fval inclusion isotonic`, and Corollary
   `cor: fval int encl` for `fvalPre` and `fvalOut`.
5. Proposition `prop: fval hölder` proved via the sharp constant `fvalHolderConst`
   (`fvalPre_boxWidth_le_sharp`, `isBoxHolder_fvalPre`, `isBoxHolder_fvalPre_exists`).
6. Corollary `corr:LpNormsconvergenceOfQuadratureRule` (`lpProblemInstance`, `lp_convergence`)
   certifying `L^p(Ω; ℝ^{d_{L+1}})` norm convergence for `1 ≤ p < ∞`.
-/

public section

namespace Papers.arxiv_2603_06431

open MeasureTheory Set Filter
open scoped Topology

/-! ### Reusable Nonnegativity, `W^{0,p}`, and `AdaQuad` `1/p`-Power Helpers -/

private lemma fst_finset_sum_nonneg {ι : Type*} (s : Finset ι)
    {f : ι → NonemptyInterval ℝ} (hf : ∀ i ∈ s, 0 ≤ (f i).fst) :
    0 ≤ (∑ i ∈ s, f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_nonneg (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every `NonemptyInterval.absRpowInterval X p hp` has nonnegative lower endpoint. -/
theorem absRpowInterval_fst_nonneg (X : NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p) :
    0 ≤ (NonemptyInterval.absRpowInterval X p hp).fst := by
  rw [NonemptyInterval.fst_absRpowInterval]
  exact Real.rpow_nonneg (NonemptyInterval.absInterval_nonneg X) p

/-- Every `sobolevIntervalEnclosure k p hp F K` has nonnegative lower endpoint. -/
theorem sobolevIntervalEnclosure_fst_nonneg {d m : ℕ} (k : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (F : MultiIndex d → Fin m → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (K : Fin d → NonemptyInterval ℝ) :
    0 ≤ (sobolevIntervalEnclosure k p hp F K).fst := by
  rw [sobolevIntervalEnclosure_apply]
  exact fst_finset_sum_nonneg Finset.univ fun _ _ ↦
    fst_finset_sum_nonneg (MeasureTheory.multiIndicesLe d k) fun _ _ ↦
      absRpowInterval_fst_nonneg _ p hp

/-- If a positive-weight constant-exact quadrature rule is applied to an enclosure with
nonnegative lower endpoints on all `K ≤ Ω`, every quadrature output `(adaQuad A P n).1` is
nonnegative. -/
theorem adaQuad_fst_nonneg_of_fst_nonneg {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {P : ProblemInstance Ω} {A : AlgorithmInstance Ω}
    (hI : A.quadRule.IsPositiveWeightExactConst)
    (hfst : ∀ K, K ≤ Ω → 0 ≤ (P.enclosure K).fst) (n : ℕ) :
    0 ≤ (adaQuad A P n).1 := by
  rw [adaQuad_fst_eq]
  refine Finset.sum_nonneg fun K hK ↦ ?_
  have hKΩ : K ≤ Ω := (adaQuadIterate A P n).partition.le_domain K hK
  have hquad := A.quadRule.eval_mem_enclosure_mul_vol hI P.isEnclosure hKΩ
  exact (mul_nonneg (hfst K hKΩ) (boxVolume_nonneg K)).trans hquad.1

/-- If `(P, A)` is certifiable and `P.enclosure` has nonnegative lower endpoints on all `K ≤ Ω`,
every quadrature output `(adaQuad A P n).1` is nonnegative. -/
theorem adaQuad_fst_nonneg_of_certifiable {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {P : ProblemInstance Ω} {A : AlgorithmInstance Ω}
    (hcert : IsCertifiablePair P A)
    (hfst : ∀ K, K ≤ Ω → 0 ≤ (P.enclosure K).fst) (n : ℕ) :
    0 ≤ (adaQuad A P n).1 := by
  rw [adaQuad_fst_eq]
  refine Finset.sum_nonneg fun K hK ↦ ?_
  have hKΩ : K ≤ Ω := (adaQuadIterate A P n).partition.le_domain K hK
  have hmem := ((isCertifiablePair_iff P A).mp hcert).2 K hKΩ
  rw [NonemptyInterval.mul_pure, NonemptyInterval.smul_of_nonneg (boxVolume_nonneg K)] at hmem
  exact (mul_nonneg (boxVolume_nonneg K) (hfst K hKΩ)).trans hmem.1

/-- Certified `1/p`-power error bound: if `1 ≤ p`, `(P, A)` is certifiable, and `P.enclosure` has
nonnegative lower endpoints on subboxes of `Ω`, then
`|(∫_Ω f)^{1/p} - Q_n^{1/p}| ≤ η_n^{1/p}`. -/
theorem adaQuad_rpow_error_bound {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {P : ProblemInstance Ω} {A : AlgorithmInstance Ω}
    (hcert : IsCertifiablePair P A) {p : ℝ} (hp : 1 ≤ p)
    (hfst : ∀ K, K ≤ Ω → 0 ≤ (P.enclosure K).fst) (n : ℕ) :
    |(∫ x in NonemptyInterval.boxSet Ω, P.integrand x) ^ (1 / p) -
        (adaQuad A P n).1 ^ (1 / p)| ≤
      (adaQuad A P n).2 ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hq0 : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hq1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
  have hEnc := (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp P.isEnclosure
  have hint_nn : 0 ≤ ∫ x in NonemptyInterval.boxSet Ω, P.integrand x := by
    refine setIntegral_nonneg (measurableSet_boxSet Ω) fun x hx ↦ ?_
    exact (hfst Ω le_rfl).trans (hEnc.2 Ω le_rfl x hx).1
  have hQ_nn : 0 ≤ (adaQuad A P n).1 := adaQuad_fst_nonneg_of_certifiable hcert hfst n
  have hholder := NonemptyInterval.abs_rpow_sub_rpow_le hint_nn hQ_nn hq0 hq1
  have hcert_bd := Real.rpow_le_rpow (abs_nonneg _) (certificate_bound hcert n) hq0.le
  exact hholder.trans hcert_bd

/-- The multi-index set `{α : MultiIndex d | |α| ≤ 0}` is the singleton `{0}`. -/
lemma multiIndicesLe_zero (d : ℕ) : MeasureTheory.multiIndicesLe d 0 = {0} := by
  ext α
  rw [MeasureTheory.mem_multiIndicesLe, Finset.mem_singleton, Nat.le_zero,
    MeasureTheory.multiIndexAbs_apply]
  constructor
  · intro h
    funext i
    exact Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
  · intro h
    subst h
    simp

/-- Every globally continuous vector map `Φ : (Fin d → ℝ) → Fin m → ℝ` belongs to
`W^{0,p}(boxSet Ω; ℝ^m)` for `1 ≤ p`, with `0`-th weak derivative `Φ`. -/
theorem isInSobolev_zero_of_continuous {d m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (Ω : Fin d → NonemptyInterval ℝ) {Φ : (Fin d → ℝ) → Fin m → ℝ} (hΦ : Continuous Φ) :
    IsInSobolev 0 p (NonemptyInterval.boxSet Ω) Φ (fun _ x i ↦ Φ x i) := by
  rw [isInSobolev_iff]
  refine ⟨hp, fun _ ↦ Filter.EventuallyEq.rfl, fun α hα i ↦ ?_⟩
  rw [multiIndicesLe_zero, Finset.mem_singleton] at hα
  subst hα
  have hcont_i : Continuous (fun x : Fin d → ℝ ↦ Φ x i) := (continuous_apply i).comp hΦ
  have hcont_euc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ x.ofLp i) :=
    hcont_i.comp (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ)
  refine ⟨hasMultiIndexWeakDerivOn_zero (hcont_euc.locallyIntegrable.locallyIntegrableOn _), ?_⟩
  have hpow : Continuous (fun x : Fin d → ℝ ↦ |Φ x i| ^ p) :=
    hcont_i.abs.rpow_const fun _ ↦ .inr (by linarith)
  exact hpow.continuousOn.integrableOn_compact (NonemptyInterval.isCompact_boxSet Ω)

/-! ### §4.1 Univariate Activation Interval Predicates and Remark `rem:monotonicSigma` -/

/-- Global interval extension predicate for a scalar activation `σ : ℝ → ℝ`:
`Fσ (pure r) = pure (σ r)` for all `r : ℝ`. -/
def IsGlobalIntervalExtension₁ (σ : ℝ → ℝ)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) : Prop :=
  ∀ r : ℝ, Fσ (NonemptyInterval.pure r) = NonemptyInterval.pure (σ r)

lemma isGlobalIntervalExtension₁_iff (σ : ℝ → ℝ)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    IsGlobalIntervalExtension₁ σ Fσ ↔
      ∀ r : ℝ, Fσ (NonemptyInterval.pure r) = NonemptyInterval.pure (σ r) := Iff.rfl

/-- Global inclusion isotonicity of a scalar interval map `Fσ : 𝕀ℝ → 𝕀ℝ`. -/
def IsGlobalInclusionMonotonic₁ (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) : Prop :=
  ∀ I J : NonemptyInterval ℝ, I ≤ J → Fσ I ≤ Fσ J

lemma isGlobalInclusionMonotonic₁_iff (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    IsGlobalInclusionMonotonic₁ Fσ ↔
      ∀ I J : NonemptyInterval ℝ, I ≤ J → Fσ I ≤ Fσ J := Iff.rfl

/-- Global interval enclosure predicate for a scalar activation `σ : ℝ → ℝ`: `Fσ` is inclusion
isotonic and encloses `σ(I)` for every `I : 𝕀ℝ`. -/
def IsGlobalIntervalEnclosure₁ (σ : ℝ → ℝ)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) : Prop :=
  IsGlobalInclusionMonotonic₁ Fσ ∧ ∀ I : NonemptyInterval ℝ, ∀ x ∈ I, σ x ∈ Fσ I

lemma isGlobalIntervalEnclosure₁_iff (σ : ℝ → ℝ)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    IsGlobalIntervalEnclosure₁ σ Fσ ↔
      IsGlobalInclusionMonotonic₁ Fσ ∧ ∀ I : NonemptyInterval ℝ, ∀ x ∈ I, σ x ∈ Fσ I := Iff.rfl

/-- **1D Fundamental Theorem of Interval Analysis (Moore 1966)**: any inclusion-isotonic global
interval extension `Fσ` of `σ` is a global interval enclosure of `σ`. -/
theorem isGlobalIntervalEnclosure₁_of_extension_of_mono {σ : ℝ → ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (hext : IsGlobalIntervalExtension₁ σ Fσ) :
    IsGlobalIntervalEnclosure₁ σ Fσ := by
  refine (isGlobalIntervalEnclosure₁_iff σ Fσ).mpr ⟨hmono, fun I x hx ↦ ?_⟩
  have hpx : NonemptyInterval.pure x ≤ I := ⟨hx.1, hx.2⟩
  have hmem : σ x ∈ Fσ (NonemptyInterval.pure x) := by
    rw [((isGlobalIntervalExtension₁_iff σ Fσ).mp hext) x]
    exact NonemptyInterval.mem_pure.mpr rfl
  exact NonemptyInterval.coe_subset_coe.mpr
    (((isGlobalInclusionMonotonic₁_iff Fσ).mp hmono) _ _ hpx) hmem

/-- Endpoint-evaluation interval map `I ↦ [σ(I.fst), σ(I.snd)]` for a monotone activation
`σ : ℝ → ℝ` (Remark `rem:monotonicSigma`). -/
@[expose] def monotoneIntervalMap (σ : ℝ → ℝ) (hσ : Monotone σ)
    (I : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(σ I.fst, σ I.snd), hσ I.fst_le_snd⟩

lemma monotoneIntervalMap_def (σ : ℝ → ℝ) (hσ : Monotone σ) (I : NonemptyInterval ℝ) :
    monotoneIntervalMap σ hσ I = ⟨(σ I.fst, σ I.snd), hσ I.fst_le_snd⟩ := rfl

@[simp]
lemma monotoneIntervalMap_fst (σ : ℝ → ℝ) (hσ : Monotone σ) (I : NonemptyInterval ℝ) :
    (monotoneIntervalMap σ hσ I).fst = σ I.fst := rfl

@[simp]
lemma monotoneIntervalMap_snd (σ : ℝ → ℝ) (hσ : Monotone σ) (I : NonemptyInterval ℝ) :
    (monotoneIntervalMap σ hσ I).snd = σ I.snd := rfl

lemma monotoneIntervalMap_length (σ : ℝ → ℝ) (hσ : Monotone σ) (I : NonemptyInterval ℝ) :
    (monotoneIntervalMap σ hσ I).length = σ I.snd - σ I.fst := rfl

/-- **Remark `rem:monotonicSigma`**: for any monotone activation `σ : ℝ → ℝ`, endpoint
evaluation `I ↦ [σ(I.fst), σ(I.snd)]` is an inclusion-isotonic interval extension and hence a
global interval enclosure of `σ`. -/
theorem isGlobalIntervalEnclosure₁_monotone {σ : ℝ → ℝ} (hσ : Monotone σ) :
    IsGlobalIntervalExtension₁ σ (monotoneIntervalMap σ hσ) ∧
      IsGlobalInclusionMonotonic₁ (monotoneIntervalMap σ hσ) ∧
      IsGlobalIntervalEnclosure₁ σ (monotoneIntervalMap σ hσ) := by
  have hext : IsGlobalIntervalExtension₁ σ (monotoneIntervalMap σ hσ) := by
    rw [isGlobalIntervalExtension₁_iff]
    intro r
    ext <;> simp
  have hmono : IsGlobalInclusionMonotonic₁ (monotoneIntervalMap σ hσ) := by
    rw [isGlobalInclusionMonotonic₁_iff]
    intro I J hIJ
    exact ⟨hσ hIJ.1, hσ hIJ.2⟩
  exact ⟨hext, hmono, isGlobalIntervalEnclosure₁_of_extension_of_mono hmono hext⟩

/-- Global Hölder continuity of a scalar interval map `Fσ : 𝕀ℝ → 𝕀ℝ` with constant `C > 0` and
exponent `γ ∈ (0, 1]`. -/
def IsGlobalIntervalHolder₁ (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (C γ : ℝ) : Prop :=
  0 < C ∧ γ ∈ Ioc 0 1 ∧ ∀ I : NonemptyInterval ℝ, (Fσ I).length ≤ C * I.length ^ γ

lemma isGlobalIntervalHolder₁_iff (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (C γ : ℝ) :
    IsGlobalIntervalHolder₁ Fσ C γ ↔
      0 < C ∧ γ ∈ Ioc 0 1 ∧ ∀ I : NonemptyInterval ℝ, (Fσ I).length ≤ C * I.length ^ γ := Iff.rfl

/-- Any scalar map admitting a global Hölder-continuous interval enclosure is continuous. -/
theorem continuous_of_global_holder_enclosure {σ : ℝ → ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} {C γ : ℝ}
    (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hHold : IsGlobalIntervalHolder₁ Fσ C γ) : Continuous σ := by
  rcases (isGlobalIntervalEnclosure₁_iff σ Fσ).mp hEnc with ⟨_, hmem⟩
  rcases (isGlobalIntervalHolder₁_iff Fσ C γ).mp hHold with ⟨hC, ⟨hγ0, _⟩, hlen⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  let δ : ℝ := (ε / (2 * C)) ^ (1 / γ)
  have hbase : 0 < ε / (2 * C) := div_pos hε (by linarith)
  refine ⟨δ, Real.rpow_pos_of_pos hbase (1 / γ), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  let I : NonemptyInterval ℝ := NonemptyInterval.unordered x y
  have hσx : σ x ∈ Fσ I := hmem I x (NonemptyInterval.left_mem_unordered x y)
  have hσy : σ y ∈ Fσ I := hmem I y (NonemptyInterval.right_mem_unordered x y)
  have hdiff : |σ y - σ x| ≤ (Fσ I).length :=
    show |σ y - σ x| ≤ (Fσ I).snd - (Fσ I).fst from
      abs_le.mpr ⟨by linarith [hσx.2, hσy.1], by linarith [hσx.1, hσy.2]⟩
  have hIlen : I.length = |y - x| := by
    change (NonemptyInterval.unordered x y).snd - (NonemptyInterval.unordered x y).fst = |y - x|
    rw [NonemptyInterval.snd_unordered, NonemptyInterval.fst_unordered, max_sub_min_eq_abs,
      abs_sub_comm]
  calc |σ y - σ x| ≤ (Fσ I).length := hdiff
    _ ≤ C * I.length ^ γ := hlen I
    _ = C * |y - x| ^ γ := by rw [hIlen]
    _ ≤ C * δ ^ γ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hy.le hγ0.le) hC.le
    _ = ε / 2 := by
        dsimp [δ]
        rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
        field_simp
    _ < ε := by linarith

/-! ### Algorithm 6 (`alg: nn fval bounds`) -/

/-- Interval affine layer evaluation `W * X + pureVec b` on interval boxes. -/
@[expose] noncomputable def affineLayerBoxEval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (X : Fin m → NonemptyInterval ℝ) : Fin n → NonemptyInterval ℝ :=
  NonemptyInterval.matMulVec (NonemptyInterval.pureMat L.weight) X +
    NonemptyInterval.pureVec L.bias

lemma affineLayerBoxEval_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (X : Fin m → NonemptyInterval ℝ) :
    affineLayerBoxEval L X =
      NonemptyInterval.matMulVec (NonemptyInterval.pureMat L.weight) X +
        NonemptyInterval.pureVec L.bias := rfl

@[simp]
lemma affineLayerBoxEval_apply {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (X : Fin m → NonemptyInterval ℝ) (i : Fin n) :
    affineLayerBoxEval L X i =
      NonemptyInterval.matMulVec (NonemptyInterval.pureMat L.weight) X i +
        NonemptyInterval.pure (L.bias i) := rfl

lemma affineLayerBoxEval_pureVec {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x : Fin m → ℝ) :
    affineLayerBoxEval L (NonemptyInterval.pureVec x) =
      NonemptyInterval.pureVec (L.eval x) := by
  rw [affineLayerBoxEval_def, NonemptyInterval.matMulVec_pureMat_pureVec]
  ext i <;> simp [NeuralNetwork.AffineLayer.eval_apply]

lemma affineLayerBoxEval_mono {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {X Y : Fin m → NonemptyInterval ℝ} (hXY : X ≤ Y) :
    affineLayerBoxEval L X ≤ affineLayerBoxEval L Y := by
  intro i
  rw [affineLayerBoxEval_apply, affineLayerBoxEval_apply]
  exact NonemptyInterval.add_mono_interval
    (NonemptyInterval.matMulVec_mono (fun _ _ ↦ le_rfl) hXY i) le_rfl

lemma eval_mem_affineLayerBoxEval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {x : Fin m → ℝ} {X : Fin m → NonemptyInterval ℝ} (hx : ∀ j, x j ∈ X j) (i : Fin n) :
    L.eval x i ∈ affineLayerBoxEval L X i := by
  rw [NeuralNetwork.AffineLayer.eval_apply, affineLayerBoxEval_apply]
  have hmul : L.weight.mulVec x i ∈
      NonemptyInterval.matMulVec (NonemptyInterval.pureMat L.weight) X i :=
    NonemptyInterval.mulVec_mem_matMulVec (fun _ _ ↦ NonemptyInterval.mem_pure.mpr rfl) hx i
  have hbias : L.bias i ∈ NonemptyInterval.pure (L.bias i) := NonemptyInterval.mem_pure.mpr rfl
  exact ⟨add_le_add hmul.1 hbias.1, add_le_add hmul.2 hbias.2⟩

lemma boxWidth_affineLayerBoxEval_le {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (X : Fin m → NonemptyInterval ℝ) :
    NonemptyInterval.boxWidth (affineLayerBoxEval L X) ≤
      NonemptyInterval.realMatRowSumNorm L.weight * NonemptyInterval.boxWidth X := by
  rw [affineLayerBoxEval_def]
  calc NonemptyInterval.boxWidth
        (NonemptyInterval.matMulVec (NonemptyInterval.pureMat L.weight) X +
          NonemptyInterval.pureVec L.bias)
      ≤ NonemptyInterval.boxWidth
          (NonemptyInterval.matMulVec (NonemptyInterval.pureMat L.weight) X) +
          NonemptyInterval.boxWidth (NonemptyInterval.pureVec L.bias) :=
        NonemptyInterval.boxWidth_add_le _ _
    _ = NonemptyInterval.boxWidth
          (NonemptyInterval.matMulVec (NonemptyInterval.pureMat L.weight) X) := by
        rw [NonemptyInterval.boxWidth_pureVec, add_zero]
    _ ≤ NonemptyInterval.realMatRowSumNorm L.weight * NonemptyInterval.boxWidth X :=
        NonemptyInterval.boxWidth_pureMat_matMulVec_le L.weight X

/-- Coordinatewise application of a univariate interval map `Fσ : 𝕀ℝ → 𝕀ℝ` to an interval
vector `X : Fin d → 𝕀ℝ`. -/
@[expose] def multidimIntervalAct (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) {d : ℕ}
    (X : Fin d → NonemptyInterval ℝ) : Fin d → NonemptyInterval ℝ :=
  fun i ↦ Fσ (X i)

lemma multidimIntervalAct_def (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) {d : ℕ}
    (X : Fin d → NonemptyInterval ℝ) :
    multidimIntervalAct Fσ X = fun i ↦ Fσ (X i) := rfl

@[simp]
lemma multidimIntervalAct_apply (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) {d : ℕ}
    (X : Fin d → NonemptyInterval ℝ) (i : Fin d) :
    multidimIntervalAct Fσ X i = Fσ (X i) := rfl

lemma multidimIntervalAct_pureVec {σ : ℝ → ℝ} {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hext : IsGlobalIntervalExtension₁ σ Fσ) {d : ℕ} (x : Fin d → ℝ) :
    multidimIntervalAct Fσ (NonemptyInterval.pureVec x) =
      NonemptyInterval.pureVec (NeuralNetwork.multidimAct σ x) := by
  ext i
  · simp [multidimIntervalAct_apply, ((isGlobalIntervalExtension₁_iff σ Fσ).mp hext) (x i)]
  · simp [multidimIntervalAct_apply, ((isGlobalIntervalExtension₁_iff σ Fσ).mp hext) (x i)]

lemma multidimIntervalAct_mono {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) {d : ℕ} {X Y : Fin d → NonemptyInterval ℝ}
    (hXY : X ≤ Y) :
    multidimIntervalAct Fσ X ≤ multidimIntervalAct Fσ Y := fun i ↦
  ((isGlobalInclusionMonotonic₁_iff Fσ).mp hmono) (X i) (Y i) (hXY i)

lemma boxWidth_multidimIntervalAct_le {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {C γ : ℝ} (hhold : IsGlobalIntervalHolder₁ Fσ C γ) {d : ℕ}
    (X : Fin d → NonemptyInterval ℝ) :
    NonemptyInterval.boxWidth (multidimIntervalAct Fσ X) ≤
      C * (NonemptyInterval.boxWidth X) ^ γ := by
  rw [isGlobalIntervalHolder₁_iff] at hhold
  rcases hhold with ⟨hC, ⟨hγ0, _⟩, hlen⟩
  refine (NonemptyInterval.boxWidth_le_iff
    (mul_nonneg hC.le (Real.rpow_nonneg (NonemptyInterval.boxWidth_nonneg X) γ))).mpr fun i ↦ ?_
  rw [multidimIntervalAct_apply]
  have h1 := hlen (X i)
  have h2 : (X i).length ^ γ ≤ (NonemptyInterval.boxWidth X) ^ γ :=
    Real.rpow_le_rpow (X i).length_nonneg (NonemptyInterval.length_apply_le_boxWidth X i) hγ0.le
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)

/-- Hidden activation box vector `X^{(k)}(K)` at layer `k ≤ c.hiddenLength` of an `ANNChain`,
structurally mirroring `NeuralNetwork.ANNChain.hiddenActivation` (Algorithm 6). -/
@[expose] noncomputable def fvalActChain : {m n : ℕ} → (c : NeuralNetwork.ANNChain m n) →
    (NonemptyInterval ℝ → NonemptyInterval ℝ) → (k : ℕ) →
    (Fin m → NonemptyInterval ℝ) → Fin (c.dimAt k) → NonemptyInterval ℝ
  | _, _, _, _, 0, K => K
  | _, _, .single _, _, _ + 1, _ => fun _ ↦ 0
  | _, _, .cons head tail, Fσ, k + 1, K =>
      fvalActChain tail Fσ k (multidimIntervalAct Fσ (affineLayerBoxEval head K))

@[simp]
lemma fvalActChain_zero {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (K : Fin m → NonemptyInterval ℝ) :
    fvalActChain c Fσ 0 K = K := by
  cases c <;> rfl

@[simp]
lemma fvalActChain_cons_succ {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (j : ℕ) (K : Fin m → NonemptyInterval ℝ) :
    fvalActChain (NeuralNetwork.ANNChain.cons head tail) Fσ (j + 1) K =
      fvalActChain tail Fσ j (multidimIntervalAct Fσ (affineLayerBoxEval head K)) := rfl

/-- Pre-activation box vector `Z^{(ℓ)}(K)` at layer `ℓ ≤ c.length` of an `ANNChain`, structurally
mirroring `NeuralNetwork.ANNChain.preActivation` (**Algorithm 6**, `alg: nn fval bounds`). -/
@[expose] noncomputable def fvalPreChain : {m n : ℕ} → (c : NeuralNetwork.ANNChain m n) →
    (NonemptyInterval ℝ → NonemptyInterval ℝ) → (ℓ : ℕ) →
    (Fin m → NonemptyInterval ℝ) → Fin (c.dimAt ℓ) → NonemptyInterval ℝ
  | _, _, _, _, 0, K => K
  | _, _, .single L, _, 1, K => affineLayerBoxEval L K
  | _, _, .single _, _, _ + 2, _ => fun _ ↦ 0
  | _, _, .cons head _, _, 1, K => affineLayerBoxEval head K
  | _, _, .cons head tail, Fσ, k + 2, K =>
      fvalPreChain tail Fσ (k + 1) (multidimIntervalAct Fσ (affineLayerBoxEval head K))

@[simp]
lemma fvalPreChain_zero {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (K : Fin m → NonemptyInterval ℝ) :
    fvalPreChain c Fσ 0 K = K := by
  cases c <;> rfl

@[simp]
lemma fvalPreChain_single_one {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (K : Fin m → NonemptyInterval ℝ) :
    fvalPreChain (NeuralNetwork.ANNChain.single L) Fσ 1 K = affineLayerBoxEval L K := rfl

@[simp]
lemma fvalPreChain_cons_one {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin m → NonemptyInterval ℝ) :
    fvalPreChain (NeuralNetwork.ANNChain.cons head tail) Fσ 1 K = affineLayerBoxEval head K := rfl

@[simp]
lemma fvalPreChain_cons_add_two {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (j : ℕ) (K : Fin m → NonemptyInterval ℝ) :
    fvalPreChain (NeuralNetwork.ANNChain.cons head tail) Fσ (j + 2) K =
      fvalPreChain tail Fσ (j + 1) (multidimIntervalAct Fσ (affineLayerBoxEval head K)) := rfl

theorem fvalPreChain_succ_eq {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) {k : ℕ} (hk : k < c.length)
    (K : Fin m → NonemptyInterval ℝ) :
    fvalPreChain c Fσ (k + 1) K = affineLayerBoxEval (c.layerAt k) (fvalActChain c Fσ k K) := by
  induction c generalizing k with
  | single L =>
    have hk0 : k = 0 := by simp only [NeuralNetwork.ANNChain.length_single] at hk; omega
    subst hk0
    rfl
  | cons head tail ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hk' : k' < tail.length := by
        simp only [NeuralNetwork.ANNChain.length_cons] at hk
        omega
      exact ih hk' (multidimIntervalAct Fσ (affineLayerBoxEval head K))

theorem fvalActChain_succ_eq {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) {k : ℕ} (hk : k < c.hiddenLength)
    (K : Fin m → NonemptyInterval ℝ) :
    fvalActChain c Fσ (k + 1) K = multidimIntervalAct Fσ (fvalPreChain c Fσ (k + 1) K) := by
  induction c generalizing k with
  | single _ => simp at hk
  | cons head tail ih =>
    cases k with
    | zero =>
      rw [fvalActChain_cons_succ, fvalActChain_zero, fvalPreChain_cons_one]; rfl
    | succ k' =>
      have hk' : k' < tail.hiddenLength := by
        have h1 := tail.one_le_length
        simp only [NeuralNetwork.ANNChain.hiddenLength_def,
          NeuralNetwork.ANNChain.length_cons] at hk ⊢
        omega
      exact ih hk' (multidimIntervalAct Fσ (affineLayerBoxEval head K))

/-- Hidden activation box vector `X^{(k)}(K)` at layer `k ≤ Φ.hiddenLength` of an `ANN`
(Algorithm 6). -/
@[expose] noncomputable def fvalAct (Φ : NeuralNetwork.ANN)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (k : ℕ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) : Fin (Φ.dimAt k) → NonemptyInterval ℝ :=
  fvalActChain Φ.chain Fσ k K

lemma fvalAct_def (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (k : ℕ) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    fvalAct Φ Fσ k K = fvalActChain Φ.chain Fσ k K := rfl

@[simp]
lemma fvalAct_zero (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    fvalAct Φ Fσ 0 K = K :=
  fvalActChain_zero Φ.chain Fσ K

/-- Pre-activation box vector `Z^{(ℓ)}(K) = Fval_{Φ, ℓ, Σ}(K)` at layer `ℓ ≤ Φ.length` of an
`ANN` (**Algorithm 6**, `alg: nn fval bounds`). -/
@[expose] noncomputable def fvalPre (Φ : NeuralNetwork.ANN)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (ℓ : ℕ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) : Fin (Φ.dimAt ℓ) → NonemptyInterval ℝ :=
  fvalPreChain Φ.chain Fσ ℓ K

lemma fvalPre_def (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (ℓ : ℕ) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    fvalPre Φ Fσ ℓ K = fvalPreChain Φ.chain Fσ ℓ K := rfl

@[simp]
lemma fvalPre_zero (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    fvalPre Φ Fσ 0 K = K :=
  fvalPreChain_zero Φ.chain Fσ K

/-- Layerwise pre-activation recurrence for Algorithm 6:
`Fval_{Φ, k+1, Σ}(K) = W^{(k)} X^{(k)}(K) + b^{(k)}` for `k < Φ.length`. -/
theorem fvalPre_succ_eq (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    {k : ℕ} (hk : k < Φ.length) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    fvalPre Φ Fσ (k + 1) K = affineLayerBoxEval (Φ.layerAt k) (fvalAct Φ Fσ k K) :=
  fvalPreChain_succ_eq Φ.chain Fσ hk K

/-- Layerwise activation recurrence for Algorithm 6:
`X^{(k+1)}(K) = Σ(Fval_{Φ, k+1, Σ}(K))` for `k < Φ.hiddenLength`. -/
theorem fvalAct_succ_eq (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    {k : ℕ} (hk : k < Φ.hiddenLength) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    fvalAct Φ Fσ (k + 1) K = multidimIntervalAct Fσ (fvalPre Φ Fσ (k + 1) K) :=
  fvalActChain_succ_eq Φ.chain Fσ hk K

/-- Output-layer interval box `Fval_{Φ, L+1, Σ}(K) ∈ 𝕀ℝ^{d_{L+1}}` enclosing `Φ.realize σ`
(Remark after Algorithm 6). -/
@[expose] noncomputable def fvalOut (Φ : NeuralNetwork.ANN)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) (i : Fin Φ.outDim) : NonemptyInterval ℝ :=
  fvalPre Φ Fσ Φ.length K (i.cast Φ.chain.dimAt_length.symm)

lemma fvalOut_def (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    fvalOut Φ Fσ = fun K i ↦ fvalPre Φ Fσ Φ.length K (i.cast Φ.chain.dimAt_length.symm) := rfl

@[simp]
lemma fvalOut_apply (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) (i : Fin Φ.outDim) :
    fvalOut Φ Fσ K i = fvalPre Φ Fσ Φ.length K (i.cast Φ.chain.dimAt_length.symm) := rfl

/-! ### Interval Extension, Inclusion Isotonicity, and Interval Enclosure of `Fval` -/

private lemma fvalPreChain_pureVec {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {σ : ℝ → ℝ} {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hext : IsGlobalIntervalExtension₁ σ Fσ) (ℓ : ℕ) (x : Fin m → ℝ) :
    fvalPreChain c Fσ ℓ (NonemptyInterval.pureVec x) =
      NonemptyInterval.pureVec (c.preActivation σ ℓ x) := by
  induction c generalizing ℓ with
  | single L =>
    match ℓ with
    | 0 => rfl
    | 1 => exact affineLayerBoxEval_pureVec L x
    | _ + 2 =>
      ext i <;> rfl
  | cons head tail ih =>
    match ℓ with
    | 0 => rfl
    | 1 => exact affineLayerBoxEval_pureVec head x
    | j + 2 =>
      rw [fvalPreChain_cons_add_two, NeuralNetwork.ANNChain.preActivation_cons_add_two,
        affineLayerBoxEval_pureVec, multidimIntervalAct_pureVec hext]
      exact ih (j + 1) _

theorem fvalPre_pureVec {σ : ℝ → ℝ} {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hext : IsGlobalIntervalExtension₁ σ Fσ) (Φ : NeuralNetwork.ANN) (ℓ : ℕ)
    (x : Fin Φ.inDim → ℝ) :
    fvalPre Φ Fσ ℓ (NonemptyInterval.pureVec x) =
      NonemptyInterval.pureVec (Φ.preActivation σ ℓ x) :=
  fvalPreChain_pureVec Φ.chain hext ℓ x

theorem fvalOut_pureVec {σ : ℝ → ℝ} {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hext : IsGlobalIntervalExtension₁ σ Fσ) (Φ : NeuralNetwork.ANN) (x : Fin Φ.inDim → ℝ) :
    fvalOut Φ Fσ (NonemptyInterval.pureVec x) =
      NonemptyInterval.pureVec (Φ.realize σ x) := by
  ext i <;>
    simp [fvalOut_apply, fvalPre_pureVec hext, NeuralNetwork.ANN.preActivation_length_apply]

/-- **Proposition `prop: fval interval extension`**: if `Fσ` is an interval extension of `σ`,
then for every `ℓ` (in particular `ℓ = 1, ..., L + 1`), `fvalPre Φ Fσ ℓ` is an interval extension
of `Φ.preActivation σ ℓ`. -/
theorem isBoxIntervalExtension_fvalPre {σ : ℝ → ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hext : IsGlobalIntervalExtension₁ σ Fσ)
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) (ℓ : ℕ) :
    NonemptyInterval.IsBoxIntervalExtension Ω (Φ.preActivation σ ℓ) (fvalPre Φ Fσ ℓ) := by
  rw [NonemptyInterval.isBoxIntervalExtension_iff]
  exact fun x _ ↦ fvalPre_pureVec hext Φ ℓ x

theorem isBoxIntervalExtension_fvalOut {σ : ℝ → ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hext : IsGlobalIntervalExtension₁ σ Fσ)
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxIntervalExtension Ω (Φ.realize σ) (fvalOut Φ Fσ) := by
  rw [NonemptyInterval.isBoxIntervalExtension_iff]
  exact fun x _ ↦ fvalOut_pureVec hext Φ x

private lemma fvalActChain_mono {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hmono : IsGlobalInclusionMonotonic₁ Fσ)
    (k : ℕ) {K' K : Fin m → NonemptyInterval ℝ} (hKK' : K' ≤ K) :
    fvalActChain c Fσ k K' ≤ fvalActChain c Fσ k K := by
  induction c generalizing k with
  | single _ =>
    cases k with
    | zero => exact hKK'
    | succ _ => intro i; exact le_rfl
  | cons head tail ih =>
    cases k with
    | zero => exact hKK'
    | succ k' =>
      rw [fvalActChain_cons_succ, fvalActChain_cons_succ]
      exact ih k' (multidimIntervalAct_mono hmono (affineLayerBoxEval_mono head hKK'))

private lemma fvalPreChain_mono {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hmono : IsGlobalInclusionMonotonic₁ Fσ)
    (ℓ : ℕ) {K' K : Fin m → NonemptyInterval ℝ} (hKK' : K' ≤ K) :
    fvalPreChain c Fσ ℓ K' ≤ fvalPreChain c Fσ ℓ K := by
  induction c generalizing ℓ with
  | single L =>
    match ℓ with
    | 0 => exact hKK'
    | 1 => exact affineLayerBoxEval_mono L hKK'
    | _ + 2 => intro i; exact le_rfl
  | cons head tail ih =>
    match ℓ with
    | 0 => exact hKK'
    | 1 => exact affineLayerBoxEval_mono head hKK'
    | j + 2 =>
      rw [fvalPreChain_cons_add_two, fvalPreChain_cons_add_two]
      exact ih (j + 1) (multidimIntervalAct_mono hmono (affineLayerBoxEval_mono head hKK'))

theorem fvalAct_mono {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (Φ : NeuralNetwork.ANN) (k : ℕ)
    {K' K : Fin Φ.inDim → NonemptyInterval ℝ} (hKK' : K' ≤ K) :
    fvalAct Φ Fσ k K' ≤ fvalAct Φ Fσ k K :=
  fvalActChain_mono Φ.chain hmono k hKK'

theorem fvalPre_mono {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (Φ : NeuralNetwork.ANN) (ℓ : ℕ)
    {K' K : Fin Φ.inDim → NonemptyInterval ℝ} (hKK' : K' ≤ K) :
    fvalPre Φ Fσ ℓ K' ≤ fvalPre Φ Fσ ℓ K :=
  fvalPreChain_mono Φ.chain hmono ℓ hKK'

theorem fvalOut_mono {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (Φ : NeuralNetwork.ANN)
    {K' K : Fin Φ.inDim → NonemptyInterval ℝ} (hKK' : K' ≤ K) :
    fvalOut Φ Fσ K' ≤ fvalOut Φ Fσ K := fun i ↦
  fvalPre_mono hmono Φ Φ.length hKK' (i.cast Φ.chain.dimAt_length.symm)

/-- **Proposition `prop: fval inclusion isotonic`**: if `Fσ` is inclusion isotonic, then `fvalPre`
is inclusion isotonic on subboxes of `Ω`. -/
theorem isBoxInclusionMonotonicOn_fvalPre {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (Φ : NeuralNetwork.ANN)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) (ℓ : ℕ) :
    NonemptyInterval.IsBoxInclusionMonotonicOn Ω (fvalPre Φ Fσ ℓ) := by
  rw [NonemptyInterval.isBoxInclusionMonotonicOn_iff]
  exact fun _ _ _ _ hKK' ↦ fvalPre_mono hmono Φ ℓ hKK'

theorem isBoxInclusionMonotonicOn_fvalOut {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (Φ : NeuralNetwork.ANN)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxInclusionMonotonicOn Ω (fvalOut Φ Fσ) := by
  rw [NonemptyInterval.isBoxInclusionMonotonicOn_iff]
  exact fun _ _ _ _ hKK' ↦ fvalOut_mono hmono Φ hKK'

/-- **Corollary `cor: fval int encl` (Moore form)**: if `Fσ` is an inclusion-isotonic interval
extension of `σ`, then `fvalPre Φ Fσ ℓ` is an interval enclosure of `Φ.preActivation σ ℓ`. -/
theorem isBoxIntervalEnclosure_fvalPre_of_extension_of_mono {σ : ℝ → ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hext : IsGlobalIntervalExtension₁ σ Fσ)
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (Φ : NeuralNetwork.ANN)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) (ℓ : ℕ) :
    NonemptyInterval.IsBoxIntervalEnclosure Ω (Φ.preActivation σ ℓ) (fvalPre Φ Fσ ℓ) :=
  NonemptyInterval.isBoxIntervalEnclosure_of_extension_of_mono
    (isBoxInclusionMonotonicOn_fvalPre hmono Φ Ω ℓ)
    (isBoxIntervalExtension_fvalPre hext Φ Ω ℓ)

theorem isBoxIntervalEnclosure_fvalOut_of_extension_of_mono {σ : ℝ → ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hext : IsGlobalIntervalExtension₁ σ Fσ)
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (Φ : NeuralNetwork.ANN)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxIntervalEnclosure Ω (Φ.realize σ) (fvalOut Φ Fσ) :=
  NonemptyInterval.isBoxIntervalEnclosure_of_extension_of_mono
    (isBoxInclusionMonotonicOn_fvalOut hmono Φ Ω)
    (isBoxIntervalExtension_fvalOut hext Φ Ω)

private lemma preActivation_mem_fvalPreChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {σ : ℝ → ℝ} {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ) (ℓ : ℕ)
    {x : Fin m → ℝ} {K : Fin m → NonemptyInterval ℝ} (hx : ∀ j, x j ∈ K j)
    (i : Fin (c.dimAt ℓ)) :
    c.preActivation σ ℓ x i ∈ fvalPreChain c Fσ ℓ K i := by
  have hEnc' := (isGlobalIntervalEnclosure₁_iff σ Fσ).mp hEnc
  induction c generalizing ℓ with
  | single L =>
    match ℓ with
    | 0 => exact hx i
    | 1 => exact eval_mem_affineLayerBoxEval L hx i
    | _ + 2 => exact NonemptyInterval.mem_pure.mpr rfl
  | cons head tail ih =>
    match ℓ with
    | 0 => exact hx i
    | 1 => exact eval_mem_affineLayerBoxEval head hx i
    | j + 2 =>
      rw [NeuralNetwork.ANNChain.preActivation_cons_add_two, fvalPreChain_cons_add_two]
      refine ih (j + 1) (fun r ↦ ?_) i
      rw [NeuralNetwork.multidimAct_apply, multidimIntervalAct_apply]
      exact hEnc'.2 (affineLayerBoxEval head K r) (head.eval x r)
        (eval_mem_affineLayerBoxEval head hx r)

/-- **Corollary `cor: fval int encl` (enclosure form)**: if `Fσ` is a global interval enclosure of
`σ` (not necessarily an interval extension), `fvalPre Φ Fσ ℓ` is an interval enclosure of
`Φ.preActivation σ ℓ` on `Ω`. -/
theorem isBoxIntervalEnclosure_fvalPre {σ : ℝ → ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) (ℓ : ℕ) :
    NonemptyInterval.IsBoxIntervalEnclosure Ω (Φ.preActivation σ ℓ) (fvalPre Φ Fσ ℓ) := by
  have hmono := ((isGlobalIntervalEnclosure₁_iff σ Fσ).mp hEnc).1
  rw [NonemptyInterval.isBoxIntervalEnclosure_iff]
  exact ⟨isBoxInclusionMonotonicOn_fvalPre hmono Φ Ω ℓ,
    fun K _ x hx i ↦ preActivation_mem_fvalPreChain Φ.chain hEnc ℓ hx i⟩

/-- Output-layer interval enclosure: if `Fσ` is a global interval enclosure of `σ`, then
`fvalOut Φ Fσ` is a box interval enclosure of `Φ.realize σ` on `Ω`. -/
theorem isBoxIntervalEnclosure_fvalOut {σ : ℝ → ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxIntervalEnclosure Ω (Φ.realize σ) (fvalOut Φ Fσ) := by
  have hmono := ((isGlobalIntervalEnclosure₁_iff σ Fσ).mp hEnc).1
  rw [NonemptyInterval.isBoxIntervalEnclosure_iff]
  refine ⟨isBoxInclusionMonotonicOn_fvalOut hmono Φ Ω, fun K _ x hx i ↦ ?_⟩
  rw [← Φ.preActivation_length_apply σ x i, fvalOut_apply]
  exact preActivation_mem_fvalPreChain Φ.chain hEnc Φ.length hx _

/-! ### Proposition `prop: fval hölder` -/

/-- Sharp Hölder constant for `fvalPre Φ Fσ ℓ`:
`(∏_{j=0}^{ℓ-2} C_σ^{γ_σ^j}) * (∏_{k=0}^{ℓ-1} ‖W^{(k)}‖^{γ_σ^{ℓ - 1 - k}})`. -/
@[expose] noncomputable def fvalHolderConst (Φ : NeuralNetwork.ANN) (C_σ γ_σ : ℝ)
    (ℓ : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (ℓ - 1), C_σ ^ (γ_σ ^ j)) *
    (∏ k ∈ Finset.range ℓ,
      (NonemptyInterval.realMatRowSumNorm (Φ.layerAt k).weight) ^ (γ_σ ^ (ℓ - 1 - k)))

lemma fvalHolderConst_def (Φ : NeuralNetwork.ANN) (C_σ γ_σ : ℝ) (ℓ : ℕ) :
    fvalHolderConst Φ C_σ γ_σ ℓ =
      (∏ j ∈ Finset.range (ℓ - 1), C_σ ^ (γ_σ ^ j)) *
        (∏ k ∈ Finset.range ℓ,
          (NonemptyInterval.realMatRowSumNorm (Φ.layerAt k).weight) ^ (γ_σ ^ (ℓ - 1 - k))) := rfl

theorem fvalHolderConst_nonneg (Φ : NeuralNetwork.ANN) {C_σ γ_σ : ℝ}
    (hC : 0 ≤ C_σ) (ℓ : ℕ) :
    0 ≤ fvalHolderConst Φ C_σ γ_σ ℓ := by
  rw [fvalHolderConst_def]
  exact mul_nonneg
    (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg hC _)
    (Finset.prod_nonneg fun k _ ↦
      Real.rpow_nonneg (NonemptyInterval.realMatRowSumNorm_nonneg _) _)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma fvalHolderConst_succ (Φ : NeuralNetwork.ANN) {C_σ γ_σ : ℝ}
    (hC : 0 ≤ C_σ) (m : ℕ) (hm : 1 ≤ m) :
    fvalHolderConst Φ C_σ γ_σ (m + 1) =
      NonemptyInterval.realMatRowSumNorm (Φ.layerAt m).weight * C_σ *
        (fvalHolderConst Φ C_σ γ_σ m) ^ γ_σ := by
  rw [fvalHolderConst_def, fvalHolderConst_def]
  have hp1_nn : 0 ≤ ∏ j ∈ Finset.range (m - 1), C_σ ^ (γ_σ ^ j) :=
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg hC _
  have hp2_nn : 0 ≤ ∏ k ∈ Finset.range m,
      (NonemptyInterval.realMatRowSumNorm (Φ.layerAt k).weight) ^ (γ_σ ^ (m - 1 - k)) :=
    Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (NonemptyInterval.realMatRowSumNorm_nonneg _) _
  rw [Real.mul_rpow hp1_nn hp2_nn]
  rw [finset_prod_rpow (Finset.range (m - 1)) _ (fun _ _ ↦ Real.rpow_nonneg hC _) γ_σ]
  rw [finset_prod_rpow (Finset.range m) _
    (fun _ _ ↦ Real.rpow_nonneg (NonemptyInterval.realMatRowSumNorm_nonneg _) _) γ_σ]
  have hP1 : C_σ * ∏ j ∈ Finset.range (m - 1), (C_σ ^ (γ_σ ^ j)) ^ γ_σ =
      ∏ j ∈ Finset.range m, C_σ ^ (γ_σ ^ j) := by
    have hprod_eq : ∏ j ∈ Finset.range (m - 1), (C_σ ^ (γ_σ ^ j)) ^ γ_σ =
        ∏ j ∈ Finset.range (m - 1), C_σ ^ (γ_σ ^ (j + 1)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul hC, pow_succ]
    rw [hprod_eq]
    conv_lhs => rw [← Real.rpow_one C_σ, ← pow_zero γ_σ]
    have hm_sub : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    conv_rhs => rw [← hm_sub, Finset.prod_range_succ']
    simp [mul_comm]
  have hP2 : NonemptyInterval.realMatRowSumNorm (Φ.layerAt m).weight *
        ∏ k ∈ Finset.range m,
          ((NonemptyInterval.realMatRowSumNorm (Φ.layerAt k).weight) ^ (γ_σ ^ (m - 1 - k))) ^ γ_σ =
      ∏ k ∈ Finset.range (m + 1),
        (NonemptyInterval.realMatRowSumNorm (Φ.layerAt k).weight) ^ (γ_σ ^ (m - k)) := by
    have hprod_eq :
        ∏ k ∈ Finset.range m,
          ((NonemptyInterval.realMatRowSumNorm (Φ.layerAt k).weight) ^
            (γ_σ ^ (m - 1 - k))) ^ γ_σ =
        ∏ k ∈ Finset.range m,
          (NonemptyInterval.realMatRowSumNorm (Φ.layerAt k).weight) ^ (γ_σ ^ (m - k)) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [← Real.rpow_mul (NonemptyInterval.realMatRowSumNorm_nonneg _), ← pow_succ]
      congr 2
      omega
    rw [hprod_eq, Finset.prod_range_succ, Nat.sub_self, pow_zero, Real.rpow_one, mul_comm]
  have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm1, ← hP1, ← hP2]
  ring

/-- **Sharp Proposition `prop: fval hölder`**: for every `1 ≤ ℓ ≤ Φ.length` and every box `K`,
`w(Fval_{Φ, ℓ, Σ}(K)) ≤ fvalHolderConst Φ C_σ γ_σ ℓ * w(K)^{γ_σ^{ℓ - 1}}`. -/
theorem fvalPre_boxWidth_le_sharp (Φ : NeuralNetwork.ANN)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} {C_σ γ_σ : ℝ}
    (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ Φ.length)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    NonemptyInterval.boxWidth (fvalPre Φ Fσ ℓ K) ≤
      fvalHolderConst Φ C_σ γ_σ ℓ * (NonemptyInterval.boxWidth K) ^ (γ_σ ^ (ℓ - 1)) := by
  have hhold' := (isGlobalIntervalHolder₁_iff Fσ C_σ γ_σ).mp hhold
  rcases hhold' with ⟨hC_pos, ⟨hγ0, _⟩, _⟩
  induction ℓ with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [fvalPre_succ_eq Φ Fσ Φ.length_pos K, fvalAct_zero]
      have h1 : fvalHolderConst Φ C_σ γ_σ 1 =
          NonemptyInterval.realMatRowSumNorm (Φ.layerAt 0).weight := by
        rw [fvalHolderConst_def]
        simp
      rw [h1, Nat.sub_self, pow_zero, Real.rpow_one]
      exact boxWidth_affineLayerBoxEval_le (Φ.layerAt 0) K
    | succ r =>
      have hm1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      have hm2 : r + 1 ≤ Φ.length := by omega
      have ihm := ih hm1 hm2
      have hm_lt : r + 1 < Φ.length := by omega
      have hr_hid : r < Φ.hiddenLength := by
        rw [NeuralNetwork.ANN.hiddenLength_def]
        omega
      rw [fvalPre_succ_eq Φ Fσ hm_lt K, fvalAct_succ_eq Φ Fσ hr_hid K]
      have hstep1 := boxWidth_affineLayerBoxEval_le (Φ.layerAt (r + 1)) (fvalAct Φ Fσ (r + 1) K)
      rw [fvalAct_succ_eq Φ Fσ hr_hid K] at hstep1
      have hstep2 := boxWidth_multidimIntervalAct_le hhold (fvalPre Φ Fσ (r + 1) K)
      have hrpow :
          (NonemptyInterval.boxWidth (fvalPre Φ Fσ (r + 1) K)) ^ γ_σ ≤
            (fvalHolderConst Φ C_σ γ_σ (r + 1) *
              (NonemptyInterval.boxWidth K) ^ (γ_σ ^ (r + 1 - 1))) ^ γ_σ :=
        Real.rpow_le_rpow (NonemptyInterval.boxWidth_nonneg _) ihm hγ0.le
      have hfc_nn : 0 ≤ fvalHolderConst Φ C_σ γ_σ (r + 1) :=
        fvalHolderConst_nonneg Φ hC_pos.le (r + 1)
      have hpow_eq :
          (fvalHolderConst Φ C_σ γ_σ (r + 1) *
            (NonemptyInterval.boxWidth K) ^ (γ_σ ^ (r + 1 - 1))) ^ γ_σ =
            (fvalHolderConst Φ C_σ γ_σ (r + 1)) ^ γ_σ *
              (NonemptyInterval.boxWidth K) ^ (γ_σ ^ (r + 1)) := by
        rw [Real.mul_rpow hfc_nn (Real.rpow_nonneg (NonemptyInterval.boxWidth_nonneg K) _),
          ← Real.rpow_mul (NonemptyInterval.boxWidth_nonneg K)]
        congr 2
      rw [hpow_eq] at hrpow
      have hW_nn : 0 ≤ NonemptyInterval.realMatRowSumNorm (Φ.layerAt (r + 1)).weight :=
        NonemptyInterval.realMatRowSumNorm_nonneg _
      have h3 : NonemptyInterval.realMatRowSumNorm (Φ.layerAt (r + 1)).weight *
            NonemptyInterval.boxWidth (multidimIntervalAct Fσ (fvalPre Φ Fσ (r + 1) K)) ≤
          NonemptyInterval.realMatRowSumNorm (Φ.layerAt (r + 1)).weight *
            (C_σ * ((fvalHolderConst Φ C_σ γ_σ (r + 1)) ^ γ_σ *
              (NonemptyInterval.boxWidth K) ^ (γ_σ ^ (r + 1)))) :=
        mul_le_mul_of_nonneg_left (hstep2.trans (mul_le_mul_of_nonneg_left hrpow hC_pos.le)) hW_nn
      have hconst := fvalHolderConst_succ Φ (γ_σ := γ_σ) hC_pos.le (r + 1) hm1
      calc NonemptyInterval.boxWidth
            (affineLayerBoxEval (Φ.layerAt (r + 1))
              (multidimIntervalAct Fσ (fvalPre Φ Fσ (r + 1) K)))
          ≤ NonemptyInterval.realMatRowSumNorm (Φ.layerAt (r + 1)).weight *
              NonemptyInterval.boxWidth
                (multidimIntervalAct Fσ (fvalPre Φ Fσ (r + 1) K)) := hstep1
        _ ≤ NonemptyInterval.realMatRowSumNorm (Φ.layerAt (r + 1)).weight *
              (C_σ * ((fvalHolderConst Φ C_σ γ_σ (r + 1)) ^ γ_σ *
                (NonemptyInterval.boxWidth K) ^ (γ_σ ^ (r + 1)))) := h3
        _ = fvalHolderConst Φ C_σ γ_σ (r + 2) *
              (NonemptyInterval.boxWidth K) ^ (γ_σ ^ (r + 2 - 1)) := by
            rw [hconst, show r + 2 - 1 = r + 1 by omega]
            ring

/-- Box Hölder continuity of `fvalPre Φ Fσ ℓ` with explicit positive constant when
`0 < fvalHolderConst Φ C_σ γ_σ ℓ`. -/
theorem isBoxHolder_fvalPre_of_pos (Φ : NeuralNetwork.ANN)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} {C_σ γ_σ : ℝ}
    (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ Φ.length)
    (hpos : 0 < fvalHolderConst Φ C_σ γ_σ ℓ) :
    NonemptyInterval.IsBoxHolder Ω (fvalPre Φ Fσ ℓ)
      (fvalHolderConst Φ C_σ γ_σ ℓ) (γ_σ ^ (ℓ - 1)) := by
  have hγ := ((isGlobalIntervalHolder₁_iff Fσ C_σ γ_σ).mp hhold).2.1
  rw [NonemptyInterval.isBoxHolder_iff]
  refine ⟨hpos, ⟨pow_pos hγ.1 _, pow_le_one₀ hγ.1.le hγ.2⟩, fun K _ ↦ ?_⟩
  exact fvalPre_boxWidth_le_sharp Φ hhold hℓ1 hℓ2 K

/-- Unconditional box Hölder continuity of `fvalPre Φ Fσ ℓ` (using `max (fvalHolderConst ...) 1`
so `0 < C` holds even when some weight matrix is zero). -/
theorem isBoxHolder_fvalPre (Φ : NeuralNetwork.ANN)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} {C_σ γ_σ : ℝ}
    (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ Φ.length) :
    NonemptyInterval.IsBoxHolder Ω (fvalPre Φ Fσ ℓ)
      (max (fvalHolderConst Φ C_σ γ_σ ℓ) 1) (γ_σ ^ (ℓ - 1)) := by
  have hγ := ((isGlobalIntervalHolder₁_iff Fσ C_σ γ_σ).mp hhold).2.1
  rw [NonemptyInterval.isBoxHolder_iff]
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    ⟨pow_pos hγ.1 _, pow_le_one₀ hγ.1.le hγ.2⟩, fun K _ ↦ ?_⟩
  refine (fvalPre_boxWidth_le_sharp Φ hhold hℓ1 hℓ2 K).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (NonemptyInterval.boxWidth_nonneg K) _)

/-- **Proposition `prop: fval hölder`**: for every `1 ≤ ℓ ≤ Φ.length`, `fvalPre Φ Fσ ℓ` is box
Hölder continuous on `Ω` for some constant `C > 0` and exponent `γ ∈ (0, 1]`. -/
theorem isBoxHolder_fvalPre_exists (Φ : NeuralNetwork.ANN)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} {C_σ γ_σ : ℝ}
    (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ Φ.length) :
    ∃ C > 0, ∃ γ ∈ Ioc 0 1, NonemptyInterval.IsBoxHolder Ω (fvalPre Φ Fσ ℓ) C γ := by
  have h := isBoxHolder_fvalPre Φ hhold Ω hℓ1 hℓ2
  have h' := (NonemptyInterval.isBoxHolder_iff _ _ _ _).mp h
  exact ⟨_, h'.1, _, h'.2.1, h⟩

/-- Unconditional box Hölder continuity of `fvalOut Φ Fσ`. -/
theorem isBoxHolder_fvalOut (Φ : NeuralNetwork.ANN)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} {C_σ γ_σ : ℝ}
    (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxHolder Ω (fvalOut Φ Fσ)
      (max (fvalHolderConst Φ C_σ γ_σ Φ.length) 1) (γ_σ ^ (Φ.length - 1)) := by
  have hpre := (NonemptyInterval.isBoxHolder_iff _ _ _ _).mp
    (isBoxHolder_fvalPre Φ hhold Ω Φ.one_le_length le_rfl)
  rw [NonemptyInterval.isBoxHolder_iff]
  refine ⟨hpre.1, hpre.2.1, fun K hK ↦ ?_⟩
  have hw_le : NonemptyInterval.boxWidth (fvalOut Φ Fσ K) ≤
      NonemptyInterval.boxWidth (fvalPre Φ Fσ Φ.length K) := by
    refine (NonemptyInterval.boxWidth_le_iff (NonemptyInterval.boxWidth_nonneg _)).mpr fun i ↦ ?_
    rw [fvalOut_apply]
    exact NonemptyInterval.length_apply_le_boxWidth _ _
  exact hw_le.trans (hpre.2.2 K hK)

/-! ### Corollary `corr:LpNormsconvergenceOfQuadratureRule` -/

/-- The `L^p(Ω; ℝ^{d_{L+1}})` integrand `f_{Φ, 0, p}(x) = ∑_i |Φ_i(x)|^p` instantiated via
`sobolevIntegrand 0 p`. -/
@[expose] noncomputable def lpIntegrand (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ)
    (x : Fin Φ.inDim → ℝ) : ℝ :=
  sobolevIntegrand 0 p (fun _ y i ↦ Φ.realize σ y i) x

lemma lpIntegrand_def (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ) :
    lpIntegrand Φ σ p = sobolevIntegrand 0 p (fun _ y i ↦ Φ.realize σ y i) := rfl

@[simp]
lemma lpIntegrand_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ) (x : Fin Φ.inDim → ℝ) :
    lpIntegrand Φ σ p x = sobolevIntegrand 0 p (fun _ y i ↦ Φ.realize σ y i) x := rfl

lemma lpIntegrand_nonneg (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ) (x : Fin Φ.inDim → ℝ) :
    0 ≤ lpIntegrand Φ σ p x :=
  sobolevIntegrand_nonneg 0 p _ x

/-- The `L^p` interval enclosure `F_{Φ, 0, p}(K) = ∑_i |Fval_{Φ, L+1, Σ}(K)_i|^p` instantiated via
`sobolevIntervalEnclosure 0 p`. -/
@[expose] noncomputable def lpEnclosure (Φ : NeuralNetwork.ANN)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  sobolevIntervalEnclosure 0 p hp (fun _ i L ↦ fvalOut Φ Fσ L i) K

lemma lpEnclosure_def (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (p : ℝ) (hp : 0 ≤ p) :
    lpEnclosure Φ Fσ p hp = sobolevIntervalEnclosure 0 p hp (fun _ i L ↦ fvalOut Φ Fσ L i) := rfl

@[simp]
lemma lpEnclosure_apply (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (p : ℝ) (hp : 0 ≤ p) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    lpEnclosure Φ Fσ p hp K =
      sobolevIntervalEnclosure 0 p hp (fun _ i L ↦ fvalOut Φ Fσ L i) K := rfl

theorem lpEnclosure_fst_nonneg (Φ : NeuralNetwork.ANN)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    0 ≤ (lpEnclosure Φ Fσ p hp K).fst :=
  sobolevIntervalEnclosure_fst_nonneg 0 p hp _ K

/-- The quadrature problem instance `P_{0,p} = (f_{Φ,0,p}, F_{Φ,0,p}, Ω)` of Corollary
`corr:LpNormsconvergenceOfQuadratureRule`. -/
@[expose] noncomputable def lpProblemInstance (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ)
    (p : ℝ) (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) : ProblemInstance Ω where
  integrand := lpIntegrand Φ σ p
  enclosure := lpEnclosure Φ Fσ p (by linarith)
  isEnclosure := by
    have hOut := (NonemptyInterval.isBoxIntervalEnclosure_iff _ _ _).mp
      (isBoxIntervalEnclosure_fvalOut hFσ Φ Ω)
    refine isBoxIntervalEnclosure₁_sobolevIntervalEnclosure (by linarith) fun α _ i ↦ ?_
    rw [NonemptyInterval.isBoxIntervalEnclosure₁_iff]
    refine ⟨?_, fun K hK x hx ↦ hOut.2 K hK x hx i⟩
    rw [NonemptyInterval.isBoxInclusionMonotonicOn₁_iff]
    intro K' K hK' hK hKK'
    exact ((NonemptyInterval.isBoxInclusionMonotonicOn_iff _ _).mp hOut.1) K' K hK' hK hKK' i

@[simp]
lemma lpProblemInstance_integrand (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ)
    (p : ℝ) (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    (lpProblemInstance Φ σ Fσ hFσ p hp Ω).integrand = lpIntegrand Φ σ p := rfl

@[simp]
lemma lpProblemInstance_enclosure (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ)
    (p : ℝ) (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    (lpProblemInstance Φ σ Fσ hFσ p hp Ω).enclosure = lpEnclosure Φ Fσ p (by linarith) := rfl

/-- Explicit box Hölder constant for `lpEnclosure Φ Fσ p hp`. -/
@[expose] noncomputable def lpHolderConst (Φ : NeuralNetwork.ANN)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) (C_σ γ_σ : ℝ) : ℝ :=
  ∑ i : Fin Φ.outDim,
    p * (‖fvalOut Φ Fσ Ω i‖ + 1) ^ (p - 1) * max (fvalHolderConst Φ C_σ γ_σ Φ.length) 1

lemma lpHolderConst_def (Φ : NeuralNetwork.ANN) (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (p : ℝ) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) (C_σ γ_σ : ℝ) :
    lpHolderConst Φ Fσ p Ω C_σ γ_σ =
      ∑ i : Fin Φ.outDim,
        p * (‖fvalOut Φ Fσ Ω i‖ + 1) ^ (p - 1) *
          max (fvalHolderConst Φ C_σ γ_σ Φ.length) 1 := rfl

theorem lpHolderConst_pos (Φ : NeuralNetwork.ANN) (hout : 0 < Φ.outDim)
    (Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ) {p : ℝ} (hp : 1 ≤ p)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) (C_σ γ_σ : ℝ) :
    0 < lpHolderConst Φ Fσ p Ω C_σ γ_σ := by
  rw [lpHolderConst_def]
  have hne : (Finset.univ : Finset (Fin Φ.outDim)).Nonempty := ⟨⟨0, hout⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun i _ ↦ ?_) hne
  have h1 : 0 < ‖fvalOut Φ Fσ Ω i‖ + 1 :=
    add_pos_of_nonneg_of_pos (NonemptyInterval.norm_nonneg (fvalOut Φ Fσ Ω i)) zero_lt_one
  have h2 : 0 < max (fvalHolderConst Φ C_σ γ_σ Φ.length) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos h1 _)) h2

theorem isBoxHolder₁_lpEnclosure (Φ : NeuralNetwork.ANN) (hout : 0 < Φ.outDim)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} {C_σ γ_σ : ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxHolder₁ Ω (lpEnclosure Φ Fσ p (by linarith))
      (lpHolderConst Φ Fσ p Ω C_σ γ_σ) (γ_σ ^ (Φ.length - 1)) := by
  have hOutHold := (NonemptyInterval.isBoxHolder_iff _ _ _ _).mp
    (isBoxHolder_fvalOut Φ hhold Ω)
  have hOutMono := isBoxInclusionMonotonicOn_fvalOut hmono Φ Ω
  rw [NonemptyInterval.isBoxHolder₁_iff]
  refine ⟨lpHolderConst_pos Φ hout Fσ hp Ω C_σ γ_σ, hOutHold.2.1, fun K hK ↦ ?_⟩
  rw [lpEnclosure_apply, sobolevIntervalEnclosure_apply, multiIndicesLe_zero]
  simp_rw [Finset.sum_singleton]
  rw [NonemptyInterval.length_sum, lpHolderConst_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hm_i : NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω (fun L ↦ fvalOut Φ Fσ L i) := by
    rw [NonemptyInterval.isBoxInclusionMonotonicOn₁_iff]
    exact fun K' K hK' hK hKK' ↦
      ((NonemptyInterval.isBoxInclusionMonotonicOn_iff _ _).mp hOutMono) K' K hK' hK hKK' i
  have hh_i : NonemptyInterval.IsBoxHolder₁ Ω (fun L ↦ fvalOut Φ Fσ L i)
      (max (fvalHolderConst Φ C_σ γ_σ Φ.length) 1) (γ_σ ^ (Φ.length - 1)) := by
    rw [NonemptyInterval.isBoxHolder₁_iff]
    refine ⟨hOutHold.1, hOutHold.2.1, fun L hL ↦ ?_⟩
    exact (NonemptyInterval.length_apply_le_boxWidth (fvalOut Φ Fσ L) i).trans
      (hOutHold.2.2 L hL)
  exact ((NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp
    (NonemptyInterval.IsBoxHolder₁.absRpowInterval hm_i hh_i hp)).2.2 K hK

/-- **Corollary `corr:LpNormsconvergenceOfQuadratureRule`**: for any neural network `Φ` with
`0 < Φ.outDim`, activation `σ` admitting a Hölder-continuous global interval enclosure `Fσ`,
`1 ≤ p < ∞`, positive-weight constant-exact quadrature rule `I`, and parameters `θ, ρ ∈ (0, 1)`,
the problem `P_{0,p}` and algorithm `A_{θ,ρ}` form a certifiable and converging pair with geometric
error decay rate `q = 1 - θ(1 - ρ) ∈ (0, 1)` and certified `L^p`-norm error bound
`|‖Φ‖_{L^p(Ω; ℝ^{d_{L+1}})} - Q_n^{1/p}| ≤ η_n^{1/p}` for all `n ∈ ℕ`. -/
theorem lp_convergence (Φ : NeuralNetwork.ANN) (hout : 0 < Φ.outDim)
    {σ : ℝ → ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    {C_σ γ_σ : ℝ} (hFσ_hold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {I : QuadratureRule Φ.inDim Ω} (hI : I.IsPositiveWeightExactConst)
    {θ ρ : ℝ} (hθ : θ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) :
    let P := lpProblemInstance Φ σ Fσ hFσ_enc p hp Ω
    let C_lp := lpHolderConst Φ Fσ p Ω C_σ γ_σ
    let γ_lp := γ_σ ^ (Φ.length - 1)
    let A := mainAlgorithmInstance Φ.inDim Ω I P.enclosure C_lp γ_lp θ ρ
    let q := 1 - θ * (1 - ρ)
    IsCertifiablePair P A ∧
      IsConvergingPair P A θ ρ ∧
      q ∈ Ioo 0 1 ∧
      (∀ n : ℕ, (adaQuad A P n).2 ≤ q ^ n * (adaQuad A P 0).2) ∧
      Tendsto (fun n : ℕ ↦ (adaQuad A P n).2) atTop (𝓝 0) ∧
      (∀ n : ℕ, 0 ≤ (adaQuad A P n).1) ∧
      (∀ n : ℕ,
        |lebesgueNorm p (NonemptyInterval.boxSet Ω) (Φ.realize σ) - (adaQuad A P n).1 ^ (1 / p)| ≤
          (adaQuad A P n).2 ^ (1 / p)) ∧
      Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / p)) atTop (𝓝 0) := by
  dsimp only
  set P := lpProblemInstance Φ σ Fσ hFσ_enc p hp Ω
  set C_lp := lpHolderConst Φ Fσ p Ω C_σ γ_σ
  set γ_lp := γ_σ ^ (Φ.length - 1)
  set A := mainAlgorithmInstance Φ.inDim Ω I P.enclosure C_lp γ_lp θ ρ
  have hσ : Continuous σ := continuous_of_global_holder_enclosure hFσ_enc hFσ_hold
  have hΦ_cont : Continuous (Φ.realize σ) := Φ.continuous_realize hσ
  have hf_cont : ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) := by
    rw [lpProblemInstance_integrand, lpIntegrand_def]
    refine continuousOn_sobolevIntegrand (by linarith) fun _ _ i ↦ ?_
    exact ((continuous_apply i).comp hΦ_cont).continuousOn
  have hmono : IsGlobalInclusionMonotonic₁ Fσ :=
    ((isGlobalIntervalEnclosure₁_iff σ Fσ).mp hFσ_enc).1
  have hhold : NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C_lp γ_lp := by
    rw [lpProblemInstance_enclosure]
    exact isBoxHolder₁_lpEnclosure Φ hout hmono hFσ_hold hp Ω
  have hpair := certifiable_and_converging_of_holder hI hf_cont hhold hθ hρ
  obtain ⟨hq, hdecay, hlim⟩ := convergence_bound hpair.2
  have hfst : ∀ K, K ≤ Ω → 0 ≤ (P.enclosure K).fst := fun K _ ↦ by
    rw [lpProblemInstance_enclosure]
    exact lpEnclosure_fst_nonneg Φ Fσ p (by linarith) K
  have hQ_nn : ∀ n : ℕ, 0 ≤ (adaQuad A P n).1 :=
    adaQuad_fst_nonneg_of_fst_nonneg hI hfst
  have hSob : IsInSobolev 0 p (NonemptyInterval.boxSet Ω) (Φ.realize σ)
      (fun _ x i ↦ Φ.realize σ x i) :=
    isInSobolev_zero_of_continuous hp Ω hΦ_cont
  have hnorm_eq :
      (∫ x in NonemptyInterval.boxSet Ω, P.integrand x) ^ (1 / p) =
        lebesgueNorm p (NonemptyInterval.boxSet Ω) (Φ.realize σ) := by
    rw [lpProblemInstance_integrand, lpIntegrand_def, integral_sobolevIntegrand_rpow hSob]
    exact sobolevNorm_zero_eq_lebesgueNorm p (NonemptyInterval.boxSet Ω) (Φ.realize σ)
      (fun _ x i ↦ Φ.realize σ x i) rfl
  have herr_bd : ∀ n : ℕ,
      |lebesgueNorm p (NonemptyInterval.boxSet Ω) (Φ.realize σ) - (adaQuad A P n).1 ^ (1 / p)| ≤
        (adaQuad A P n).2 ^ (1 / p) := fun n ↦ by
    rw [← hnorm_eq]
    exact adaQuad_rpow_error_bound hpair.1 hp hfst n
  have hlim_rpow : Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / p)) atTop (𝓝 0) := by
    have hq0 : 0 < 1 / p := one_div_pos.mpr (by linarith)
    have hcont0 : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / p) (.inr hq0.le)
    have h0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow hq0.ne'
    have hcomp :
        Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / p)) atTop (𝓝 ((0 : ℝ) ^ (1 / p))) :=
      hcont0.tendsto.comp hlim
    rwa [h0] at hcomp
  exact ⟨hpair.1, hpair.2, hq, hdecay, hlim, hQ_nn, herr_bd, hlim_rpow⟩

end Papers.arxiv_2603_06431

end
