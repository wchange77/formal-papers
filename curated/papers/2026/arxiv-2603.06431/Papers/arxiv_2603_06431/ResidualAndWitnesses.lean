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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_06431.AdaptiveQuadrature
public import Papers.arxiv_2603_06431.BoxPartitionAndQuadrature
public import Papers.arxiv_2603_06431.FvalBounds
public import Papers.arxiv_2603_06431.HessianBounds
public import Papers.arxiv_2603_06431.IntegrandEnclosures
public import Papers.arxiv_2603_06431.JacobianBounds
public import Papers.arxiv_2603_06431.RefinementStrategies
public import Papers.arxiv_2603_06431.SobolevAndBoxes
public import Papers.arxiv_2603_06431.TanhEnclosures

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Neural Network PDE Residual Bounds, Note 3, and Joint Non-Vacuity Witnesses

Formalizes Subsection 4.4 (`Neural network residual bounds`, `main.tex:1600–1624`) of
Gründler–Maibaum–Petersen (`arXiv:2603.06431` v2) together with joint non-vacuity witnesses for
all four main convergence corollaries under standard Lean axioms:
1. Box-Hölder interval enclosures imply classical Hölder continuity and `ContinuousOn`
   (`continuousOn_of_boxHolder_enclosure`).
2. Scalar neural network output `energyScalarReal`, derivative-table box enclosures
   `energyDerivEncl`, residual enclosure `energyEnclosure`, and problem instance
   `energyProblemInstance`.
3. **Note 3 (`energy_residual_vs_l2_counterexample`, `main.tex:1618`)**: concrete counterexample
   showing that the literal norm `‖r_{Φ,p}‖_{L^p(Ω; ℝ)}` in `corr:mainEnergy` disagrees with
   `Q_n^{1/p}` for all `n ∈ ℕ` (which converges to `‖𝒟Φ - g‖_{L^p(Ω; ℝ)}`).
4. **Repaired Corollary `corr:mainEnergy` (`energy_convergence`)**: certified adaptive quadrature
   convergence to `‖𝒟Φ - g‖_{L^p(Ω; ℝ)}` for `1 ≤ p < ∞`.
5. **Joint Non-Vacuity Witnesses**: non-constant 2-layer `Real.tanh` network `witnessANN` on
   `witnessOmega = [0, 1]` instantiating `lp_convergence`, `w1p_convergence`, `w2p_convergence`,
   and `energy_convergence`.
-/

public section

namespace Papers.arxiv_2603_06431

open Filter MeasureTheory Set Topology
open scoped Matrix

/-! ### Box-Hölder Enclosure Implies Classical Continuity (`main.tex:1622`) -/

private lemma boxDist_le_dist {d : ℕ} (x y : Fin d → ℝ) : boxDist x y ≤ dist y x := by
  rw [boxDist_def]
  have hsup : (Finset.univ.sup fun i : Fin d ↦ (⟨|x i - y i|, abs_nonneg _⟩ : NNReal)) ≤
      ⟨dist y x, dist_nonneg⟩ := by
    refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_
    change |x i - y i| ≤ dist y x
    rw [abs_sub_comm, dist_eq_norm]
    exact norm_le_pi_norm (y - x) i
  exact NNReal.coe_le_coe.mpr hsup

/-- Any function admitting a box-Hölder interval enclosure on `Ω` is classically Hölder continuous
with respect to `boxDist`, and in particular `ContinuousOn f (NonemptyInterval.boxSet Ω)`
(`main.tex:1622`). -/
theorem continuousOn_of_boxHolder_enclosure {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {f : (Fin d → ℝ) → ℝ} {F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C γ : ℝ}
    (hEnc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω f F)
    (hHold : NonemptyInterval.IsBoxHolder₁ Ω F C γ) :
    (∀ x ∈ NonemptyInterval.boxSet Ω, ∀ y ∈ NonemptyInterval.boxSet Ω,
      |f y - f x| ≤ C * (boxDist x y) ^ γ) ∧
      ContinuousOn f (NonemptyInterval.boxSet Ω) := by
  have hEnc' := (NonemptyInterval.isBoxIntervalEnclosure₁_iff Ω f F).mp hEnc
  rcases (NonemptyInterval.isBoxHolder₁_iff Ω F C γ).mp hHold with ⟨hC, ⟨hγ0, _⟩, hlen⟩
  have hLip : ∀ x ∈ NonemptyInterval.boxSet Ω, ∀ y ∈ NonemptyInterval.boxSet Ω,
      |f y - f x| ≤ C * (boxDist x y) ^ γ := by
    intro x hx y hy
    let K : Fin d → NonemptyInterval ℝ := fun i ↦ NonemptyInterval.unordered (x i) (y i)
    have hKΩ : K ≤ Ω := fun i ↦ by
      have hxi := hx i
      have hyi := hy i
      exact ⟨le_min hxi.1 hyi.1, max_le hxi.2 hyi.2⟩
    have hxK : x ∈ NonemptyInterval.boxSet K := fun i ↦ NonemptyInterval.left_mem_unordered _ _
    have hyK : y ∈ NonemptyInterval.boxSet K := fun i ↦ NonemptyInterval.right_mem_unordered _ _
    have hfx : f x ∈ F K := hEnc'.2 K hKΩ x hxK
    have hfy : f y ∈ F K := hEnc'.2 K hKΩ y hyK
    have hdiff : |f y - f x| ≤ (F K).length :=
      show |f y - f x| ≤ (F K).snd - (F K).fst from
        abs_le.mpr ⟨by linarith [hfx.2, hfy.1], by linarith [hfx.1, hfy.2]⟩
    have hwK : NonemptyInterval.boxWidth K ≤ boxDist x y := by
      refine (NonemptyInterval.boxWidth_le_iff (boxDist_nonneg x y)).mpr fun i ↦ ?_
      have hlen_i : (K i).length = |x i - y i| := by
        change (NonemptyInterval.unordered (x i) (y i)).snd -
          (NonemptyInterval.unordered (x i) (y i)).fst = |x i - y i|
        rw [NonemptyInterval.snd_unordered, NonemptyInterval.fst_unordered, max_sub_min_eq_abs,
          abs_sub_comm]
      rw [hlen_i, boxDist_def]
      exact NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun j : Fin d ↦ (⟨|x j - y j|, abs_nonneg _⟩ : NNReal))
          (Finset.mem_univ i))
    calc |f y - f x|
        ≤ (F K).length := hdiff
      _ ≤ C * (NonemptyInterval.boxWidth K) ^ γ := hlen K hKΩ
      _ ≤ C * (boxDist x y) ^ γ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (NonemptyInterval.boxWidth_nonneg K) hwK hγ0.le) hC.le
  refine ⟨hLip, ?_⟩
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let δ : ℝ := (ε / (2 * C)) ^ (1 / γ)
  have hbase : 0 < ε / (2 * C) := div_pos hε (by linarith)
  refine ⟨δ, Real.rpow_pos_of_pos hbase (1 / γ), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq]
  calc |f y - f x|
      ≤ C * (boxDist x y) ^ γ := hLip x hx y hy
    _ ≤ C * (dist y x) ^ γ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (boxDist_nonneg x y) (boxDist_le_dist x y) hγ0.le) hC.le
    _ ≤ C * δ ^ γ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hdist.le hγ0.le) hC.le
    _ = ε / 2 := by
          dsimp [δ]
          rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
          field_simp
    _ < ε := by linarith

/-! ### Scalar Output, Derivative Table Enclosures, and Residual Problem Instance -/

/-- Scalar realization `x ↦ (Φ.realize σ x)_0` of a single-output neural network (`Φ.outDim = 1`).
-/
noncomputable def energyScalarReal (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1) (σ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) : ℝ :=
  Φ.realize σ x ⟨0, by omega⟩

lemma energyScalarReal_def (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1) (σ : ℝ → ℝ) :
    energyScalarReal Φ hout σ = fun x ↦ Φ.realize σ x ⟨0, by omega⟩ := by
  funext x; rw [energyScalarReal]

@[simp]
lemma energyScalarReal_apply (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1) (σ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    energyScalarReal Φ hout σ x = Φ.realize σ x ⟨0, by omega⟩ := by
  rw [energyScalarReal]

/-- Derivative-table box enclosure `F_{i,j}(K)` for `i, j ∈ {0, ..., d}` combining `fvalOut`
at `(0, 0)`, `jacBox` at `(i + 1, 0)` and `(0, j + 1)`, and `hessBox` at `(i + 1, j + 1)`. -/
noncomputable def energyDerivEncl (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    Fin (Φ.inDim + 1) → Fin (Φ.inDim + 1) →
      (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
  let i0 : Fin Φ.outDim := ⟨0, by omega⟩
  Fin.cases
    (Fin.cases (fun K ↦ fvalOut Φ Fσ K i0)
      (fun j K ↦ jacBox Φ Fσ Fσ' 0 K i0 j))
    (fun i ↦ Fin.cases (fun K ↦ jacBox Φ Fσ Fσ' 0 K i0 i)
      (fun j K ↦ hessBox Φ Fσ Fσ' Fσ'' i0 0 K i j))

lemma energyDerivEncl_def (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    energyDerivEncl Φ hout Fσ Fσ' Fσ'' =
      Fin.cases
        (Fin.cases (fun K ↦ fvalOut Φ Fσ K ⟨0, by omega⟩)
          (fun j K ↦ jacBox Φ Fσ Fσ' 0 K ⟨0, by omega⟩ j))
        (fun i ↦ Fin.cases (fun K ↦ jacBox Φ Fσ Fσ' 0 K ⟨0, by omega⟩ i)
          (fun j K ↦ hessBox Φ Fσ Fσ' Fσ'' ⟨0, by omega⟩ 0 K i j)) := by
  rw [energyDerivEncl]

@[simp]
lemma energyDerivEncl_zero_zero (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    energyDerivEncl Φ hout Fσ Fσ' Fσ'' 0 0 K = fvalOut Φ Fσ K ⟨0, by omega⟩ := by
  rw [energyDerivEncl]; rfl

@[simp]
lemma energyDerivEncl_succ_zero (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (i : Fin Φ.inDim) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    energyDerivEncl Φ hout Fσ Fσ' Fσ'' i.succ 0 K =
      jacBox Φ Fσ Fσ' 0 K ⟨0, by omega⟩ i := by
  rw [energyDerivEncl]; rfl

@[simp]
lemma energyDerivEncl_zero_succ (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (j : Fin Φ.inDim) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    energyDerivEncl Φ hout Fσ Fσ' Fσ'' 0 j.succ K =
      jacBox Φ Fσ Fσ' 0 K ⟨0, by omega⟩ j := by
  rw [energyDerivEncl]; rfl

@[simp]
lemma energyDerivEncl_succ_succ (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (i j : Fin Φ.inDim) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    energyDerivEncl Φ hout Fσ Fσ' Fσ'' i.succ j.succ K =
      hessBox Φ Fσ Fσ' Fσ'' ⟨0, by omega⟩ 0 K i j := by
  rw [energyDerivEncl]; rfl

private lemma isBoxIntervalEnclosure₁_congr_res {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {f g : (Fin d → ℝ) → ℝ} {F G : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (hf : ∀ x, f x = g x) (hF : ∀ K, F K = G K)
    (hG : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω f F := by
  have h := (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp hG
  exact (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr
    ⟨(NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr fun K' K hK' hK hKK' ↦ by
      rw [hF, hF]
      exact ((NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp h.1) K' K hK' hK hKK',
     fun K hK x hx ↦ by rw [hf, hF]; exact h.2 K hK x hx⟩

private lemma isBoxHolder₁_congr_res {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F G : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C γ : ℝ}
    (hF : ∀ K, F K = G K) (hG : NonemptyInterval.IsBoxHolder₁ Ω G C γ) :
    NonemptyInterval.IsBoxHolder₁ Ω F C γ := by
  have h := (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hG
  exact (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr
    ⟨h.1, h.2.1, fun K hK ↦ by rw [hF]; exact h.2.2 K hK⟩

/-- Each entry `(i, j)` of `energyDerivEncl` is a box interval enclosure of the corresponding
entry of `diffOpDerivativeTable (energyScalarReal Φ hout σ)` on `Ω`. -/
theorem isBoxIntervalEnclosure₁_energyDerivEncl (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    ∀ i j : Fin (Φ.inDim + 1),
      NonemptyInterval.IsBoxIntervalEnclosure₁ Ω
        (diffOpDerivativeTable (energyScalarReal Φ hout σ) i j)
        (energyDerivEncl Φ hout Fσ Fσ' Fσ'' i j) := by
  intro i j
  let i0 : Fin Φ.outDim := ⟨0, by omega⟩
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have hOut := (NonemptyInterval.isBoxIntervalEnclosure_iff _ _ _).mp
        (isBoxIntervalEnclosure_fvalOut hFσ_enc Φ Ω)
      exact isBoxIntervalEnclosure₁_congr_res
        (fun x ↦ by simp [diffOpDerivativeTable_zero_zero, energyScalarReal_apply, i0])
        (energyDerivEncl_zero_zero Φ hout Fσ Fσ' Fσ'')
        ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr
          ⟨(NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr fun K' K hK' hK hKK' ↦
            ((NonemptyInterval.isBoxInclusionMonotonicOn_iff _ _).mp hOut.1) K' K hK' hK hKK' i0,
           fun K hK x hx ↦ hOut.2 K hK x hx i0⟩)
    · exact isBoxIntervalEnclosure₁_congr_res
        (fun x ↦ by
          simp only [diffOpDerivativeTable_zero_succ, energyScalarReal_def,
            ← nnTailJacobian_zero_apply, Φ.hiddenActivation_zero]; rfl)
        (energyDerivEncl_zero_succ Φ hout Fσ Fσ' Fσ'' j')
        (isBoxIntervalEnclosure₁_jacBox_entry hDeriv1 hFσ_enc hFσ'_enc Φ Ω (Nat.zero_le _) i0 j')
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact isBoxIntervalEnclosure₁_congr_res
        (fun x ↦ by
          simp only [diffOpDerivativeTable_succ_zero, energyScalarReal_def,
            ← nnTailJacobian_zero_apply, Φ.hiddenActivation_zero]; rfl)
        (energyDerivEncl_succ_zero Φ hout Fσ Fσ' Fσ'' i')
        (isBoxIntervalEnclosure₁_jacBox_entry hDeriv1 hFσ_enc hFσ'_enc Φ Ω (Nat.zero_le _) i0 i')
    · exact isBoxIntervalEnclosure₁_congr_res
        (fun x ↦ by
          simp only [diffOpDerivativeTable_succ_succ, energyScalarReal_def,
            ← nnTailHessian_zero_apply, Φ.hiddenActivation_zero]; rfl)
        (energyDerivEncl_succ_succ Φ hout Fσ Fσ' Fσ'' i' j')
        (isBoxIntervalEnclosure₁_hessBox_entry hDeriv1 hDeriv2 hFσ_enc hFσ'_enc hFσ''_enc Φ Ω
          i0 (Nat.zero_le _) i' j')

/-- Each entry `(i, j)` of `energyDerivEncl` is box Hölder continuous on `Ω`. -/
theorem isBoxHolder₁_energyDerivEncl (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {C_σ γ_σ C_σ' γ_σ' C_σ'' γ_σ'' : ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (hFσ_hold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    (hmono' : IsGlobalInclusionMonotonic₁ Fσ') (hFσ'_hold : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    (hmono'' : IsGlobalInclusionMonotonic₁ Fσ'')
    (hFσ''_hold : IsGlobalIntervalHolder₁ Fσ'' C_σ'' γ_σ'')
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    ∀ i j : Fin (Φ.inDim + 1),
      ∃ C > 0, ∃ γ ∈ Ioc 0 1,
        NonemptyInterval.IsBoxHolder₁ Ω (energyDerivEncl Φ hout Fσ Fσ' Fσ'' i j) C γ := by
  intro i j
  let i0 : Fin Φ.outDim := ⟨0, by omega⟩
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have hOut := (NonemptyInterval.isBoxHolder_iff _ _ _ _).mp
        (isBoxHolder_fvalOut Φ hFσ_hold Ω)
      refine ⟨max (fvalHolderConst Φ C_σ γ_σ Φ.length) 1, hOut.1, γ_σ ^ (Φ.length - 1), hOut.2.1,
        isBoxHolder₁_congr_res (energyDerivEncl_zero_zero Φ hout Fσ Fσ' Fσ'')
          ((NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr ⟨hOut.1, hOut.2.1, fun K hK ↦
            (NonemptyInterval.length_apply_le_boxWidth (fvalOut Φ Fσ K) i0).trans
              (hOut.2.2 K hK)⟩)⟩
    · obtain ⟨C, hC, γ, hγ, hJ⟩ :=
        isBoxHolder₁_jacBox_entry hmono hFσ_hold hmono' hFσ'_hold Φ Ω (Nat.zero_le _) i0 j'
      exact ⟨C, hC, γ, hγ,
        isBoxHolder₁_congr_res (energyDerivEncl_zero_succ Φ hout Fσ Fσ' Fσ'' j') hJ⟩
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · obtain ⟨C, hC, γ, hγ, hJ⟩ :=
        isBoxHolder₁_jacBox_entry hmono hFσ_hold hmono' hFσ'_hold Φ Ω (Nat.zero_le _) i0 i'
      exact ⟨C, hC, γ, hγ,
        isBoxHolder₁_congr_res (energyDerivEncl_succ_zero Φ hout Fσ Fσ' Fσ'' i') hJ⟩
    · obtain ⟨C, hC, γ, hγ, hH⟩ := isBoxHolder₁_hessBox_entry hmono hFσ_hold hmono' hFσ'_hold
        hmono'' hFσ''_hold Φ Ω i0 (Nat.zero_le _) i' j'
      exact ⟨C, hC, γ, hγ,
        isBoxHolder₁_congr_res (energyDerivEncl_succ_succ Φ hout Fσ Fσ' Fσ'' i' j') hH⟩

/-- The PDE residual interval enclosure `R_{Φ, p}(K)` built from coefficient enclosures
`A, B, C`, source enclosure `G`, and neural network derivative-table enclosure `energyDerivEncl`.
-/
noncomputable def energyEnclosure (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (p : ℝ) (hp : 0 ≤ p) (K : Fin Φ.inDim → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  energyResidualIntervalEnclosure A B C (energyDerivEncl Φ hout Fσ Fσ' Fσ'') G p hp K

lemma energyEnclosure_def (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (p : ℝ) (hp : 0 ≤ p) :
    energyEnclosure Φ hout Fσ Fσ' Fσ'' A B C G p hp =
      energyResidualIntervalEnclosure A B C (energyDerivEncl Φ hout Fσ Fσ' Fσ'') G p hp := by
  funext K; rw [energyEnclosure]

@[simp]
lemma energyEnclosure_apply (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (p : ℝ) (hp : 0 ≤ p) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    energyEnclosure Φ hout Fσ Fσ' Fσ'' A B C G p hp K =
      energyResidualIntervalEnclosure A B C (energyDerivEncl Φ hout Fσ Fσ' Fσ'') G p hp K := by
  rw [energyEnclosure]

theorem energyEnclosure_fst_nonneg (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (p : ℝ) (hp : 0 ≤ p) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    0 ≤ (energyEnclosure Φ hout Fσ Fσ' Fσ'' A B C G p hp K).fst := by
  rw [energyEnclosure_apply, energyResidualIntervalEnclosure_apply,
    NonemptyInterval.fst_absRpowInterval]
  exact Real.rpow_nonneg (NonemptyInterval.absInterval_nonneg _) p

/-- The PDE residual quadrature problem instance `P_{𝒟, p} = (r_{Φ, p}, R_{Φ, p}, Ω)` of
Corollary `corr:mainEnergy`. -/
noncomputable def energyProblemInstance (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    {a : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {b : Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {c g : (Fin Φ.inDim → ℝ) → ℝ}
    {A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (hA_enc : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
    (hB_enc : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
    (hC_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
    (hG_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G) : ProblemInstance Ω where
  integrand := energyResidual a b c (energyScalarReal Φ hout σ) g p
  enclosure := energyEnclosure Φ hout Fσ Fσ' Fσ'' A B C G p (by linarith)
  isEnclosure := by
    rw [energyEnclosure_def]
    exact isBoxIntervalEnclosure₁_energyResidualIntervalEnclosure (by linarith)
      hA_enc hB_enc hC_enc
      (isBoxIntervalEnclosure₁_energyDerivEncl Φ hout hDeriv1 hDeriv2
        hFσ_enc hFσ'_enc hFσ''_enc Ω)
      hG_enc

@[simp]
lemma energyProblemInstance_integrand (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    {a : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {b : Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {c g : (Fin Φ.inDim → ℝ) → ℝ}
    {A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (hA_enc : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
    (hB_enc : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
    (hC_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
    (hG_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G) :
    (energyProblemInstance Φ hout hDeriv1 hDeriv2 hFσ_enc hFσ'_enc hFσ''_enc hp Ω
      hA_enc hB_enc hC_enc hG_enc).integrand =
      energyResidual a b c (energyScalarReal Φ hout σ) g p := by
  rw [energyProblemInstance]

@[simp]
lemma energyProblemInstance_enclosure (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    {a : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {b : Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {c g : (Fin Φ.inDim → ℝ) → ℝ}
    {A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (hA_enc : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
    (hB_enc : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
    (hC_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
    (hG_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G) :
    (energyProblemInstance Φ hout hDeriv1 hDeriv2 hFσ_enc hFσ'_enc hFσ''_enc hp Ω
      hA_enc hB_enc hC_enc hG_enc).enclosure =
      energyEnclosure Φ hout Fσ Fσ' Fσ'' A B C G p (by linarith) := by
  rw [energyProblemInstance]

/-- Box Hölder continuity of `energyEnclosure` on subboxes of `Ω`. -/
theorem isBoxHolder₁_energyEnclosure (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    {C_σ γ_σ : ℝ} (hFσ_hold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    {Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    {C_σ' γ_σ' : ℝ} (hFσ'_hold : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    {Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    {C_σ'' γ_σ'' : ℝ} (hFσ''_hold : IsGlobalIntervalHolder₁ Fσ'' C_σ'' γ_σ'')
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {a : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {b : Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {c g : (Fin Φ.inDim → ℝ) → ℝ}
    {A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {CA γA : Fin Φ.inDim → Fin Φ.inDim → ℝ}
    {CB γB : Fin Φ.inDim → ℝ}
    {CC γC CG γG : ℝ}
    (hA_enc : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
    (hB_enc : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
    (hC_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
    (hG_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G)
    (hA_hold : ∀ i j, NonemptyInterval.IsBoxHolder₁ Ω (A i j) (CA i j) (γA i j))
    (hB_hold : ∀ i, NonemptyInterval.IsBoxHolder₁ Ω (B i) (CB i) (γB i))
    (hC_hold : NonemptyInterval.IsBoxHolder₁ Ω C CC γC)
    (hG_hold : NonemptyInterval.IsBoxHolder₁ Ω G CG γG) :
    ∃ C_res > 0, ∃ γ_res ∈ Ioc 0 1,
      NonemptyInterval.IsBoxHolder₁ Ω
        (energyEnclosure Φ hout Fσ Fσ' Fσ'' A B C G p (by linarith)) C_res γ_res := by
  have hmono := ((isGlobalIntervalEnclosure₁_iff σ Fσ).mp hFσ_enc).1
  have hmono' := ((isGlobalIntervalEnclosure₁_iff σ' Fσ').mp hFσ'_enc).1
  have hmono'' := ((isGlobalIntervalEnclosure₁_iff σ'' Fσ'').mp hFσ''_enc).1
  have hF_enc := isBoxIntervalEnclosure₁_energyDerivEncl Φ hout hDeriv1 hDeriv2
    hFσ_enc hFσ'_enc hFσ''_enc Ω
  choose CF _ γF _ hF_hold using
    isBoxHolder₁_energyDerivEncl Φ hout hmono hFσ_hold hmono' hFσ'_hold hmono'' hFσ''_hold Ω
  obtain ⟨_, C_res, hC_res, γ_res, hγ_res, hHold⟩ :=
    isBoxIntervalEnclosure₁_and_holder_energyResidual hp hA_enc hB_enc hC_enc hF_enc hG_enc
      hA_hold hB_hold hC_hold hF_hold hG_hold
  refine ⟨C_res, hC_res, γ_res, hγ_res, ?_⟩
  rw [energyEnclosure_def]
  exact hHold

/-! ### Note 3 (`corr:mainEnergy`, `main.tex:1618`) -/

/-- **Note 3 (`corr:mainEnergy`, `main.tex:1618`)**: Corollary `corr:mainEnergy` defines the
residual integrand `r_{Φ,p}(x) = |𝒟Φ(x) - g(x)|^p` and then asserts
`|‖r_{Φ,p}‖_{L^p(Ω; ℝ)} - Q_n^{1/p}| ≤ η_n^{1/p}` instead of
`|‖𝒟Φ - g‖_{L^p(Ω; ℝ)} - Q_n^{1/p}| ≤ η_n^{1/p}`. For `d = 1`, `Ω = [0, 1]`, `p = 2`, the zero
2-layer `tanh` network (`L = 1` hidden layer), `a = b = c = 0`, `g = 2`, midpoint quadrature, and
`θ = ρ = 1/2`, all hypotheses of Corollary `corr:mainEnergy` hold, yet
`‖r_{Φ,2}‖_{L^2(Ω; ℝ)} = 4`, `Q_n^{1/2} = 2`, and `η_n^{1/2} = 0 < |4 - 2|` for all `n ∈ ℕ`.
-/
theorem energy_residual_vs_l2_counterexample :
    ∃ (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
      (σ σ' σ'' : ℝ → ℝ)
      (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
      (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
      (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
      (C_σ γ_σ : ℝ)
      (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
      (C_σ' γ_σ' : ℝ)
      (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
      (C_σ'' γ_σ'' : ℝ)
      (p : ℝ) (hp_gt : 1 < p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
      (a : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ)
      (b : Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ)
      (c g : (Fin Φ.inDim → ℝ) → ℝ)
      (A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
      (B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
      (C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ)
      (CA γA : Fin Φ.inDim → Fin Φ.inDim → ℝ)
      (CB γB : Fin Φ.inDim → ℝ)
      (CC γC CG γG : ℝ)
      (hA_enc : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
      (hB_enc : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
      (hC_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
      (hG_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G)
      (I : QuadratureRule Φ.inDim Ω) (θ ρ C_res γ_res : ℝ),
      0 < Φ.hiddenLength ∧
        Φ.HasPosDims ∧
        (∀ i, (Ω i).fst < (Ω i).snd) ∧
        IsGlobalIntervalHolder₁ Fσ C_σ γ_σ ∧
        IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ' ∧
        IsGlobalIntervalHolder₁ Fσ'' C_σ'' γ_σ'' ∧
        (∀ i j, NonemptyInterval.IsBoxHolder₁ Ω (A i j) (CA i j) (γA i j)) ∧
        (∀ i, NonemptyInterval.IsBoxHolder₁ Ω (B i) (CB i) (γB i)) ∧
        NonemptyInterval.IsBoxHolder₁ Ω C CC γC ∧
        NonemptyInterval.IsBoxHolder₁ Ω G CG γG ∧
        I.IsPositiveWeightExactConst ∧
        θ ∈ Ioo 0 1 ∧ ρ ∈ Ioo 0 1 ∧
        let P := energyProblemInstance Φ hout hDeriv1 hDeriv2 hFσ_enc hFσ'_enc hFσ''_enc
          hp_gt.le Ω hA_enc hB_enc hC_enc hG_enc
        0 < C_res ∧ γ_res ∈ Ioc 0 1 ∧ NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C_res γ_res ∧
          let Alg := mainAlgorithmInstance Φ.inDim Ω I P.enclosure C_res γ_res θ ρ
          let r_vec : (Fin Φ.inDim → ℝ) → Fin 1 → ℝ := fun x _ ↦ P.integrand x
          lebesgueNorm p (NonemptyInterval.boxSet Ω) r_vec = 4 ∧
            ∀ n : ℕ, (adaQuad Alg P n).1 ^ (1 / p) = 2 ∧
              (adaQuad Alg P n).2 ^ (1 / p) = 0 ∧
              (adaQuad Alg P n).2 ^ (1 / p) <
                |lebesgueNorm p (NonemptyInterval.boxSet Ω) r_vec -
                  (adaQuad Alg P n).1 ^ (1 / p)| := by
  let Φ : NeuralNetwork.ANN := ⟨1, 1, .cons (k := 1) ⟨0, 0⟩ (.single ⟨0, 0⟩)⟩
  let Ω : Fin Φ.inDim → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 1), by norm_num⟩
  have hΦ_pos : Φ.HasPosDims := by
    simp only [Φ, NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨Nat.one_pos, Nat.one_pos, Nat.one_pos⟩
  have hΩ_pos : ∀ i, (Ω i).fst < (Ω i).snd := fun _ ↦ by
    dsimp only [Ω]
    norm_num
  let a : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ := fun _ _ _ ↦ 0
  let b : Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ := fun _ _ ↦ 0
  let c : (Fin Φ.inDim → ℝ) → ℝ := fun _ ↦ 0
  let g : (Fin Φ.inDim → ℝ) → ℝ := fun _ ↦ 2
  let A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
    fun _ _ _ ↦ NonemptyInterval.pure 0
  let B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
    fun _ _ ↦ NonemptyInterval.pure 0
  let C : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
    fun _ ↦ NonemptyInterval.pure 0
  let G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
    fun _ ↦ NonemptyInterval.pure 2
  have hA_enc : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j) :=
    fun _ _ ↦ (constBoxEnclosure 0 Ω).1
  have hB_enc : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i) :=
    fun _ ↦ (constBoxEnclosure 0 Ω).1
  have hC_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C := (constBoxEnclosure 0 Ω).1
  have hG_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G := (constBoxEnclosure 2 Ω).1
  have hA_hold : ∀ i j, NonemptyInterval.IsBoxHolder₁ Ω (A i j) 1 1 :=
    fun _ _ ↦ (constBoxEnclosure 0 Ω).2
  have hB_hold : ∀ i, NonemptyInterval.IsBoxHolder₁ Ω (B i) 1 1 :=
    fun _ ↦ (constBoxEnclosure 0 Ω).2
  have hC_hold : NonemptyInterval.IsBoxHolder₁ Ω C 1 1 := (constBoxEnclosure 0 Ω).2
  have hG_hold : NonemptyInterval.IsBoxHolder₁ Ω G 1 1 := (constBoxEnclosure 2 Ω).2
  have hp_gt : (1 : ℝ) < 2 := by norm_num
  obtain ⟨C_res, hC_res, γ_res, hγ_res, hHold_res⟩ :=
    isBoxHolder₁_energyEnclosure Φ rfl hasDerivAt_tanh hasDerivAt_tanhDeriv
      isGlobalIntervalEnclosure₁_tanhIntervalMap isGlobalIntervalHolder₁_tanhIntervalMap
      isGlobalIntervalEnclosure₁_tanhDerivIntervalMap isGlobalIntervalHolder₁_tanhDerivIntervalMap
      isGlobalIntervalEnclosure₁_tanhSecondDerivIntervalMap
      isGlobalIntervalHolder₁_tanhSecondDerivIntervalMap hp_gt.le Ω
      hA_enc hB_enc hC_enc hG_enc hA_hold hB_hold hC_hold hG_hold
  refine ⟨Φ, rfl, Real.tanh, tanhDeriv, tanhSecondDeriv,
    hasDerivAt_tanh, hasDerivAt_tanhDeriv,
    tanhIntervalMap, tanhDerivIntervalMap, tanhSecondDerivIntervalMap,
    isGlobalIntervalEnclosure₁_tanhIntervalMap, 1, 1,
    isGlobalIntervalEnclosure₁_tanhDerivIntervalMap, 2, 1,
    isGlobalIntervalEnclosure₁_tanhSecondDerivIntervalMap, 8, 1,
    2, hp_gt, Ω, a, b, c, g, A, B, C, G,
    fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 1, 1, 1, 1,
    hA_enc, hB_enc, hC_enc, hG_enc,
    midpointQuadratureRule Φ.inDim Ω, 1 / 2, 1 / 2, C_res, γ_res,
    Nat.one_pos,
    hΦ_pos,
    hΩ_pos,
    isGlobalIntervalHolder₁_tanhIntervalMap,
    isGlobalIntervalHolder₁_tanhDerivIntervalMap,
    isGlobalIntervalHolder₁_tanhSecondDerivIntervalMap,
    hA_hold, hB_hold, hC_hold, hG_hold,
    isPositiveWeightExactConst_midpoint Ω,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  dsimp only
  set P := energyProblemInstance Φ rfl hasDerivAt_tanh hasDerivAt_tanhDeriv
    isGlobalIntervalEnclosure₁_tanhIntervalMap
    isGlobalIntervalEnclosure₁_tanhDerivIntervalMap
    isGlobalIntervalEnclosure₁_tanhSecondDerivIntervalMap
    hp_gt.le Ω hA_enc hB_enc hC_enc hG_enc
  have hP_hold : NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C_res γ_res := by
    rw [energyProblemInstance_enclosure]; exact hHold_res
  refine ⟨hC_res, hγ_res, hP_hold, ?_⟩
  set Alg := mainAlgorithmInstance Φ.inDim Ω (midpointQuadratureRule Φ.inDim Ω)
    P.enclosure C_res γ_res (1 / 2) (1 / 2)
  have hvol : boxVolume Ω = 1 := by
    rw [boxVolume_def]
    dsimp only [Ω, Φ]
    rw [Fin.prod_univ_one]
    change (1 : ℝ) - 0 = 1
    norm_num
  have hint_eq : ∀ x : Fin Φ.inDim → ℝ, P.integrand x = 4 := fun x ↦ by
    rw [energyProblemInstance_integrand, energyResidual_apply, diffOpNonDiv_apply]
    simp only [a, b, c, g, zero_mul, Finset.sum_const_zero, neg_zero, add_zero, zero_sub, abs_neg]
    norm_num
  have hpure0_mul : ∀ X : NonemptyInterval ℝ, NonemptyInterval.pure (0 : ℝ) * X = 0 := fun X ↦ by
    rw [NonemptyInterval.pure_mul]
    ext <;> simp
  have hencl_eq : ∀ K : Fin Φ.inDim → NonemptyInterval ℝ,
      P.enclosure K = NonemptyInterval.pure 4 := fun K ↦ by
    rw [energyProblemInstance_enclosure, energyEnclosure_apply,
      energyResidualIntervalEnclosure_apply, diffOpIntervalEnclosure_apply]
    simp only [A, B, C, G, hpure0_mul, Finset.sum_const_zero, neg_zero, add_zero]
    rw [show (0 : NonemptyInterval ℝ) = NonemptyInterval.pure 0 from rfl,
      NonemptyInterval.pure_sub_pure, zero_sub, NonemptyInterval.absRpowInterval_pure, abs_neg]
    norm_num
  have hnorm4 :
      lebesgueNorm 2 (NonemptyInterval.boxSet Ω) (fun x (_ : Fin 1) ↦ P.integrand x) = 4 := by
    rw [lebesgueNorm_def, Fin.sum_univ_one]
    simp_rw [hint_eq]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_boxSet_toReal, hvol, one_mul]
    have h4 : |(4 : ℝ)| ^ (2 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by rw [abs_of_nonneg (by norm_num)]
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  refine ⟨hnorm4, fun n ↦ ?_⟩
  have hQn : (adaQuad Alg P n).1 ^ (1 / (2 : ℝ)) = 2 := by
    rw [adaQuad_fst_eq]
    change (∑ K ∈ (adaQuadIterate Alg P n).partition.boxes,
      (midpointQuadratureRule Φ.inDim Ω).eval P.integrand K) ^ (1 / (2 : ℝ)) = 2
    simp_rw [midpointQuadratureRule_eval, hint_eq]
    rw [← Finset.sum_mul, sum_boxVolume_eq, hvol, one_mul,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hηn : (adaQuad Alg P n).2 ^ (1 / (2 : ℝ)) = 0 := by
    rw [adaQuad_snd_eq]
    simp_rw [hencl_eq, NonemptyInterval.length_pure, zero_mul, Finset.sum_const_zero]
    exact Real.zero_rpow (by norm_num)
  refine ⟨hQn, hηn, ?_⟩
  rw [hnorm4, hQn, hηn]
  norm_num

/-! ### Repaired Corollary `corr:mainEnergy` -/

/-- **Repaired Corollary `corr:mainEnergy`**: for any single-output neural network `Φ`
(`Φ.outDim = 1`), twice differentiable activation `σ` with derivatives `σ', σ''` everywhere,
Hölder-continuous global interval enclosures `Fσ, Fσ', Fσ''`, `1 ≤ p < ∞`, Hölder-continuous box
interval enclosures `A, B, C, G` of `a, b, c, g` on `Ω`, positive-weight constant-exact quadrature
rule `I`, and parameters `θ, ρ ∈ (0, 1)`, `Φ.realize σ` is `C²`, the PDE residual integrand
`r_{Φ, p}(x) = |𝒟Φ(x) - g(x)|^p` is continuous on `boxSet Ω`, its enclosure `R_{Φ, p}` is box
Hölder continuous, and `(P_{𝒟, p}, A_{θ, ρ})` is a certifiable and converging pair satisfying the
repaired certified error bound `|‖𝒟Φ - g‖_{L^p(Ω; ℝ)} - Q_n^{1/p}| ≤ η_n^{1/p}` for all `n ∈ ℕ`.
-/
theorem energy_convergence (Φ : NeuralNetwork.ANN) (hout : Φ.outDim = 1)
    {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    {C_σ γ_σ : ℝ} (hFσ_hold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    {Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    {C_σ' γ_σ' : ℝ} (hFσ'_hold : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    {Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    {C_σ'' γ_σ'' : ℝ} (hFσ''_hold : IsGlobalIntervalHolder₁ Fσ'' C_σ'' γ_σ'')
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {a : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {b : Fin Φ.inDim → (Fin Φ.inDim → ℝ) → ℝ}
    {c g : (Fin Φ.inDim → ℝ) → ℝ}
    {A : Fin Φ.inDim → Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin Φ.inDim → (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C G : (Fin Φ.inDim → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {CA γA : Fin Φ.inDim → Fin Φ.inDim → ℝ}
    {CB γB : Fin Φ.inDim → ℝ}
    {CC γC CG γG : ℝ}
    (hA_enc : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
    (hB_enc : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
    (hC_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
    (hG_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G)
    (hA_hold : ∀ i j, NonemptyInterval.IsBoxHolder₁ Ω (A i j) (CA i j) (γA i j))
    (hB_hold : ∀ i, NonemptyInterval.IsBoxHolder₁ Ω (B i) (CB i) (γB i))
    (hC_hold : NonemptyInterval.IsBoxHolder₁ Ω C CC γC)
    (hG_hold : NonemptyInterval.IsBoxHolder₁ Ω G CG γG)
    {I : QuadratureRule Φ.inDim Ω} (hI : I.IsPositiveWeightExactConst)
    {θ ρ : ℝ} (hθ : θ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) :
    let P := energyProblemInstance Φ hout hDeriv1 hDeriv2 hFσ_enc hFσ'_enc hFσ''_enc hp Ω
      hA_enc hB_enc hC_enc hG_enc
    ContDiff ℝ 2 (Φ.realize σ) ∧
      ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) ∧
      ∃ C_res > 0, ∃ γ_res ∈ Ioc 0 1, NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C_res γ_res ∧
        let Alg := mainAlgorithmInstance Φ.inDim Ω I P.enclosure C_res γ_res θ ρ
        let q := 1 - θ * (1 - ρ)
        IsCertifiablePair P Alg ∧
          IsConvergingPair P Alg θ ρ ∧
          q ∈ Ioo 0 1 ∧
          (∀ n : ℕ, (adaQuad Alg P n).2 ≤ q ^ n * (adaQuad Alg P 0).2) ∧
          Tendsto (fun n : ℕ ↦ (adaQuad Alg P n).2) atTop (𝓝 0) ∧
          (∀ n : ℕ, 0 ≤ (adaQuad Alg P n).1) ∧
          (∀ n : ℕ,
            |lebesgueNorm p (NonemptyInterval.boxSet Ω)
                (fun x (_ : Fin 1) ↦ diffOpNonDiv a b c (energyScalarReal Φ hout σ) x - g x) -
              (adaQuad Alg P n).1 ^ (1 / p)| ≤ (adaQuad Alg P n).2 ^ (1 / p)) ∧
          Tendsto (fun n : ℕ ↦ (adaQuad Alg P n).2 ^ (1 / p)) atTop (𝓝 0) := by
  dsimp only
  set P := energyProblemInstance Φ hout hDeriv1 hDeriv2 hFσ_enc hFσ'_enc hFσ''_enc hp Ω
    hA_enc hB_enc hC_enc hG_enc
  have hΦ_cd := contDiff_two_realize Φ hDeriv1 hDeriv2 hFσ''_enc hFσ''_hold
  obtain ⟨C_res, hC_res, γ_res, hγ_res, hHold0⟩ := isBoxHolder₁_energyEnclosure Φ hout
    hDeriv1 hDeriv2 hFσ_enc hFσ_hold hFσ'_enc hFσ'_hold hFσ''_enc hFσ''_hold hp Ω
    hA_enc hB_enc hC_enc hG_enc hA_hold hB_hold hC_hold hG_hold
  have hHold : NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C_res γ_res := by
    rw [energyProblemInstance_enclosure]; exact hHold0
  have hf_cont : ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) :=
    (continuousOn_of_boxHolder_enclosure P.isEnclosure hHold).2
  refine ⟨hΦ_cd, hf_cont, C_res, hC_res, γ_res, hγ_res, hHold, ?_⟩
  set Alg := mainAlgorithmInstance Φ.inDim Ω I P.enclosure C_res γ_res θ ρ
  have hpair := certifiable_and_converging_of_holder hI hf_cont hHold hθ hρ
  obtain ⟨hq, hdecay, hlim⟩ := convergence_bound hpair.2
  have hfst : ∀ K, K ≤ Ω → 0 ≤ (P.enclosure K).fst := fun K _ ↦ by
    rw [energyProblemInstance_enclosure]
    exact energyEnclosure_fst_nonneg Φ hout Fσ Fσ' Fσ'' A B C G p (by linarith) K
  have hQ_nn : ∀ n : ℕ, 0 ≤ (adaQuad Alg P n).1 := adaQuad_fst_nonneg_of_fst_nonneg hI hfst
  have hnorm_eq : (∫ x in NonemptyInterval.boxSet Ω, P.integrand x) ^ (1 / p) =
      lebesgueNorm p (NonemptyInterval.boxSet Ω)
        (fun x (_ : Fin 1) ↦ diffOpNonDiv a b c (energyScalarReal Φ hout σ) x - g x) := by
    rw [energyProblemInstance_integrand]
    exact integral_energyResidual_rpow p (NonemptyInterval.boxSet Ω) a b c
      (energyScalarReal Φ hout σ) g
  have herr_bd : ∀ n : ℕ,
      |lebesgueNorm p (NonemptyInterval.boxSet Ω)
          (fun x (_ : Fin 1) ↦ diffOpNonDiv a b c (energyScalarReal Φ hout σ) x - g x) -
        (adaQuad Alg P n).1 ^ (1 / p)| ≤ (adaQuad Alg P n).2 ^ (1 / p) := fun n ↦ by
    rw [← hnorm_eq]; exact adaQuad_rpow_error_bound hpair.1 hp hfst n
  have hlim_rpow : Tendsto (fun n : ℕ ↦ (adaQuad Alg P n).2 ^ (1 / p)) atTop (𝓝 0) := by
    have hq0 : 0 < 1 / p := one_div_pos.mpr (by linarith)
    have hcomp := (Real.continuousAt_rpow_const 0 (1 / p) (.inr hq0.le)).tendsto.comp hlim
    rwa [Real.zero_rpow hq0.ne'] at hcomp
  exact ⟨hpair.1, hpair.2, hq, hdecay, hlim, hQ_nn, herr_bd, hlim_rpow⟩

/-! ### Joint Non-Vacuity Witnesses -/

/-- Concrete 2-layer neural network with `inDim = 1`, `outDim = 1`, hidden width `1`, weights `1`,
and biases `1 / 2` and `0`. -/
@[expose] noncomputable def witnessANN : NeuralNetwork.ANN where
  inDim := 1
  outDim := 1
  chain := .cons (k := 1) ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1 / 2⟩
    (.single ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩)

/-- Concrete 1D domain box `Ω = [0, 1]` used for the joint non-vacuity witnesses. -/
@[expose] noncomputable def witnessOmega : Fin 1 → NonemptyInterval ℝ :=
  fun _ ↦ ⟨(0, 1), by norm_num⟩

lemma witnessANN_realize_apply (x : Fin 1 → ℝ) :
    witnessANN.realize Real.tanh x ⟨0, Nat.one_pos⟩ = Real.tanh (x 0 + 1 / 2) := by
  rw [show witnessANN.realize Real.tanh x ⟨0, Nat.one_pos⟩ =
      (NeuralNetwork.ANNChain.cons
        (⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1 / 2⟩ : NeuralNetwork.AffineLayer 1 1)
        (.single (⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩ : NeuralNetwork.AffineLayer 1 1))).realize
        Real.tanh x 0 from rfl]
  rw [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply]
  simp only [NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.multidimAct_def,
    Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply]
  ring_nf

/-- `witnessANN` with `Real.tanh` activation is non-constant on `[0, 1]`. -/
theorem witnessANN_nonconstant :
    witnessANN.realize Real.tanh (fun _ ↦ 0) ≠
      witnessANN.realize Real.tanh (fun _ ↦ 1) := by
  intro h
  have h0 : witnessANN.realize Real.tanh (fun _ ↦ 0) ⟨0, Nat.one_pos⟩ =
      witnessANN.realize Real.tanh (fun _ ↦ 1) ⟨0, Nat.one_pos⟩ :=
    congrFun h ⟨0, Nat.one_pos⟩
  have hL := witnessANN_realize_apply (fun _ ↦ 0)
  have hR := witnessANN_realize_apply (fun _ ↦ 1)
  have heq : Real.tanh ((fun _ : Fin 1 ↦ (0 : ℝ)) 0 + 1 / 2) =
      Real.tanh ((fun _ : Fin 1 ↦ (1 : ℝ)) 0 + 1 / 2) :=
    hL.symm.trans (h0.trans hR)
  exact (ne_of_lt (strictMono_tanh (by norm_num))) heq

/-- Joint non-vacuity witness for Corollary `corr:LpNormsconvergenceOfQuadratureRule`
(`lp_convergence`) on the non-constant 2-layer `Real.tanh` network `witnessANN` and `[0, 1]`. -/
theorem lp_convergence_nonvacuous :
    let P := lpProblemInstance witnessANN Real.tanh tanhIntervalMap
      isGlobalIntervalEnclosure₁_tanhIntervalMap 2 (by norm_num) witnessOmega
    let C_lp := lpHolderConst witnessANN tanhIntervalMap 2 witnessOmega 1 1
    let γ_lp := (1 : ℝ) ^ (witnessANN.length - 1)
    let A := mainAlgorithmInstance 1 witnessOmega (midpointQuadratureRule 1 witnessOmega)
      P.enclosure C_lp γ_lp (1 / 2) (1 / 2)
    IsCertifiablePair P A ∧
      IsConvergingPair P A (1 / 2) (1 / 2) ∧
      (∀ n : ℕ,
        |lebesgueNorm 2 (NonemptyInterval.boxSet witnessOmega) (witnessANN.realize Real.tanh) -
          (adaQuad A P n).1 ^ (1 / (2 : ℝ))| ≤ (adaQuad A P n).2 ^ (1 / (2 : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
  rcases lp_convergence witnessANN Nat.one_pos
    isGlobalIntervalEnclosure₁_tanhIntervalMap isGlobalIntervalHolder₁_tanhIntervalMap
    (p := 2) (by norm_num) witnessOmega (isPositiveWeightExactConst_midpoint witnessOmega)
    (θ := 1 / 2) (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ with
    ⟨h1, h2, _, _, _, _, h7, h8⟩
  exact ⟨h1, h2, h7, h8⟩

/-- Joint non-vacuity witness for Corollary `corr:mainW1p` (`w1p_convergence`) on the
non-constant 2-layer `Real.tanh` network `witnessANN` and `[0, 1]`. -/
theorem w1p_convergence_nonvacuous :
    let P := w1pProblemInstance witnessANN hasDerivAt_tanh
      isGlobalIntervalEnclosure₁_tanhIntervalMap isGlobalIntervalEnclosure₁_tanhDerivIntervalMap
      2 (by norm_num) witnessOmega
    ContDiff ℝ 1 (witnessANN.realize Real.tanh) ∧
      ContinuousOn P.integrand (NonemptyInterval.boxSet witnessOmega) ∧
      IsInSobolev 1 2 (NonemptyInterval.boxSet witnessOmega)
        (witnessANN.realize Real.tanh) (w1pDerivReal witnessANN Real.tanh) ∧
      ∃ C > 0, ∃ γ ∈ Ioc 0 1, NonemptyInterval.IsBoxHolder₁ witnessOmega P.enclosure C γ ∧
        let A := mainAlgorithmInstance 1 witnessOmega (midpointQuadratureRule 1 witnessOmega)
          P.enclosure C γ (1 / 2) (1 / 2)
        IsCertifiablePair P A ∧
          IsConvergingPair P A (1 / 2) (1 / 2) ∧
          (∀ n : ℕ,
            |sobolevNorm 1 2 (NonemptyInterval.boxSet witnessOmega)
                (w1pDerivReal witnessANN Real.tanh) -
              (adaQuad A P n).1 ^ (1 / (2 : ℝ))| ≤ (adaQuad A P n).2 ^ (1 / (2 : ℝ))) ∧
          Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
  rcases w1p_convergence witnessANN Nat.one_pos hasDerivAt_tanh
    isGlobalIntervalEnclosure₁_tanhIntervalMap isGlobalIntervalHolder₁_tanhIntervalMap
    isGlobalIntervalEnclosure₁_tanhDerivIntervalMap isGlobalIntervalHolder₁_tanhDerivIntervalMap
    (p := 2) (by norm_num) witnessOmega (isPositiveWeightExactConst_midpoint witnessOmega)
    (θ := 1 / 2) (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ with
    ⟨hcd, hcont, hsob, C, hC, γ, hγ, hhold, h1, h2, _, _, _, _, h7, h8⟩
  exact ⟨hcd, hcont, hsob, C, hC, γ, hγ, hhold, h1, h2, h7, h8⟩

/-- Joint non-vacuity witness for Corollary `corr:mainW2p` (`w2p_convergence`) on the
non-constant 2-layer `Real.tanh` network `witnessANN` and `[0, 1]`. -/
theorem w2p_convergence_nonvacuous :
    let P := w2pProblemInstance witnessANN hasDerivAt_tanh hasDerivAt_tanhDeriv
      isGlobalIntervalEnclosure₁_tanhIntervalMap isGlobalIntervalEnclosure₁_tanhDerivIntervalMap
      isGlobalIntervalEnclosure₁_tanhSecondDerivIntervalMap 2 (by norm_num) witnessOmega
    ContDiff ℝ 2 (witnessANN.realize Real.tanh) ∧
      ContinuousOn P.integrand (NonemptyInterval.boxSet witnessOmega) ∧
      IsInSobolev 2 2 (NonemptyInterval.boxSet witnessOmega)
        (witnessANN.realize Real.tanh) (w2pDerivReal witnessANN Real.tanh) ∧
      ∃ C > 0, ∃ γ ∈ Ioc 0 1, NonemptyInterval.IsBoxHolder₁ witnessOmega P.enclosure C γ ∧
        let A := mainAlgorithmInstance 1 witnessOmega (midpointQuadratureRule 1 witnessOmega)
          P.enclosure C γ (1 / 2) (1 / 2)
        IsCertifiablePair P A ∧
          IsConvergingPair P A (1 / 2) (1 / 2) ∧
          (∀ n : ℕ,
            |sobolevNorm 2 2 (NonemptyInterval.boxSet witnessOmega)
                (w2pDerivReal witnessANN Real.tanh) -
              (adaQuad A P n).1 ^ (1 / (2 : ℝ))| ≤ (adaQuad A P n).2 ^ (1 / (2 : ℝ))) ∧
          Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
  rcases w2p_convergence witnessANN Nat.one_pos hasDerivAt_tanh hasDerivAt_tanhDeriv
    isGlobalIntervalEnclosure₁_tanhIntervalMap isGlobalIntervalHolder₁_tanhIntervalMap
    isGlobalIntervalEnclosure₁_tanhDerivIntervalMap isGlobalIntervalHolder₁_tanhDerivIntervalMap
    isGlobalIntervalEnclosure₁_tanhSecondDerivIntervalMap
    isGlobalIntervalHolder₁_tanhSecondDerivIntervalMap
    (p := 2) (by norm_num) witnessOmega (isPositiveWeightExactConst_midpoint witnessOmega)
    (θ := 1 / 2) (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ with
    ⟨hcd, hcont, hsob, C, hC, γ, hγ, hhold, h1, h2, _, _, _, _, h7, h8⟩
  exact ⟨hcd, hcont, hsob, C, hC, γ, hγ, hhold, h1, h2, h7, h8⟩

/-- Joint non-vacuity witness for repaired Corollary `corr:mainEnergy` (`energy_convergence`) on
the non-constant 2-layer `Real.tanh` network `witnessANN`, `[0, 1]`, and nontrivial PDE operator
coefficients `a = 1`, `b(x) = x_0`, `c = 1`, `g(x) = x_0`. -/
theorem energy_convergence_nonvacuous :
    let P := energyProblemInstance witnessANN rfl hasDerivAt_tanh hasDerivAt_tanhDeriv
      isGlobalIntervalEnclosure₁_tanhIntervalMap isGlobalIntervalEnclosure₁_tanhDerivIntervalMap
      isGlobalIntervalEnclosure₁_tanhSecondDerivIntervalMap (by norm_num : (1 : ℝ) ≤ 2)
      witnessOmega
      (fun _ _ ↦ (constBoxEnclosure 1 witnessOmega).1)
      (fun _ ↦ (coordBoxEnclosure 0 witnessOmega).1)
      (constBoxEnclosure 1 witnessOmega).1
      (coordBoxEnclosure 0 witnessOmega).1
    ContDiff ℝ 2 (witnessANN.realize Real.tanh) ∧
      ContinuousOn P.integrand (NonemptyInterval.boxSet witnessOmega) ∧
      ∃ C_res > 0, ∃ γ_res ∈ Ioc 0 1,
        NonemptyInterval.IsBoxHolder₁ witnessOmega P.enclosure C_res γ_res ∧
        let Alg := mainAlgorithmInstance 1 witnessOmega (midpointQuadratureRule 1 witnessOmega)
          P.enclosure C_res γ_res (1 / 2) (1 / 2)
        IsCertifiablePair P Alg ∧
          IsConvergingPair P Alg (1 / 2) (1 / 2) ∧
          (∀ n : ℕ,
            |lebesgueNorm 2 (NonemptyInterval.boxSet witnessOmega)
                (fun x (_ : Fin 1) ↦
                  diffOpNonDiv (fun _ _ _ ↦ 1) (fun _ y ↦ y (0 : Fin 1)) (fun _ ↦ 1)
                    (energyScalarReal witnessANN rfl Real.tanh) x - x (0 : Fin 1)) -
              (adaQuad Alg P n).1 ^ (1 / (2 : ℝ))| ≤ (adaQuad Alg P n).2 ^ (1 / (2 : ℝ))) ∧
          Tendsto (fun n : ℕ ↦ (adaQuad Alg P n).2 ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
  rcases energy_convergence witnessANN rfl hasDerivAt_tanh hasDerivAt_tanhDeriv
    isGlobalIntervalEnclosure₁_tanhIntervalMap isGlobalIntervalHolder₁_tanhIntervalMap
    isGlobalIntervalEnclosure₁_tanhDerivIntervalMap isGlobalIntervalHolder₁_tanhDerivIntervalMap
    isGlobalIntervalEnclosure₁_tanhSecondDerivIntervalMap
    isGlobalIntervalHolder₁_tanhSecondDerivIntervalMap
    (by norm_num : (1 : ℝ) ≤ 2) witnessOmega
    (fun _ _ ↦ (constBoxEnclosure 1 witnessOmega).1)
    (fun _ ↦ (coordBoxEnclosure 0 witnessOmega).1)
    (constBoxEnclosure 1 witnessOmega).1
    (coordBoxEnclosure 0 witnessOmega).1
    (fun _ _ ↦ (constBoxEnclosure 1 witnessOmega).2)
    (fun _ ↦ (coordBoxEnclosure 0 witnessOmega).2)
    (constBoxEnclosure 1 witnessOmega).2
    (coordBoxEnclosure 0 witnessOmega).2
    (isPositiveWeightExactConst_midpoint witnessOmega)
    (θ := 1 / 2) (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ with
    ⟨hcd, hcont, C, hC, γ, hγ, hhold, h1, h2, _, _, _, _, h7, h8⟩
  exact ⟨hcd, hcont, C, hC, γ, hγ, hhold, h1, h2, h7, h8⟩

end Papers.arxiv_2603_06431

end
