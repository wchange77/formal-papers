module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiqi Liu, Xiaojing Shen, Zhiguo Wang,
   Fanqin Meng, Junfeng Wang, Pramod, Varshney, "Randomized Multiple Model Multiple Hypothesis
   Tracking", arXiv:2105.01379 (v1), https://arxiv.org/abs/2105.01379. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Papers.arxiv_2105_01379.RandomCoeffKalman

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Stochastic Random Coefficient Matrices Dynamic System and Appendix B

This module formalizes the genuine probability-space discrete-time random-coefficient dynamic
system from Section 2.2 (Eqs. 2.9–2.16 under Conditions 1–3) and all Appendix B derivations of
*Randomized Multiple Model Multiple Hypothesis Tracking* (`arXiv:2105.01379v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2105_01379.vecCrossMoment`: vector cross-moment matrix `E[X Y']` (companion to
  `ProbabilityTheory.vecSecondMoment`).
- `Papers.arxiv_2105_01379.RCMKFShockIdx`, `Papers.arxiv_2105_01379.RCMKFShockSpace`,
  `Papers.arxiv_2105_01379.rcmkfShockFamily`, `Papers.arxiv_2105_01379.IsRCMKFSystem`:
  independent shock-index space and probability-space Conditions 1–3 (Eqs. 2.9–2.12).
- `Papers.arxiv_2105_01379.rcmkfStateSeq`, `Papers.arxiv_2105_01379.rcmkfMeasSeq`,
  `Papers.arxiv_2105_01379.rcmkfEffProcessNoise`,
  `Papers.arxiv_2105_01379.rcmkfEffMeasNoise`,
  `Papers.arxiv_2105_01379.pastStateShocks`, `Papers.arxiv_2105_01379.pastObsShocks`,
  `Papers.arxiv_2105_01379.FactorsThroughShocks`: trajectories, effective noises
  (Eqs. 2.15–2.16), `L²` integrability, and finite-shock factorization.
- `Papers.arxiv_2105_01379.IsRCMKFSystem.vecMean_effProcessNoise`,
  `Papers.arxiv_2105_01379.IsRCMKFSystem.vecMean_effMeasNoise`,
  `Papers.arxiv_2105_01379.IsRCMKFSystem.vecCrossMoment_effProcessNoise_of_disjoint`,
  `Papers.arxiv_2105_01379.IsRCMKFSystem.vecCrossMoment_effMeasNoise_of_disjoint`,
  `Papers.arxiv_2105_01379.IsRCMKFSystem.vecSecondMoment_effProcessNoise`,
  `Papers.arxiv_2105_01379.IsRCMKFSystem.vecSecondMoment_effMeasNoise`,
  `Papers.arxiv_2105_01379.IsRCMKFSystem.vecSecondMoment_stateSeq_zero`,
  `Papers.arxiv_2105_01379.IsRCMKFSystem.vecSecondMoment_stateSeq_succ`: Appendix B theorems.
- `Papers.arxiv_2105_01379.exists_nondegenerate_rcmkfSystem`: non-degenerate witness.

## Source correspondence

- Section 2.2 (``, Eqs. 2.9–2.16, Conditions 1–3) and Appendix B.
-/

public section

namespace Papers.arxiv_2105_01379

open Matrix MeasureTheory ProbabilityTheory BigOperators

universe u

/-! ### Vector cross-moments and second-moment matrices -/

section CrossMoments

variable {Ω ι ι' κ κ' : Type*} [MeasurableSpace Ω]

/-- Cross-moment matrix `E[X Y'] ∈ Matrix ι κ ℝ` with `(i, j)` entry `∫ ω, X ω i * Y ω j ∂P`. -/
@[expose] noncomputable def vecCrossMoment (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    Matrix ι κ ℝ := fun i j ↦ ∫ ω, X ω i * Y ω j ∂P
/-- Definitional expansion of `vecCrossMoment`. -/
theorem vecCrossMoment_def (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    vecCrossMoment P X Y = fun i j ↦ ∫ ω, X ω i * Y ω j ∂P := rfl
/-- Entrywise evaluation of `vecCrossMoment`. -/
@[simp, grind =] theorem vecCrossMoment_apply (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ)
    (i : ι) (j : κ) : vecCrossMoment P X Y i j = ∫ ω, X ω i * Y ω j ∂P := rfl

/-- Relationship between `ProbabilityTheory.vecSecondMoment` and diagonal `vecCrossMoment`. -/
theorem vecSecondMoment_eq_vecCrossMoment (P : Measure Ω) (X : Ω → ι → ℝ) :
    vecSecondMoment P X = vecCrossMoment P X X := rfl

/-- Transpose reverses the arguments of `vecCrossMoment`: `(E[X Y'])ᵀ = E[Y X']`. -/
@[simp] theorem vecCrossMoment_transpose (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    (vecCrossMoment P X Y)ᵀ = vecCrossMoment P Y X := by
  ext i j; simp only [Matrix.transpose_apply, vecCrossMoment_apply, mul_comm]

@[simp] theorem vecCrossMoment_zero_left (P : Measure Ω) (Y : Ω → κ → ℝ) :
    vecCrossMoment P (0 : Ω → ι → ℝ) Y = 0 := by ext i j; simp
@[simp] theorem vecCrossMoment_zero_right (P : Measure Ω) (X : Ω → ι → ℝ) :
    vecCrossMoment P X (0 : Ω → κ → ℝ) = 0 := by ext i j; simp

theorem vecCrossMoment_add_left {P : Measure Ω} {X₁ X₂ : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 P) (hX₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossMoment P (fun ω ↦ X₁ ω + X₂ ω) Y = vecCrossMoment P X₁ Y + vecCrossMoment P X₂ Y := by
  ext i j; simp only [vecCrossMoment_apply, Pi.add_apply, add_mul, Matrix.add_apply]
  exact integral_add ((hX₁ i).integrable_mul (hY j)) ((hX₂ i).integrable_mul (hY j))

theorem vecCrossMoment_add_right {P : Measure Ω} {X : Ω → ι → ℝ} {Y₁ Y₂ : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY₁ : ∀ j, MemLp (fun ω ↦ Y₁ ω j) 2 P)
    (hY₂ : ∀ j, MemLp (fun ω ↦ Y₂ ω j) 2 P) :
    vecCrossMoment P X (fun ω ↦ Y₁ ω + Y₂ ω) = vecCrossMoment P X Y₁ + vecCrossMoment P X Y₂ := by
  ext i j; simp only [vecCrossMoment_apply, Pi.add_apply, mul_add, Matrix.add_apply]
  exact integral_add ((hX i).integrable_mul (hY₁ j)) ((hX i).integrable_mul (hY₂ j))

theorem vecCrossMoment_sub_left {P : Measure Ω} {X₁ X₂ : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 P) (hX₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossMoment P (fun ω ↦ X₁ ω - X₂ ω) Y = vecCrossMoment P X₁ Y - vecCrossMoment P X₂ Y := by
  ext i j; simp only [vecCrossMoment_apply, Pi.sub_apply, sub_mul, Matrix.sub_apply]
  exact integral_sub ((hX₁ i).integrable_mul (hY j)) ((hX₂ i).integrable_mul (hY j))

theorem vecCrossMoment_sub_right {P : Measure Ω} {X : Ω → ι → ℝ} {Y₁ Y₂ : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY₁ : ∀ j, MemLp (fun ω ↦ Y₁ ω j) 2 P)
    (hY₂ : ∀ j, MemLp (fun ω ↦ Y₂ ω j) 2 P) :
    vecCrossMoment P X (fun ω ↦ Y₁ ω - Y₂ ω) = vecCrossMoment P X Y₁ - vecCrossMoment P X Y₂ := by
  ext i j; simp only [vecCrossMoment_apply, Pi.sub_apply, mul_sub, Matrix.sub_apply]
  exact integral_sub ((hX i).integrable_mul (hY₁ j)) ((hX i).integrable_mul (hY₂ j))

theorem vecCrossMoment_mulVec_left [Fintype ι] {P : Measure Ω} (A : Matrix ι' ι ℝ)
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossMoment P (fun ω ↦ A *ᵥ X ω) Y = A * vecCrossMoment P X Y := by
  ext i' j
  simp only [vecCrossMoment_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc,
    Matrix.mul_apply]
  have hsum : ∫ ω, ∑ i, A i' i * (X ω i * Y ω j) ∂P =
      ∑ i, ∫ ω, A i' i * (X ω i * Y ω j) ∂P :=
    integral_finsetSum Finset.univ fun i _ ↦ ((hX i).integrable_mul (hY j)).const_mul (A i' i)
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (A i' i) _

theorem vecCrossMoment_mulVec_right [Fintype κ] {P : Measure Ω} (B : Matrix κ' κ ℝ)
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossMoment P X (fun ω ↦ B *ᵥ Y ω) = vecCrossMoment P X Y * Bᵀ := by
  calc vecCrossMoment P X (fun ω ↦ B *ᵥ Y ω)
      = (vecCrossMoment P (fun ω ↦ B *ᵥ Y ω) X)ᵀ := (vecCrossMoment_transpose ..).symm
    _ = (B * vecCrossMoment P Y X)ᵀ := by rw [vecCrossMoment_mulVec_left B hY hX]
    _ = vecCrossMoment P X Y * Bᵀ := by rw [Matrix.transpose_mul, vecCrossMoment_transpose]

theorem vecSecondMoment_eq_vecCov_add_vecMulVec_vecMean {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    vecSecondMoment P X = vecCov P X + vecMulVec (vecMean P X) (vecMean P X) := by
  rw [vecSecondMoment_eq_secondMomentMatrix hX, secondMomentMatrix_def]

theorem vecSecondMoment_eq_vecCov_of_vecMean_eq_zero {P : Measure Ω} {X : Ω → ι → ℝ}
    (hmean : vecMean P X = 0) : vecSecondMoment P X = vecCov P X := by
  ext i j
  have hi : ∫ ω, X ω i ∂P = 0 := congr_fun hmean i
  have hj : ∫ ω, X ω j ∂P = 0 := congr_fun hmean j
  simp only [vecSecondMoment_apply, vecCov_apply, covariance, hi, hj, sub_zero]

theorem trace_vecSecondMoment_eq_integral_dotProduct [Fintype ι] {P : Measure Ω} {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    (vecSecondMoment P X).trace = ∫ ω, X ω ⬝ᵥ X ω ∂P := by
  classical
  simpa only [one_mulVec, Matrix.one_mul] using
    (integral_dotProduct_mulVec_eq_trace_vecSecondMoment (1 : Matrix ι ι ℝ) hX).symm

end CrossMoments

/-! ### Shock-index space and `IsRCMKFSystem` (Conditions 1–3, Eqs. 2.9–2.12) -/

section SystemModel

/-- Index type for all mutually independent primitive shocks of the RCMKF dynamic system. -/
inductive RCMKFShockIdx : Type
  | init | modeF (k : ℕ) | noiseF (k : ℕ) | modeH (k : ℕ) | noiseH (k : ℕ)
  deriving DecidableEq

/-- Codomain family of primitive shocks indexed by `RCMKFShockIdx`. -/
@[expose] def RCMKFShockSpace (n m S M : Type u) : RCMKFShockIdx → Type u
  | .init => n → ℝ
  | .modeF _ => S
  | .noiseF _ => S → n → ℝ
  | .modeH _ => M
  | .noiseH _ => M → m → ℝ

/-- Scoped measurable space instance on `RCMKFShockSpace n m S M idx`. -/
@[instance_reducible] scoped instance instMeasurableSpaceRCMKFShockSpace
    (n m S M : Type u) [MeasurableSpace S] [MeasurableSpace M] :
    ∀ idx : RCMKFShockIdx, MeasurableSpace (RCMKFShockSpace n m S M idx)
  | .init => inferInstanceAs (MeasurableSpace (n → ℝ))
  | .modeF _ => inferInstanceAs (MeasurableSpace S)
  | .noiseF _ => inferInstanceAs (MeasurableSpace (S → n → ℝ))
  | .modeH _ => inferInstanceAs (MeasurableSpace M)
  | .noiseH _ => inferInstanceAs (MeasurableSpace (M → m → ℝ))

/-- Combined primitive shock family `(x₀, σF, vMode, σH, wMode)` indexed by `RCMKFShockIdx`. -/
@[expose] def rcmkfShockFamily {n m S M : Type u} {Ω : Type*} (x₀ : Ω → n → ℝ)
    (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) :
    (idx : RCMKFShockIdx) → Ω → RCMKFShockSpace n m S M idx
  | .init => x₀ | .modeF k => σF k | .noiseF k => vMode k | .modeH k => σH k | .noiseH k => wMode k

theorem rcmkfShockFamily_def {n m S M : Type u} {Ω : Type*} (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S)
    (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) :
    rcmkfShockFamily x₀ σF vMode σH wMode = fun idx ↦ match idx with
      | .init => x₀ | .modeF k => σF k | .noiseF k => vMode k
      | .modeH k => σH k | .noiseH k => wMode k := rfl

@[simp, grind =] theorem rcmkfShockFamily_init {n m S M : Type u} {Ω : Type*} (x₀ : Ω → n → ℝ)
    (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) :
    rcmkfShockFamily x₀ σF vMode σH wMode .init = x₀ := rfl
@[simp, grind =] theorem rcmkfShockFamily_modeF {n m S M : Type u} {Ω : Type*} (x₀ : Ω → n → ℝ)
    (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ)
    (k : ℕ) : rcmkfShockFamily x₀ σF vMode σH wMode (.modeF k) = σF k := rfl
@[simp, grind =] theorem rcmkfShockFamily_noiseF {n m S M : Type u} {Ω : Type*} (x₀ : Ω → n → ℝ)
    (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ)
    (k : ℕ) : rcmkfShockFamily x₀ σF vMode σH wMode (.noiseF k) = vMode k := rfl
@[simp, grind =] theorem rcmkfShockFamily_modeH {n m S M : Type u} {Ω : Type*} (x₀ : Ω → n → ℝ)
    (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ)
    (k : ℕ) : rcmkfShockFamily x₀ σF vMode σH wMode (.modeH k) = σH k := rfl
@[simp, grind =] theorem rcmkfShockFamily_noiseH {n m S M : Type u} {Ω : Type*} (x₀ : Ω → n → ℝ)
    (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ)
    (k : ℕ) : rcmkfShockFamily x₀ σF vMode σH wMode (.noiseH k) = wMode k := rfl

/-- Probability-space formulation of the RCMKF system (Section 2.2, Eqs. 2.9–2.12,
Conditions 1–3). -/
structure IsRCMKFSystem {n m S M : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Fintype M] [DecidableEq M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Pf : ℕ → S → ℝ) (Fk : ℕ → S → Matrix n n ℝ) (Qk : ℕ → S → Matrix n n ℝ)
    (Ph : ℕ → M → ℝ) (Hk : ℕ → M → Matrix m n ℝ) (Rk : ℕ → M → Matrix m m ℝ)
    (μ₀ : n → ℝ) (P₀ : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S)
    (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) : Prop where
  indep : iIndepFun (rcmkfShockFamily x₀ σF vMode σH wMode) P
  meas : ∀ idx, Measurable (rcmkfShockFamily x₀ σF vMode σH wMode idx)
  memLpInit : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P
  memLpV : ∀ k s i, MemLp (fun ω ↦ vMode k ω s i) 2 P
  memLpW : ∀ k r j, MemLp (fun ω ↦ wMode k ω r j) 2 P
  probF : ∀ k s, P.real {ω | σF k ω = s} = Pf k s
  probH : ∀ k r, P.real {ω | σH k ω = r} = Ph k r
  meanInit : vecMean P x₀ = μ₀
  covInit : vecCov P x₀ = P₀
  meanV : ∀ k s, vecMean P (fun ω ↦ vMode k ω s) = 0
  covV : ∀ k s, vecCov P (fun ω ↦ vMode k ω s) = Qk k s
  meanW : ∀ k r, vecMean P (fun ω ↦ wMode k ω r) = 0
  covW : ∀ k r, vecCov P (fun ω ↦ wMode k ω r) = Rk k r

section DerivedSystemProperties

variable {n m S M : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [Fintype M] [DecidableEq M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Pf : ℕ → S → ℝ} {Fk : ℕ → S → Matrix n n ℝ} {Qk : ℕ → S → Matrix n n ℝ}
  {Ph : ℕ → M → ℝ} {Hk : ℕ → M → Matrix m n ℝ} {Rk : ℕ → M → Matrix m m ℝ}
  {μ₀ : n → ℝ} {P₀ : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {σF : ℕ → Ω → S}
  {vMode : ℕ → Ω → S → n → ℝ} {σH : ℕ → Ω → M} {wMode : ℕ → Ω → M → m → ℝ}

private lemma sum_measureReal_preimage_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {f : Ω → α} (hf : Measurable f) {p : α → ℝ}
    (hp : ∀ a, P.real {ω | f ω = a} = p a) : ∑ a : α, p a = 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α)) fun a ↦ {ω | f ω = a} :=
    fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
  have hm : ∀ a ∈ (Finset.univ : Finset α), MeasurableSet {ω | f ω = a} :=
    fun a _ ↦ hf (MeasurableSet.of_discrete (s := {a}))
  have hunion : (⋃ a ∈ (Finset.univ : Finset α), {ω | f ω = a}) = Set.univ := by ext; simp
  calc ∑ a : α, p a = ∑ a : α, P.real {ω | f ω = a} :=
        Finset.sum_congr rfl fun a _ ↦ (hp a).symm
    _ = P.real (⋃ a ∈ (Finset.univ : Finset α), {ω | f ω = a}) :=
        (measureReal_biUnion_finset hdisj hm).symm
    _ = 1 := by rw [hunion]; simp [Measure.real_def]

theorem IsRCMKFSystem.Pf_nonneg (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    (k : ℕ) (s : S) : 0 ≤ Pf k s := by rw [← h.probF k s]; exact measureReal_nonneg

theorem IsRCMKFSystem.sum_Pf_eq_one
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    ∑ s : S, Pf k s = 1 :=
  sum_measureReal_preimage_eq_one (α := S) (show Measurable (σF k) from h.meas (.modeF k))
    (h.probF k)

theorem IsRCMKFSystem.Ph_nonneg (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    (k : ℕ) (r : M) : 0 ≤ Ph k r := by rw [← h.probH k r]; exact measureReal_nonneg

theorem IsRCMKFSystem.sum_Ph_eq_one
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    ∑ r : M, Ph k r = 1 :=
  sum_measureReal_preimage_eq_one (α := M) (show Measurable (σH k) from h.meas (.modeH k))
    (h.probH k)

theorem IsRCMKFSystem.posSemidef_P₀
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) : P₀.PosSemidef := by
  rw [← h.covInit]; exact posSemidef_vecCov h.memLpInit

theorem IsRCMKFSystem.posSemidef_Qk
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) (s : S) :
    (Qk k s).PosSemidef := by rw [← h.covV k s]; exact posSemidef_vecCov (h.memLpV k s)

theorem IsRCMKFSystem.posSemidef_Rk
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) (r : M) :
    (Rk k r).PosSemidef := by rw [← h.covW k r]; exact posSemidef_vecCov (h.memLpW k r)

end DerivedSystemProperties

end SystemModel

/-! ### System trajectories, effective noises (Eqs. 2.15–2.16), and shock factorization -/

section TrajectoriesAndFactorization

section Definitions

variable {n m S M Ω : Type*} [Fintype n]

/-- State trajectory `x_k(ω)` of Eqs. (2.9) and (2.11). -/
@[expose] def rcmkfStateSeq (Fk : ℕ → S → Matrix n n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S)
    (vMode : ℕ → Ω → S → n → ℝ) : ℕ → Ω → n → ℝ
  | 0 => x₀
  | k + 1 => fun ω ↦ Fk k (σF k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode k ω + vMode k ω (σF k ω)

theorem rcmkfStateSeq_def (Fk : ℕ → S → Matrix n n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S)
    (vMode : ℕ → Ω → S → n → ℝ) : rcmkfStateSeq Fk x₀ σF vMode =
      Nat.rec x₀ fun k xk ω ↦ Fk k (σF k ω) *ᵥ xk ω + vMode k ω (σF k ω) := by
  funext k; induction k with | zero => rfl | succ k ih => funext ω; simp [rcmkfStateSeq, ih]

@[simp, grind =] theorem rcmkfStateSeq_zero (Fk : ℕ → S → Matrix n n ℝ) (x₀ : Ω → n → ℝ)
    (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) : rcmkfStateSeq Fk x₀ σF vMode 0 = x₀ := rfl
@[simp, grind =] theorem rcmkfStateSeq_succ (Fk : ℕ → S → Matrix n n ℝ) (x₀ : Ω → n → ℝ)
    (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (k : ℕ) (ω : Ω) :
    rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω =
      Fk k (σF k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode k ω + vMode k ω (σF k ω) := rfl

/-- Measurement sequence `z_{k+1}(ω) = H_{k+1}^{(σH k)} x_{k+1}(ω) + w_{k+1}^{(σH k)}(ω)`. -/
@[expose] def rcmkfMeasSeq (Fk : ℕ → S → Matrix n n ℝ) (Hk : ℕ → M → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M)
    (wMode : ℕ → Ω → M → m → ℝ) (k : ℕ) (ω : Ω) : m → ℝ :=
  Hk k (σH k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω + wMode k ω (σH k ω)

theorem rcmkfMeasSeq_def (Fk : ℕ → S → Matrix n n ℝ) (Hk : ℕ → M → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M)
    (wMode : ℕ → Ω → M → m → ℝ) : rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode = fun k ω ↦
      Hk k (σH k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω + wMode k ω (σH k ω) := rfl
@[simp, grind =] theorem rcmkfMeasSeq_apply (Fk : ℕ → S → Matrix n n ℝ)
    (Hk : ℕ → M → Matrix m n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ)
    (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) (k : ℕ) (ω : Ω) :
    rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω =
      Hk k (σH k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω + wMode k ω (σH k ω) := rfl

/-- Effective process noise `\tilde{v}_k(ω) = v_k^{(σF k)} + \widetilde{F}_k^{(σF k)} x_k`. -/
@[expose] def rcmkfEffProcessNoise [Fintype S] (Pf : ℕ → S → ℝ) (Fk : ℕ → S → Matrix n n ℝ)
    (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (k : ℕ) (ω : Ω) : n → ℝ :=
  effectiveProcessNoise (Pf k) (Fk k) (σF k ω) (rcmkfStateSeq Fk x₀ σF vMode k ω)
    (vMode k ω (σF k ω))

theorem rcmkfEffProcessNoise_def [Fintype S] (Pf : ℕ → S → ℝ) (Fk : ℕ → S → Matrix n n ℝ)
    (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) :
    rcmkfEffProcessNoise Pf Fk x₀ σF vMode = fun k ω ↦ effectiveProcessNoise (Pf k) (Fk k)
      (σF k ω) (rcmkfStateSeq Fk x₀ σF vMode k ω) (vMode k ω (σF k ω)) := rfl
@[simp, grind =] theorem rcmkfEffProcessNoise_apply [Fintype S] (Pf : ℕ → S → ℝ)
    (Fk : ℕ → S → Matrix n n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ)
    (k : ℕ) (ω : Ω) : rcmkfEffProcessNoise Pf Fk x₀ σF vMode k ω =
      effectiveProcessNoise (Pf k) (Fk k) (σF k ω) (rcmkfStateSeq Fk x₀ σF vMode k ω)
        (vMode k ω (σF k ω)) := rfl

/-- Effective measurement noise `\tilde{w}_{k+1}(ω) = w_{k+1}^{(σH k)} +
\widetilde{H}_{k+1}^{(σH k)} x_{k+1}(ω)`. -/
@[expose] def rcmkfEffMeasNoise [Fintype M] (Fk : ℕ → S → Matrix n n ℝ) (Ph : ℕ → M → ℝ)
    (Hk : ℕ → M → Matrix m n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ)
    (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) (k : ℕ) (ω : Ω) : m → ℝ :=
  effectiveMeasNoise (Ph k) (Hk k) (σH k ω) (rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω)
    (wMode k ω (σH k ω))

theorem rcmkfEffMeasNoise_def [Fintype M] (Fk : ℕ → S → Matrix n n ℝ) (Ph : ℕ → M → ℝ)
    (Hk : ℕ → M → Matrix m n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ)
    (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) :
    rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode = fun k ω ↦ effectiveMeasNoise (Ph k) (Hk k)
      (σH k ω) (rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω) (wMode k ω (σH k ω)) := rfl
@[simp, grind =] theorem rcmkfEffMeasNoise_apply [Fintype M] (Fk : ℕ → S → Matrix n n ℝ)
    (Ph : ℕ → M → ℝ) (Hk : ℕ → M → Matrix m n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S)
    (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) (k : ℕ) (ω : Ω) :
    rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k ω = effectiveMeasNoise (Ph k) (Hk k)
      (σH k ω) (rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω) (wMode k ω (σH k ω)) := rfl

/-- Eq. (2.15): `x_{k+1} = \overline{F}_k x_k + \tilde{v}_k`. -/
theorem rcmkfStateSeq_succ_eq_mean_add_eff [Fintype S] (Pf : ℕ → S → ℝ)
    (Fk : ℕ → S → Matrix n n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ)
    (k : ℕ) (ω : Ω) : rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω =
      meanStateMatrix (Pf k) (Fk k) *ᵥ rcmkfStateSeq Fk x₀ σF vMode k ω +
        rcmkfEffProcessNoise Pf Fk x₀ σF vMode k ω :=
  rcmkfNextState_eq_mean_add_effectiveProcessNoise (Pf k) (Fk k) (σF k ω)
    (rcmkfStateSeq Fk x₀ σF vMode k ω) (vMode k ω (σF k ω))

/-- Eq. (2.16): `z_{k+1} = \overline{H}_{k+1} x_{k+1} + \tilde{w}_{k+1}`. -/
theorem rcmkfMeasSeq_eq_mean_add_eff [Fintype M] (Fk : ℕ → S → Matrix n n ℝ) (Ph : ℕ → M → ℝ)
    (Hk : ℕ → M → Matrix m n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ)
    (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) (k : ℕ) (ω : Ω) :
    rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω =
      meanMeasMatrix (Ph k) (Hk k) *ᵥ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω +
        rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k ω :=
  rcmkfMeasurement_eq_mean_add_effectiveMeasNoise (Ph k) (Hk k) (σH k ω)
    (rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω) (wMode k ω (σH k ω))

end Definitions

/-- Shocks needed to determine the state `x_k`: `.init` and `modeF j, noiseF j` for `j < k`. -/
def pastStateShocks (k : ℕ) : Finset RCMKFShockIdx :=
  insert .init ((Finset.range k).biUnion fun j ↦ {.modeF j, .noiseF j})

/-- Shocks needed to determine observations up to `z_k` (0-indexed `j < k`). -/
def pastObsShocks (k : ℕ) : Finset RCMKFShockIdx :=
  pastStateShocks k ∪ (Finset.range k).biUnion fun j ↦ {.modeH j, .noiseH j}

@[simp] theorem mem_pastStateShocks_init (k : ℕ) : RCMKFShockIdx.init ∈ pastStateShocks k := by
  simp [pastStateShocks]
@[simp] theorem mem_pastStateShocks_modeF (k j : ℕ) :
    RCMKFShockIdx.modeF j ∈ pastStateShocks k ↔ j < k := by simp [pastStateShocks]
@[simp] theorem mem_pastStateShocks_noiseF (k j : ℕ) :
    RCMKFShockIdx.noiseF j ∈ pastStateShocks k ↔ j < k := by simp [pastStateShocks]
@[simp] theorem mem_pastStateShocks_modeH (k j : ℕ) :
    RCMKFShockIdx.modeH j ∉ pastStateShocks k := by simp [pastStateShocks]
@[simp] theorem mem_pastStateShocks_noiseH (k j : ℕ) :
    RCMKFShockIdx.noiseH j ∉ pastStateShocks k := by simp [pastStateShocks]
@[simp] theorem mem_pastObsShocks_init (k : ℕ) : RCMKFShockIdx.init ∈ pastObsShocks k := by
  simp [pastObsShocks]
@[simp] theorem mem_pastObsShocks_modeF (k j : ℕ) :
    RCMKFShockIdx.modeF j ∈ pastObsShocks k ↔ j < k := by simp [pastObsShocks]
@[simp] theorem mem_pastObsShocks_noiseF (k j : ℕ) :
    RCMKFShockIdx.noiseF j ∈ pastObsShocks k ↔ j < k := by simp [pastObsShocks]
@[simp] theorem mem_pastObsShocks_modeH (k j : ℕ) :
    RCMKFShockIdx.modeH j ∈ pastObsShocks k ↔ j < k := by simp [pastObsShocks]
@[simp] theorem mem_pastObsShocks_noiseH (k j : ℕ) :
    RCMKFShockIdx.noiseH j ∈ pastObsShocks k ↔ j < k := by simp [pastObsShocks]

theorem pastStateShocks_subset_pastObsShocks (k : ℕ) : pastStateShocks k ⊆ pastObsShocks k :=
  Finset.subset_union_left

theorem pastStateShocks_mono {j k : ℕ} (hjk : j ≤ k) : pastStateShocks j ⊆ pastStateShocks k := by
  intro idx hidx; cases idx <;> simp at hidx ⊢ <;> omega

theorem pastObsShocks_mono {j k : ℕ} (hjk : j ≤ k) : pastObsShocks j ⊆ pastObsShocks k := by
  intro idx hidx; cases idx <;> simp at hidx ⊢ <;> omega

/-- Predicate asserting that `Y : Ω → α` is a measurable function of the primitive shocks
restricted to a finite index set `I : Finset RCMKFShockIdx`. -/
def FactorsThroughShocks {n m S M : Type u} {Ω α : Type*} [MeasurableSpace α]
    [MeasurableSpace S] [MeasurableSpace M]
    (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ)
    (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ)
    (I : Finset RCMKFShockIdx) (Y : Ω → α) : Prop :=
  ∃ f : (∀ i : I, RCMKFShockSpace n m S M i.1) → α,
    Measurable f ∧ Y = fun ω ↦ f (fun i : I ↦ rcmkfShockFamily x₀ σF vMode σH wMode i.1 ω)

@[simp, grind =] theorem factorsThroughShocks_iff {n m S M : Type u} {Ω α : Type*}
    [MeasurableSpace α] [MeasurableSpace S] [MeasurableSpace M]
    (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ)
    (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) (I : Finset RCMKFShockIdx) (Y : Ω → α) :
    FactorsThroughShocks x₀ σF vMode σH wMode I Y ↔
      ∃ f : (∀ i : I, RCMKFShockSpace n m S M i.1) → α,
        Measurable f ∧ Y = fun ω ↦ f (fun i : I ↦ rcmkfShockFamily x₀ σF vMode σH wMode i.1 ω) :=
  Iff.rfl

section FactorizationAPI

variable {n m S M : Type u} {Ω α β γ : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace S] [MeasurableSpace M]
  {x₀ : Ω → n → ℝ} {σF : ℕ → Ω → S} {vMode : ℕ → Ω → S → n → ℝ}
  {σH : ℕ → Ω → M} {wMode : ℕ → Ω → M → m → ℝ}

theorem factorsThroughShocks_const (I : Finset RCMKFShockIdx) (c : α) :
    FactorsThroughShocks x₀ σF vMode σH wMode I (fun _ ↦ c) := ⟨fun _ ↦ c, measurable_const, rfl⟩

theorem factorsThroughShocks_mono {I J : Finset RCMKFShockIdx} (hIJ : I ⊆ J) {Y : Ω → α}
    (hY : FactorsThroughShocks x₀ σF vMode σH wMode I Y) :
    FactorsThroughShocks x₀ σF vMode σH wMode J Y := by
  rcases hY with ⟨f, hf, rfl⟩
  exact ⟨fun z ↦ f (fun i : I ↦ z ⟨i.1, hIJ i.2⟩),
    hf.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (a := (⟨i.1, hIJ i.2⟩ : J))), rfl⟩

theorem factorsThroughShocks_shock {I : Finset RCMKFShockIdx} (idx : RCMKFShockIdx)
    (hidx : idx ∈ I) : FactorsThroughShocks x₀ σF vMode σH wMode I
      (rcmkfShockFamily x₀ σF vMode σH wMode idx) :=
  ⟨fun z ↦ z ⟨idx, hidx⟩, measurable_pi_apply (a := (⟨idx, hidx⟩ : I)), rfl⟩

theorem factorsThroughShocks_comp {I : Finset RCMKFShockIdx} {Y : Ω → α}
    (hY : FactorsThroughShocks x₀ σF vMode σH wMode I Y) {g : α → β} (hg : Measurable g) :
    FactorsThroughShocks x₀ σF vMode σH wMode I (fun ω ↦ g (Y ω)) := by
  rcases hY with ⟨f, hf, rfl⟩; exact ⟨g ∘ f, hg.comp hf, rfl⟩

theorem factorsThroughShocks_comp₂ {I₁ I₂ : Finset RCMKFShockIdx} {Y₁ : Ω → α} {Y₂ : Ω → β}
    (hY₁ : FactorsThroughShocks x₀ σF vMode σH wMode I₁ Y₁)
    (hY₂ : FactorsThroughShocks x₀ σF vMode σH wMode I₂ Y₂)
    {g : α → β → γ} (hg : Measurable (Function.uncurry g)) :
    FactorsThroughShocks x₀ σF vMode σH wMode (I₁ ∪ I₂) (fun ω ↦ g (Y₁ ω) (Y₂ ω)) := by
  rcases factorsThroughShocks_mono (Finset.subset_union_left (s₂ := I₂)) hY₁ with ⟨f₁, hf₁, h1⟩
  rcases factorsThroughShocks_mono (Finset.subset_union_right (s₁ := I₁)) hY₂ with ⟨f₂, hf₂, h2⟩
  refine ⟨fun z ↦ g (f₁ z) (f₂ z), hg.comp (hf₁.prodMk hf₂), ?_⟩; ext ω; rw [h1, h2]

theorem factorsThroughShocks_add {ι : Type*} {I : Finset RCMKFShockIdx} {Y₁ Y₂ : Ω → ι → ℝ}
    (hY₁ : FactorsThroughShocks x₀ σF vMode σH wMode I Y₁)
    (hY₂ : FactorsThroughShocks x₀ σF vMode σH wMode I Y₂) :
    FactorsThroughShocks x₀ σF vMode σH wMode I (fun ω ↦ Y₁ ω + Y₂ ω) := by
  have hadd : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
  simpa only [Finset.union_self] using factorsThroughShocks_comp₂ hY₁ hY₂ hadd

theorem factorsThroughShocks_sub {ι : Type*} {I : Finset RCMKFShockIdx} {Y₁ Y₂ : Ω → ι → ℝ}
    (hY₁ : FactorsThroughShocks x₀ σF vMode σH wMode I Y₁)
    (hY₂ : FactorsThroughShocks x₀ σF vMode σH wMode I Y₂) :
    FactorsThroughShocks x₀ σF vMode σH wMode I (fun ω ↦ Y₁ ω - Y₂ ω) := by
  have hsub : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 - p.2) := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp measurable_snd)
  simpa only [Finset.union_self] using factorsThroughShocks_comp₂ hY₁ hY₂ hsub

theorem factorsThroughShocks_mulVec {ι ι' : Type*} [Fintype ι] {I : Finset RCMKFShockIdx}
    (A : Matrix ι' ι ℝ) {Y : Ω → ι → ℝ}
    (hY : FactorsThroughShocks x₀ σF vMode σH wMode I Y) :
    FactorsThroughShocks x₀ σF vMode σH wMode I (fun ω ↦ A *ᵥ Y ω) :=
  factorsThroughShocks_comp hY (measurable_pi_iff.mpr fun _ ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))

theorem factorsThroughShocks_measurable [MeasurableSpace Ω] {I : Finset RCMKFShockIdx} {Y : Ω → α}
    (hMeas : ∀ idx, Measurable (rcmkfShockFamily x₀ σF vMode σH wMode idx))
    (hY : FactorsThroughShocks x₀ σF vMode σH wMode I Y) : Measurable Y := by
  rcases hY with ⟨f, hf, rfl⟩; exact hf.comp (measurable_pi_iff.mpr fun i ↦ hMeas i.1)

theorem indepFun_of_factorsThroughShocks_disjoint [MeasurableSpace Ω] {P : Measure Ω}
    (hIndep : iIndepFun (rcmkfShockFamily x₀ σF vMode σH wMode) P)
    (hMeas : ∀ idx, Measurable (rcmkfShockFamily x₀ σF vMode σH wMode idx))
    {I J : Finset RCMKFShockIdx} (hIJ : Disjoint I J) {Y₁ : Ω → α} {Y₂ : Ω → β}
    (hY₁ : FactorsThroughShocks x₀ σF vMode σH wMode I Y₁)
    (hY₂ : FactorsThroughShocks x₀ σF vMode σH wMode J Y₂) : IndepFun Y₁ Y₂ P := by
  rcases hY₁ with ⟨f₁, hf₁, rfl⟩; rcases hY₂ with ⟨f₂, hf₂, rfl⟩
  exact (hIndep.indepFun_finset I J hIJ hMeas).comp hf₁ hf₂

theorem factorsThroughShocks_init {x₀ : Ω → n → ℝ} {σF : ℕ → Ω → S}
    {vMode : ℕ → Ω → S → n → ℝ} {σH : ℕ → Ω → M} {wMode : ℕ → Ω → M → m → ℝ} :
    FactorsThroughShocks x₀ σF vMode σH wMode {.init} x₀ :=
  factorsThroughShocks_shock .init (Finset.mem_singleton_self (.init : RCMKFShockIdx))

end FactorizationAPI

section SystemFactorizationAndMemLp

private lemma measurable_modeEval {α β : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] : Measurable (fun p : α × (α → β → ℝ) ↦ p.2 p.1) := by
  classical
  cases nonempty_fintype α
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have heq : (fun p : α × (α → β → ℝ) ↦ p.2 p.1 i) =
      fun p ↦ ∑ a : α, if p.1 = a then p.2 a i else 0 := by
    ext p
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ p.1) h
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite (measurable_fst (MeasurableSet.of_discrete (s := {a})))
      ((measurable_pi_apply i).comp ((measurable_pi_apply a).comp measurable_snd)) measurable_const

private lemma measurable_modeMulVec {α β γ : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Fintype β] (A : α → Matrix γ β ℝ) :
    Measurable (fun p : α × (β → ℝ) ↦ A p.1 *ᵥ p.2) := by
  classical
  cases nonempty_fintype α
  refine measurable_pi_iff.mpr fun i' ↦ ?_
  have heq : (fun p : α × (β → ℝ) ↦ (A p.1 *ᵥ p.2) i') =
      fun p ↦ ∑ a : α, if p.1 = a then (A a *ᵥ p.2) i' else 0 := by
    ext p
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ p.1) h
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.ite
    (measurable_fst (MeasurableSet.of_discrete (s := {a}))) ?_ measurable_const
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)

private lemma memLp_modeSelect {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {g : Ω → α} (hg : Measurable g)
    {f : α → Ω → ℝ} (hf : ∀ a, MemLp (f a) 2 P) : MemLp (fun ω ↦ f (g ω) ω) 2 P := by
  classical
  cases nonempty_fintype α
  have heq : (fun ω ↦ f (g ω) ω) = fun ω ↦ ∑ a : α, {ω' | g ω' = a}.indicator (f a) ω := by
    ext ω
    rw [Finset.sum_eq_single (g ω)]
    · simp
    · intro b _ hb; simp [Set.indicator, hb.symm]
    · intro h; exact absurd (Finset.mem_univ (g ω)) h
  rw [heq]
  exact memLp_finsetSum Finset.univ fun a _ ↦
    (hf a).indicator (hg (MeasurableSet.of_discrete (s := {a}))).nullMeasurableSet

variable {n m S M : Type u}

theorem factorsThroughShocks_stateSeq [Fintype n] [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace M] {Ω : Type*} (Fk : ℕ → S → Matrix n n ℝ)
    (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M)
    (wMode : ℕ → Ω → M → m → ℝ) (k : ℕ) :
    FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks k)
      (rcmkfStateSeq Fk x₀ σF vMode k) := by
  induction k with
  | zero =>
    exact factorsThroughShocks_mono (Finset.singleton_subset_iff.mpr (by simp))
      factorsThroughShocks_init
  | succ k ih =>
    have hxk := factorsThroughShocks_mono (pastStateShocks_mono (Nat.le_succ k)) ih
    have hσF : FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1)) (σF k) :=
      factorsThroughShocks_shock (.modeF k) (by simp)
    have hv : FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1)) (vMode k) :=
      factorsThroughShocks_shock (.noiseF k) (by simp)
    have hFx : FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1))
        (fun ω ↦ Fk k (σF k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode k ω) := by
      simpa only [Finset.union_self] using factorsThroughShocks_comp₂ hσF hxk
        (g := fun s x ↦ Fk k s *ᵥ x) (measurable_modeMulVec (Fk k))
    have hvsel : FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1))
        (fun ω ↦ vMode k ω (σF k ω)) := by
      simpa only [Finset.union_self] using
        factorsThroughShocks_comp₂ hσF hv (g := fun s v ↦ v s) measurable_modeEval
    exact factorsThroughShocks_add hFx hvsel

theorem factorsThroughShocks_effProcessNoise [Fintype n] [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace M] {Ω : Type*} (Pf : ℕ → S → ℝ)
    (Fk : ℕ → S → Matrix n n ℝ) (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S)
    (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ) (k : ℕ) :
    FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1))
      (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) := by
  have hxk := factorsThroughShocks_mono (pastStateShocks_mono (Nat.le_succ k))
    (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode k)
  have hσF : FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1)) (σF k) :=
    factorsThroughShocks_shock (.modeF k) (by simp)
  have hv : FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1)) (vMode k) :=
    factorsThroughShocks_shock (.noiseF k) (by simp)
  have hvsel : FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1))
      (fun ω ↦ vMode k ω (σF k ω)) := by
    simpa only [Finset.union_self] using
      factorsThroughShocks_comp₂ hσF hv (g := fun s v ↦ v s) measurable_modeEval
  have htFx : FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1))
      (fun ω ↦ tildeStateMatrix (Pf k) (Fk k) (σF k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode k ω) := by
    simpa only [Finset.union_self] using factorsThroughShocks_comp₂ hσF hxk
      (g := fun s x ↦ tildeStateMatrix (Pf k) (Fk k) s *ᵥ x)
      (measurable_modeMulVec (tildeStateMatrix (Pf k) (Fk k)))
  change FactorsThroughShocks x₀ σF vMode σH wMode (pastStateShocks (k + 1))
    (fun ω ↦ vMode k ω (σF k ω) +
      tildeStateMatrix (Pf k) (Fk k) (σF k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode k ω)
  exact factorsThroughShocks_add hvsel htFx

theorem factorsThroughShocks_effMeasNoise [Fintype n] [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {Ω : Type*} (Fk : ℕ → S → Matrix n n ℝ) (Ph : ℕ → M → ℝ) (Hk : ℕ → M → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M)
    (wMode : ℕ → Ω → M → m → ℝ) (k : ℕ) :
    FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1))
      (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) := by
  have hxk1 := factorsThroughShocks_mono (pastStateShocks_subset_pastObsShocks (k + 1))
    (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode (k + 1))
  have hσH : FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1)) (σH k) :=
    factorsThroughShocks_shock (.modeH k) (by simp)
  have hw : FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1)) (wMode k) :=
    factorsThroughShocks_shock (.noiseH k) (by simp)
  have hwsel : FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1))
      (fun ω ↦ wMode k ω (σH k ω)) := by
    simpa only [Finset.union_self] using
      factorsThroughShocks_comp₂ hσH hw (g := fun r w ↦ w r) measurable_modeEval
  have htHx : FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1))
      (fun ω ↦ tildeMeasMatrix (Ph k) (Hk k) (σH k ω) *ᵥ
        rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω) := by
    simpa only [Finset.union_self] using factorsThroughShocks_comp₂ hσH hxk1
      (g := fun r x ↦ tildeMeasMatrix (Ph k) (Hk k) r *ᵥ x)
      (measurable_modeMulVec (tildeMeasMatrix (Ph k) (Hk k)))
  change FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1))
    (fun ω ↦ wMode k ω (σH k ω) +
      tildeMeasMatrix (Ph k) (Hk k) (σH k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω)
  exact factorsThroughShocks_add hwsel htHx

theorem factorsThroughShocks_measSeq [Fintype n] [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Finite M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {Ω : Type*} (Fk : ℕ → S → Matrix n n ℝ) (Hk : ℕ → M → Matrix m n ℝ) (x₀ : Ω → n → ℝ)
    (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ)
    (k : ℕ) : FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1))
      (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k) := by
  have hxk1 := factorsThroughShocks_mono (pastStateShocks_subset_pastObsShocks (k + 1))
    (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode (k + 1))
  have hσH : FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1)) (σH k) :=
    factorsThroughShocks_shock (.modeH k) (by simp)
  have hw : FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1)) (wMode k) :=
    factorsThroughShocks_shock (.noiseH k) (by simp)
  have hwsel : FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1))
      (fun ω ↦ wMode k ω (σH k ω)) := by
    simpa only [Finset.union_self] using
      factorsThroughShocks_comp₂ hσH hw (g := fun r w ↦ w r) measurable_modeEval
  have hHx : FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks (k + 1))
      (fun ω ↦ Hk k (σH k ω) *ᵥ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω) := by
    simpa only [Finset.union_self] using factorsThroughShocks_comp₂ hσH hxk1
      (g := fun r x ↦ Hk k r *ᵥ x) (measurable_modeMulVec (Hk k))
  exact factorsThroughShocks_add hHx hwsel

section SystemMemLp

variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [Fintype M] [DecidableEq M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Pf : ℕ → S → ℝ} {Fk : ℕ → S → Matrix n n ℝ} {Qk : ℕ → S → Matrix n n ℝ}
  {Ph : ℕ → M → ℝ} {Hk : ℕ → M → Matrix m n ℝ} {Rk : ℕ → M → Matrix m m ℝ}
  {μ₀ : n → ℝ} {P₀ : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {σF : ℕ → Ω → S}
  {vMode : ℕ → Ω → S → n → ℝ} {σH : ℕ → Ω → M} {wMode : ℕ → Ω → M → m → ℝ}

theorem IsRCMKFSystem.memLp_stateSeq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) (i : n) :
    MemLp (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω i) 2 P := by
  induction k generalizing i with
  | zero => exact h.memLpInit i
  | succ k ih =>
    have hσ : Measurable (σF k) := h.meas (.modeF k)
    have hFx := memLp_modeSelect hσ fun s ↦ memLp_mulVec (Fk k s) ih i
    have hv := memLp_modeSelect hσ fun s ↦ h.memLpV k s i
    exact hFx.add hv

theorem IsRCMKFSystem.memLp_effProcessNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) (i : n) :
    MemLp (fun ω ↦ rcmkfEffProcessNoise Pf Fk x₀ σF vMode k ω i) 2 P := by
  have hσ : Measurable (σF k) := h.meas (.modeF k)
  have hv := memLp_modeSelect hσ fun s ↦ h.memLpV k s i
  have htFx := memLp_modeSelect hσ fun s ↦
    memLp_mulVec (tildeStateMatrix (Pf k) (Fk k) s) (h.memLp_stateSeq k) i
  exact hv.add htFx

theorem IsRCMKFSystem.memLp_effMeasNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) (j : m) :
    MemLp (fun ω ↦ rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k ω j) 2 P := by
  have hσ : Measurable (σH k) := h.meas (.modeH k)
  have hw := memLp_modeSelect hσ fun r ↦ h.memLpW k r j
  have htHx := memLp_modeSelect hσ fun r ↦
    memLp_mulVec (tildeMeasMatrix (Ph k) (Hk k) r) (h.memLp_stateSeq (k + 1)) j
  exact hw.add htHx

theorem IsRCMKFSystem.memLp_measSeq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) (j : m) :
    MemLp (fun ω ↦ rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω j) 2 P := by
  have hσ : Measurable (σH k) := h.meas (.modeH k)
  have hHx := memLp_modeSelect hσ fun r ↦ memLp_mulVec (Hk k r) (h.memLp_stateSeq (k + 1)) j
  have hw := memLp_modeSelect hσ fun r ↦ h.memLpW k r j
  exact hHx.add hw

end SystemMemLp

end SystemFactorizationAndMemLp

end TrajectoriesAndFactorization

/-! ### Appendix B: Zero-mean, uncorrelatedness, and second-moment propagation -/

section AppendixB

section GenericModeHelpers

variable {n m S M : Type u} {Ω α β γ κ : Type*}
  [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace S] [MeasurableSpace M]
  {x₀ : Ω → n → ℝ} {σF : ℕ → Ω → S} {vMode : ℕ → Ω → S → n → ℝ}
  {σH : ℕ → Ω → M} {wMode : ℕ → Ω → M → m → ℝ}

private lemma integral_modeIndicator_eq_prob [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {σ : Ω → α} (hσ : Measurable σ) {p : α → ℝ}
    (hp : ∀ a, P.real {ω | σ ω = a} = p a) (a : α) :
    ∫ ω, (if σ ω = a then (1 : ℝ) else 0) ∂P = p a := by
  have hset : (fun ω ↦ if σ ω = a then (1 : ℝ) else 0) = {ω | σ ω = a}.indicator 1 := by
    ext ω; simp [Set.indicator]
  rw [hset, ← hp a]
  exact integral_indicator_one (hσ (MeasurableSet.of_discrete (s := {a})))

private lemma integral_modeMatrix_entry [IsProbabilityMeasure P] [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {σ : Ω → α} (hσ : Measurable σ) {p : α → ℝ}
    (hp : ∀ a, P.real {ω | σ ω = a} = p a) (A : α → Matrix β γ ℝ) (i : β) (c : γ) :
    ∫ ω, A (σ ω) i c ∂P = ∑ a : α, p a * A a i c := by
  classical
  have hpt : (fun ω ↦ A (σ ω) i c) =
      fun ω ↦ ∑ a : α, {ω' | σ ω' = a}.indicator (fun _ ↦ A a i c) ω := by
    ext ω
    rw [Finset.sum_eq_single (σ ω) (fun b _ hb ↦ by simp [Set.indicator, hb.symm]) (by simp)]; simp
  have hsum : ∫ ω, ∑ a : α, {ω' | σ ω' = a}.indicator (fun _ ↦ A a i c) ω ∂P =
      ∑ a : α, ∫ ω, {ω' | σ ω' = a}.indicator (fun _ ↦ A a i c) ω ∂P :=
    integral_finsetSum Finset.univ fun a _ ↦
      (integrable_const (A a i c)).indicator (hσ (MeasurableSet.of_discrete (s := {a})))
  rw [hpt, hsum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← hp a]
  exact (integral_indicator_const (A a i c)
    (hσ (MeasurableSet.of_discrete (s := {a})))).trans (smul_eq_mul _ _)

private lemma integrable_ind_mul [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {σ : Ω → α} (hσ : Measurable σ) {g : Ω → ℝ} (hg : Integrable g P) (a : α) :
    Integrable (fun ω ↦ (if σ ω = a then (1 : ℝ) else 0) * g ω) P := by
  have hsub : (fun ω ↦ (if σ ω = a then (1 : ℝ) else 0) * g ω) =
      {ω | σ ω = a}.indicator g := by ext ω; simp [Set.indicator]
  rw [hsub]; exact hg.indicator (hσ (MeasurableSet.of_discrete (s := {a})))

private lemma integral_noise_mul_ind_eq_zero [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (hIndep : iIndepFun (rcmkfShockFamily x₀ σF vMode σH wMode) P)
    (hMeas : ∀ idx, Measurable (rcmkfShockFamily x₀ σF vMode σH wMode idx))
    {Iσ Inoise IZ : Finset RCMKFShockIdx} (hσInoise : Disjoint Iσ Inoise)
    (hInoiseZ : Disjoint Inoise IZ) {σ : Ω → α}
    (hσF : FactorsThroughShocks x₀ σF vMode σH wMode Iσ σ) {fN Z : Ω → ℝ}
    (hfN : FactorsThroughShocks x₀ σF vMode σH wMode Inoise fN)
    (hZF : FactorsThroughShocks x₀ σF vMode σH wMode IZ Z) (hfN0 : ∫ ω, fN ω ∂P = 0)
    (hfNLp : MemLp fN 2 P) (hZLp : MemLp Z 2 P) (a : α) :
    ∫ ω, fN ω * ((if σ ω = a then (1 : ℝ) else 0) * Z ω) ∂P = 0 := by
  have hf1 : FactorsThroughShocks x₀ σF vMode σH wMode Iσ
      (fun ω ↦ if σ ω = a then (1 : ℝ) else 0) :=
    factorsThroughShocks_comp hσF (Measurable.ite (MeasurableSet.of_discrete (s := {a}))
      measurable_const measurable_const)
  have hfR := factorsThroughShocks_comp₂ hf1 hZF (g := (· * ·)) (measurable_fst.mul measurable_snd)
  have hind := indepFun_of_factorsThroughShocks_disjoint hIndep hMeas
    (Finset.disjoint_union_right.mpr ⟨hσInoise.symm, hInoiseZ⟩) hfN hfR
  have hmul := hind.integral_fun_mul_eq_mul_integral hfNLp.aestronglyMeasurable
    ((factorsThroughShocks_measurable hMeas hf1).aestronglyMeasurable.mul
      hZLp.aestronglyMeasurable)
  simpa only [hfN0, zero_mul] using hmul

private lemma vecCrossMoment_modeComposite_of_disjoint
    [IsProbabilityMeasure P] [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype γ]
    (hIndep : iIndepFun (rcmkfShockFamily x₀ σF vMode σH wMode) P)
    (hMeas : ∀ idx, Measurable (rcmkfShockFamily x₀ σF vMode σH wMode idx))
    {Iσ Inoise IX IY : Finset RCMKFShockIdx}
    (hσInoise : Disjoint Iσ Inoise) (hσX : Disjoint Iσ IX)
    (hY_Iσ : Disjoint IY Iσ) (hY_Inoise : Disjoint IY Inoise)
    {σ : Ω → α} (hσF : FactorsThroughShocks x₀ σF vMode σH wMode Iσ σ)
    {noise : Ω → α → β → ℝ} (hnoiseF : FactorsThroughShocks x₀ σF vMode σH wMode Inoise noise)
    {X : Ω → γ → ℝ} (hXF : FactorsThroughShocks x₀ σF vMode σH wMode IX X)
    {Y : Ω → κ → ℝ} (hYF : FactorsThroughShocks x₀ σF vMode σH wMode IY Y)
    (hnoiseLp : ∀ a i, MemLp (fun ω ↦ noise ω a i) 2 P)
    (hXLp : ∀ c, MemLp (fun ω ↦ X ω c) 2 P) (hYLp : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    {p : α → ℝ} (hp : ∀ a, P.real {ω | σ ω = a} = p a)
    (hnoiseMean : ∀ a, vecMean P (fun ω ↦ noise ω a) = 0)
    (A : α → Matrix β γ ℝ) (hA : ∑ a : α, p a • A a = 0) :
    vecCrossMoment P (fun ω ↦ noise ω (σ ω) + A (σ ω) *ᵥ X ω) Y = 0 := by
  classical
  have hσMeas : Measurable σ := factorsThroughShocks_measurable hMeas hσF
  ext i j
  simp only [vecCrossMoment_apply, Pi.add_apply, add_mul, Matrix.zero_apply]
  have h1Lp := memLp_modeSelect hσMeas fun a ↦ hnoiseLp a i
  have h2Lp := memLp_modeSelect hσMeas fun a ↦ memLp_mulVec (A a) hXLp i
  have hadd : ∫ ω, noise ω (σ ω) i * Y ω j + (A (σ ω) *ᵥ X ω) i * Y ω j ∂P =
      ∫ ω, noise ω (σ ω) i * Y ω j ∂P + ∫ ω, (A (σ ω) *ᵥ X ω) i * Y ω j ∂P :=
    integral_add (h1Lp.integrable_mul (hYLp j)) (h2Lp.integrable_mul (hYLp j))
  have hterm1 : ∫ ω, noise ω (σ ω) i * Y ω j ∂P = 0 := by
    have hpt : (fun ω ↦ noise ω (σ ω) i * Y ω j) =
        fun ω ↦ ∑ a : α, noise ω a i * ((if σ ω = a then (1 : ℝ) else 0) * Y ω j) := by
      ext ω
      rw [Finset.sum_eq_single (σ ω) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]; simp
    have hint : ∀ a : α,
        Integrable (fun ω ↦ noise ω a i * ((if σ ω = a then (1 : ℝ) else 0) * Y ω j)) P :=
      fun a ↦ (integrable_ind_mul hσMeas ((hnoiseLp a i).integrable_mul (hYLp j)) a).congr
        (.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
    have hsum := integral_finsetSum Finset.univ fun a _ ↦ hint a
    rw [hpt, hsum]
    refine Finset.sum_eq_zero fun a _ ↦ integral_noise_mul_ind_eq_zero hIndep hMeas hσInoise
      hY_Inoise.symm hσF (fN := fun ω ↦ noise ω a i) (Z := fun ω ↦ Y ω j)
      (factorsThroughShocks_comp hnoiseF (g := fun f ↦ f a i)
        ((measurable_pi_apply i).comp (measurable_pi_apply a)))
      (factorsThroughShocks_comp hYF (g := fun y ↦ y j) (measurable_pi_apply j))
      (by simpa [vecMean_apply] using congr_fun (hnoiseMean a) i) (hnoiseLp a i) (hYLp j) a
  have hterm2 : ∫ ω, (A (σ ω) *ᵥ X ω) i * Y ω j ∂P = 0 := by
    have hpt : (fun ω ↦ (A (σ ω) *ᵥ X ω) i * Y ω j) =
        fun ω ↦ ∑ c : γ, A (σ ω) i c * (X ω c * Y ω j) := by
      ext ω; simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    have hint : ∀ c : γ, Integrable (fun ω ↦ A (σ ω) i c * (X ω c * Y ω j)) P := fun c ↦ by
      have hptc : (fun ω ↦ A (σ ω) i c * (X ω c * Y ω j)) = fun ω ↦
          ∑ a : α, {ω' | σ ω' = a}.indicator (fun ω' ↦ A a i c * (X ω' c * Y ω' j)) ω := by
        ext ω
        rw [Finset.sum_eq_single (σ ω) (fun b _ hb ↦ by simp [Set.indicator, hb.symm]) (by simp)]
        simp
      rw [hptc]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        (((hXLp c).integrable_mul (hYLp j)).const_mul (A a i c)).indicator
          (hσMeas (MeasurableSet.of_discrete (s := {a})))
    have hsum := integral_finsetSum Finset.univ fun c _ ↦ hint c
    rw [hpt, hsum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hfA := factorsThroughShocks_comp hσF (g := fun a ↦ A a i c) Measurable.of_discrete
    have hfXY := factorsThroughShocks_comp₂ hXF hYF (g := fun x y ↦ x c * y j)
      (((measurable_pi_apply c).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd))
    have hind := indepFun_of_factorsThroughShocks_disjoint hIndep hMeas
      (Finset.disjoint_union_right.mpr ⟨hσX, hY_Iσ.symm⟩) hfA hfXY
    have hmul := hind.integral_fun_mul_eq_mul_integral
      (factorsThroughShocks_measurable hMeas hfA).aestronglyMeasurable
      ((hXLp c).aestronglyMeasurable.mul (hYLp j).aestronglyMeasurable)
    have hA0 : ∫ ω, A (σ ω) i c ∂P = 0 := by
      rw [integral_modeMatrix_entry hσMeas hp A i c]
      simpa [Finset.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        congr_fun (congr_fun hA i) c
    simpa only [hA0, zero_mul] using hmul
  rw [hadd, hterm1, hterm2, add_zero]

private lemma vecSecondMoment_modeComposite
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype γ]
    (hIndep : iIndepFun (rcmkfShockFamily x₀ σF vMode σH wMode) P)
    (hMeas : ∀ idx, Measurable (rcmkfShockFamily x₀ σF vMode σH wMode idx))
    {Iσ Inoise IX : Finset RCMKFShockIdx}
    (hσInoise : Disjoint Iσ Inoise) (hσX : Disjoint Iσ IX) (hInoiseX : Disjoint Inoise IX)
    {σ : Ω → α} (hσF : FactorsThroughShocks x₀ σF vMode σH wMode Iσ σ)
    {noise : Ω → α → β → ℝ} (hnoiseF : FactorsThroughShocks x₀ σF vMode σH wMode Inoise noise)
    {X : Ω → γ → ℝ} (hXF : FactorsThroughShocks x₀ σF vMode σH wMode IX X)
    (hnoiseLp : ∀ a i, MemLp (fun ω ↦ noise ω a i) 2 P)
    (hXLp : ∀ c, MemLp (fun ω ↦ X ω c) 2 P)
    {p : α → ℝ} (hp : ∀ a, P.real {ω | σ ω = a} = p a)
    (hnoiseMean : ∀ a, vecMean P (fun ω ↦ noise ω a) = 0)
    {covMode : α → Matrix β β ℝ} (hnoiseCov : ∀ a, vecCov P (fun ω ↦ noise ω a) = covMode a)
    (A : α → Matrix β γ ℝ) :
    vecSecondMoment P (fun ω ↦ noise ω (σ ω) + A (σ ω) *ᵥ X ω) =
      ∑ a : α, p a • (covMode a + A a * vecSecondMoment P X * (A a)ᵀ) := by
  classical
  have hσMeas : Measurable σ := factorsThroughShocks_measurable hMeas hσF
  have hnoise2 : ∀ a, vecSecondMoment P (fun ω ↦ noise ω a) = covMode a := fun a ↦ by
    rw [vecSecondMoment_eq_vecCov_of_vecMean_eq_zero (hnoiseMean a), hnoiseCov a]
  ext i j; rw [vecSecondMoment_apply]; simp only [Pi.add_apply]
  have hpt : (fun ω ↦ (noise ω (σ ω) i + (A (σ ω) *ᵥ X ω) i) *
        (noise ω (σ ω) j + (A (σ ω) *ᵥ X ω) j)) = fun ω ↦ ∑ a : α,
      (if σ ω = a then (1 : ℝ) else 0) * (noise ω a i * noise ω a j +
        noise ω a i * (A a *ᵥ X ω) j + (A a *ᵥ X ω) i * noise ω a j +
        (A a *ᵥ X ω) i * (A a *ᵥ X ω) j) := by
    ext ω
    rw [Finset.sum_eq_single (σ ω)]
    · simp only [↓reduceIte, one_mul]; ring
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAXLp : ∀ a i', MemLp (fun ω ↦ (A a *ᵥ X ω) i') 2 P :=
    fun a i' ↦ memLp_mulVec (A a) hXLp i'
  have hint : ∀ a : α, Integrable (fun ω ↦ (if σ ω = a then (1 : ℝ) else 0) *
      (noise ω a i * noise ω a j + noise ω a i * (A a *ᵥ X ω) j +
        (A a *ᵥ X ω) i * noise ω a j + (A a *ᵥ X ω) i * (A a *ᵥ X ω) j)) P := fun a ↦
    integrable_ind_mul hσMeas ((((hnoiseLp a i).integrable_mul (hnoiseLp a j)).add
      ((hnoiseLp a i).integrable_mul (hAXLp a j))).add
      ((hAXLp a i).integrable_mul (hnoiseLp a j)) |>.add
      ((hAXLp a i).integrable_mul (hAXLp a j))) a
  have hsum := integral_finsetSum Finset.univ fun a _ ↦ hint a
  rw [hpt, hsum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let f1 : Ω → ℝ := fun ω ↦ (if σ ω = a then (1 : ℝ) else 0) * (noise ω a i * noise ω a j)
  let f2 : Ω → ℝ := fun ω ↦ noise ω a i * ((if σ ω = a then (1 : ℝ) else 0) * (A a *ᵥ X ω) j)
  let f3 : Ω → ℝ := fun ω ↦ noise ω a j * ((if σ ω = a then (1 : ℝ) else 0) * (A a *ᵥ X ω) i)
  let f4 : Ω → ℝ := fun ω ↦ (if σ ω = a then (1 : ℝ) else 0) * ((A a *ᵥ X ω) i * (A a *ᵥ X ω) j)
  have hsplit : (fun ω ↦ (if σ ω = a then (1 : ℝ) else 0) *
      (noise ω a i * noise ω a j + noise ω a i * (A a *ᵥ X ω) j +
        (A a *ᵥ X ω) i * noise ω a j + (A a *ᵥ X ω) i * (A a *ᵥ X ω) j)) =
      fun ω ↦ (f1 ω + f2 ω) + (f3 ω + f4 ω) := by ext ω; dsimp only [f1, f2, f3, f4]; ring
  have h1 : Integrable f1 P :=
    integrable_ind_mul hσMeas ((hnoiseLp a i).integrable_mul (hnoiseLp a j)) a
  have h2 : Integrable f2 P :=
    (integrable_ind_mul hσMeas ((hnoiseLp a i).integrable_mul (hAXLp a j)) a).congr
      (.of_forall fun ω ↦ by dsimp only [f2, Pi.mul_apply]; ring)
  have h3 : Integrable f3 P :=
    (integrable_ind_mul hσMeas ((hnoiseLp a j).integrable_mul (hAXLp a i)) a).congr
      (.of_forall fun ω ↦ by dsimp only [f3, Pi.mul_apply]; ring)
  have h4 : Integrable f4 P :=
    integrable_ind_mul hσMeas ((hAXLp a i).integrable_mul (hAXLp a j)) a
  have h12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := h1.add h2
  have h34 : Integrable (fun ω ↦ f3 ω + f4 ω) P := h3.add h4
  rw [hsplit, integral_add h12 h34, integral_add h1 h2, integral_add h3 h4]
  dsimp only [f1, f2, f3, f4]
  have hf1 : FactorsThroughShocks x₀ σF vMode σH wMode Iσ
      (fun ω ↦ if σ ω = a then (1 : ℝ) else 0) :=
    factorsThroughShocks_comp hσF (Measurable.ite (MeasurableSet.of_discrete (s := {a}))
      measurable_const measurable_const)
  have hfN : ∀ i', FactorsThroughShocks x₀ σF vMode σH wMode Inoise (fun ω ↦ noise ω a i') :=
    fun i' ↦ factorsThroughShocks_comp hnoiseF
      ((measurable_pi_apply i').comp (measurable_pi_apply a))
  have hfAX : ∀ i', FactorsThroughShocks x₀ σF vMode σH wMode IX (fun ω ↦ (A a *ᵥ X ω) i') :=
    fun i' ↦ factorsThroughShocks_comp (factorsThroughShocks_mulVec (A a) hXF)
      (measurable_pi_apply i')
  have hI1 : ∫ ω, (if σ ω = a then (1 : ℝ) else 0) * (noise ω a i * noise ω a j) ∂P =
      p a * covMode a i j := by
    have hfNN := factorsThroughShocks_comp₂ (hfN i) (hfN j) (g := (· * ·))
      (measurable_fst.mul measurable_snd)
    have hdisj : Disjoint Iσ (Inoise ∪ Inoise) := by simpa only [Finset.union_self] using hσInoise
    have hmul := (indepFun_of_factorsThroughShocks_disjoint hIndep hMeas hdisj hf1
      hfNN).integral_fun_mul_eq_mul_integral
      (factorsThroughShocks_measurable hMeas hf1).aestronglyMeasurable
      ((hnoiseLp a i).aestronglyMeasurable.mul (hnoiseLp a j).aestronglyMeasurable)
    rw [hmul, integral_modeIndicator_eq_prob hσMeas hp a]
    congr 1; simpa only [vecSecondMoment_apply] using congr_fun (congr_fun (hnoise2 a) i) j
  have hI2 := integral_noise_mul_ind_eq_zero hIndep hMeas hσInoise hInoiseX hσF (hfN i) (hfAX j)
    (by simpa [vecMean_apply] using congr_fun (hnoiseMean a) i) (hnoiseLp a i) (hAXLp a j) a
  have hI3 := integral_noise_mul_ind_eq_zero hIndep hMeas hσInoise hInoiseX hσF (hfN j) (hfAX i)
    (by simpa [vecMean_apply] using congr_fun (hnoiseMean a) j) (hnoiseLp a j) (hAXLp a i) a
  have hI4 : ∫ ω, (if σ ω = a then (1 : ℝ) else 0) * ((A a *ᵥ X ω) i * (A a *ᵥ X ω) j) ∂P =
      p a * (A a * vecSecondMoment P X * (A a)ᵀ) i j := by
    have hfR := factorsThroughShocks_comp₂ (hfAX i) (hfAX j) (g := (· * ·))
      (measurable_fst.mul measurable_snd)
    have hdisj : Disjoint Iσ (IX ∪ IX) := by simpa only [Finset.union_self] using hσX
    have hmul := (indepFun_of_factorsThroughShocks_disjoint hIndep hMeas hdisj hf1
      hfR).integral_fun_mul_eq_mul_integral
      (factorsThroughShocks_measurable hMeas hf1).aestronglyMeasurable
      ((hAXLp a i).aestronglyMeasurable.mul (hAXLp a j).aestronglyMeasurable)
    rw [hmul, integral_modeIndicator_eq_prob hσMeas hp a]
    congr 1
    simpa only [vecSecondMoment_apply] using
      congr_fun (congr_fun (vecSecondMoment_mulVec (A a) hXLp) i) j
  rw [hI1, hI2, hI3, hI4]; ring

end GenericModeHelpers

section AppendixBTheorems

variable {n m S M : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [Fintype M] [DecidableEq M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Pf : ℕ → S → ℝ} {Fk : ℕ → S → Matrix n n ℝ} {Qk : ℕ → S → Matrix n n ℝ}
  {Ph : ℕ → M → ℝ} {Hk : ℕ → M → Matrix m n ℝ} {Rk : ℕ → M → Matrix m m ℝ}
  {μ₀ : n → ℝ} {P₀ : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {σF : ℕ → Ω → S}
  {vMode : ℕ → Ω → S → n → ℝ} {σH : ℕ → Ω → M} {wMode : ℕ → Ω → M → m → ℝ}

/-- Appendix B: for any `L²` random vector `Y` factoring through `I` disjoint from
`{modeF k, noiseF k}`, `E[\tilde{v}_k Y'] = 0` and `E[Y \tilde{v}_k'] = 0`. -/
theorem IsRCMKFSystem.vecCrossMoment_effProcessNoise_of_disjoint
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    {κ : Type*} {I : Finset RCMKFShockIdx} (k : ℕ) {Y : Ω → κ → ℝ}
    (hI : Disjoint I {.modeF k, .noiseF k})
    (hYF : FactorsThroughShocks x₀ σF vMode σH wMode I Y)
    (hYLp : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossMoment P (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) Y = 0 ∧
      vecCrossMoment P Y (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) = 0 := by
  have hL : vecCrossMoment P (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) Y = 0 := by
    have hσF : FactorsThroughShocks x₀ σF vMode σH wMode {.modeF k} (σF k) :=
      factorsThroughShocks_shock (.modeF k) (by simp)
    have hv : FactorsThroughShocks x₀ σF vMode σH wMode {.noiseF k} (vMode k) :=
      factorsThroughShocks_shock (.noiseF k) (by simp)
    have hbase := vecCrossMoment_modeComposite_of_disjoint (α := S) h.indep h.meas
      (by simp : Disjoint ({.modeF k} : Finset RCMKFShockIdx) {.noiseF k})
      (by simp : Disjoint ({.modeF k} : Finset RCMKFShockIdx) (pastStateShocks k))
      (Finset.disjoint_of_subset_right (by simp) hI)
      (Finset.disjoint_of_subset_right (by simp) hI)
      hσF hv (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode k) hYF
      (h.memLpV k) (h.memLp_stateSeq k) hYLp (h.probF k) (h.meanV k)
      (tildeStateMatrix (Pf k) (Fk k))
      (sum_smul_tildeStateMatrix_eq_zero (Pf k) (Fk k) (h.sum_Pf_eq_one k))
    simpa only [rcmkfEffProcessNoise_def, effectiveProcessNoise_def] using hbase
  refine ⟨hL, ?_⟩
  rw [← vecCrossMoment_transpose, hL, Matrix.transpose_zero]

/-- Appendix B: for any `L²` random vector `Y` factoring through `I` disjoint from
`{modeH k, noiseH k}`, `E[\tilde{w}_{k+1} Y'] = 0` and `E[Y \tilde{w}_{k+1}'] = 0`. -/
theorem IsRCMKFSystem.vecCrossMoment_effMeasNoise_of_disjoint
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    {κ : Type*} {I : Finset RCMKFShockIdx} (k : ℕ) {Y : Ω → κ → ℝ}
    (hI : Disjoint I {.modeH k, .noiseH k})
    (hYF : FactorsThroughShocks x₀ σF vMode σH wMode I Y)
    (hYLp : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossMoment P (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) Y = 0 ∧
      vecCrossMoment P Y (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) = 0 := by
  have hL : vecCrossMoment P (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) Y = 0 := by
    have hσH : FactorsThroughShocks x₀ σF vMode σH wMode {.modeH k} (σH k) :=
      factorsThroughShocks_shock (.modeH k) (by simp)
    have hw : FactorsThroughShocks x₀ σF vMode σH wMode {.noiseH k} (wMode k) :=
      factorsThroughShocks_shock (.noiseH k) (by simp)
    have hbase := vecCrossMoment_modeComposite_of_disjoint (α := M) h.indep h.meas
      (by simp : Disjoint ({.modeH k} : Finset RCMKFShockIdx) {.noiseH k})
      (by simp : Disjoint ({.modeH k} : Finset RCMKFShockIdx) (pastStateShocks (k + 1)))
      (Finset.disjoint_of_subset_right (by simp) hI)
      (Finset.disjoint_of_subset_right (by simp) hI)
      hσH hw (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode (k + 1)) hYF
      (h.memLpW k) (h.memLp_stateSeq (k + 1)) hYLp (h.probH k) (h.meanW k)
      (tildeMeasMatrix (Ph k) (Hk k))
      (sum_smul_tildeMeasMatrix_eq_zero (Ph k) (Hk k) (h.sum_Ph_eq_one k))
    simpa only [rcmkfEffMeasNoise_def, effectiveMeasNoise_def] using hbase
  refine ⟨hL, ?_⟩
  rw [← vecCrossMoment_transpose, hL, Matrix.transpose_zero]

theorem IsRCMKFSystem.vecMean_effProcessNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecMean P (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) = 0 := by
  have hcross := (h.vecCrossMoment_effProcessNoise_of_disjoint k (I := ∅)
    (Y := fun _ (_ : Unit) ↦ (1 : ℝ)) (by simp) (factorsThroughShocks_const ∅ _)
    (fun _ ↦ memLp_const _)).1
  ext i; simpa [vecCrossMoment_apply] using congr_fun (congr_fun hcross i) ()

theorem IsRCMKFSystem.vecMean_effMeasNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecMean P (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) = 0 := by
  have hcross := (h.vecCrossMoment_effMeasNoise_of_disjoint k (I := ∅)
    (Y := fun _ (_ : Unit) ↦ (1 : ℝ)) (by simp) (factorsThroughShocks_const ∅ _)
    (fun _ ↦ memLp_const _)).1
  ext j; simpa [vecCrossMoment_apply] using congr_fun (congr_fun hcross j) ()

theorem IsRCMKFSystem.vecCrossMoment_init_effProcessNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecCrossMoment P x₀ (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) = 0 :=
  (h.vecCrossMoment_effProcessNoise_of_disjoint k (by simp) factorsThroughShocks_init
    h.memLpInit).2

theorem IsRCMKFSystem.vecCrossMoment_init_effMeasNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecCrossMoment P x₀ (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) = 0 :=
  (h.vecCrossMoment_effMeasNoise_of_disjoint k (by simp) factorsThroughShocks_init
    h.memLpInit).2

theorem IsRCMKFSystem.vecCrossMoment_effProcessNoise_ne
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) {k l : ℕ} (hkl : k ≠ l) :
    vecCrossMoment P (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k)
      (rcmkfEffProcessNoise Pf Fk x₀ σF vMode l) = 0 := by
  rcases Nat.lt_or_gt_of_ne hkl with hlt | hgt
  · have hdisj : Disjoint (pastStateShocks (k + 1)) {.modeF l, .noiseF l} := by
      rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;> omega
    exact (h.vecCrossMoment_effProcessNoise_of_disjoint l hdisj
      (factorsThroughShocks_effProcessNoise Pf Fk x₀ σF vMode σH wMode k)
      (h.memLp_effProcessNoise k)).2
  · have hdisj : Disjoint (pastStateShocks (l + 1)) {.modeF k, .noiseF k} := by
      rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;> omega
    exact (h.vecCrossMoment_effProcessNoise_of_disjoint k hdisj
      (factorsThroughShocks_effProcessNoise Pf Fk x₀ σF vMode σH wMode l)
      (h.memLp_effProcessNoise l)).1

theorem IsRCMKFSystem.vecCrossMoment_effMeasNoise_ne
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) {k l : ℕ} (hkl : k ≠ l) :
    vecCrossMoment P (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k)
      (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode l) = 0 := by
  rcases Nat.lt_or_gt_of_ne hkl with hlt | hgt
  · have hdisj : Disjoint (pastObsShocks (k + 1)) {.modeH l, .noiseH l} := by
      rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;> omega
    exact (h.vecCrossMoment_effMeasNoise_of_disjoint l hdisj
      (factorsThroughShocks_effMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k)
      (h.memLp_effMeasNoise k)).2
  · have hdisj : Disjoint (pastObsShocks (l + 1)) {.modeH k, .noiseH k} := by
      rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;> omega
    exact (h.vecCrossMoment_effMeasNoise_of_disjoint k hdisj
      (factorsThroughShocks_effMeasNoise Fk Ph Hk x₀ σF vMode σH wMode l)
      (h.memLp_effMeasNoise l)).1

theorem IsRCMKFSystem.vecCrossMoment_effProcessNoise_effMeasNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k l : ℕ) :
    vecCrossMoment P (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k)
      (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode l) = 0 := by
  have hdisj : Disjoint (pastStateShocks (k + 1)) {.modeH l, .noiseH l} := by
    rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2
  exact (h.vecCrossMoment_effMeasNoise_of_disjoint l hdisj
    (factorsThroughShocks_effProcessNoise Pf Fk x₀ σF vMode σH wMode k)
    (h.memLp_effProcessNoise k)).2

theorem IsRCMKFSystem.vecCrossMoment_stateSeq_effProcessNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecCrossMoment P (rcmkfStateSeq Fk x₀ σF vMode k)
      (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) = 0 := by
  have hdisj : Disjoint (pastStateShocks k) {.modeF k, .noiseF k} := by
    rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;> omega
  exact (h.vecCrossMoment_effProcessNoise_of_disjoint k hdisj
    (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode k) (h.memLp_stateSeq k)).2

theorem IsRCMKFSystem.vecCrossMoment_stateSeq_effMeasNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecCrossMoment P (rcmkfStateSeq Fk x₀ σF vMode (k + 1))
      (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) = 0 := by
  have hdisj : Disjoint (pastStateShocks (k + 1)) {.modeH k, .noiseH k} := by
    rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2
  exact (h.vecCrossMoment_effMeasNoise_of_disjoint k hdisj
    (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode (k + 1))
    (h.memLp_stateSeq (k + 1))).2

theorem IsRCMKFSystem.vecCrossMoment_effProcessNoise_measSeq_of_lt
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) {j k : ℕ} (hjk : j < k) :
    vecCrossMoment P (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k)
      (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode j) = 0 := by
  have hdisj : Disjoint (pastObsShocks (j + 1)) {.modeF k, .noiseF k} := by
    rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;> omega
  exact (h.vecCrossMoment_effProcessNoise_of_disjoint k hdisj
    (factorsThroughShocks_measSeq Fk Hk x₀ σF vMode σH wMode j) (h.memLp_measSeq j)).1

theorem IsRCMKFSystem.vecCrossMoment_effMeasNoise_measSeq_of_lt
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) {j k : ℕ} (hjk : j < k) :
    vecCrossMoment P (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k)
      (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode j) = 0 := by
  have hdisj : Disjoint (pastObsShocks (j + 1)) {.modeH k, .noiseH k} := by
    rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;> omega
  exact (h.vecCrossMoment_effMeasNoise_of_disjoint k hdisj
    (factorsThroughShocks_measSeq Fk Hk x₀ σF vMode σH wMode j) (h.memLp_measSeq j)).1

theorem IsRCMKFSystem.vecSecondMoment_effProcessNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecSecondMoment P (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) =
      effectiveProcessCov (Pf k) (Fk k) (Qk k)
        (vecSecondMoment P (rcmkfStateSeq Fk x₀ σF vMode k)) := by
  have hσF : FactorsThroughShocks x₀ σF vMode σH wMode {.modeF k} (σF k) :=
    factorsThroughShocks_shock (.modeF k) (by simp)
  have hv : FactorsThroughShocks x₀ σF vMode σH wMode {.noiseF k} (vMode k) :=
    factorsThroughShocks_shock (.noiseF k) (by simp)
  have hbase := vecSecondMoment_modeComposite (α := S) h.indep h.meas
    (by simp : Disjoint ({.modeF k} : Finset RCMKFShockIdx) {.noiseF k})
    (by simp : Disjoint ({.modeF k} : Finset RCMKFShockIdx) (pastStateShocks k))
    (by simp : Disjoint ({.noiseF k} : Finset RCMKFShockIdx) (pastStateShocks k))
    hσF hv (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode k)
    (h.memLpV k) (h.memLp_stateSeq k) (h.probF k) (h.meanV k) (h.covV k)
    (tildeStateMatrix (Pf k) (Fk k))
  simpa only [rcmkfEffProcessNoise_def, effectiveProcessNoise_def, effectiveProcessCov_def] using
    hbase

theorem IsRCMKFSystem.vecSecondMoment_effMeasNoise
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecSecondMoment P (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) =
      effectiveMeasCov (Ph k) (Hk k) (Rk k)
        (vecSecondMoment P (rcmkfStateSeq Fk x₀ σF vMode (k + 1))) := by
  have hσH : FactorsThroughShocks x₀ σF vMode σH wMode {.modeH k} (σH k) :=
    factorsThroughShocks_shock (.modeH k) (by simp)
  have hw : FactorsThroughShocks x₀ σF vMode σH wMode {.noiseH k} (wMode k) :=
    factorsThroughShocks_shock (.noiseH k) (by simp)
  have hbase := vecSecondMoment_modeComposite (α := M) h.indep h.meas
    (by simp : Disjoint ({.modeH k} : Finset RCMKFShockIdx) {.noiseH k})
    (by simp : Disjoint ({.modeH k} : Finset RCMKFShockIdx) (pastStateShocks (k + 1)))
    (by simp : Disjoint ({.noiseH k} : Finset RCMKFShockIdx) (pastStateShocks (k + 1)))
    hσH hw (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode (k + 1))
    (h.memLpW k) (h.memLp_stateSeq (k + 1)) (h.probH k) (h.meanW k) (h.covW k)
    (tildeMeasMatrix (Ph k) (Hk k))
  simpa only [rcmkfEffMeasNoise_def, effectiveMeasNoise_def, effectiveMeasCov_def] using hbase

theorem IsRCMKFSystem.vecSecondMoment_stateSeq_zero
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) :
    vecSecondMoment P (rcmkfStateSeq Fk x₀ σF vMode 0) = initialStateSecondMoment μ₀ P₀ := by
  rw [rcmkfStateSeq_zero, vecSecondMoment_eq_vecCov_add_vecMulVec_vecMean h.memLpInit,
    h.covInit, h.meanInit, initialStateSecondMoment_def, add_comm]

theorem IsRCMKFSystem.vecSecondMoment_stateSeq_succ
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecSecondMoment P (rcmkfStateSeq Fk x₀ σF vMode (k + 1)) =
      nextStateSecondMoment (Pf k) (Fk k) (Qk k)
        (vecSecondMoment P (rcmkfStateSeq Fk x₀ σF vMode k)) := by
  set Fbar := meanStateMatrix (Pf k) (Fk k)
  set xk := rcmkfStateSeq Fk x₀ σF vMode k
  set vk := rcmkfEffProcessNoise Pf Fk x₀ σF vMode k
  have hdecomp : rcmkfStateSeq Fk x₀ σF vMode (k + 1) = fun ω ↦ Fbar *ᵥ xk ω + vk ω :=
    funext (rcmkfStateSeq_succ_eq_mean_add_eff Pf Fk x₀ σF vMode k)
  have hxkLp := h.memLp_stateSeq k
  have hFxLp : ∀ i, MemLp (fun ω ↦ (Fbar *ᵥ xk ω) i) 2 P := fun i ↦ memLp_mulVec Fbar hxkLp i
  have hvkLp := h.memLp_effProcessNoise k
  have hcross1 : vecCrossMoment P xk vk = 0 := h.vecCrossMoment_stateSeq_effProcessNoise k
  have hcross2 : vecCrossMoment P vk xk = 0 := by
    rw [← vecCrossMoment_transpose, hcross1, Matrix.transpose_zero]
  have h12 : vecCrossMoment P (fun ω ↦ Fbar *ᵥ xk ω) vk = 0 := by
    rw [vecCrossMoment_mulVec_left Fbar hxkLp hvkLp, hcross1, Matrix.mul_zero]
  have h21 : vecCrossMoment P vk (fun ω ↦ Fbar *ᵥ xk ω) = 0 := by
    rw [vecCrossMoment_mulVec_right Fbar hvkLp hxkLp, hcross2, Matrix.zero_mul]
  have hsum : vecSecondMoment P (fun ω ↦ Fbar *ᵥ xk ω + vk ω) =
      vecSecondMoment P (fun ω ↦ Fbar *ᵥ xk ω) + vecSecondMoment P vk := by
    rw [vecSecondMoment_eq_vecCrossMoment, vecCrossMoment_add_left hFxLp hvkLp
        (Y := fun ω ↦ Fbar *ᵥ xk ω + vk ω) (fun i ↦ (hFxLp i).add (hvkLp i)),
      vecCrossMoment_add_right hFxLp hFxLp hvkLp, vecCrossMoment_add_right hvkLp hFxLp hvkLp,
      h12, h21, add_zero, zero_add, ← vecSecondMoment_eq_vecCrossMoment,
      ← vecSecondMoment_eq_vecCrossMoment]
  rw [hdecomp, hsum, vecSecondMoment_mulVec Fbar hxkLp,
    h.vecSecondMoment_effProcessNoise k, nextStateSecondMoment_def]

end AppendixBTheorems

end AppendixB

/-! ### Concrete non-degenerate probability-space witness -/

section NondegenerateWitness

open scoped NNReal

private def rademacher4Pts : Fin 4 → Fin 2 → ℝ
  | 0 => ![1, 1] | 1 => ![1, -1] | 2 => ![-1, 1] | 3 => ![-1, -1]

private noncomputable def uniformFin4 : Measure (Fin 4) :=
  (1 / 4 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private lemma isProbabilityMeasure_uniformFin4 : IsProbabilityMeasure uniformFin4 := ⟨by
  simp only [uniformFin4, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩

private lemma integral_uniformFin4 (g : Fin 4 → ℝ) :
    ∫ c, g c ∂uniformFin4 = (1 / 4 : ℝ) * (g 0 + g 1 + g 2 + g 3) := by
  simp only [uniformFin4, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure .of_finite .of_finite, integral_add_measure .of_finite .of_finite,
    integral_add_measure .of_finite .of_finite,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

private noncomputable def twoModeProb (p0 p1 : ℝ≥0) : Measure (Fin 2) :=
  (p0 : ENNReal) • Measure.dirac 0 + (p1 : ENNReal) • Measure.dirac 1

private lemma isProbabilityMeasure_twoModeProb {p0 p1 : ℝ≥0} (hsum : p0 + p1 = 1) :
    IsProbabilityMeasure (twoModeProb p0 p1) := ⟨by
  simp only [twoModeProb, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.coe_add, hsum,
    ENNReal.coe_one]⟩

private lemma twoModeProb_real_singleton {p0 p1 : ℝ≥0} (s : Fin 2) :
    (twoModeProb p0 p1).real {s} = if s = 0 then (p0 : ℝ) else (p1 : ℝ) := by
  fin_cases s <;> simp [twoModeProb, Measure.real_def]

private lemma memLp_eval_map_uniformFin4 {α : Type*} [MeasurableSpace α]
    (φ : Fin 4 → α) (hφ : Measurable φ) (f : α → ℝ) (hf : Measurable f) :
    MemLp f 2 (uniformFin4.map φ) := by
  have := isProbabilityMeasure_uniformFin4
  exact (memLp_map_measure_iff hf.aestronglyMeasurable hφ.aemeasurable).mpr
    ((memLp_two_iff_integrable_sq (hf.comp hφ).aestronglyMeasurable).mpr .of_finite)

/-- Concrete non-degenerate probability-space witness for `IsRCMKFSystem` constructed via
`Measure.infinitePi` and `ProbabilityTheory.iIndepFun_infinitePi`. -/
theorem exists_nondegenerate_rcmkfSystem :
    ∃ (Pf : ℕ → Fin 2 → ℝ) (Fk Qk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Ph : ℕ → Fin 2 → ℝ) (Hk Rk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (μ₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 2 → ℝ) (σF : ℕ → Ω → Fin 2) (vMode : ℕ → Ω → Fin 2 → Fin 2 → ℝ)
      (σH : ℕ → Ω → Fin 2) (wMode : ℕ → Ω → Fin 2 → Fin 2 → ℝ),
      IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode ∧
      Fk 0 0 ≠ Fk 0 1 ∧ Hk 0 0 ≠ Hk 0 1 ∧ μ₀ ≠ 0 ∧
      P₀.PosDef ∧ (Qk 0 0).PosDef ∧ (Rk 0 0).PosDef ∧ 0 < Pf 0 0 ∧ 0 < Pf 0 1 := by
  let μ₀ : Fin 2 → ℝ := ![1, 2]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Pf : ℕ → Fin 2 → ℝ := fun _ s ↦ if s = 0 then 4 / 5 else 1 / 5
  let Ph : ℕ → Fin 2 → ℝ := fun _ r ↦ if r = 0 then 3 / 4 else 1 / 4
  let Fk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ s ↦ if s = 0 then 1 else (2 : ℝ) • 1
  let Hk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ r ↦ if r = 0 then 1 else (3 : ℝ) • 1
  let Qk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ s ↦ if s = 0 then 1 else (4 : ℝ) • 1
  let Rk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ r ↦ if r = 0 then 1 else (9 : ℝ) • 1
  let φInit : Fin 4 → Fin 2 → ℝ := fun c ↦ μ₀ + rademacher4Pts c
  let φV : Fin 4 → Fin 2 → Fin 2 → ℝ := fun c s ↦ (if s = 0 then (1 : ℝ) else 2) • rademacher4Pts c
  let φW : Fin 4 → Fin 2 → Fin 2 → ℝ := fun c r ↦ (if r = 0 then (1 : ℝ) else 3) • rademacher4Pts c
  let ν : (idx : RCMKFShockIdx) → Measure (RCMKFShockSpace (Fin 2) (Fin 2) (Fin 2) (Fin 2) idx)
    | .init => uniformFin4.map φInit
    | .modeF _ => twoModeProb (4 / 5 : ℝ≥0) (1 / 5 : ℝ≥0)
    | .noiseF _ => uniformFin4.map φV
    | .modeH _ => twoModeProb (3 / 4 : ℝ≥0) (1 / 4 : ℝ≥0)
    | .noiseH _ => uniformFin4.map φW
  have hU4 : IsProbabilityMeasure uniformFin4 := isProbabilityMeasure_uniformFin4
  have hProbν : ∀ idx, IsProbabilityMeasure (ν idx) := fun idx ↦ by
    cases idx <;>
      first | exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
                hU4
            | exact isProbabilityMeasure_twoModeProb (by norm_num)
  let Ω := ∀ idx : RCMKFShockIdx, RCMKFShockSpace (Fin 2) (Fin 2) (Fin 2) (Fin 2) idx
  let P : Measure Ω := Measure.infinitePi ν
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ ω .init
  let σF : ℕ → Ω → Fin 2 := fun k ω ↦ ω (.modeF k)
  let vMode : ℕ → Ω → Fin 2 → Fin 2 → ℝ := fun k ω ↦ ω (.noiseF k)
  let σH : ℕ → Ω → Fin 2 := fun k ω ↦ ω (.modeH k)
  let wMode : ℕ → Ω → Fin 2 → Fin 2 → ℝ := fun k ω ↦ ω (.noiseH k)
  have hfam : rcmkfShockFamily x₀ σF vMode σH wMode = fun idx (ω : Ω) ↦ ω idx := by
    ext idx ω; cases idx <;> rfl
  have hIndep : iIndepFun (rcmkfShockFamily x₀ σF vMode σH wMode) P := by
    rw [hfam]; exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hMeas : ∀ idx, Measurable (rcmkfShockFamily x₀ σF vMode σH wMode idx) := fun idx ↦ by
    rw [hfam]; exact measurable_pi_apply idx
  have hx₀m : Measurable x₀ := measurable_pi_apply RCMKFShockIdx.init
  have hvModem : ∀ k, Measurable (vMode k) := fun k ↦ measurable_pi_apply (RCMKFShockIdx.noiseF k)
  have hwModem : ∀ k, Measurable (wMode k) := fun k ↦ measurable_pi_apply (RCMKFShockIdx.noiseH k)
  have hMemLpInit : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P := fun i ↦
    (memLp_eval_map_uniformFin4 φInit Measurable.of_discrete (fun x ↦ x i)
      (measurable_pi_apply i)).comp_measurePreserving (measurePreserving_eval_infinitePi ν .init)
  have hMemLpV : ∀ k s i, MemLp (fun ω ↦ vMode k ω s i) 2 P := fun k s i ↦
    (memLp_eval_map_uniformFin4 φV Measurable.of_discrete (fun x ↦ x s i)
      ((measurable_pi_apply i).comp (measurable_pi_apply s))).comp_measurePreserving
      (measurePreserving_eval_infinitePi ν (.noiseF k))
  have hMemLpW : ∀ k r j, MemLp (fun ω ↦ wMode k ω r j) 2 P := fun k r j ↦
    (memLp_eval_map_uniformFin4 φW Measurable.of_discrete (fun x ↦ x r j)
      ((measurable_pi_apply j).comp (measurable_pi_apply r))).comp_measurePreserving
      (measurePreserving_eval_infinitePi ν (.noiseH k))
  have hProbF : ∀ k s, P.real {ω | σF k ω = s} = Pf k s := fun k s ↦ by
    have hmp : MeasurePreserving (σF k) P (ν (.modeF k)) :=
      measurePreserving_eval_infinitePi ν (.modeF k)
    rw [show {ω : Ω | σF k ω = s} = σF k ⁻¹' {s} from rfl, Measure.real_def,
      hmp.measure_preimage (MeasurableSet.of_discrete (s := {s})).nullMeasurableSet]
    change (twoModeProb (4 / 5 : ℝ≥0) (1 / 5 : ℝ≥0)).real {s} = Pf k s
    rw [twoModeProb_real_singleton]; fin_cases s <;> norm_num [Pf]
  have hProbH : ∀ k r, P.real {ω | σH k ω = r} = Ph k r := fun k r ↦ by
    have hmp : MeasurePreserving (σH k) P (ν (.modeH k)) :=
      measurePreserving_eval_infinitePi ν (.modeH k)
    rw [show {ω : Ω | σH k ω = r} = σH k ⁻¹' {r} from rfl, Measure.real_def,
      hmp.measure_preimage (MeasurableSet.of_discrete (s := {r})).nullMeasurableSet]
    change (twoModeProb (3 / 4 : ℝ≥0) (1 / 4 : ℝ≥0)).real {r} = Ph k r
    rw [twoModeProb_real_singleton]; fin_cases r <;> norm_num [Ph]
  have hintInit : ∀ g : (Fin 2 → ℝ) → ℝ, Measurable g → ∫ ω, g (x₀ ω) ∂P =
      (1 / 4 : ℝ) * (g (φInit 0) + g (φInit 1) + g (φInit 2) + g (φInit 3)) := fun g hg ↦ by
    have hmap : Measure.map x₀ P = ν .init := (measurePreserving_eval_infinitePi ν .init).map_eq
    rw [← integral_map hx₀m.aemeasurable hg.aestronglyMeasurable, hmap]
    change ∫ x, g x ∂(uniformFin4.map φInit) = _
    rw [integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable,
      integral_uniformFin4]
  have hintV : ∀ (k : ℕ) (g : (Fin 2 → Fin 2 → ℝ) → ℝ), Measurable g → ∫ ω, g (vMode k ω) ∂P =
      (1 / 4 : ℝ) * (g (φV 0) + g (φV 1) + g (φV 2) + g (φV 3)) := fun k g hg ↦ by
    have hmap : Measure.map (vMode k) P = ν (.noiseF k) :=
      (measurePreserving_eval_infinitePi ν (.noiseF k)).map_eq
    rw [← integral_map (hvModem k).aemeasurable hg.aestronglyMeasurable, hmap]
    change ∫ x, g x ∂(uniformFin4.map φV) = _
    rw [integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable,
      integral_uniformFin4]
  have hintW : ∀ (k : ℕ) (g : (Fin 2 → Fin 2 → ℝ) → ℝ), Measurable g → ∫ ω, g (wMode k ω) ∂P =
      (1 / 4 : ℝ) * (g (φW 0) + g (φW 1) + g (φW 2) + g (φW 3)) := fun k g hg ↦ by
    have hmap : Measure.map (wMode k) P = ν (.noiseH k) :=
      (measurePreserving_eval_infinitePi ν (.noiseH k)).map_eq
    rw [← integral_map (hwModem k).aemeasurable hg.aestronglyMeasurable, hmap]
    change ∫ x, g x ∂(uniformFin4.map φW) = _
    rw [integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable,
      integral_uniformFin4]
  have hMeanInit : vecMean P x₀ = μ₀ := by
    ext i; rw [vecMean_apply, hintInit (fun x ↦ x i) (measurable_pi_apply i)]
    fin_cases i <;> simp [φInit, μ₀, rademacher4Pts] <;> norm_num
  have hCovInit : vecCov P x₀ = P₀ := by
    ext i j; rw [vecCov_apply, covariance_eq_sub (hMemLpInit i) (hMemLpInit j)]
    simp only [Pi.mul_apply]
    rw [hintInit (fun x ↦ x i * x j) (by fun_prop),
      hintInit (fun x ↦ x i) (measurable_pi_apply i),
      hintInit (fun x ↦ x j) (measurable_pi_apply j)]
    fin_cases i <;> fin_cases j <;> simp [φInit, μ₀, P₀, rademacher4Pts] <;> norm_num
  have hMeanV : ∀ k s, vecMean P (fun ω ↦ vMode k ω s) = 0 := fun k s ↦ by
    ext i; rw [vecMean_apply, hintV k (fun x ↦ x s i) (by fun_prop)]
    fin_cases s <;> fin_cases i <;> simp [φV, rademacher4Pts]
  have hCovV : ∀ k s, vecCov P (fun ω ↦ vMode k ω s) = Qk k s := fun k s ↦ by
    ext i j; rw [vecCov_apply, covariance_eq_sub (hMemLpV k s i) (hMemLpV k s j)]
    simp only [Pi.mul_apply]
    rw [hintV k (fun x ↦ x s i * x s j) (by fun_prop),
      hintV k (fun x ↦ x s i) (by fun_prop), hintV k (fun x ↦ x s j) (by fun_prop)]
    fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [φV, Qk, rademacher4Pts] <;> norm_num
  have hMeanW : ∀ k r, vecMean P (fun ω ↦ wMode k ω r) = 0 := fun k r ↦ by
    ext j; rw [vecMean_apply, hintW k (fun x ↦ x r j) (by fun_prop)]
    fin_cases r <;> fin_cases j <;> simp [φW, rademacher4Pts]
  have hCovW : ∀ k r, vecCov P (fun ω ↦ wMode k ω r) = Rk k r := fun k r ↦ by
    ext i j; rw [vecCov_apply, covariance_eq_sub (hMemLpW k r i) (hMemLpW k r j)]
    simp only [Pi.mul_apply]
    rw [hintW k (fun x ↦ x r i * x r j) (by fun_prop),
      hintW k (fun x ↦ x r i) (by fun_prop), hintW k (fun x ↦ x r j) (by fun_prop)]
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [φW, Rk, rademacher4Pts] <;> norm_num
  refine ⟨Pf, Fk, Qk, Ph, Hk, Rk, μ₀, P₀, Ω, inferInstance, P, inferInstance,
    x₀, σF, vMode, σH, wMode,
    ⟨hIndep, hMeas, hMemLpInit, hMemLpV, hMemLpW, hProbF, hProbH,
      hMeanInit, hCovInit, hMeanV, hCovV, hMeanW, hCovW⟩,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [Fk] at h0,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [Hk] at h0,
    fun h ↦ by have h0 := congr_fun h 0; simp [μ₀] at h0,
    Matrix.PosDef.one, by simp only [Qk, ↓reduceIte]; exact Matrix.PosDef.one,
    by simp only [Rk, ↓reduceIte]; exact Matrix.PosDef.one, by norm_num [Pf], by norm_num [Pf]⟩

end NondegenerateWitness

end Papers.arxiv_2105_01379
