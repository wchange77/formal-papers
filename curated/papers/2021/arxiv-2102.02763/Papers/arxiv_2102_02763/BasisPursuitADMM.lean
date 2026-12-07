module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Sebastian Miron, David
   Brie, "A general framework for constrained convex quaternion optimization", arXiv:2102.02763
   (v1), https://arxiv.org/abs/2102.02763, DOI: https://doi.org/10.1109/TSP.2021.3137746.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02763.BasisPursuitDenoising
public import Papers.arxiv_2102_02763.QuaternionADMMConvergence
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# 3D Basis Pursuit Denoising Q-ADMM Formulation and Convergence

Instantiates the Section V-D general Q-ADMM convergence framework (`QuaternionADMMConvergence`) on
the Section VI-B 3D basis pursuit denoising problem (`BasisPursuitDenoising`, `prob:3DLasso`,
eqs. (102)–(114)) of Flamant, Miron, and Brie (`arXiv:2102.02763v1`) under standard Lean axioms:

- **Extended-real block formulation**: `bpdnPureQuatSet` (`{q | Re(D q) = 0}`), closedness,
  convexity, and the proper convex lower-semicontinuous block objective `bpdnQuatBlockObj`.
- **`q`-subproblem bridges**: `bpdn_scaled_admm_xMin_iff`, `bpdnSubproblemKKT.isScaledQuatAdmmXMin`,
  `bpdnSubproblemKKT.isQuatAdmmXMin`, and `bpdn_admm_xMin_iff_eq_proximalOp`.
- **Trajectory construction & convergence**: `IsBpdnScaledAdmmTraj`,
  `isBpdnScaledAdmmTraj_iff_isScaledQuatAdmmTraj`, `isBpdnScaledAdmmTraj_iff_isQuatAdmmTraj`,
  `exists_bpdn_closedForm_admm_traj`, `bpdn_qadmm_convergence` (Section VI-B, lines 1456–1457),
  and the non-vacuous domain witness `bpdn_nonzero_saddlePoint_witness`.

## Main declarations

- `Papers.«arxiv-2102.02763».bpdnPureQuatSet`, `Papers.«arxiv-2102.02763».bpdnQuatBlockObj`,
  `Papers.«arxiv-2102.02763».convex_epigraph_bpdnQuatBlockObj`,
  `Papers.«arxiv-2102.02763».lowerSemicontinuous_bpdnQuatBlockObj`
- `Papers.«arxiv-2102.02763».bpdn_scaled_admm_xMin_iff`,
  `Papers.«arxiv-2102.02763».bpdnSubproblemKKT.isScaledQuatAdmmXMin`,
  `Papers.«arxiv-2102.02763».bpdnSubproblemKKT.isQuatAdmmXMin`,
  `Papers.«arxiv-2102.02763».bpdn_admm_xMin_iff_eq_proximalOp`
- `Papers.«arxiv-2102.02763».IsBpdnScaledAdmmTraj`,
  `Papers.«arxiv-2102.02763».isBpdnScaledAdmmTraj_iff_isScaledQuatAdmmTraj`,
  `Papers.«arxiv-2102.02763».isBpdnScaledAdmmTraj_iff_isQuatAdmmTraj`,
  `Papers.«arxiv-2102.02763».exists_bpdn_closedForm_admm_traj`,
  `Papers.«arxiv-2102.02763».bpdn_qadmm_convergence`,
  `Papers.«arxiv-2102.02763».bpdn_nonzero_saddlePoint_witness`

## Source correspondence

Anchored to `quaternionConvexOptimization.tex`
(`\label{sub:3DLasso}`, lines 1387–1457):

- Section VI-B Q-ADMM splitting (`prob:3DLasso`, `eq:quaternionSparseADMM1`–
  `eq:quaternionSparseADMM2`): `bpdnPureQuatSet`, `bpdnQuatBlockObj`, `bpdn_scaled_admm_xMin_iff`,
  `bpdnSubproblemKKT.isScaledQuatAdmmXMin`, `bpdnSubproblemKKT.isQuatAdmmXMin`,
  `bpdn_admm_xMin_iff_eq_proximalOp`.
- Infinite-horizon Q-ADMM trajectory and Section V-D convergence instantiation (lines 1456–1457):
  `IsBpdnScaledAdmmTraj`, `isBpdnScaledAdmmTraj_iff_isScaledQuatAdmmTraj`,
  `isBpdnScaledAdmmTraj_iff_isQuatAdmmTraj`, `exists_bpdn_closedForm_admm_traj`,
  `bpdn_qadmm_convergence`, `bpdn_nonzero_saddlePoint_witness`.
-/

namespace Papers.arxiv_2102_02763

open Quaternion Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology

public section

/-! ### Section VI-B: 3D BPDN Q-ADMM Formulation and Convergence Instantiation -/

/-- Pure-quaternion output feasible set `{q : QVec n | ∀ i : Fin m, ((D *ᵥ q.ofLp) i).re = 0}`
for 3D basis pursuit denoising (`prob:3DLasso`, Section VI-B). -/
def bpdnPureQuatSet {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) : Set (QVec n) :=
  {q : QVec n | ∀ i : Fin m, ((D *ᵥ q.ofLp) i).re = 0}

/-- Membership characterization for `bpdnPureQuatSet`. -/
theorem bpdnPureQuatSet_def {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (q : QVec n) :
    q ∈ bpdnPureQuatSet D ↔ ∀ i : Fin m, ((D *ᵥ q.ofLp) i).re = 0 :=
  Iff.rfl

/-- Zero belongs to `bpdnPureQuatSet D`. -/
theorem zero_mem_bpdnPureQuatSet {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) :
    (0 : QVec n) ∈ bpdnPureQuatSet D := by
  intro i; simp

/-- `bpdnPureQuatSet D` is convex over `ℝ`. -/
theorem convex_bpdnPureQuatSet {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) :
    Convex ℝ (bpdnPureQuatSet D) := by
  intro q₁ hq₁ q₂ hq₂ a b _ _ _ i
  change ((D *ᵥ (a • q₁.ofLp + b • q₂.ofLp)) i).re = 0
  have hmul : ∀ (r : ℝ) (v : Fin n → ℍ), D *ᵥ (r • v) = r • (D *ᵥ v) := fun r v ↦ by
    ext j : 1
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum]
  rw [Matrix.mulVec_add, hmul a, hmul b]
  simp [hq₁ i, hq₂ i]

/-- `bpdnPureQuatSet D` is closed in `QVec n`. -/
theorem isClosed_bpdnPureQuatSet {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) :
    IsClosed (bpdnPureQuatSet D) := by
  have heq : bpdnPureQuatSet D =
      ⋂ i : Fin m, (fun q : QVec n ↦ ((D *ᵥ q.ofLp) i).re) ⁻¹' {(0 : ℝ)} := by
    ext q
    simp [bpdnPureQuatSet_def]
  have hcont : ∀ i : Fin m, Continuous fun q : QVec n ↦ ((D *ᵥ q.ofLp) i).re := fun i ↦ by
    have hsum : Continuous fun q : QVec n ↦ ∑ j : Fin n, D i j * q j := by
      have hind : ∀ s : Finset (Fin n), Continuous fun q : QVec n ↦ ∑ j ∈ s, D i j * q j := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact Continuous.add
            (Continuous.mul continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℍ) a)) ih
      exact hind Finset.univ
    have hfn : (fun q : QVec n ↦ ((D *ᵥ q.ofLp) i).re) =
        fun q : QVec n ↦ ⟪∑ j : Fin n, D i j * q j, (1 : ℍ)⟫ := by
      ext q
      simp [Matrix.mulVec, dotProduct, Quaternion.inner_def]
    rw [hfn]
    exact hsum.inner continuous_const
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (hcont i)

/-- Extended-real `q`-block objective
`f(q) = (1 / 2) ‖D q - y‖₂² + ι_{Re(D q) = 0}(q)` for the Q-ADMM splitting of 3D BPDN
(Section VI-B, lines 1387–1398). -/
noncomputable def bpdnQuatBlockObj {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (q : QVec n) : EReal :=
  (((1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ q.ofLp - y)‖ ^ 2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (bpdnPureQuatSet D) q

/-- Definitional unfolding of `bpdnQuatBlockObj`. -/
theorem bpdnQuatBlockObj_def {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (q : QVec n) :
    bpdnQuatBlockObj D y q =
      (((1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ q.ofLp - y)‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (bpdnPureQuatSet D) q := by
  unfold bpdnQuatBlockObj; rfl

theorem bpdnQuatBlockObj_ne_bot {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (q : QVec n) : bpdnQuatBlockObj D y q ≠ ⊥ := by
  rw [bpdnQuatBlockObj_def]
  exact EReal.add_ne_bot_iff.mpr
    ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩

theorem bpdnQuatBlockObj_zero_ne_top {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ) :
    bpdnQuatBlockObj D y 0 ≠ ⊤ := by
  rw [bpdnQuatBlockObj_def, VariationalAnalysis.charIndicator_of_mem (zero_mem_bpdnPureQuatSet D),
    add_zero]
  exact EReal.coe_ne_top _

theorem bpdnQuatBlockObj_ne_top_iff {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℍ} {y : Fin m → ℍ}
    {q : QVec n} : bpdnQuatBlockObj D y q ≠ ⊤ ↔ q ∈ bpdnPureQuatSet D := by
  rw [bpdnQuatBlockObj_def]
  by_cases hq : q ∈ bpdnPureQuatSet D
  · rw [VariationalAnalysis.charIndicator_of_mem hq, add_zero]
    exact ⟨fun _ ↦ hq, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [VariationalAnalysis.charIndicator_of_notMem hq, EReal.coe_add_top]
    exact ⟨fun h ↦ (h rfl).elim, fun hq' ↦ (hq hq').elim⟩

theorem bpdnQuatBlockObj_of_mem {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℍ} {y : Fin m → ℍ}
    {q : QVec n} (hq : q ∈ bpdnPureQuatSet D) :
    bpdnQuatBlockObj D y q =
      (((1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ q.ofLp - y)‖ ^ 2 : ℝ) : EReal) := by
  rw [bpdnQuatBlockObj_def, VariationalAnalysis.charIndicator_of_mem hq, add_zero]

/-- Epigraph convexity of `bpdnQuatBlockObj D y`. -/
theorem convex_epigraph_bpdnQuatBlockObj {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) :
    Convex ℝ {w : QVec n × ℝ | bpdnQuatBlockObj D y w.1 ≤ (w.2 : EReal)} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  change bpdnQuatBlockObj D y w₁.1 ≤ (w₁.2 : EReal) at hw₁
  change bpdnQuatBlockObj D y w₂.1 ≤ (w₂.2 : EReal) at hw₂
  have hmem₁ : w₁.1 ∈ bpdnPureQuatSet D := by
    by_contra h
    rw [bpdnQuatBlockObj_def, VariationalAnalysis.charIndicator_of_notMem h,
      EReal.coe_add_top] at hw₁
    exact absurd (top_le_iff.mp hw₁) (EReal.coe_ne_top _)
  have hmem₂ : w₂.1 ∈ bpdnPureQuatSet D := by
    by_contra h
    rw [bpdnQuatBlockObj_def, VariationalAnalysis.charIndicator_of_notMem h,
      EReal.coe_add_top] at hw₂
    exact absurd (top_le_iff.mp hw₂) (EReal.coe_ne_top _)
  have hcomb_mem : a • w₁.1 + b • w₂.1 ∈ bpdnPureQuatSet D :=
    convex_bpdnPureQuatSet D hmem₁ hmem₂ ha hb hab
  have hw₁' : bpdnObj D y 0 w₁.1 ≤ w₁.2 := by
    rw [bpdnQuatBlockObj_of_mem hmem₁, EReal.coe_le_coe_iff] at hw₁
    rw [bpdnObj_def, zero_mul, add_zero]
    exact hw₁
  have hw₂' : bpdnObj D y 0 w₂.1 ≤ w₂.2 := by
    rw [bpdnQuatBlockObj_of_mem hmem₂, EReal.coe_le_coe_iff] at hw₂
    rw [bpdnObj_def, zero_mul, add_zero]
    exact hw₂
  have hconv := (convexOn_bpdnObj D y le_rfl).2 (Set.mem_univ w₁.1) (Set.mem_univ w₂.1) ha hb hab
  change bpdnQuatBlockObj D y (a • w₁.1 + b • w₂.1) ≤ ((a * w₁.2 + b * w₂.2 : ℝ) : EReal)
  rw [bpdnQuatBlockObj_of_mem hcomb_mem, EReal.coe_le_coe_iff]
  simp only [bpdnObj_def, zero_mul, add_zero, smul_eq_mul] at hw₁' hw₂' hconv
  nlinarith

/-- Lower semicontinuity of `bpdnQuatBlockObj D y`. -/
theorem lowerSemicontinuous_bpdnQuatBlockObj {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) : LowerSemicontinuous (bpdnQuatBlockObj D y) := by
  let f₀ : QVec n → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ q.ofLp - y)‖ ^ 2
  have hf₀_eq : f₀ = fun q ↦
      (1 / 2 : ℝ) * ‖realAugLinOfWidely D 0 0 0 (augRealEquiv n q) -
        augRealEquiv m (WithLp.toLp 2 y)‖ ^ 2 := by
    ext q
    have hwa : widelyAffineMap D 0 0 0 q = D *ᵥ q.ofLp := by
      ext i : 1; simp [widelyAffineMap_apply, Matrix.mulVec, dotProduct]
    have hwl := widelyLsObj_eq_realAug D 0 0 0 y q
    rw [widelyLsObj_def, hwa] at hwl
    exact hwl
  have hf₀_cont : Continuous f₀ := by
    rw [hf₀_eq]
    exact continuous_const.mul
      ((((realAugLinOfWidely D 0 0 0).continuous.comp (augRealEquiv n).continuous).sub
        continuous_const).norm.pow 2)
  intro x r hr
  induction r with
  | bot =>
    exact Filter.Eventually.of_forall fun z ↦ by
      change (⊥ : EReal) < bpdnQuatBlockObj D y z
      rw [bpdnQuatBlockObj_def]
      have h0 : (0 : EReal) ≤ ((f₀ z : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (bpdnPureQuatSet D) z :=
        add_nonneg (EReal.coe_nonneg.mpr (by dsimp only [f₀]; positivity))
          (VariationalAnalysis.charIndicator_nonneg _ _)
      exact lt_of_lt_of_le (EReal.bot_lt_coe 0) h0
  | top => exact absurd hr not_top_lt
  | coe a =>
    by_cases hx : x ∈ bpdnPureQuatSet D
    · have hlt : a < f₀ x := by
        change (a : EReal) < bpdnQuatBlockObj D y x at hr
        rw [bpdnQuatBlockObj_of_mem hx, EReal.coe_lt_coe_iff] at hr
        exact hr
      filter_upwards [(hf₀_cont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt))] with z hz
      change (a : EReal) < bpdnQuatBlockObj D y z
      rw [bpdnQuatBlockObj_def]
      have hcz : (0 : EReal) ≤ VariationalAnalysis.charIndicator (bpdnPureQuatSet D) z :=
        VariationalAnalysis.charIndicator_nonneg _ _
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hz) (le_add_of_nonneg_right hcz)
    · filter_upwards [(isClosed_bpdnPureQuatSet D).isOpen_compl.mem_nhds hx] with z hz
      change (a : EReal) < bpdnQuatBlockObj D y z
      rw [bpdnQuatBlockObj_def, VariationalAnalysis.charIndicator_of_notMem hz, EReal.coe_add_top]
      exact EReal.coe_lt_top a

/-- **3D BPDN Q-ADMM `q`-subproblem equivalence (`eq:quaternionSparseADMM1`)**: `q` solves
`IsScaledQuatAdmmXMin (bpdnQuatBlockObj D y) 1 0 0 0 (-1) 0 0 0 0 ρ pVec u q` iff
`q ∈ bpdnPureQuatSet D` and `q` minimizes `bpdnSubproblemObj D y (pVec - u) ρ` over
`bpdnPureQuatSet D`. -/
theorem bpdn_scaled_admm_xMin_iff {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (ρ : ℝ) (pVec u q : QVec n) :
    IsScaledQuatAdmmXMin (bpdnQuatBlockObj D y)
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec u q ↔
      (q ∈ bpdnPureQuatSet D ∧
        IsMinOn (bpdnSubproblemObj D y (pVec - u) ρ) (bpdnPureQuatSet D) q) := by
  have hnorm_eq : ∀ z : QVec n,
      ‖qadmmResidual (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 z pVec + u‖ ^ 2 =
        ‖z - (pVec - u)‖ ^ 2 := fun z ↦ by
    rw [qadmmResidual_eq_sub]; congr 2; abel
  have hmem_eq : ∀ {z : QVec n}, z ∈ bpdnPureQuatSet D →
      bpdnQuatBlockObj D y z +
          (((ρ / 2) * ‖qadmmResidual (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 z pVec +
            u‖ ^ 2 : ℝ) : EReal) =
        (bpdnSubproblemObj D y (pVec - u) ρ z : EReal) := fun hz ↦ by
    rw [bpdnQuatBlockObj_of_mem hz, hnorm_eq, ← EReal.coe_add, bpdnSubproblemObj_def]
  rw [isScaledQuatAdmmXMin_iff]
  constructor
  · intro hmin
    have hq_mem : q ∈ bpdnPureQuatSet D := by
      by_contra hq_not
      have h0 := hmin 0
      rw [bpdnQuatBlockObj_def, VariationalAnalysis.charIndicator_of_notMem hq_not,
        EReal.coe_add_top, EReal.top_add_coe, hmem_eq (zero_mem_bpdnPureQuatSet D)] at h0
      exact absurd (top_le_iff.mp h0) (EReal.coe_ne_top _)
    refine ⟨hq_mem, fun z hz ↦ ?_⟩
    have hz_le := hmin z
    rw [hmem_eq hq_mem, hmem_eq hz, EReal.coe_le_coe_iff] at hz_le
    exact hz_le
  · rintro ⟨hq_mem, hmin⟩ z
    by_cases hz : z ∈ bpdnPureQuatSet D
    · rw [hmem_eq hq_mem, hmem_eq hz, EReal.coe_le_coe_iff]
      exact hmin hz
    · rw [hmem_eq hq_mem, bpdnQuatBlockObj_def, VariationalAnalysis.charIndicator_of_notMem hz,
        EReal.coe_add_top, EReal.top_add_coe]
      exact le_top

/-- Any KKT pair `(qStar, lamTilde)` for `bpdnSubproblemKKT D y (pVec - u) ρ` yields a scaled
Q-ADMM `q`-subproblem minimizer `IsScaledQuatAdmmXMin (bpdnQuatBlockObj D y)`. -/
theorem bpdnSubproblemKKT.isScaledQuatAdmmXMin {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℍ}
    {y : Fin m → ℍ} {pVec u qStar : QVec n} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {lamTilde : Fin m → ℍ} (hkkt : bpdnSubproblemKKT D y (pVec - u) ρ qStar lamTilde) :
    IsScaledQuatAdmmXMin (bpdnQuatBlockObj D y)
      (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec u qStar :=
  (bpdn_scaled_admm_xMin_iff D y ρ pVec u qStar).mpr
    ⟨(bpdnSubproblemKKT_iff.mp hkkt).1,
      bpdnSubproblem_kkt_sufficient D y (pVec - u) hρ hkkt⟩

/-- Any KKT pair `(qStar, lamTilde)` for `bpdnSubproblemKKT D y (pVec - (1 / ρ) • lam) ρ` yields
an unscaled Q-ADMM `q`-subproblem minimizer `IsQuatAdmmXMin (bpdnQuatBlockObj D y)`. -/
theorem bpdnSubproblemKKT.isQuatAdmmXMin {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℍ}
    {y : Fin m → ℍ} {pVec lam qStar : QVec n} {ρ : ℝ} (hρ : 0 < ρ)
    {lamTilde : Fin m → ℍ}
    (hkkt : bpdnSubproblemKKT D y (pVec - (1 / ρ) • lam) ρ qStar lamTilde) :
    IsQuatAdmmXMin (bpdnQuatBlockObj D y)
      (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec lam qStar :=
  (isQuatAdmmXMin_iff_scaled hρ.ne' pVec lam qStar).mpr (hkkt.isScaledQuatAdmmXMin hρ.le)

/-- **3D BPDN `q`-subproblem as quaternion proximal operator (`eq:quaternionSparseADMM1`)**:
for `0 < ρ`, `q` minimizes the unscaled Q-ADMM `q`-subproblem for `bpdnQuatBlockObj D y` iff
`q = VariationalAnalysis.proximalOp (bpdnQuatBlockObj D y) ⟨1 / ρ, ...⟩ (pVec - (1 / ρ) • lam)`. -/
theorem bpdn_admm_xMin_iff_eq_proximalOp {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    {ρ : ℝ} (hρ : 0 < ρ) (pVec lam q : QVec n) :
    IsQuatAdmmXMin (bpdnQuatBlockObj D y)
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec lam q ↔
      q = VariationalAnalysis.proximalOp (bpdnQuatBlockObj D y)
        ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩ (pVec - (1 / ρ) • lam) :=
  isQuatAdmmXMin_sub_iff_eq_proximalOp hρ (bpdnQuatBlockObj_ne_bot D y)
    ⟨0, bpdnQuatBlockObj_zero_ne_top D y⟩ (convex_epigraph_bpdnQuatBlockObj D y)
    (lowerSemicontinuous_bpdnQuatBlockObj D y) pVec lam q

/-- Scaled 3D BPDN Q-ADMM trajectory predicate (`eq:quaternionSparseADMM1`–
`eq:quaternionSparseADMM2`, Section VI-B). -/
def IsBpdnScaledAdmmTraj {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (beta ρ : ℝ) (q pVec u : ℕ → QVec n) : Prop :=
  ∀ k : ℕ,
    q (k + 1) ∈ bpdnPureQuatSet D ∧
      IsMinOn (bpdnSubproblemObj D y (pVec k - u k) ρ) (bpdnPureQuatSet D) (q (k + 1)) ∧
      pVec (k + 1) = quatSoftThreshold (beta / ρ) (q (k + 1) + u k) ∧
      u (k + 1) = u k + (q (k + 1) - pVec (k + 1))

/-- Definitional unfolding of `IsBpdnScaledAdmmTraj`. -/
theorem isBpdnScaledAdmmTraj_def {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ)
    (beta ρ : ℝ) (q pVec u : ℕ → QVec n) :
    IsBpdnScaledAdmmTraj D y beta ρ q pVec u ↔
      ∀ k : ℕ,
        q (k + 1) ∈ bpdnPureQuatSet D ∧
          IsMinOn (bpdnSubproblemObj D y (pVec k - u k) ρ) (bpdnPureQuatSet D) (q (k + 1)) ∧
          pVec (k + 1) = quatSoftThreshold (beta / ρ) (q (k + 1) + u k) ∧
          u (k + 1) = u k + (q (k + 1) - pVec (k + 1)) :=
  Iff.rfl

@[simp]
theorem isBpdnScaledAdmmTraj_iff {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℍ} {y : Fin m → ℍ}
    {beta ρ : ℝ} {q pVec u : ℕ → QVec n} :
    IsBpdnScaledAdmmTraj D y beta ρ q pVec u ↔
      ∀ k : ℕ,
        q (k + 1) ∈ bpdnPureQuatSet D ∧
          IsMinOn (bpdnSubproblemObj D y (pVec k - u k) ρ) (bpdnPureQuatSet D) (q (k + 1)) ∧
          pVec (k + 1) = quatSoftThreshold (beta / ρ) (q (k + 1) + u k) ∧
          u (k + 1) = u k + (q (k + 1) - pVec (k + 1)) :=
  Iff.rfl

/-- Exact equivalence between `IsBpdnScaledAdmmTraj` and `IsScaledQuatAdmmTraj` for
`f = bpdnQuatBlockObj D y` and `g(p) = beta * ‖p‖₁`. -/
theorem isBpdnScaledAdmmTraj_iff_isScaledQuatAdmmTraj {m n : ℕ}
    {D : Matrix (Fin m) (Fin n) ℍ} {y : Fin m → ℍ} {beta ρ : ℝ}
    (hbeta : 0 < beta) (hρ : 0 < ρ) {q pVec u : ℕ → QVec n} :
    IsBpdnScaledAdmmTraj D y beta ρ q pVec u ↔
      IsScaledQuatAdmmTraj (bpdnQuatBlockObj D y)
        (fun p ↦ ((beta * quatL1Norm p : ℝ) : EReal))
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ q pVec u := by
  rw [isBpdnScaledAdmmTraj_iff, isScaledQuatAdmmTraj_iff]
  refine forall_congr' fun k ↦ ?_
  rw [bpdn_scaled_admm_xMin_iff, bpdn_scaled_admm_zMin_iff_quatSoftThreshold hbeta hρ,
    scaledQadmmDualUpdate_def, qadmmResidual_eq_sub, and_assoc]

/-- Exact equivalence between `IsBpdnScaledAdmmTraj` and unscaled `IsQuatAdmmTraj` with
`lam k = ρ • u k`. -/
theorem isBpdnScaledAdmmTraj_iff_isQuatAdmmTraj {m n : ℕ}
    {D : Matrix (Fin m) (Fin n) ℍ} {y : Fin m → ℍ} {beta ρ : ℝ}
    (hbeta : 0 < beta) (hρ : 0 < ρ) {q pVec u : ℕ → QVec n} :
    IsBpdnScaledAdmmTraj D y beta ρ q pVec u ↔
      IsQuatAdmmTraj (bpdnQuatBlockObj D y)
        (fun p ↦ ((beta * quatL1Norm p : ℝ) : EReal))
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ q pVec (fun k ↦ ρ • u k) := by
  rw [isBpdnScaledAdmmTraj_iff_isScaledQuatAdmmTraj hbeta hρ,
    isQuatAdmmTraj_iff_scaled hρ.ne']
  have hu : (fun k ↦ (1 / ρ) • (ρ • u k)) = u := funext fun k ↦ by
    rw [smul_smul, one_div_mul_cancel hρ.ne', one_smul]
  rw [hu]

/-- **Existence of an infinite-horizon 3D BPDN Q-ADMM trajectory using the closed-form KKT
`q`-update and soft-thresholding `p`-update (eqs. (102)–(114))**: under `0 < beta`, `0 < ρ`, and
real row-independence of `D`, any initialization `(q₀, p₀, u₀)` generates a valid
`IsBpdnScaledAdmmTraj` (equivalently `IsScaledQuatAdmmTraj`) whose `q`-updates are given by the
repaired closed-form KKT solver. -/
theorem exists_bpdn_closedForm_admm_traj {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) {beta ρ : ℝ} (hbeta : 0 < beta) (hρ : 0 < ρ)
    (hrow : ∀ u : Fin m → ℝ, Dᴴ *ᵥ (fun j : Fin m ↦ (u j : ℍ)) = 0 → u = 0)
    (q₀ p₀ u₀ : QVec n) :
    ∃ (q pVec u : ℕ → QVec n) (lamTilde : ℕ → Fin m → ℍ),
      q 0 = q₀ ∧ pVec 0 = p₀ ∧ u 0 = u₀ ∧
      IsBpdnScaledAdmmTraj D y beta ρ q pVec u ∧
      IsScaledQuatAdmmTraj (bpdnQuatBlockObj D y)
        (fun p ↦ ((beta * quatL1Norm p : ℝ) : EReal))
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ q pVec u ∧
      (∀ k : ℕ, bpdnSubproblemKKT D y (pVec k - u k) ρ (q (k + 1)) (lamTilde k)) := by
  have hex : ∀ v : QVec n, ∃ (lam : Fin m → ℍ) (qStar : QVec n),
      bpdnSubproblemKKT D y v ρ qStar lam := fun v ↦ by
    obtain ⟨_, lam, qStar, _, _, _, _, _, hkkt⟩ :=
      exists_bpdnSubproblem_closedForm_kkt D y v hρ hrow
    exact ⟨lam, qStar, hkkt⟩
  let nextLam : QVec n → Fin m → ℍ := fun v ↦ (hex v).choose
  let nextQ : QVec n → QVec n := fun v ↦ (hex v).choose_spec.choose
  have hnext : ∀ v : QVec n, bpdnSubproblemKKT D y v ρ (nextQ v) (nextLam v) :=
    fun v ↦ (hex v).choose_spec.choose_spec
  let state : ℕ → QVec n × QVec n × QVec n := Nat.rec (q₀, p₀, u₀) fun _ s ↦
    let q1 := nextQ (s.2.1 - s.2.2)
    let p1 := quatSoftThreshold (beta / ρ) (q1 + s.2.2)
    (q1, p1, s.2.2 + (q1 - p1))
  let q : ℕ → QVec n := fun k ↦ (state k).1
  let pVec : ℕ → QVec n := fun k ↦ (state k).2.1
  let u : ℕ → QVec n := fun k ↦ (state k).2.2
  let lamTilde : ℕ → Fin m → ℍ := fun k ↦ nextLam (pVec k - u k)
  have htraj : IsBpdnScaledAdmmTraj D y beta ρ q pVec u := by
    rw [isBpdnScaledAdmmTraj_iff]
    intro k
    have hkkt := hnext (pVec k - u k)
    exact ⟨(bpdnSubproblemKKT_iff.mp hkkt).1,
      bpdnSubproblem_kkt_sufficient D y (pVec k - u k) hρ.le hkkt, rfl, rfl⟩
  exact ⟨q, pVec, u, lamTilde, rfl, rfl, rfl, htraj,
    (isBpdnScaledAdmmTraj_iff_isScaledQuatAdmmTraj hbeta hρ).mp htraj,
    fun k ↦ hnext (pVec k - u k)⟩

private lemma norm_widelyAffineMap_neg_one {n : ℕ} (v : QVec n) :
    ‖WithLp.toLp 2 (widelyAffineMap (-1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 v)‖ = ‖v‖ := by
  have hwa : widelyAffineMap (-1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 v = -v.ofLp := by
    rw [widelyAffineMap_def]
    have hm : (-1 : Matrix (Fin n) (Fin n) ℍ) *ᵥ v.ofLp = -v.ofLp := by
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hm]
    ext i : 1
    simp
  have h : WithLp.toLp 2 (widelyAffineMap (-1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 v) = -v := by
    rw [hwa]; rfl
  rw [h, norm_neg]

/-- **Convergence of 3D basis pursuit denoising Q-ADMM (Section VI-B, lines 1456–1457)**:
for any `IsBpdnScaledAdmmTraj D y beta ρ q pVec u` with `0 < beta`, `0 < ρ`, and any saddle point
`(qStar, pStar, lamStar)` of the 3D BPDN Q-ADMM Lagrangian:
1. `(qStar, pStar)` solves `prob:3DLasso` (`qStar = pStar`, `Re(D qStar) = 0`, global minimum of
   `bpdnObj D y beta` on `bpdnPureQuatSet D`);
2. every iterate `q (k + 1)` and ergodic average `ADMM.ergodicAvg q N` satisfies `Re(D ·) = 0`,
   with $O(1/N)$ ergodic primal-residual and objective convergence;
3. the scaled Lyapunov energy decays monotonically at every step;
4. `q k - pVec k → 0`, the feasible objective `(1 / 2) ‖D q^(k+1) - y‖² + β ‖p^(k+1)‖₁`
   converges to `bpdnObj D y beta qStar`, and `u k` converges to `(1 / ρ) • lamLim` for a
   saddle multiplier `lamLim`. -/
theorem bpdn_qadmm_convergence {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℍ} {y : Fin m → ℍ}
    {beta ρ : ℝ} (hbeta : 0 < beta) (hρ : 0 < ρ)
    {q pVec u : ℕ → QVec n} (htraj : IsBpdnScaledAdmmTraj D y beta ρ q pVec u)
    {qStar pStar lamStar : QVec n}
    (hsad : IsQuatAdmmSaddlePoint (bpdnQuatBlockObj D y)
      (fun p ↦ ((beta * quatL1Norm p : ℝ) : EReal))
      (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 qStar pStar lamStar) :
    (qStar = pStar ∧ qStar ∈ bpdnPureQuatSet D ∧
        IsMinOn (bpdnObj D y beta) (bpdnPureQuatSet D) qStar) ∧
      (∀ k : ℕ, q (k + 1) ∈ bpdnPureQuatSet D) ∧
      (∀ {N : ℕ}, 0 < N →
        let qBar := ADMM.ergodicAvg q N
        let pBar := ADMM.ergodicAvg pVec N
        let D₀ : ℝ :=
          (1 / (2 * ρ)) * ‖ρ • u 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖pVec 0 - pStar‖ ^ 2
        let D₀Plus : ℝ :=
          (1 / (2 * ρ)) * (‖ρ • u 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖pVec 0 - pStar‖ ^ 2
        let gap : ℝ :=
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ qBar.ofLp - y)‖ ^ 2 + beta * quatL1Norm pBar +
            ⟪lamStar, qBar - pBar⟫ - bpdnObj D y beta qStar
        qBar ∈ bpdnPureQuatSet D ∧
          (0 ≤ gap ∧ gap ≤ D₀ / (N : ℝ)) ∧
          ‖qBar - pBar‖ ≤ D₀Plus / (N : ℝ) ∧
          |(1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ qBar.ofLp - y)‖ ^ 2 + beta * quatL1Norm pBar -
            bpdnObj D y beta qStar| ≤ (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ)) ∧
      (∀ k : ℕ,
        qadmmLyapunovEnergy (-1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 ρ pStar lamStar
            (pVec (k + 1)) (ρ • u (k + 1)) ≤
          qadmmLyapunovEnergy (-1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 ρ pStar lamStar
            (pVec k) (ρ • u k)) ∧
      Filter.Tendsto (fun k ↦ q k - pVec k) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun k ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ (q (k + 1)).ofLp - y)‖ ^ 2 +
          beta * quatL1Norm (pVec (k + 1)))
        Filter.atTop (𝓝 (bpdnObj D y beta qStar)) ∧
      ∃ lamLim : QVec n,
        IsQuatAdmmSaddlePoint (bpdnQuatBlockObj D y)
          (fun p ↦ ((beta * quatL1Norm p : ℝ) : EReal))
          (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 qStar pStar lamLim ∧
        Filter.Tendsto u Filter.atTop (𝓝 ((1 / ρ) • lamLim)) := by
  let f := bpdnQuatBlockObj D y
  let g : QVec n → EReal := fun p ↦ ((beta * quatL1Norm p : ℝ) : EReal)
  have hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)} :=
    convex_epigraph_bpdnQuatBlockObj D y
  have hf_bot : ∀ w, f w ≠ ⊥ := bpdnQuatBlockObj_ne_bot D y
  have hf_dom : ∃ q₀, f q₀ ≠ ⊤ := ⟨0, bpdnQuatBlockObj_zero_ne_top D y⟩
  have hg_conv : Convex ℝ {w : QVec n × ℝ | g w.1 ≤ (w.2 : EReal)} := by
    let gR : QVec n → ℝ := fun p ↦ beta * quatL1Norm p
    have hgR_conv : ConvexOn ℝ Set.univ gR := (convexOn_quatL1Norm n).smul hbeta.le
    have heq : {w : QVec n × ℝ | g w.1 ≤ (w.2 : EReal)} =
        {w : QVec n × ℝ | w.1 ∈ Set.univ ∧ gR w.1 ≤ w.2} := by
      ext w; dsimp only [g, gR]; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and,
        EReal.coe_le_coe_iff]
    rw [heq]
    exact hgR_conv.convex_epigraph
  have hg_bot : ∀ w, g w ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_dom : ∃ p₀, g p₀ ≠ ⊤ := ⟨0, EReal.coe_ne_top _⟩
  have hqtraj := (isBpdnScaledAdmmTraj_iff_isQuatAdmmTraj hbeta hρ).mp htraj
  have hpf := hsad.primal_feasible hf_bot hg_bot ⟨0, 0, bpdnQuatBlockObj_zero_ne_top D y,
    EReal.coe_ne_top _⟩
  have hfeas_star : qStar = pStar := by
    have h0 := hpf.2.2.2.2
    rw [qadmmResidual_eq_sub, sub_eq_zero] at h0
    exact h0
  have hqStar_mem : qStar ∈ bpdnPureQuatSet D := bpdnQuatBlockObj_ne_top_iff.mp hpf.2.1
  have hval_star : (f qStar).toReal + (g pStar).toReal = bpdnObj D y beta qStar := by
    dsimp only [f, g]
    rw [bpdnQuatBlockObj_of_mem hqStar_mem, EReal.toReal_coe, EReal.toReal_coe, hfeas_star,
      bpdnObj_def]
  have hopt : IsMinOn (bpdnObj D y beta) (bpdnPureQuatSet D) qStar := by
    intro q' hq'
    have hpo := (hsad.primal_optimal hf_bot hf_dom hg_bot hg_dom).2 q' q'
      (by rw [qadmmResidual_eq_sub, sub_self])
    change (((f qStar).toReal + (g pStar).toReal : ℝ) : EReal) ≤ f q' + g q' at hpo
    rw [hval_star] at hpo
    have hq'_eq : f q' + g q' = (bpdnObj D y beta q' : EReal) := by
      dsimp only [f, g]
      rw [bpdnQuatBlockObj_of_mem hq', ← EReal.coe_add, bpdnObj_def]
    rw [hq'_eq, EReal.coe_le_coe_iff] at hpo
    exact hpo
  have hquant := qadmm_ergodic_and_lyapunov_convergence hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom hqtraj hsad
  have hasym := qadmm_asymptotic_convergence hρ hf_conv hf_bot hf_dom
    hg_conv hg_bot hg_dom hqtraj hsad
  have hq_mem : ∀ k : ℕ, q (k + 1) ∈ bpdnPureQuatSet D := fun k ↦
    (isBpdnScaledAdmmTraj_iff.mp htraj k).1
  refine ⟨⟨hfeas_star, hqStar_mem, hopt⟩, hq_mem, fun {N} hN ↦ ?_, hquant.2, ?_, ?_, ?_⟩
  · obtain ⟨hqBar_top, _, hgap, hres, hobj⟩ := hquant.1 hN
    have hqBar_mem : ADMM.ergodicAvg q N ∈ bpdnPureQuatSet D :=
      bpdnQuatBlockObj_ne_top_iff.mp hqBar_top
    have hqBar_val : (f (ADMM.ergodicAvg q N)).toReal =
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ (ADMM.ergodicAvg q N).ofLp - y)‖ ^ 2 := by
      dsimp only [f]
      rw [bpdnQuatBlockObj_of_mem hqBar_mem, EReal.toReal_coe]
    have hgBar_val : (g (ADMM.ergodicAvg pVec N)).toReal =
        beta * quatL1Norm (ADMM.ergodicAvg pVec N) := rfl
    have hB_norm :
        ‖WithLp.toLp 2 (widelyAffineMap (-1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0
          (pVec 0 - pStar))‖ = ‖pVec 0 - pStar‖ := norm_widelyAffineMap_neg_one _
    rw [hqBar_val, hgBar_val, hval_star, qadmmResidual_eq_sub, hB_norm] at hgap
    rw [qadmmResidual_eq_sub, hB_norm] at hres
    rw [hqBar_val, hgBar_val, hB_norm, sub_sub, hval_star] at hobj
    exact ⟨hqBar_mem, hgap, hres, hobj⟩
  · simpa [qadmmResidual_eq_sub] using hasym.1
  · have hobj_shift := hasym.2.1.comp (Filter.tendsto_add_atTop_nat 1)
    rw [hval_star] at hobj_shift
    refine hobj_shift.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, f, g]
    rw [bpdnQuatBlockObj_of_mem (hq_mem k), EReal.toReal_coe, EReal.toReal_coe]
  · obtain ⟨lamLim, hlim_sad, hlim_tend⟩ := hasym.2.2
    refine ⟨lamLim, hlim_sad, ?_⟩
    have hsc := (tendsto_const_nhds (x := (1 / ρ : ℝ))).smul hlim_tend
    refine hsc.congr fun k ↦ ?_
    rw [smul_smul, one_div_mul_cancel hρ.ne', one_smul]

/-- **Joint non-vacuity witness for `bpdn_qadmm_convergence`**: for `m = n = 1`, `D = 1`,
`y = ![qi]`, `beta = 1 / 2`, `ρ = 1`, the nonzero point `qStar = WithLp.toLp 2 ![(1 / 2 : ℝ) • qi]`
satisfies `IsBpdnScaledAdmmTraj` (stationary at `(qStar, qStar, qStar)`) and
`IsQuatAdmmSaddlePoint` (solving `prob:3DLasso` with `bpdnObj D y beta qStar = 3 / 8`). -/
theorem bpdn_nonzero_saddlePoint_witness :
    let D : Matrix (Fin 1) (Fin 1) ℍ := 1
    let y : Fin 1 → ℍ := ![qi]
    let qStar : QVec 1 := WithLp.toLp 2 ![(1 / 2 : ℝ) • qi]
    let q : ℕ → QVec 1 := fun _ ↦ qStar
    IsBpdnScaledAdmmTraj D y (1 / 2) 1 q q q ∧
      IsQuatAdmmSaddlePoint (bpdnQuatBlockObj D y)
        (fun p ↦ (((1 / 2 : ℝ) * quatL1Norm p : ℝ) : EReal))
        (1 : Matrix (Fin 1) (Fin 1) ℍ) 0 0 0 (-1) 0 0 0 0 qStar qStar qStar := by
  intro D y qStar q
  have hqi_norm : ‖qi‖ = 1 := (isPureUnitQuat_iff.mp isPureUnitQuat_qi).2
  have hq_mem : qStar ∈ bpdnPureQuatSet D := fun i ↦ by
    fin_cases i
    simp [D, qStar, Matrix.one_mulVec]
  have hD_mul : ∀ v : QVec 1, WithLp.toLp 2 (D *ᵥ v.ofLp - y) =
      WithLp.toLp 2 ![v 0 - qi] := fun v ↦ by
    ext i : 1; fin_cases i; simp [D, y, Matrix.one_mulVec]
  have hnorm1 : ∀ a : ℍ, ‖WithLp.toLp 2 ![a]‖ = ‖a‖ := fun a ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp
  have hnorm_v : ∀ v : QVec 1, ‖v‖ = ‖v 0‖ := fun v ↦ by
    rw [← hnorm1 (v 0)]
    congr 1
    ext i : 1
    fin_cases i
    rfl
  have hnorm_half : ‖WithLp.toLp 2 (D *ᵥ qStar.ofLp - y)‖ = 1 / 2 := by
    rw [hD_mul, hnorm1]
    have hsub : qStar 0 - qi = (-1 / 2 : ℝ) • qi := by
      refine QuaternionAlgebra.ext (by simp [qStar]) (by simp [qStar]; norm_num)
        (by simp [qStar]) (by simp [qStar])
    rw [hsub, norm_smul, hqi_norm, mul_one, Real.norm_eq_abs]
    norm_num
  have hl1_star : quatL1Norm qStar = 1 / 2 := by
    rw [quatL1Norm_def, Fin.sum_univ_one]
    change ‖(1 / 2 : ℝ) • qi‖ = 1 / 2
    rw [norm_smul, hqi_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hinner_val : ∀ v : QVec 1, ⟪qStar, v⟫ = (1 / 2 : ℝ) * ⟪qi, v 0⟫ := fun v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    change ⟪(1 / 2 : ℝ) • qi, v 0⟫ = _
    rw [real_inner_smul_left]
  refine ⟨?_, ?_⟩
  · rw [isBpdnScaledAdmmTraj_iff]
    intro k
    refine ⟨hq_mem, fun z _ ↦ ?_, ?_, ?_⟩
    · have hnorm_z : ‖WithLp.toLp 2 (D *ᵥ z.ofLp - y)‖ = ‖z 0 - qi‖ := by
        rw [hD_mul, hnorm1]
      have hq_norm : ‖qStar‖ = 1 / 2 := by
        rw [hnorm_v qStar]
        change ‖(1 / 2 : ℝ) • qi‖ = 1 / 2
        rw [norm_smul, hqi_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
      change bpdnSubproblemObj D y (qStar - qStar) 1 qStar ≤
        bpdnSubproblemObj D y (qStar - qStar) 1 z
      rw [bpdnSubproblemObj_def, bpdnSubproblemObj_def, sub_self, sub_zero, sub_zero,
        hnorm_half, hnorm_z, hq_norm, hnorm_v z]
      have hid : (1 / 2 : ℝ) * ‖z 0 - qi‖ ^ 2 + (1 / 2 : ℝ) * ‖z 0‖ ^ 2 =
          ‖z 0 - (1 / 2 : ℝ) • qi‖ ^ 2 + 1 / 4 := by
        rw [norm_sub_sq_real (z 0) qi, norm_sub_sq_real (z 0) ((1 / 2 : ℝ) • qi),
          hqi_norm, norm_smul, hqi_norm, Real.norm_of_nonneg (by norm_num),
          real_inner_smul_right]
        ring
      have hsq : 0 ≤ ‖z 0 - (1 / 2 : ℝ) • qi‖ ^ 2 := sq_nonneg _
      linarith
    · change qStar = quatSoftThreshold ((1 / 2 : ℝ) / 1) (qStar + qStar)
      ext i : 1; fin_cases i; dsimp
      rw [quatSoftThreshold_apply]
      have hsum : (qStar + qStar) 0 = qi := by
        refine QuaternionAlgebra.ext (by simp [qStar]) (by simp [qStar]; norm_num)
          (by simp [qStar]) (by simp [qStar])
      rw [hsum, hqi_norm]
      simp [qStar]
      norm_num
    · simp [q]
  · rw [isQuatAdmmSaddlePoint_iff]
    refine ⟨fun lam ↦ ?_, fun x z ↦ ?_⟩
    · rw [qadmmLagrangian_of_feasible _ _ (by rw [qadmmResidual_eq_sub, sub_self]),
        qadmmLagrangian_of_feasible _ _ (by rw [qadmmResidual_eq_sub, sub_self])]
    · have hval :
          qadmmLagrangian (bpdnQuatBlockObj D y)
              (fun p ↦ (((1 / 2 : ℝ) * quatL1Norm p : ℝ) : EReal))
              (1 : Matrix (Fin 1) (Fin 1) ℍ) 0 0 0 (-1) 0 0 0 0 qStar qStar qStar =
            ((3 / 8 : ℝ) : EReal) := by
        rw [qadmmLagrangian_of_feasible _ _ (by rw [qadmmResidual_eq_sub, sub_self])]
        rw [bpdnQuatBlockObj_of_mem hq_mem, hnorm_half, hl1_star, ← EReal.coe_add]
        norm_num
      rw [hval]
      by_cases hx : x ∈ bpdnPureQuatSet D
      · rw [qadmmLagrangian_def, bpdnQuatBlockObj_of_mem hx, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff, qadmmResidual_eq_sub, inner_sub_right, hD_mul, hnorm1,
          quatL1Norm_def, Fin.sum_univ_one, hinner_val x, hinner_val z]
        have hx_bd : 3 / 8 ≤ (1 / 2 : ℝ) * ‖x 0 - qi‖ ^ 2 + (1 / 2 : ℝ) * ⟪qi, x 0⟫ := by
          have hid : (1 / 2 : ℝ) * ‖x 0 - qi‖ ^ 2 + (1 / 2 : ℝ) * ⟪qi, x 0⟫ =
              (1 / 2 : ℝ) * ‖x 0 - (1 / 2 : ℝ) • qi‖ ^ 2 + 3 / 8 := by
            rw [norm_sub_sq_real (x 0) qi, norm_sub_sq_real (x 0) ((1 / 2 : ℝ) • qi),
              hqi_norm, norm_smul, hqi_norm, Real.norm_of_nonneg (by norm_num),
              real_inner_smul_right, real_inner_comm (x 0) qi]
            ring
          rw [hid]
          have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x 0 - (1 / 2 : ℝ) • qi‖ ^ 2 := by positivity
          linarith
        have hz_bd : (1 / 2 : ℝ) * ⟪qi, z 0⟫ ≤ (1 / 2 : ℝ) * ‖z 0‖ := by
          have hcs := real_inner_le_norm qi (z 0)
          rw [hqi_norm, one_mul] at hcs
          linarith
        linarith
      · rw [qadmmLagrangian_def, bpdnQuatBlockObj_def,
          VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe]
        exact le_top

end

end Papers.arxiv_2102_02763
