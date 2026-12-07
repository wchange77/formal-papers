module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_11007.Policy
public import Papers.arxiv_2610_11007.StructureBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tied-Loads Calculus, ETC-$m$ Constants, Plug-In Estimators, and Edit-Capped Schedule

Formalizes the tied-loads calculus and inverse-curve Lipschitz bounds, the explore-then-commit
constants ($c_{\max}$, $s$, $J$, $B'$, $n_B$, $g_s$, $L_{1/g}$, $K_g$, $\epsilon_0$,
$\varepsilon_{\mathrm{SD}}$), the batch partition and exploration windows, the plug-in load and
value estimators with a canonical measurable maximizer over $\mathcal{S}'$, and the removal-first
move schedule with full feasibility, per-epoch $m$-edit cap, and session-count bounds from
Section 4.4 and Appendices C.1 and C.5 of Zexuan Liu, Yuning Yang, and Tiancheng Zhao,
*Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `clipIcc`, `GCurve`, `xBatch`, `GDerivCurve`, `gammaBatch`, `invGCurve`, `gMinBatch`,
  `invGLipschitz`, `scaledGLipschitz`: interval clipping, load-weighted compliance curve
  $G(x) = x g(x)$, minimum slope $\gamma_s > 0$, measurable $1 / \gamma_s$-Lipschitz inverse
  $G^{-1}$, and smoothness constants $g_s$, $L_{1/g}$, and $K_g$.
- `maxPoolCost`, `etcBatchSize`, `etcBatchCount`, `effectiveBudget`, `maxFeasibleCard`, `epsZero`,
  `epsA`, `epsItemA`, `epsBeta`, `epsSD`: algorithm and concentration constants for ETC-$m$,
  together with the effective-budget optimality reduction $C(S^\star) \le B'$.
- `batchOf`, `etcBatch`, `exploreEpochs`, `exploreSessionsPerBatch`, `batchWindow`,
  `exploreDesign`: canonical batch partition of $[N]$ and deterministic exploration schedule.
- `estBatchLoad`, `estItemLoad`, `estBeta`, `estFileLoad`, `estNetValue`, `commitFile`: plug-in
  batch/item estimators and canonical measurable maximizer $\hat S \in \mathcal{S}'$.
- `moveEpochs`, `moveAfterEdits`, `etcScheduleFile`, `stepEditCount`: removal-first move operator
  and full ETC-$m$ file trajectory satisfying budget feasibility, per-epoch $m$-edit bounds, and
  session-count bounds.

## Source correspondence

- Edit-capped setting and ETC-$m$ summary: Section 4.4 (`\label{sec:editcap}`, `\label{alg:etc}`).
- Tied-loads condition and invertibility of $G$: Appendix C.1 (`\label{ass:tied}`).
- Constants, estimators, move schedule, feasibility, and Step 1 decomposition: Appendix C.5
  (`\label{app:regret}`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_11007

/-! ### Interval Clipping Helper -/

/-- Projection of `x : ℝ` onto `[lo, hi]` via `max lo (min hi x)`. -/
def clipIcc (lo hi x : ℝ) : ℝ := max lo (min hi x)
/-- Definitional unfolding lemma for `clipIcc`. -/
theorem clipIcc_def (lo hi x : ℝ) : clipIcc lo hi x = max lo (min hi x) := by unfold clipIcc; rfl

/-- When `lo ≤ hi`, `clipIcc lo hi x ∈ Set.Icc lo hi`. -/
theorem clipIcc_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clipIcc lo hi x ∈ Set.Icc lo hi := by
  rw [clipIcc_def]; exact ⟨le_max_left lo _, max_le h (min_le_left hi x)⟩

/-- Identity `clipIcc lo hi x = x` on `Set.Icc lo hi`. -/
@[simp] theorem clipIcc_eq_self {lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) : clipIcc lo hi x = x := by
  rw [clipIcc_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Monotonicity of `clipIcc lo hi` on `ℝ`. -/
theorem monotone_clipIcc (lo hi : ℝ) : Monotone (clipIcc lo hi) :=
  fun _ _ hxy ↦ max_le_max_left lo (min_le_min_left hi hxy)

/-- Borel measurability of `clipIcc lo hi`. -/
theorem measurable_clipIcc (lo hi : ℝ) : Measurable (clipIcc lo hi) :=
  (monotone_clipIcc lo hi).measurable

/-- `clipIcc lo hi` is `1`-Lipschitz on `ℝ`. -/
theorem abs_clipIcc_sub_clipIcc_le (lo hi x y : ℝ) :
    |clipIcc lo hi x - clipIcc lo hi y| ≤ |x - y| := by
  have hMin : |min hi x - min hi y| ≤ |x - y| := by
    rw [abs_le]; cases le_total hi x <;> cases le_total hi y <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  rw [clipIcc_def, clipIcc_def, abs_le]
  cases le_total lo (min hi x) <;> cases le_total lo (min hi y) <;>
    simp only [max_eq_left, max_eq_right, *] <;> constructor <;>
    linarith [le_abs_self (min hi x - min hi y), neg_abs_le (min hi x - min hi y), hMin]

/-- Clipping `x` to `[lo, hi]` never increases distance to any target `y ∈ Set.Icc lo hi`. -/
theorem abs_clipIcc_sub_le_of_mem_Icc {lo hi : ℝ} (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc lo hi) :
    |clipIcc lo hi x - y| ≤ |x - y| := by
  simpa [clipIcc_eq_self hy] using abs_clipIcc_sub_clipIcc_le lo hi x y

/-! ### Tied-Loads Calculus and Smoothness Bounds -/

/-- Load-weighted dilution curve $G(x) = x g(x)$ of a shared-dilution model. -/
def GCurve (M : SharedDilutionModel) (x : ℝ) : ℝ := x * M.dilutionCurve x
/-- Definitional unfolding lemma for `GCurve`. -/
theorem GCurve_def (M : SharedDilutionModel) (x : ℝ) : GCurve M x = x * M.dilutionCurve x := by
  unfold GCurve; rfl

/-- Evaluation $G(0) = 0$. -/
@[simp] theorem GCurve_zero (M : SharedDilutionModel) : GCurve M 0 = 0 := by
  rw [GCurve_def, zero_mul]

/-- Nonnegativity $G(x) \ge 0$ for $x \ge 0$. -/
theorem GCurve_nonneg (M : SharedDilutionModel) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ GCurve M x := by
  rw [GCurve_def]; exact mul_nonneg hx (M.dilutionCurve_pos x hx).le

section TiedCalculus

variable {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)

/-- Maximum attention load $x_s = s a_{\max}$ of an $s$-item batch. -/
def xBatch : ℝ := (s : ℝ) * hT.aMax
/-- Definitional unfolding lemma for `xBatch`. -/
theorem xBatch_def : xBatch hT = (s : ℝ) * hT.aMax := by unfold xBatch; rfl

/-- Nonnegativity $0 \le x_s$. -/
theorem xBatch_nonneg : 0 ≤ xBatch hT := by
  rw [xBatch_def]; exact mul_nonneg (Nat.cast_nonneg s) hT.aMax_pos.le

/-- Derivative $G'(x) = g(x) + x g'(x)$ of $G(x) = x g(x)$ on $[0, \infty)$. -/
def GDerivCurve (x : ℝ) : ℝ := M.dilutionCurve x + x * hT.gDeriv x
/-- Definitional unfolding lemma for `GDerivCurve`. -/
theorem GDerivCurve_def (x : ℝ) : GDerivCurve hT x = M.dilutionCurve x + x * hT.gDeriv x := by
  unfold GDerivCurve; rfl

/-- Continuity of $g$ on $[0, \infty)$ under tied loads. -/
theorem continuousOn_dilutionCurve (hT : TiedLoadsCondition M s) :
    ContinuousOn M.dilutionCurve (Set.Ici 0) :=
  fun x hx ↦ (hT.hasDerivWithinAt_g x hx).continuousWithinAt

/-- Derivative of $G(x) = x g(x)$ within $[0, \infty)$ at $x \ge 0$. -/
theorem hasDerivWithinAt_GCurve {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (GCurve M) (GDerivCurve hT x) (Set.Ici 0) x := by
  have hFun : GCurve M = fun y ↦ id y • M.dilutionCurve y := by
    ext y; rw [GCurve_def, id_eq, smul_eq_mul]
  have hDer : GDerivCurve hT x = id x • hT.gDeriv x + (1 : ℝ) • M.dilutionCurve x := by
    rw [GDerivCurve_def, id_eq, smul_eq_mul, smul_eq_mul, one_mul, add_comm]
  rw [hFun, hDer]
  exact (hasDerivWithinAt_id x (Set.Ici (0 : ℝ))).fun_smul (hT.hasDerivWithinAt_g x hx)

/-- Continuity of $G$ on $[0, \infty)$ under tied loads. -/
theorem continuousOn_GCurve (hT : TiedLoadsCondition M s) : ContinuousOn (GCurve M) (Set.Ici 0) :=
  fun _ hx ↦ (hasDerivWithinAt_GCurve hT hx).continuousWithinAt

/-- Continuity of $G'$ on $[0, \infty)$ under tied loads. -/
theorem continuousOn_GDerivCurve : ContinuousOn (GDerivCurve hT) (Set.Ici 0) := by
  rw [show GDerivCurve hT = fun x ↦ M.dilutionCurve x + x * hT.gDeriv x from
    funext (GDerivCurve_def hT)]
  exact (continuousOn_dilutionCurve hT).add (continuousOn_id.mul hT.continuousOn_gDeriv)

/-- Minimum derivative $\gamma_s = \inf_{x \in [0, x_s]} G'(x)$ on $[0, x_s]$. -/
noncomputable def gammaBatch : ℝ := sInf (GDerivCurve hT '' Set.Icc 0 (xBatch hT))
/-- Definitional unfolding lemma for `gammaBatch`. -/
theorem gammaBatch_def : gammaBatch hT = sInf (GDerivCurve hT '' Set.Icc 0 (xBatch hT)) := by
  unfold gammaBatch; rfl

/-- Strict positivity $\gamma_s > 0$ by compactness of $[0, x_s]$ and continuity of $G'$. -/
theorem gammaBatch_pos : 0 < gammaBatch hT := by
  have hNe : (Set.Icc 0 (xBatch hT)).Nonempty := Set.nonempty_Icc.mpr (xBatch_nonneg hT)
  obtain ⟨x₀, hx₀, hMin⟩ := isCompact_Icc.exists_isMinOn hNe
    ((continuousOn_GDerivCurve hT).mono Set.Icc_subset_Ici_self)
  have hPos : 0 < GDerivCurve hT x₀ := by
    rw [GDerivCurve_def]; exact hT.GDeriv_pos x₀ (by rwa [← xBatch_def])
  rw [gammaBatch_def]
  exact lt_of_lt_of_le hPos (le_csInf (hNe.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hMin hx)

/-- Lower bound $\gamma_s \le G'(x)$ for all $x \in [0, x_s]$. -/
theorem gammaBatch_le_GDerivCurve {x : ℝ} (hx : x ∈ Set.Icc 0 (xBatch hT)) :
    gammaBatch hT ≤ GDerivCurve hT x := by
  have hBdd : BddBelow (GDerivCurve hT '' Set.Icc 0 (xBatch hT)) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_GDerivCurve hT).mono Set.Icc_subset_Ici_self)).bddBelow
  rw [gammaBatch_def]; exact csInf_le hBdd ⟨x, hx, rfl⟩

/-- Mean-value lower bound $\gamma_s (y - x) \le G(y) - G(x)$ for $0 \le x \le y \le x_s$. -/
theorem gammaBatch_mul_sub_le_GCurve_sub {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (xBatch hT)) (hy : y ∈ Set.Icc 0 (xBatch hT)) (hxy : x ≤ y) :
    gammaBatch hT * (y - x) ≤ GCurve M y - GCurve M x := by
  have hDerivAt : ∀ z ∈ interior (Set.Icc 0 (xBatch hT)),
      HasDerivAt (GCurve M) (GDerivCurve hT z) z := fun z hz ↦ by
    rw [interior_Icc] at hz
    exact (hasDerivWithinAt_GCurve hT hz.1.le).hasDerivAt (Ici_mem_nhds hz.1)
  refine (convex_Icc 0 (xBatch hT)).mul_sub_le_image_sub_of_le_deriv
    ((continuousOn_GCurve hT).mono Set.Icc_subset_Ici_self)
    (fun z hz ↦ (hDerivAt z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ?_) x hx y hy hxy
  rw [(hDerivAt z hz).deriv]; exact gammaBatch_le_GDerivCurve hT (interior_subset hz)

/-- Strict monotonicity of $G$ on $[0, x_s]$. -/
theorem strictMonoOn_GCurve : StrictMonoOn (GCurve M) (Set.Icc 0 (xBatch hT)) := fun _ hx _ hy h ↦
  by linarith [gammaBatch_mul_sub_le_GCurve_sub hT hx hy h.le,
    mul_pos (gammaBatch_pos hT) (sub_pos.mpr h)]

/-- Range identity $G([0, x_s]) = [0, G(x_s)]$. -/
theorem image_GCurve_Icc :
    GCurve M '' Set.Icc 0 (xBatch hT) = Set.Icc 0 (GCurve M (xBatch hT)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hMono := (strictMonoOn_GCurve hT).monotoneOn
    exact ⟨by simpa using hMono ⟨le_rfl, xBatch_nonneg hT⟩ hx hx.1,
      hMono hx ⟨xBatch_nonneg hT, le_rfl⟩ hx.2⟩
  · simpa [GCurve_zero] using intermediate_value_Icc (xBatch_nonneg hT)
      ((continuousOn_GCurve hT).mono Set.Icc_subset_Ici_self)

private theorem exists_GCurve_eq_clipIcc (y : ℝ) :
    ∃ x ∈ Set.Icc 0 (xBatch hT), GCurve M x = clipIcc 0 (GCurve M (xBatch hT)) y := by
  change clipIcc 0 (GCurve M (xBatch hT)) y ∈ GCurve M '' Set.Icc 0 (xBatch hT)
  rw [image_GCurve_Icc hT]; exact clipIcc_mem_Icc (GCurve_nonneg M (xBatch_nonneg hT)) y

/-- Clipped inverse $G^{-1} : \mathbb{R} \to [0, x_s]$ of $G$ on $[0, x_s]$, clipped to $0$ below
$0$ and to $x_s$ above $G(x_s)$. -/
noncomputable def invGCurve (y : ℝ) : ℝ := (exists_GCurve_eq_clipIcc hT y).choose

/-- Every value of `invGCurve hT` lies in `[0, xBatch hT]`. -/
theorem invGCurve_mem_Icc (y : ℝ) : invGCurve hT y ∈ Set.Icc 0 (xBatch hT) := by
  unfold invGCurve; exact (exists_GCurve_eq_clipIcc hT y).choose_spec.1

/-- Evaluation identity $G(G^{-1}(y)) = \mathrm{clip}_{[0, G(x_s)]}(y)$ for $y \in \mathbb{R}$. -/
theorem GCurve_invGCurve_eq_clipIcc (y : ℝ) :
    GCurve M (invGCurve hT y) = clipIcc 0 (GCurve M (xBatch hT)) y := by
  unfold invGCurve; exact (exists_GCurve_eq_clipIcc hT y).choose_spec.2

/-- Right-inverse identity $G(G^{-1}(y)) = y$ for $y \in [0, G(x_s)]$. -/
theorem GCurve_invGCurve {y : ℝ} (hy : y ∈ Set.Icc 0 (GCurve M (xBatch hT))) :
    GCurve M (invGCurve hT y) = y := by rw [GCurve_invGCurve_eq_clipIcc hT y, clipIcc_eq_self hy]

/-- Left-inverse identity $G^{-1}(G(x)) = x$ for $x \in [0, x_s]$. -/
theorem invGCurve_GCurve {x : ℝ} (hx : x ∈ Set.Icc 0 (xBatch hT)) :
    invGCurve hT (GCurve M x) = x := by
  have hy : GCurve M x ∈ Set.Icc 0 (GCurve M (xBatch hT)) := by
    rw [← image_GCurve_Icc hT]; exact ⟨x, hx, rfl⟩
  exact (strictMonoOn_GCurve hT).injOn (invGCurve_mem_Icc hT _) hx (GCurve_invGCurve hT hy)

/-- Monotonicity of `invGCurve hT` on `ℝ`. -/
theorem monotone_invGCurve : Monotone (invGCurve hT) := fun y₁ y₂ hy ↦ by
  rw [← (strictMonoOn_GCurve hT).le_iff_le (invGCurve_mem_Icc hT y₁) (invGCurve_mem_Icc hT y₂),
    GCurve_invGCurve_eq_clipIcc, GCurve_invGCurve_eq_clipIcc]
  exact monotone_clipIcc _ _ hy

/-- Borel measurability of `invGCurve hT`. -/
theorem measurable_invGCurve : Measurable (invGCurve hT) := (monotone_invGCurve hT).measurable

/-- Global $(1 / \gamma_s)$-Lipschitz bound
$|G^{-1}(y_1) - G^{-1}(y_2)| \le |y_1 - y_2| / \gamma_s$. -/
theorem abs_invGCurve_sub_le (y₁ y₂ : ℝ) :
    |invGCurve hT y₁ - invGCurve hT y₂| ≤ |y₁ - y₂| / gammaBatch hT := by
  have hStep : ∀ u v : ℝ, u ≤ v →
      gammaBatch hT * (invGCurve hT v - invGCurve hT u) ≤ v - u := fun u v huv ↦ by
    have hMVT := gammaBatch_mul_sub_le_GCurve_sub hT
      (invGCurve_mem_Icc hT u) (invGCurve_mem_Icc hT v) (monotone_invGCurve hT huv)
    rw [GCurve_invGCurve_eq_clipIcc, GCurve_invGCurve_eq_clipIcc] at hMVT
    exact hMVT.trans ((le_abs_self _).trans
      ((abs_clipIcc_sub_clipIcc_le 0 (GCurve M (xBatch hT)) v u).trans_eq
        (abs_of_nonneg (sub_nonneg.mpr huv))))
  rw [le_div_iff₀ (gammaBatch_pos hT), mul_comm]
  rcases le_total y₁ y₂ with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_invGCurve hT hle)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hStep y₁ y₂ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_invGCurve hT hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]; exact hStep y₂ y₁ hle

private theorem abs_sub_le_of_hasDerivWithinAt_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Set.Ici 0) x)
    {b C : ℝ} (hC : ∀ z ∈ Set.Icc 0 b, |f' z| ≤ C)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b) :
    |f x - f y| ≤ C * |x - y| := by
  have hCont : ContinuousOn f (Set.Icc 0 b) :=
    fun z hz ↦ (hf z hz.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hDerivAt : ∀ z ∈ interior (Set.Icc 0 b), HasDerivAt f (f' z) z := fun z hz ↦ by
    rw [interior_Icc] at hz; exact (hf z hz.1.le).hasDerivAt (Ici_mem_nhds hz.1)
  have hDiff : DifferentiableOn ℝ f (interior (Set.Icc 0 b)) :=
    fun z hz ↦ (hDerivAt z hz).differentiableAt.differentiableWithinAt
  have hOrd : ∀ u ∈ Set.Icc 0 b, ∀ v ∈ Set.Icc 0 b, u ≤ v → |f v - f u| ≤ C * (v - u) :=
    fun u hu v hv huv ↦ by
      have hLo := (convex_Icc 0 b).mul_sub_le_image_sub_of_le_deriv hCont hDiff
        (fun z hz ↦ by rw [(hDerivAt z hz).deriv]; exact (abs_le.mp (hC z (interior_subset hz))).1)
        u hu v hv huv
      have hHi := (convex_Icc 0 b).image_sub_le_mul_sub_of_deriv_le hCont hDiff
        (fun z hz ↦ by rw [(hDerivAt z hz).deriv]; exact (abs_le.mp (hC z (interior_subset hz))).2)
        u hu v hv huv
      exact abs_le.mpr ⟨by linarith, hHi⟩
  rcases le_total x y with hle | hle
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hOrd x hx y hy hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hOrd y hy x hx hle

/-- Minimum batch dilution factor $g_s = g(x_s) > 0$. -/
def gMinBatch : ℝ := M.dilutionCurve (xBatch hT)
/-- Definitional unfolding lemma for `gMinBatch`. -/
theorem gMinBatch_def : gMinBatch hT = M.dilutionCurve (xBatch hT) := by unfold gMinBatch; rfl
/-- Strict positivity $g_s > 0$. -/
theorem gMinBatch_pos : 0 < gMinBatch hT := M.dilutionCurve_pos (xBatch hT) (xBatch_nonneg hT)
/-- Upper bound $g_s \le 1$. -/
theorem gMinBatch_le_one : gMinBatch hT ≤ 1 := M.dilutionCurve_le_one (xBatch hT) (xBatch_nonneg hT)

/-- Lower bound $g_s \le g(x)$ for $x \in [0, x_s]$. -/
theorem gMinBatch_le_dilutionCurve {x : ℝ} (hx : x ∈ Set.Icc 0 (xBatch hT)) :
    gMinBatch hT ≤ M.dilutionCurve x := M.dilutionCurve_antitone hx.1 (xBatch_nonneg hT) hx.2

/-- Lipschitz constant $L_{1/g} = \sup_{x \in [0, x_s]} |g'(x)| / g(x)^2$ of $1 / g$
on $[0, x_s]$. -/
noncomputable def invGLipschitz : ℝ :=
  sSup ((fun x ↦ |hT.gDeriv x| / (M.dilutionCurve x) ^ 2) '' Set.Icc 0 (xBatch hT))
/-- Definitional unfolding lemma for `invGLipschitz`. -/
theorem invGLipschitz_def : invGLipschitz hT =
    sSup ((fun x ↦ |hT.gDeriv x| / (M.dilutionCurve x) ^ 2) '' Set.Icc 0 (xBatch hT)) := by
  unfold invGLipschitz; rfl

private theorem bddAbove_invGLipschitz_set :
    BddAbove ((fun x ↦ |hT.gDeriv x| / (M.dilutionCurve x) ^ 2) '' Set.Icc 0 (xBatch hT)) := by
  refine (isCompact_Icc.image_of_continuousOn ?_).bddAbove
  exact (continuous_abs.comp_continuousOn
    (hT.continuousOn_gDeriv.mono Set.Icc_subset_Ici_self)).div
    (((continuousOn_dilutionCurve hT).mono Set.Icc_subset_Ici_self).pow 2)
    fun x hx ↦ pow_ne_zero 2 (M.dilutionCurve_pos x hx.1).ne'

/-- Nonnegativity $0 \le L_{1/g}$. -/
theorem nonneg_invGLipschitz : 0 ≤ invGLipschitz hT := by
  rw [invGLipschitz_def]
  exact le_trans (div_nonneg (abs_nonneg _) (sq_nonneg _))
    (le_csSup (bddAbove_invGLipschitz_set hT) ⟨0, ⟨le_rfl, xBatch_nonneg hT⟩, rfl⟩)

/-- Reciprocal Lipschitz bound $|1 / g(x) - 1 / g(y)| \le L_{1/g} |x - y|$ on $[0, x_s]$. -/
theorem abs_one_div_dilutionCurve_sub_le {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (xBatch hT)) (hy : y ∈ Set.Icc 0 (xBatch hT)) :
    |1 / M.dilutionCurve x - 1 / M.dilutionCurve y| ≤ invGLipschitz hT * |x - y| := by
  have hDeriv : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ (M.dilutionCurve u)⁻¹)
      (-hT.gDeriv z / (M.dilutionCurve z) ^ 2) (Set.Ici 0) z :=
    fun z hz ↦ (hT.hasDerivWithinAt_g z hz).inv (M.dilutionCurve_pos z hz).ne'
  have hBound : ∀ z ∈ Set.Icc 0 (xBatch hT),
      |-hT.gDeriv z / (M.dilutionCurve z) ^ 2| ≤ invGLipschitz hT := fun z hz ↦ by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (M.dilutionCurve z)), invGLipschitz_def]
    exact le_csSup (bddAbove_invGLipschitz_set hT) ⟨z, hz, rfl⟩
  simpa [one_div] using abs_sub_le_of_hasDerivWithinAt_Ici hDeriv hBound hx hy

end TiedCalculus

/-- Load-scaled Lipschitz modulus
$K_g(x_B) = \sup_{x \ne y \in [0, x_B]} x |g(x) - g(y)| / |x - y|$ (with $0$ adjoined). -/
noncomputable def scaledGLipschitz (M : SharedDilutionModel) (xB : ℝ) : ℝ :=
  sSup ({0} ∪ {z : ℝ | ∃ x ∈ Set.Icc 0 xB, ∃ y ∈ Set.Icc 0 xB,
    x ≠ y ∧ z = x * |M.dilutionCurve x - M.dilutionCurve y| / |x - y|})
/-- Definitional unfolding lemma for `scaledGLipschitz`. -/
theorem scaledGLipschitz_def (M : SharedDilutionModel) (xB : ℝ) :
    scaledGLipschitz M xB = sSup ({0} ∪ {z : ℝ | ∃ x ∈ Set.Icc 0 xB, ∃ y ∈ Set.Icc 0 xB,
      x ≠ y ∧ z = x * |M.dilutionCurve x - M.dilutionCurve y| / |x - y|}) := by
  unfold scaledGLipschitz; rfl

private theorem scaledGLipschitz_elem_le {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) {xB : ℝ} (hxB : 0 ≤ xB) :
    ∀ z ∈ ({0} : Set ℝ) ∪ {z : ℝ | ∃ x ∈ Set.Icc 0 xB, ∃ y ∈ Set.Icc 0 xB,
        x ≠ y ∧ z = x * |M.dilutionCurve x - M.dilutionCurve y| / |x - y|},
      z ≤ xB * sSup ((fun x ↦ |hT.gDeriv x|) '' Set.Icc 0 xB) := by
  have hBddD : BddAbove ((fun x ↦ |hT.gDeriv x|) '' Set.Icc 0 xB) :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_abs.comp_continuousOn
        (hT.continuousOn_gDeriv.mono Set.Icc_subset_Ici_self))).bddAbove
  let D := sSup ((fun x ↦ |hT.gDeriv x|) '' Set.Icc 0 xB)
  have hDNonneg : 0 ≤ D := le_trans (abs_nonneg _) (le_csSup hBddD ⟨0, ⟨le_rfl, hxB⟩, rfl⟩)
  rintro z (rfl | ⟨x, hx, y, hy, hne, rfl⟩)
  · exact mul_nonneg hxB hDNonneg
  · have hPos : 0 < |x - y| := abs_sub_pos.mpr hne
    have hLip : |M.dilutionCurve x - M.dilutionCurve y| ≤ D * |x - y| :=
      abs_sub_le_of_hasDerivWithinAt_Ici hT.hasDerivWithinAt_g
        (fun u hu ↦ le_csSup hBddD ⟨u, hu, rfl⟩) hx hy
    rw [div_le_iff₀ hPos]
    exact (mul_le_mul_of_nonneg_left hLip hx.1).trans
      ((mul_le_mul_of_nonneg_right hx.2 (mul_nonneg hDNonneg hPos.le)).trans_eq
        (mul_assoc xB D |x - y|).symm)

/-- Under tied loads, the defining set of `scaledGLipschitz M xB` is bounded above
for $x_B \ge 0$. -/
theorem bddAbove_scaledGLipschitz_set {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) {xB : ℝ} (hxB : 0 ≤ xB) :
    BddAbove ({0} ∪ {z : ℝ | ∃ x ∈ Set.Icc 0 xB, ∃ y ∈ Set.Icc 0 xB,
      x ≠ y ∧ z = x * |M.dilutionCurve x - M.dilutionCurve y| / |x - y|}) :=
  ⟨xB * sSup ((fun x ↦ |hT.gDeriv x|) '' Set.Icc 0 xB), scaledGLipschitz_elem_le hT hxB⟩

/-- Smoothness upper bound $K_g(x_B) \le x_B \sup_{x \in [0, x_B]} |g'(x)|$ for $x_B \ge 0$. -/
theorem scaledGLipschitz_le {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) {xB : ℝ} (hxB : 0 ≤ xB) :
    scaledGLipschitz M xB ≤ xB * sSup ((fun x ↦ |hT.gDeriv x|) '' Set.Icc 0 xB) := by
  rw [scaledGLipschitz_def]; exact csSup_le ⟨0, Or.inl rfl⟩ (scaledGLipschitz_elem_le hT hxB)

/-- Nonnegativity $0 \le K_g(x_B)$. -/
theorem nonneg_scaledGLipschitz (M : SharedDilutionModel) (xB : ℝ) :
    0 ≤ scaledGLipschitz M xB := by
  classical
  rw [scaledGLipschitz_def]
  by_cases hBdd : BddAbove ({0} ∪ {z : ℝ | ∃ x ∈ Set.Icc 0 xB, ∃ y ∈ Set.Icc 0 xB,
      x ≠ y ∧ z = x * |M.dilutionCurve x - M.dilutionCurve y| / |x - y|})
  · exact le_csSup hBdd (Or.inl rfl)
  · rw [Real.sSup_of_not_bddAbove hBdd]

/-- Load-scaled Lipschitz inequality $x |g(y) - g(x)| \le K_g(x_B) |y - x|$ on $[0, x_B]$. -/
theorem mul_abs_dilutionCurve_sub_le {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) {xB x y : ℝ} (hxB : 0 ≤ xB)
    (hx : x ∈ Set.Icc 0 xB) (hy : y ∈ Set.Icc 0 xB) :
    x * |M.dilutionCurve y - M.dilutionCurve x| ≤ scaledGLipschitz M xB * |y - x| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [← div_le_iff₀ (abs_sub_pos.mpr (Ne.symm hxy)), abs_sub_comm (M.dilutionCurve y),
      abs_sub_comm y x, scaledGLipschitz_def]
    exact le_csSup (bddAbove_scaledGLipschitz_set hT hxB) (Or.inr ⟨x, hx, y, hy, hxy, rfl⟩)

/-- Under tied loads $\theta_i = \lambda a_i$, $Q(S) = \lambda G(A(S))$. -/
theorem totalCompliance_eq_lambda_mul_GCurve {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) (S : Finset ℕ) :
    M.toAssortmentModel.totalCompliance S = hT.lambda * GCurve M (M.fileLoad S) := by
  rw [M.totalCompliance_eq S, GCurve_def, SharedDilutionModel.totalIntrinsic_def,
    SharedDilutionModel.fileLoad_def]
  simp only [hT.tied_eq, ← Finset.mul_sum, mul_assoc]

/-- Under `TiedLoadsCondition`, every file $S$ satisfies $A(S) \le |S| a_{\max}$. -/
theorem fileLoad_le_card_mul_aMax {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) (S : Finset ℕ) :
    M.fileLoad S ≤ (S.card : ℝ) * hT.aMax := by
  simpa [SharedDilutionModel.fileLoad_def] using
    Finset.sum_le_sum fun i (_ : i ∈ S) ↦ hT.attentionLoad_le_aMax i

/-- Target item parameter $\beta_i = w_i \theta_i$ estimated by ETC-$m$. -/
def targetBeta (M : SharedDilutionModel) (i : ℕ) : ℝ :=
  M.toAssortmentModel.itemValue i * M.intrinsicCompliance i
/-- Definitional unfolding lemma for `targetBeta`. -/
theorem targetBeta_def (M : SharedDilutionModel) (i : ℕ) :
    targetBeta M i = M.toAssortmentModel.itemValue i * M.intrinsicCompliance i := by
  unfold targetBeta; rfl

/-- Under tied loads, $\beta_i = \lambda w_i a_i$. -/
theorem targetBeta_eq_lambda_mul {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) (i : ℕ) :
    targetBeta M i = hT.lambda * M.toAssortmentModel.itemValue i * M.attentionLoad i := by
  rw [targetBeta_def, hT.tied_eq i]; ring

/-- Shared-dilution net value written via $\beta_i$:
$R(S) = g(A(S)) \sum_{i \in S} \beta_i - \kappa C(S)$. -/
theorem netValue_eq_targetBeta (M : SharedDilutionModel) (S : Finset ℕ) :
    M.toAssortmentModel.netValue S =
      M.dilutionCurve (M.fileLoad S) * (∑ i ∈ S, targetBeta M i) - M.tokenPrice * M.fileCost S := by
  rw [AssortmentModel.netValue_def, netValue_def, ← AssortmentModel.grossValue_def,
    M.grossValue_eq S, SharedDilutionModel.fileCost_def]
  simp only [targetBeta_def, SharedDilutionModel.toAssortmentModel_tokenPrice,
    SharedDilutionModel.toAssortmentModel_tokenCost]

/-! ### ETC-$m$ Constants and Effective-Budget Reduction -/

/-- Maximum instruction token cost $c_{\max} = \max_{i \in [N]} c_i$ (`0` when $N = 0$). -/
noncomputable def maxPoolCost (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  if h : (pool N).Nonempty then (pool N).sup' h c else 0
/-- Definitional unfolding lemma for `maxPoolCost`. -/
theorem maxPoolCost_def (c : ℕ → ℝ) (N : ℕ) :
    maxPoolCost c N = if h : (pool N).Nonempty then (pool N).sup' h c else 0 := by
  unfold maxPoolCost; rfl

/-- Every candidate $i \in [N]$ satisfies $c_i \le c_{\max}$. -/
theorem le_maxPoolCost {c : ℕ → ℝ} {N i : ℕ} (hi : i ∈ pool N) : c i ≤ maxPoolCost c N := by
  have hNe : (pool N).Nonempty := ⟨i, hi⟩
  simp only [maxPoolCost_def, hNe, ↓reduceDIte]; exact Finset.le_sup' c hi

/-- Nonnegativity $0 \le c_{\max}$ when costs are nonnegative on $[N]$. -/
theorem maxPoolCost_nonneg {c : ℕ → ℝ} {N : ℕ} (hc : ∀ i ∈ pool N, 0 ≤ c i) :
    0 ≤ maxPoolCost c N := by
  rw [maxPoolCost_def]; split_ifs with hNe
  · obtain ⟨i, hi⟩ := hNe; exact (hc i hi).trans (Finset.le_sup' c hi)
  · exact le_rfl

/-- Strict positivity $0 < c_{\max}$ when $N \ge 1$ and costs are positive on $[N]$. -/
theorem maxPoolCost_pos {c : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hc : ∀ i ∈ pool N, 0 < c i) :
    0 < maxPoolCost c N :=
  have h1 : 1 ∈ pool N := mem_pool_iff.mpr ⟨le_rfl, hN⟩
  (hc 1 h1).trans_le (le_maxPoolCost h1)

/-- Subset cost bound $C(S) \le |S| c_{\max}$ for $S \subseteq [N]$. -/
theorem fileCost_le_card_mul_maxPoolCost {c : ℕ → ℝ} {N : ℕ} {S : Finset ℕ} (hS : S ⊆ pool N) :
    fileCost c S ≤ (S.card : ℝ) * maxPoolCost c N := by
  rw [fileCost_def]
  exact (Finset.sum_le_sum fun i (hi : i ∈ S) ↦ le_maxPoolCost (hS hi)).trans_eq (by simp)

/-- Exploration batch size $s = \min(\lfloor m / 2 \rfloor, \lfloor B / c_{\max} \rfloor)$. -/
noncomputable def etcBatchSize (m : ℕ) (B cMax : ℝ) : ℕ := min (m / 2) ⌊B / cMax⌋₊
/-- Definitional unfolding lemma for `etcBatchSize`. -/
theorem etcBatchSize_def (m : ℕ) (B cMax : ℝ) :
    etcBatchSize m B cMax = min (m / 2) ⌊B / cMax⌋₊ := by unfold etcBatchSize; rfl

/-- Batch-size positivity $1 \le s$ when $m \ge 2$ and $0 < c_{\max} \le B$. -/
theorem one_le_etcBatchSize {m : ℕ} {B cMax : ℝ} (hm : 2 ≤ m) (hcPos : 0 < cMax)
    (hB : cMax ≤ B) : 1 ≤ etcBatchSize m B cMax := by
  rw [etcBatchSize_def, le_min_iff]
  exact ⟨by omega, Nat.le_floor (by simpa using (one_le_div hcPos).mpr hB)⟩

/-- Batch swap edit bound $2 s \le m$. -/
theorem two_mul_etcBatchSize_le (m : ℕ) (B cMax : ℝ) : 2 * etcBatchSize m B cMax ≤ m := by
  have hLe : etcBatchSize m B cMax ≤ m / 2 := by rw [etcBatchSize_def]; exact min_le_left _ _
  omega

/-- Batch budget bound $s c_{\max} \le B$ for $B, c_{\max} \ge 0$. -/
theorem etcBatchSize_mul_le (m : ℕ) {B cMax : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ cMax) :
    (etcBatchSize m B cMax : ℝ) * cMax ≤ B := by
  rcases eq_or_lt_of_le hc with rfl | hcPos
  · simpa using hB
  · refine (le_div_iff₀ hcPos).mp ?_
    have hNat : etcBatchSize m B cMax ≤ ⌊B / cMax⌋₊ := by
      rw [etcBatchSize_def]; exact min_le_right _ _
    exact (Nat.cast_le.mpr hNat).trans (Nat.floor_le (div_nonneg hB hcPos.le))

/-- Number of exploration batches $J = \lceil N / s \rceil = (N + s - 1) / s$. -/
def etcBatchCount (N s : ℕ) : ℕ := (N + s - 1) / s
/-- Definitional unfolding lemma for `etcBatchCount`. -/
theorem etcBatchCount_def (N s : ℕ) : etcBatchCount N s = (N + s - 1) / s := by
  unfold etcBatchCount; rfl

/-- Strict positivity $1 \le J$ when $N, s \ge 1$. -/
theorem etcBatchCount_pos {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) : 1 ≤ etcBatchCount N s := by
  rw [etcBatchCount_def]; exact Nat.div_pos (by omega) hs

/-- Covering inequality $N \le J s$ when $s \ge 1$. -/
theorem le_etcBatchCount_mul {N s : ℕ} (hs : 1 ≤ s) : N ≤ etcBatchCount N s * s := by
  rw [etcBatchCount_def, mul_comm]
  have := Nat.div_add_mod (N + s - 1) s; have := Nat.mod_lt (N + s - 1) hs; omega

/-- Ceiling upper bound $\lceil N / s \rceil \le \lfloor N / s \rfloor + 1$. -/
theorem etcBatchCount_le_div_add_one (N s : ℕ) : etcBatchCount N s ≤ N / s + 1 := by
  rw [etcBatchCount_def]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact (Nat.div_le_div_right (by omega : N + s - 1 ≤ N + s)).trans_eq (Nat.add_div_right N hs)

/-- Effective budget $B' = \min(B, \lambda \bar G / \kappa)$ when $\bar G < \infty$, and $B$
otherwise. -/
noncomputable def effectiveBudget (M : SharedDilutionModel) (lam B : ℝ) : ℝ :=
  let _ := Classical.propDecidable (BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
  if BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0) then
    min B (lam * M.GBar / M.tokenPrice) else B
/-- Definitional unfolding lemma for `effectiveBudget`. -/
theorem effectiveBudget_def (M : SharedDilutionModel) (lam B : ℝ) :
    effectiveBudget M lam B =
      let _ := Classical.propDecidable (BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
      if BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0) then
        min B (lam * M.GBar / M.tokenPrice) else B := by unfold effectiveBudget; rfl

/-- Effective budget equals $\min(B, \lambda \bar G / \kappa)$ when $G$ is bounded above. -/
theorem effectiveBudget_of_bddAbove {M : SharedDilutionModel} (lam B : ℝ)
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) :
    effectiveBudget M lam B = min B (lam * M.GBar / M.tokenPrice) := by
  classical
  rw [effectiveBudget_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hG h

/-- Effective budget equals $B$ when $G$ is unbounded above. -/
theorem effectiveBudget_of_not_bddAbove {M : SharedDilutionModel} (lam B : ℝ)
    (hG : ¬ BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) :
    effectiveBudget M lam B = B := by
  classical
  rw [effectiveBudget_def]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h hG

/-- Effective-budget upper bound $B' \le B$. -/
theorem effectiveBudget_le (M : SharedDilutionModel) (lam B : ℝ) :
    effectiveBudget M lam B ≤ B := by
  classical
  by_cases hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)
  · rw [effectiveBudget_of_bddAbove lam B hG]; exact min_le_left _ _
  · rw [effectiveBudget_of_not_bddAbove lam B hG]

/-- Effective-budget nonnegativity $0 \le B'$ when $\lambda, B \ge 0$. -/
theorem effectiveBudget_nonneg (M : SharedDilutionModel) {lam B : ℝ}
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) : 0 ≤ effectiveBudget M lam B := by
  classical
  by_cases hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)
  · rw [effectiveBudget_of_bddAbove lam B hG]
    exact le_min hB (div_nonneg (mul_nonneg hlam M.nonneg_GBar) M.tokenPrice_pos.le)
  · rw [effectiveBudget_of_not_bddAbove lam B hG]; exact hB

/-- Under tied loads $\theta_i = \lambda a_i$ ($\lambda > 0$) and $|w_i| \le 1$, every optimal file
$S^\star$ for budget $B \ge 0$ lies in `feasibleFinset M.tokenCost (effectiveBudget M lam B) N`. -/
theorem IsOptimalFile.mem_effectiveFeasibleFinset {M : SharedDilutionModel} {lam B : ℝ} {N : ℕ}
    {S : Finset ℕ} (hB : 0 ≤ B) (hlam : 0 < lam)
    (hTied : ∀ i, M.intrinsicCompliance i = lam * M.attentionLoad i)
    (hw : ∀ i, |M.toAssortmentModel.itemValue i| ≤ 1)
    (hOpt : M.toAssortmentModel.IsOptimalFile B N S) :
    S ∈ feasibleFinset M.tokenCost (effectiveBudget M lam B) N := by
  classical
  refine mem_feasibleFinset_iff.mpr ⟨hOpt.1.1, ?_⟩
  by_cases hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)
  · rw [effectiveBudget_of_bddAbove lam B hG]
    refine le_min hOpt.1.2 ?_
    have hRatio : ∀ i, M.intrinsicCompliance i / M.attentionLoad i = lam := fun i ↦ by
      rw [hTied i, mul_div_cancel_right₀ _ (M.attentionLoad_pos i).ne']
    have hChiBdd : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i) :=
      ⟨lam, by rintro _ ⟨i, rfl⟩; dsimp only; rw [hRatio i]⟩
    have hChiEq : M.chi = lam := by rw [M.chi_def]; simp_rw [hRatio]; exact ciSup_const
    have hwMax : M.toAssortmentModel.maxItemValue ≤ 1 := by
      rw [AssortmentModel.maxItemValue_def]
      exact max_le zero_le_one (ciSup_le fun i ↦ (abs_le.mp (hw i)).2)
    have hCost := M.cost_le_of_nonneg_netValue hChiBdd hG (hOpt.nonneg_netValue hB)
    rw [hChiEq, mul_assoc] at hCost
    have hBound : M.toAssortmentModel.maxItemValue * (lam * M.GBar) ≤ lam * M.GBar :=
      (mul_le_mul_of_nonneg_right hwMax (mul_nonneg hlam.le M.nonneg_GBar)).trans_eq (one_mul _)
    exact (le_div_iff₀' M.tokenPrice_pos).mpr (hCost.trans hBound)
  · rw [effectiveBudget_of_not_bddAbove lam B hG]; exact hOpt.1.2

/-- Under tied loads $\theta_i = \lambda a_i$ ($\lambda > 0$) and $|w_i| \le 1$, every optimal file
$S^\star$ for budget $B \ge 0$ satisfies $C(S^\star) \le B'$. -/
theorem IsOptimalFile.fileCost_le_effectiveBudget {M : SharedDilutionModel} {lam B : ℝ} {N : ℕ}
    {S : Finset ℕ} (hB : 0 ≤ B) (hlam : 0 < lam)
    (hTied : ∀ i, M.intrinsicCompliance i = lam * M.attentionLoad i)
    (hw : ∀ i, |M.toAssortmentModel.itemValue i| ≤ 1)
    (hOpt : M.toAssortmentModel.IsOptimalFile B N S) :
    M.fileCost S ≤ effectiveBudget M lam B := by
  rw [SharedDilutionModel.fileCost_def]
  exact (mem_feasibleFinset_iff.mp
    (IsOptimalFile.mem_effectiveFeasibleFinset hB hlam hTied hw hOpt)).2

/-- Existence of an optimal file $S^\star$ for $(B, N)$ lying inside $\mathcal{S}'$. -/
theorem exists_isOptimalFile_mem_effectiveFeasibleFinset (M : SharedDilutionModel) {lam B : ℝ}
    (hB : 0 ≤ B) (hlam : 0 < lam)
    (hTied : ∀ i, M.intrinsicCompliance i = lam * M.attentionLoad i)
    (hw : ∀ i, |M.toAssortmentModel.itemValue i| ≤ 1) (N : ℕ) :
    ∃ SStar, M.toAssortmentModel.IsOptimalFile B N SStar ∧
      SStar ∈ feasibleFinset M.tokenCost (effectiveBudget M lam B) N := by
  obtain ⟨SStar, hOpt, _⟩ := exists_isOptimalFile M.tokenCost M.toAssortmentModel.itemValue
    M.toAssortmentModel.compliance M.tokenPrice hB N
  exact ⟨SStar, hOpt, IsOptimalFile.mem_effectiveFeasibleFinset hB hlam hTied hw hOpt⟩

/-- Maximum cardinality $n_B = \max \{|S| : S \in \mathcal{S}'\}$ over `feasibleFinset c B' N`. -/
noncomputable def maxFeasibleCard (c : ℕ → ℝ) (B' : ℝ) (N : ℕ) : ℕ :=
  (feasibleFinset c B' N).sup Finset.card
/-- Definitional unfolding lemma for `maxFeasibleCard`. -/
theorem maxFeasibleCard_def (c : ℕ → ℝ) (B' : ℝ) (N : ℕ) :
    maxFeasibleCard c B' N = (feasibleFinset c B' N).sup Finset.card := by
  unfold maxFeasibleCard; rfl

/-- Cardinality bound $|S| \le n_B$ for $S \in \mathcal{S}'$. -/
theorem card_le_maxFeasibleCard {c : ℕ → ℝ} {B' : ℝ} {N : ℕ} {S : Finset ℕ}
    (hS : S ∈ feasibleFinset c B' N) : S.card ≤ maxFeasibleCard c B' N := by
  rw [maxFeasibleCard_def]; exact Finset.le_sup hS

/-- Pool bound $n_B \le N$. -/
theorem maxFeasibleCard_le_pool (c : ℕ → ℝ) (B' : ℝ) (N : ℕ) : maxFeasibleCard c B' N ≤ N := by
  rw [maxFeasibleCard_def]
  exact Finset.sup_le fun S hS ↦
    (Finset.card_le_card (mem_feasibleFinset_iff.mp hS).1).trans_eq (card_pool N)

/-- Base concentration radius $\epsilon_0 = \sqrt{\ln(6 N T) / (n_0 p_{\min})}$. -/
noncomputable def epsZero (N T n0 : ℕ) (pMin : ℝ) : ℝ :=
  Real.sqrt (Real.log (6 * (N : ℝ) * (T : ℝ)) / ((n0 : ℝ) * pMin))
/-- Definitional unfolding lemma for `epsZero`. -/
theorem epsZero_def (N T n0 : ℕ) (pMin : ℝ) :
    epsZero N T n0 pMin = Real.sqrt (Real.log (6 * (N : ℝ) * (T : ℝ)) / ((n0 : ℝ) * pMin)) := by
  unfold epsZero; rfl

/-- Nonnegativity $0 \le \epsilon_0$. -/
theorem epsZero_nonneg (N T n0 : ℕ) (pMin : ℝ) : 0 ≤ epsZero N T n0 pMin := by
  rw [epsZero_def]; exact Real.sqrt_nonneg _

/-- Batch-load estimation error radius $\epsilon_A = s \epsilon_0 / (\lambda \gamma_s)$. -/
noncomputable def epsA {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T : ℕ) (pMin : ℝ) (n0 : ℕ) : ℝ :=
  (s : ℝ) * epsZero N T n0 pMin / (hT.lambda * gammaBatch hT)
/-- Definitional unfolding lemma for `epsA`. -/
theorem epsA_def {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T : ℕ) (pMin : ℝ) (n0 : ℕ) :
    epsA hT N T pMin n0 = (s : ℝ) * epsZero N T n0 pMin / (hT.lambda * gammaBatch hT) := by
  unfold epsA; rfl

/-- Item-load estimation error radius
$\epsilon_a = \epsilon_0 / (\lambda g_s) + (L_{1/g} / \lambda) \epsilon_A$. -/
noncomputable def epsItemA {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T : ℕ) (pMin : ℝ) (n0 : ℕ) : ℝ :=
  epsZero N T n0 pMin / (hT.lambda * gMinBatch hT) +
    invGLipschitz hT / hT.lambda * epsA hT N T pMin n0
/-- Definitional unfolding lemma for `epsItemA`. -/
theorem epsItemA_def {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T : ℕ) (pMin : ℝ) (n0 : ℕ) :
    epsItemA hT N T pMin n0 = epsZero N T n0 pMin / (hT.lambda * gMinBatch hT) +
      invGLipschitz hT / hT.lambda * epsA hT N T pMin n0 := by unfold epsItemA; rfl

/-- Item-value estimation error radius
$\epsilon_\beta = 2 \epsilon_0 / g_s + L_{1/g} \epsilon_A$. -/
noncomputable def epsBeta {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T : ℕ) (pMin : ℝ) (n0 : ℕ) : ℝ :=
  2 * epsZero N T n0 pMin / gMinBatch hT + invGLipschitz hT * epsA hT N T pMin n0
/-- Definitional unfolding lemma for `epsBeta`. -/
theorem epsBeta_def {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T : ℕ) (pMin : ℝ) (n0 : ℕ) :
    epsBeta hT N T pMin n0 =
      2 * epsZero N T n0 pMin / gMinBatch hT + invGLipschitz hT * epsA hT N T pMin n0 := by
  unfold epsBeta; rfl

/-- Per-item plug-in stability radius
$\varepsilon_{\mathrm{SD}}(n_0) =
  \epsilon_0 [(2 + K_g) / g_s + (1 + K_g) L_{1/g} s / (\lambda \gamma_s)]$. -/
noncomputable def epsSD {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T nB : ℕ) (pMin : ℝ) (n0 : ℕ) : ℝ :=
  let Kg := scaledGLipschitz M ((nB : ℝ) * hT.aMax)
  epsZero N T n0 pMin * ((2 + Kg) / gMinBatch hT +
    (1 + Kg) * invGLipschitz hT * (s : ℝ) / (hT.lambda * gammaBatch hT))
/-- Definitional unfolding lemma for `epsSD`. -/
theorem epsSD_def {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T nB : ℕ) (pMin : ℝ) (n0 : ℕ) :
    epsSD hT N T nB pMin n0 = epsZero N T n0 pMin *
      ((2 + scaledGLipschitz M ((nB : ℝ) * hT.aMax)) / gMinBatch hT +
        (1 + scaledGLipschitz M ((nB : ℝ) * hT.aMax)) * invGLipschitz hT * (s : ℝ) /
          (hT.lambda * gammaBatch hT)) := by unfold epsSD; rfl

/-- Nonnegativity $0 \le \varepsilon_{\mathrm{SD}}(n_0)$. -/
theorem epsSD_nonneg {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T nB : ℕ) (pMin : ℝ) (n0 : ℕ) : 0 ≤ epsSD hT N T nB pMin n0 := by
  rw [epsSD_def]
  have hKg := nonneg_scaledGLipschitz M ((nB : ℝ) * hT.aMax)
  have hL := nonneg_invGLipschitz hT
  exact mul_nonneg (epsZero_nonneg N T n0 pMin)
    (add_nonneg (div_nonneg (by linarith) (gMinBatch_pos hT).le)
      (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hL) (Nat.cast_nonneg s))
        (mul_nonneg hT.lambda_pos.le (gammaBatch_pos hT).le)))

/-- Algebraic combination identity
$\epsilon_\beta + \lambda K_g \epsilon_a = \varepsilon_{\mathrm{SD}}(n_0)$. -/
theorem epsBeta_add_lambda_mul_epsItemA_eq_epsSD {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) (N T nB : ℕ) (pMin : ℝ) (n0 : ℕ) :
    epsBeta hT N T pMin n0 +
        hT.lambda * scaledGLipschitz M ((nB : ℝ) * hT.aMax) * epsItemA hT N T pMin n0 =
      epsSD hT N T nB pMin n0 := by
  rw [epsBeta_def, epsItemA_def, epsA_def, epsSD_def]
  have := hT.lambda_pos.ne'; have := (gMinBatch_pos hT).ne'; have := (gammaBatch_pos hT).ne'
  field_simp; ring

/-! ### Batch Partition and Exploration Session Windows -/

/-- 0-indexed batch index $\lfloor (i - 1) / s \rfloor$ assigned to instruction $i$. -/
def batchOf (s i : ℕ) : ℕ := (i - 1) / s
/-- Definitional unfolding lemma for `batchOf`. -/
theorem batchOf_def (s i : ℕ) : batchOf s i = (i - 1) / s := by unfold batchOf; rfl

/-- `j`-th exploration batch
$\mathcal{J}_{j + 1} = \{j s + 1, \dots, \min(N, (j + 1) s)\}$. -/
def etcBatch (N s j : ℕ) : Finset ℕ := Finset.Icc (j * s + 1) (min N ((j + 1) * s))
/-- Definitional unfolding lemma for `etcBatch`. -/
theorem etcBatch_def (N s j : ℕ) :
    etcBatch N s j = Finset.Icc (j * s + 1) (min N ((j + 1) * s)) := by unfold etcBatch; rfl

/-- Every exploration batch lies in `pool N`. -/
theorem etcBatch_subset_pool (N s j : ℕ) : etcBatch N s j ⊆ pool N := fun _ hi ↦ by
  rw [etcBatch_def, Finset.mem_Icc] at hi
  exact mem_pool_iff.mpr ⟨by omega, hi.2.trans (min_le_left _ _)⟩

/-- Every exploration batch has cardinality at most `s`. -/
theorem card_etcBatch_le (N s j : ℕ) : (etcBatch N s j).card ≤ s := by
  rw [etcBatch_def, Nat.card_Icc]
  have := min_le_right N ((j + 1) * s); have : (j + 1) * s = j * s + s := by ring
  omega

/-- Batch attention load bound $A(\mathcal{J}_{j + 1}) \in [0, x_s]$. -/
theorem fileLoad_etcBatch_mem_Icc {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) (N j : ℕ) :
    M.fileLoad (etcBatch N s j) ∈ Set.Icc 0 (xBatch hT) := by
  refine ⟨M.fileLoad_nonneg _, (fileLoad_le_card_mul_aMax hT _).trans ?_⟩; rw [xBatch_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_etcBatch_le N s j)) hT.aMax_pos.le

/-- When $s \ge 1$, `i ∈ etcBatch N s j ↔ i ∈ pool N ∧ batchOf s i = j`. -/
theorem mem_etcBatch_iff_batchOf {N s j i : ℕ} (hs : 1 ≤ s) :
    i ∈ etcBatch N s j ↔ i ∈ pool N ∧ batchOf s i = j := by
  rw [etcBatch_def, Finset.mem_Icc, le_min_iff, mem_pool_iff, batchOf_def]
  constructor
  · rintro ⟨hLo, hHiN, hHiS⟩
    have : (j + 1) * s = j * s + s := by ring
    have hLt : (i - 1) / s < j + 1 := (Nat.div_lt_iff_lt_mul hs).mpr (by omega)
    have hGe : j ≤ (i - 1) / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
    exact ⟨⟨by omega, hHiN⟩, by omega⟩
  · rintro ⟨⟨h1, hN⟩, rfl⟩
    have hMod := Nat.div_add_mod (i - 1) s; rw [mul_comm] at hMod
    have := Nat.mod_lt (i - 1) hs
    have : ((i - 1) / s + 1) * s = (i - 1) / s * s + s := by ring
    exact ⟨by omega, hN, by omega⟩

/-- Every candidate $i \in [N]$ lies in `etcBatch N s (batchOf s i)` when $s \ge 1$. -/
theorem mem_etcBatch_batchOf {N s i : ℕ} (hs : 1 ≤ s) (hi : i ∈ pool N) :
    i ∈ etcBatch N s (batchOf s i) := (mem_etcBatch_iff_batchOf hs).mpr ⟨hi, rfl⟩

/-- When $s \ge 1$ and $i \in [N]$, `batchOf s i < etcBatchCount N s`. -/
theorem batchOf_lt_etcBatchCount {N s i : ℕ} (hs : 1 ≤ s) (hi : i ∈ pool N) :
    batchOf s i < etcBatchCount N s := by
  rw [mem_pool_iff] at hi; rw [batchOf_def]
  exact (Nat.div_lt_iff_lt_mul hs).mpr (lt_of_lt_of_le (by omega) (le_etcBatchCount_mul hs))

/-- Pairwise disjointness of `etcBatch N s j` across `j : ℕ`. -/
theorem pairwiseDisjoint_etcBatch (N s : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (etcBatch N s) := fun j₁ _ j₂ _ hne ↦ by
  change Disjoint (etcBatch N s j₁) (etcBatch N s j₂)
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [etcBatch_def] at hi₁
  · exact hne (((mem_etcBatch_iff_batchOf hs).mp hi₁).2.symm.trans
      ((mem_etcBatch_iff_batchOf hs).mp hi₂).2)

/-- Partition identity $\bigsqcup_{j < J} \mathcal{J}_{j + 1} = [N]$ when $s \ge 1$. -/
theorem biUnion_etcBatch {N s : ℕ} (hs : 1 ≤ s) :
    (Finset.range (etcBatchCount N s)).biUnion (etcBatch N s) = pool N := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_range]
  exact ⟨fun ⟨j, _, hi⟩ ↦ etcBatch_subset_pool N s j hi,
    fun hi ↦ ⟨batchOf s i, batchOf_lt_etcBatchCount hs hi, mem_etcBatch_batchOf hs hi⟩⟩

/-- Feasibility of every exploration batch of size `s = etcBatchSize m B (maxPoolCost c N)`. -/
theorem isFeasibleFile_etcBatch {c : ℕ → ℝ} {N : ℕ} (m : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ i ∈ pool N, 0 ≤ c i) (j : ℕ) :
    IsFeasibleFile c B N (etcBatch N (etcBatchSize m B (maxPoolCost c N)) j) := by
  let cMax := maxPoolCost c N; let s := etcBatchSize m B cMax
  have hcMax : 0 ≤ cMax := maxPoolCost_nonneg hc
  exact ⟨etcBatch_subset_pool N s j,
    (fileCost_le_card_mul_maxPoolCost (etcBatch_subset_pool N s j)).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_etcBatch_le N s j)) hcMax).trans
        (etcBatchSize_mul_le m hB hcMax))⟩

/-- Exploration epochs per batch $\lceil n_0 / L \rceil = (n_0 + L - 1) / L$. -/
def exploreEpochs (n0 L : ℕ) : ℕ := (n0 + L - 1) / L
/-- Definitional unfolding lemma for `exploreEpochs`. -/
theorem exploreEpochs_def (n0 L : ℕ) : exploreEpochs n0 L = (n0 + L - 1) / L := by
  unfold exploreEpochs; rfl

/-- Positivity `1 ≤ exploreEpochs n0 L` when $n_0, L \ge 1$. -/
theorem one_le_exploreEpochs {n0 L : ℕ} (hn0 : 1 ≤ n0) (hL : 1 ≤ L) :
    1 ≤ exploreEpochs n0 L := by rw [exploreEpochs_def]; exact Nat.div_pos (by omega) hL

/-- Exploration sessions per batch $n = \lceil n_0 / L \rceil L$. -/
def exploreSessionsPerBatch (n0 L : ℕ) : ℕ := exploreEpochs n0 L * L
/-- Definitional unfolding lemma for `exploreSessionsPerBatch`. -/
theorem exploreSessionsPerBatch_def (n0 L : ℕ) :
    exploreSessionsPerBatch n0 L = exploreEpochs n0 L * L := by
  unfold exploreSessionsPerBatch; rfl

/-- Lower bound $n_0 \le n$ when $L \ge 1$. -/
theorem le_exploreSessionsPerBatch (n0 : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    n0 ≤ exploreSessionsPerBatch n0 L := by
  rw [exploreSessionsPerBatch_def, exploreEpochs_def, mul_comm]
  have := Nat.div_add_mod (n0 + L - 1) L; have := Nat.mod_lt (n0 + L - 1) hL; omega

/-- Strict upper bound $n < n_0 + L$ when $L \ge 1$. -/
theorem exploreSessionsPerBatch_lt_add (n0 : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    exploreSessionsPerBatch n0 L < n0 + L := by
  rw [exploreSessionsPerBatch_def, exploreEpochs_def]
  have := Nat.div_mul_le_self (n0 + L - 1) L; omega

/-- Session window $I_j = [j n, (j + 1) n)$ during which batch `j` is explored. -/
def batchWindow (n0 L j : ℕ) : Finset ℕ :=
  Finset.Ico (j * exploreSessionsPerBatch n0 L) ((j + 1) * exploreSessionsPerBatch n0 L)
/-- Definitional unfolding lemma for `batchWindow`. -/
theorem batchWindow_def (n0 L j : ℕ) : batchWindow n0 L j =
    Finset.Ico (j * exploreSessionsPerBatch n0 L) ((j + 1) * exploreSessionsPerBatch n0 L) := by
  unfold batchWindow; rfl

/-- Cardinality `|batchWindow n0 L j| = exploreSessionsPerBatch n0 L`. -/
@[simp] theorem card_batchWindow (n0 L j : ℕ) :
    (batchWindow n0 L j).card = exploreSessionsPerBatch n0 L := by
  rw [batchWindow_def, Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]

/-- Membership characterization for `batchWindow`. -/
theorem mem_batchWindow_iff {n0 L j u : ℕ} : u ∈ batchWindow n0 L j ↔
    j * exploreSessionsPerBatch n0 L ≤ u ∧ u < (j + 1) * exploreSessionsPerBatch n0 L := by
  rw [batchWindow_def, Finset.mem_Ico]

/-- Pairwise disjointness of `batchWindow n0 L j` across `j : ℕ`. -/
theorem pairwiseDisjoint_batchWindow (n0 L : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (batchWindow n0 L) := fun j₁ _ j₂ _ hne ↦ by
  change Disjoint (batchWindow n0 L j₁) (batchWindow n0 L j₂)
  rw [Finset.disjoint_left]; intro u hu₁ hu₂; rw [mem_batchWindow_iff] at hu₁ hu₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := Nat.mul_le_mul_right (exploreSessionsPerBatch n0 L) (by omega : j₁ + 1 ≤ j₂); omega
  · have := Nat.mul_le_mul_right (exploreSessionsPerBatch n0 L) (by omega : j₂ + 1 ≤ j₁); omega

/-- Deterministic exploration design playing `etcBatch N s (t / n)` for `t < J * n` and `∅`
thereafter. -/
def exploreDesign (N s n0 L t : ℕ) : Finset ℕ :=
  let n := exploreSessionsPerBatch n0 L
  if t < etcBatchCount N s * n then etcBatch N s (t / n) else ∅
/-- Definitional unfolding lemma for `exploreDesign`. -/
theorem exploreDesign_def (N s n0 L t : ℕ) : exploreDesign N s n0 L t =
    if t < etcBatchCount N s * exploreSessionsPerBatch n0 L then
      etcBatch N s (t / exploreSessionsPerBatch n0 L) else ∅ := by unfold exploreDesign; rfl

/-- On `batchWindow n0 L j` for `j < etcBatchCount N s`, `exploreDesign` plays `etcBatch N s j`. -/
theorem exploreDesign_of_mem_batchWindow {N s n0 L j t : ℕ}
    (hj : j < etcBatchCount N s) (ht : t ∈ batchWindow n0 L j) :
    exploreDesign N s n0 L t = etcBatch N s j := by
  let n := exploreSessionsPerBatch n0 L; rw [mem_batchWindow_iff] at ht
  have hnPos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | hPos
    · exfalso; have := lt_of_le_of_lt ht.1 ht.2; simp [n, h0] at this
    · exact hPos
  have htLt : t < etcBatchCount N s * n := lt_of_lt_of_le ht.2 (Nat.mul_le_mul_right n hj)
  have hDiv : t / n = j :=
    le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hnPos).mpr ht.2))
      ((Nat.le_div_iff_mul_le hnPos).mpr ht.1)
  rw [exploreDesign_def, ite_eq_left_iff.mpr fun h ↦ absurd htLt h, hDiv]

/-! ### Plug-In Estimators and Canonical Measurable Commit Maximizer -/

section Estimators

variable {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)

/-- Estimated batch attention load
$\hat A_j = G^{-1}(\mathrm{clip}_{[0, G(x_s)]}(
  (\sum_{l \in \mathcal{J}_j} \hat q_l) / \lambda))$. -/
noncomputable def estBatchLoad (N : ℕ) (qHat : ℕ → ℝ) (j : ℕ) : ℝ :=
  invGCurve hT (clipIcc 0 (GCurve M (xBatch hT)) ((∑ l ∈ etcBatch N s j, qHat l) / hT.lambda))
/-- Definitional unfolding lemma for `estBatchLoad`. -/
theorem estBatchLoad_def (N : ℕ) (qHat : ℕ → ℝ) (j : ℕ) :
    estBatchLoad hT N qHat j = invGCurve hT
      (clipIcc 0 (GCurve M (xBatch hT)) ((∑ l ∈ etcBatch N s j, qHat l) / hT.lambda)) := by
  unfold estBatchLoad; rfl

/-- Range bound $\hat A_j \in [0, x_s]$. -/
theorem estBatchLoad_mem_Icc (N : ℕ) (qHat : ℕ → ℝ) (j : ℕ) :
    estBatchLoad hT N qHat j ∈ Set.Icc 0 (xBatch hT) := by
  rw [estBatchLoad_def]; exact invGCurve_mem_Icc hT _

/-- Estimated instruction load
$\hat a_i = \mathrm{clip}_{[0, a_{\max}]}(\hat q_i / (\lambda g(\hat A_{j(i)})))$. -/
noncomputable def estItemLoad (N : ℕ) (qHat : ℕ → ℝ) (i : ℕ) : ℝ :=
  clipIcc 0 hT.aMax
    (qHat i / (hT.lambda * M.dilutionCurve (estBatchLoad hT N qHat (batchOf s i))))
/-- Definitional unfolding lemma for `estItemLoad`. -/
theorem estItemLoad_def (N : ℕ) (qHat : ℕ → ℝ) (i : ℕ) :
    estItemLoad hT N qHat i = clipIcc 0 hT.aMax
      (qHat i / (hT.lambda * M.dilutionCurve (estBatchLoad hT N qHat (batchOf s i)))) := by
  unfold estItemLoad; rfl

/-- Range bound $\hat a_i \in [0, a_{\max}]$. -/
theorem estItemLoad_mem_Icc (N : ℕ) (qHat : ℕ → ℝ) (i : ℕ) :
    estItemLoad hT N qHat i ∈ Set.Icc 0 hT.aMax := by
  rw [estItemLoad_def]; exact clipIcc_mem_Icc hT.aMax_pos.le _

/-- Estimated instruction value parameter $\hat\beta_i = \bar Y_i / g(\hat A_{j(i)})$. -/
noncomputable def estBeta (N : ℕ) (qHat yBar : ℕ → ℝ) (i : ℕ) : ℝ :=
  yBar i / M.dilutionCurve (estBatchLoad hT N qHat (batchOf s i))
/-- Definitional unfolding lemma for `estBeta`. -/
theorem estBeta_def (N : ℕ) (qHat yBar : ℕ → ℝ) (i : ℕ) :
    estBeta hT N qHat yBar i =
      yBar i / M.dilutionCurve (estBatchLoad hT N qHat (batchOf s i)) := by unfold estBeta; rfl

/-- Estimated file load $\hat A(S) = \sum_{i \in S} \hat a_i$. -/
noncomputable def estFileLoad (N : ℕ) (qHat : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ i ∈ S, estItemLoad hT N qHat i
/-- Definitional unfolding lemma for `estFileLoad`. -/
theorem estFileLoad_def (N : ℕ) (qHat : ℕ → ℝ) (S : Finset ℕ) :
    estFileLoad hT N qHat S = ∑ i ∈ S, estItemLoad hT N qHat i := by unfold estFileLoad; rfl

/-- Range bound $\hat A(S) \in [0, |S| a_{\max}]$. -/
theorem estFileLoad_mem_Icc (N : ℕ) (qHat : ℕ → ℝ) (S : Finset ℕ) :
    estFileLoad hT N qHat S ∈ Set.Icc 0 ((S.card : ℝ) * hT.aMax) := by
  rw [estFileLoad_def]
  exact ⟨Finset.sum_nonneg fun i _ ↦ (estItemLoad_mem_Icc hT N qHat i).1,
    by simpa using Finset.sum_le_sum fun i (_ : i ∈ S) ↦ (estItemLoad_mem_Icc hT N qHat i).2⟩

/-- Plug-in estimated net value
$\hat R(S) = g(\hat A(S)) \sum_{i \in S} \hat\beta_i - \kappa C(S)$. -/
noncomputable def estNetValue (N : ℕ) (qHat yBar : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  M.dilutionCurve (estFileLoad hT N qHat S) * (∑ i ∈ S, estBeta hT N qHat yBar i) -
    M.tokenPrice * M.fileCost S
/-- Definitional unfolding lemma for `estNetValue`. -/
theorem estNetValue_def (N : ℕ) (qHat yBar : ℕ → ℝ) (S : Finset ℕ) :
    estNetValue hT N qHat yBar S =
      M.dilutionCurve (estFileLoad hT N qHat S) * (∑ i ∈ S, estBeta hT N qHat yBar i) -
        M.tokenPrice * M.fileCost S := by unfold estNetValue; rfl

private theorem measurable_dilutionCurve_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : Measurable f) (hNonneg : ∀ ω, 0 ≤ f ω) :
    Measurable fun ω ↦ M.dilutionCurve (f ω) := by
  have hAnti : Antitone (fun x : ℝ ↦ M.dilutionCurve (max 0 x)) := fun x y hxy ↦
    M.dilutionCurve_antitone (le_max_left 0 x) (le_max_left 0 y) (max_le_max_left 0 hxy)
  have hEq : (fun ω ↦ M.dilutionCurve (f ω)) = (fun x ↦ M.dilutionCurve (max 0 x)) ∘ f := by
    funext ω; simp [max_eq_right (hNonneg ω)]
  rw [hEq]; exact hAnti.measurable.comp hf

/-- Measurability of `estBatchLoad` with respect to measurable empirical compliances. -/
theorem measurable_estBatchLoad {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    {qHat : Ω → ℕ → ℝ} (hq : ∀ i, Measurable fun ω ↦ qHat ω i) (j : ℕ) :
    Measurable fun ω ↦ estBatchLoad hT N (qHat ω) j := by
  simp_rw [estBatchLoad_def]
  exact (measurable_invGCurve hT).comp ((measurable_clipIcc _ _).comp
    ((Finset.measurable_sum (etcBatch N s j) fun l _ ↦ hq l).div_const hT.lambda))

/-- Measurability of `estItemLoad` with respect to measurable empirical compliances. -/
theorem measurable_estItemLoad {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    {qHat : Ω → ℕ → ℝ} (hq : ∀ i, Measurable fun ω ↦ qHat ω i) (i : ℕ) :
    Measurable fun ω ↦ estItemLoad hT N (qHat ω) i := by
  simp_rw [estItemLoad_def]
  refine (measurable_clipIcc 0 hT.aMax).comp ((hq i).div (measurable_const.mul ?_))
  exact measurable_dilutionCurve_of_nonneg (measurable_estBatchLoad hT N hq _)
    fun ω ↦ (estBatchLoad_mem_Icc hT N (qHat ω) _).1

/-- Measurability of `estBeta` with respect to measurable `(qHat, yBar)`. -/
theorem measurable_estBeta {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    {qHat yBar : Ω → ℕ → ℝ} (hq : ∀ i, Measurable fun ω ↦ qHat ω i)
    (hy : ∀ i, Measurable fun ω ↦ yBar ω i) (i : ℕ) :
    Measurable fun ω ↦ estBeta hT N (qHat ω) (yBar ω) i := by
  simp_rw [estBeta_def]
  exact (hy i).div (measurable_dilutionCurve_of_nonneg (measurable_estBatchLoad hT N hq _)
    fun ω ↦ (estBatchLoad_mem_Icc hT N (qHat ω) _).1)

/-- Measurability of `estNetValue` with respect to measurable `(qHat, yBar)`. -/
theorem measurable_estNetValue {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    {qHat yBar : Ω → ℕ → ℝ} (hq : ∀ i, Measurable fun ω ↦ qHat ω i)
    (hy : ∀ i, Measurable fun ω ↦ yBar ω i) (S : Finset ℕ) :
    Measurable fun ω ↦ estNetValue hT N (qHat ω) (yBar ω) S := by
  have hLoad : Measurable fun ω ↦ estFileLoad hT N (qHat ω) S := by
    simp_rw [estFileLoad_def]
    exact Finset.measurable_sum S fun i _ ↦ measurable_estItemLoad hT N hq i
  simp_rw [estNetValue_def]
  exact ((measurable_dilutionCurve_of_nonneg hLoad
    fun ω ↦ (estFileLoad_mem_Icc hT N (qHat ω) S).1).mul
      (Finset.measurable_sum S fun i _ ↦ measurable_estBeta hT N hq hy i)).sub measurable_const

private noncomputable def argmaxList {α : Type*} (f : α → ℝ) : List α → α → α
  | [], acc => acc
  | x :: xs, acc => argmaxList f xs (if f acc < f x then x else acc)

private theorem argmaxList_mem {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) {acc : α} {P : α → Prop}, P acc → (∀ x ∈ l, P x) → P (argmaxList f l acc)
  | [], _, _, hAcc, _ => hAcc
  | x :: xs, acc, _, hAcc, hList =>
      argmaxList_mem f xs (by split_ifs <;> [exact hList x List.mem_cons_self; exact hAcc])
        fun y hy ↦ hList y (List.mem_cons_of_mem x hy)

private theorem le_argmaxList_acc {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (acc : α), f acc ≤ f (argmaxList f l acc)
  | [], _ => le_rfl
  | x :: xs, acc => by
      dsimp only [argmaxList]; split_ifs with h
      · exact h.le.trans (le_argmaxList_acc f xs x)
      · exact le_argmaxList_acc f xs acc

private theorem le_argmaxList_of_mem {α : Type*} (f : α → ℝ) :
    ∀ {l : List α} (acc : α) {y : α}, y ∈ l → f y ≤ f (argmaxList f l acc)
  | [], _, _, hy => nomatch hy
  | x :: xs, acc, y, hy => by
      dsimp only [argmaxList]; rcases List.mem_cons.mp hy with rfl | hMem
      · split_ifs with h
        · exact le_argmaxList_acc f xs y
        · exact (not_lt.mp h).trans (le_argmaxList_acc f xs acc)
      · exact le_argmaxList_of_mem f _ hMem

private theorem measurable_argmaxList {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Finset ℕ → ℝ} (hF : ∀ S, Measurable fun ω ↦ F ω S) :
    ∀ (l : List (Finset ℕ)) {acc : Ω → Finset ℕ},
      Measurable acc → Measurable fun ω ↦ argmaxList (F ω) l (acc ω)
  | [], _, hAcc => hAcc
  | S :: xs, acc, hAcc =>
      have hEval : Measurable fun ω ↦ F ω (acc ω) :=
        (measurable_from_prod_countable_left (f := fun p : Ω × Finset ℕ ↦ F p.1 p.2) hF).comp
          (measurable_id.prodMk hAcc)
      measurable_argmaxList hF xs
        (Measurable.ite (measurableSet_lt hEval (hF S)) measurable_const hAcc)

/-- Canonical deterministic measurable commit maximizer
$\hat S \in \arg\max_{S \in \mathcal{S}'} \hat R(S)$ over `feasibleFinset M.tokenCost B' N`. -/
noncomputable def commitFile (B' : ℝ) (N : ℕ) (qHat yBar : ℕ → ℝ) : Finset ℕ :=
  argmaxList (estNetValue hT N qHat yBar) (feasibleFinset M.tokenCost B' N).toList ∅

/-- Feasibility `commitFile hT B' N qHat yBar ∈ feasibleFinset M.tokenCost B' N` when $B' \ge 0$. -/
theorem commitFile_mem_feasibleFinset {B' : ℝ} (hB' : 0 ≤ B') (N : ℕ) (qHat yBar : ℕ → ℝ) :
    commitFile hT B' N qHat yBar ∈ feasibleFinset M.tokenCost B' N := by
  unfold commitFile
  exact argmaxList_mem _ _ (empty_mem_feasibleFinset M.tokenCost hB' N)
    fun _ hS ↦ Finset.mem_toList.mp hS

/-- When $0 \le B' \le B$, `commitFile hT B' N qHat yBar` is feasible for budget $B$. -/
theorem commitFile_isFeasibleFile {B' B : ℝ} (hB' : 0 ≤ B') (hBB : B' ≤ B) (N : ℕ)
    (qHat yBar : ℕ → ℝ) :
    IsFeasibleFile M.tokenCost B N (commitFile hT B' N qHat yBar) := by
  have hMem := mem_feasibleFinset_iff.mp (commitFile_mem_feasibleFinset hT hB' N qHat yBar)
  exact ⟨hMem.1, hMem.2.trans hBB⟩

/-- Cardinality bound $|\hat S| \le n_B$ when $B' \ge 0$. -/
theorem card_commitFile_le_maxFeasibleCard {B' : ℝ} (hB' : 0 ≤ B') (N : ℕ) (qHat yBar : ℕ → ℝ) :
    (commitFile hT B' N qHat yBar).card ≤ maxFeasibleCard M.tokenCost B' N :=
  card_le_maxFeasibleCard (commitFile_mem_feasibleFinset hT hB' N qHat yBar)

/-- Maximality $\hat R(S) \le \hat R(\hat S)$ for every $S \in \mathcal{S}'$. -/
theorem estNetValue_le_commitFile {B' : ℝ} {N : ℕ} (qHat yBar : ℕ → ℝ) {S : Finset ℕ}
    (hS : S ∈ feasibleFinset M.tokenCost B' N) :
    estNetValue hT N qHat yBar S ≤ estNetValue hT N qHat yBar (commitFile hT B' N qHat yBar) := by
  unfold commitFile; exact le_argmaxList_of_mem _ ∅ (Finset.mem_toList.mpr hS)

/-- Measurability of `commitFile` with respect to measurable `(qHat, yBar)` statistics. -/
theorem measurable_commitFile {Ω : Type*} [MeasurableSpace Ω] (B' : ℝ) (N : ℕ)
    {qHat yBar : Ω → ℕ → ℝ} (hq : ∀ i, Measurable fun ω ↦ qHat ω i)
    (hy : ∀ i, Measurable fun ω ↦ yBar ω i) :
    Measurable fun ω ↦ commitFile hT B' N (qHat ω) (yBar ω) := by
  unfold commitFile
  exact measurable_argmaxList (fun S ↦ measurable_estNetValue hT N hq hy S) _ measurable_const

end Estimators

/-! ### Removal-First Move Schedule, Feasibility, and Edit-Cap Guarantees -/

/-- Upper bound $\lceil (s + n_B) / m \rceil = (s + n_B + m - 1) / m$ on move epochs. -/
def moveEpochs (s nB m : ℕ) : ℕ := (s + nB + m - 1) / m
/-- Definitional unfolding lemma for `moveEpochs`. -/
theorem moveEpochs_def (s nB m : ℕ) : moveEpochs s nB m = (s + nB + m - 1) / m := by
  unfold moveEpochs; rfl

/-- Covering inequality $s + n_B \le \mathrm{moveEpochs}\; s\; n_B\; m \cdot m$ when $m \ge 1$. -/
theorem le_moveEpochs_mul {s nB m : ℕ} (hm : 1 ≤ m) : s + nB ≤ moveEpochs s nB m * m := by
  rw [moveEpochs_def, mul_comm]
  have := Nat.div_add_mod (s + nB + m - 1) m; have := Nat.mod_lt (s + nB + m - 1) hm; omega

/-- Ceiling bound $\lceil (s + n_B) / m \rceil \le \lfloor (s + n_B) / m \rfloor + 1$. -/
theorem moveEpochs_le_div_add_one (s nB m : ℕ) : moveEpochs s nB m ≤ (s + nB) / m + 1 := by
  rw [moveEpochs_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (Nat.div_le_div_right (by omega : s + nB + m - 1 ≤ s + nB + m)).trans_eq
      (Nat.add_div_right (s + nB) hm)

/-- File after `k` edits of the removal-first transition from `S₀` to `S₁`: sorted removals
`(S₀ \ S₁).sort (· ≤ ·)` are applied first, followed by sorted additions
`(S₁ \ S₀).sort (· ≤ ·)`. -/
def moveAfterEdits (S₀ S₁ : Finset ℕ) (k : ℕ) : Finset ℕ :=
  let rems := (S₀ \ S₁).sort (· ≤ ·); let adds := (S₁ \ S₀).sort (· ≤ ·)
  if k ≤ rems.length then S₀ \ (rems.take k).toFinset
  else (S₀ ∩ S₁) ∪ (adds.take (k - rems.length)).toFinset
/-- Definitional unfolding lemma for `moveAfterEdits`. -/
theorem moveAfterEdits_def (S₀ S₁ : Finset ℕ) (k : ℕ) :
    moveAfterEdits S₀ S₁ k =
      let rems := (S₀ \ S₁).sort (· ≤ ·); let adds := (S₁ \ S₀).sort (· ≤ ·)
      if k ≤ rems.length then S₀ \ (rems.take k).toFinset
      else (S₀ ∩ S₁) ∪ (adds.take (k - rems.length)).toFinset := by unfold moveAfterEdits; rfl

/-- Zero-edit identity `moveAfterEdits S₀ S₁ 0 = S₀`. -/
@[simp] theorem moveAfterEdits_zero (S₀ S₁ : Finset ℕ) : moveAfterEdits S₀ S₁ 0 = S₀ := by
  simp [moveAfterEdits_def]

/-- Every intermediate move file is a subset of `S₀` or a subset of `S₁`. -/
theorem moveAfterEdits_subset (S₀ S₁ : Finset ℕ) (k : ℕ) :
    moveAfterEdits S₀ S₁ k ⊆ S₀ ∨ moveAfterEdits S₀ S₁ k ⊆ S₁ := by
  rw [moveAfterEdits_def]; dsimp only; split_ifs
  · exact Or.inl Finset.sdiff_subset
  · refine Or.inr (Finset.union_subset Finset.inter_subset_right fun x hx ↦ ?_)
    exact (Finset.mem_sdiff.mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)))).1

/-- Once `k ≥ (S₀ \ S₁).card + (S₁ \ S₀).card`, `moveAfterEdits S₀ S₁ k = S₁`. -/
theorem moveAfterEdits_eq_target {S₀ S₁ : Finset ℕ} {k : ℕ}
    (hk : (S₀ \ S₁).card + (S₁ \ S₀).card ≤ k) : moveAfterEdits S₀ S₁ k = S₁ := by
  rw [moveAfterEdits_def]; dsimp only
  have hLenR : ((S₀ \ S₁).sort (· ≤ ·)).length = (S₀ \ S₁).card := Finset.length_sort _
  have hLenA : ((S₁ \ S₀).sort (· ≤ ·)).length = (S₁ \ S₀).card := Finset.length_sort _
  split_ifs with hLe
  · have hkEq : k = ((S₀ \ S₁).sort (· ≤ ·)).length := by omega
    have hEmpty : S₁ \ S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hkEq, List.take_length, Finset.sort_toFinset]; ext x
    have hxNot : x ∈ S₁ → x ∈ S₀ := fun hx₁ ↦ by
      by_contra hx₀; exact Finset.notMem_empty x (hEmpty ▸ Finset.mem_sdiff.mpr ⟨hx₁, hx₀⟩)
    simp only [Finset.mem_sdiff]; tauto
  · rw [List.take_of_length_le (by omega), Finset.sort_toFinset]; ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ S₀ <;> simp [hx]

private theorem moveAfterEdits_of_ge_rems (S₀ S₁ : Finset ℕ) {k : ℕ}
    (hk : ((S₀ \ S₁).sort (· ≤ ·)).length ≤ k) :
    moveAfterEdits S₀ S₁ k = (S₀ ∩ S₁) ∪
      (((S₁ \ S₀).sort (· ≤ ·)).take (k - ((S₀ \ S₁).sort (· ≤ ·)).length)).toFinset := by
  rw [moveAfterEdits_def]; dsimp only; split_ifs with hLe
  · rw [le_antisymm hLe hk, Nat.sub_self, List.take_zero, List.toFinset_nil, Finset.union_empty,
      List.take_length, Finset.sort_toFinset]; ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  · rfl

private theorem card_symmDiff_moveAfterEdits_succ_le (S₀ S₁ : Finset ℕ) (k : ℕ) :
    (symmDiff (moveAfterEdits S₀ S₁ k) (moveAfterEdits S₀ S₁ (k + 1))).card ≤ 1 := by
  let rems := (S₀ \ S₁).sort (· ≤ ·); let adds := (S₁ \ S₀).sort (· ≤ ·)
  by_cases hk : k < rems.length
  · have h1 : moveAfterEdits S₀ S₁ k = S₀ \ (rems.take k).toFinset := by
      rw [moveAfterEdits_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hk.le h
    have h2 : moveAfterEdits S₀ S₁ (k + 1) = S₀ \ (rems.take (k + 1)).toFinset := by
      rw [moveAfterEdits_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
    rw [h1, h2, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
    refine (Finset.card_le_card (t := {rems[k]}) fun x ↦ ?_).trans_eq (Finset.card_singleton _)
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]; tauto
  · have hkGe : rems.length ≤ k := not_lt.mp hk
    rw [moveAfterEdits_of_ge_rems S₀ S₁ hkGe,
      moveAfterEdits_of_ge_rems S₀ S₁ (Nat.le_succ_of_le hkGe),
      show k + 1 - rems.length = (k - rems.length) + 1 by omega]
    let j := k - rems.length
    change (symmDiff ((S₀ ∩ S₁) ∪ (adds.take j).toFinset)
      ((S₀ ∩ S₁) ∪ (adds.take (j + 1)).toFinset)).card ≤ 1
    by_cases hj : j < adds.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
      refine (Finset.card_le_card (t := {adds[j]}) fun x ↦ ?_).trans_eq (Finset.card_singleton _)
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_symmDiff, Finset.mem_union, Finset.mem_singleton]; tauto
    · rw [List.take_of_length_le (by omega : adds.length ≤ j + 1),
        List.take_of_length_le (by omega : adds.length ≤ j)]; simp

/-- Advancing the removal-first transition by `d` edits changes at most `d` items. -/
theorem card_symmDiff_moveAfterEdits_le (S₀ S₁ : Finset ℕ) (k : ℕ) :
    ∀ d : ℕ, (symmDiff (moveAfterEdits S₀ S₁ k) (moveAfterEdits S₀ S₁ (k + d))).card ≤ d
  | 0 => by simp
  | d + 1 => by
      rw [← Nat.add_assoc]
      have hSub : symmDiff (moveAfterEdits S₀ S₁ k) (moveAfterEdits S₀ S₁ (k + d + 1)) ⊆
          symmDiff (moveAfterEdits S₀ S₁ k) (moveAfterEdits S₀ S₁ (k + d)) ∪
            symmDiff (moveAfterEdits S₀ S₁ (k + d)) (moveAfterEdits S₀ S₁ (k + d + 1)) := by
        intro x; simp only [Finset.mem_symmDiff, Finset.mem_union]
        by_cases hx : x ∈ moveAfterEdits S₀ S₁ (k + d) <;> tauto
      have hTri := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
      have := card_symmDiff_moveAfterEdits_le S₀ S₁ k d
      have := card_symmDiff_moveAfterEdits_succ_le S₀ S₁ (k + d); omega

/-- File played by ETC-$m$ at 0-indexed session `u` given commit target `S_hat`. -/
def etcScheduleFile (N s m n0 L : ℕ) (S_hat : Finset ℕ) (u : ℕ) : Finset ℕ :=
  let J := etcBatchCount N s; let n := exploreSessionsPerBatch n0 L
  if u < J * n then etcBatch N s (u / n)
  else moveAfterEdits (etcBatch N s (J - 1)) S_hat ((((u - J * n) / L) + 1) * m)
/-- Definitional unfolding lemma for `etcScheduleFile`. -/
theorem etcScheduleFile_def (N s m n0 L : ℕ) (S_hat : Finset ℕ) (u : ℕ) :
    etcScheduleFile N s m n0 L S_hat u =
      let J := etcBatchCount N s; let n := exploreSessionsPerBatch n0 L
      if u < J * n then etcBatch N s (u / n)
      else moveAfterEdits (etcBatch N s (J - 1)) S_hat ((((u - J * n) / L) + 1) * m) := by
  unfold etcScheduleFile; rfl

/-- During exploration (`u < J * n`), `etcScheduleFile` plays `etcBatch N s (u / n)`. -/
theorem etcScheduleFile_of_lt_explore {N s m n0 L u : ℕ} (S_hat : Finset ℕ)
    (hu : u < etcBatchCount N s * exploreSessionsPerBatch n0 L) :
    etcScheduleFile N s m n0 L S_hat u = etcBatch N s (u / exploreSessionsPerBatch n0 L) := by
  rw [etcScheduleFile_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h

/-- After exploration (`J * n ≤ u`), `etcScheduleFile` plays `moveAfterEdits`. -/
theorem etcScheduleFile_of_ge_explore {N s m n0 L u : ℕ} (S_hat : Finset ℕ)
    (hu : etcBatchCount N s * exploreSessionsPerBatch n0 L ≤ u) :
    etcScheduleFile N s m n0 L S_hat u = moveAfterEdits (etcBatch N s (etcBatchCount N s - 1))
      S_hat ((((u - etcBatchCount N s * exploreSessionsPerBatch n0 L) / L) + 1) * m) := by
  rw [etcScheduleFile_def]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)

/-- On `batchWindow n0 L j` (`j < J`), `etcScheduleFile` plays `etcBatch N s j`. -/
theorem etcScheduleFile_of_mem_batchWindow {N s m n0 L j u : ℕ} (S_hat : Finset ℕ)
    (hj : j < etcBatchCount N s) (hu : u ∈ batchWindow n0 L j) :
    etcScheduleFile N s m n0 L S_hat u = etcBatch N s j := by
  have huLt : u < etcBatchCount N s * exploreSessionsPerBatch n0 L :=
    lt_of_lt_of_le (mem_batchWindow_iff.mp hu).2 (Nat.mul_le_mul_right _ hj)
  rw [etcScheduleFile_of_lt_explore S_hat huLt]
  have hExp := exploreDesign_of_mem_batchWindow (N := N) (s := s) hj hu
  rwa [exploreDesign_def, ite_eq_left_iff.mpr fun h ↦ absurd huLt h] at hExp

/-- Once `u ≥ J * n + moveEpochs s nB m * L` and `S_hat.card ≤ nB`, `etcScheduleFile` equals
`S_hat`. -/
theorem etcScheduleFile_eq_commit {N s m n0 L nB u : ℕ} {S_hat : Finset ℕ}
    (hL : 1 ≤ L) (hm : 1 ≤ m) (hCard : S_hat.card ≤ nB)
    (hu : etcBatchCount N s * exploreSessionsPerBatch n0 L + moveEpochs s nB m * L ≤ u) :
    etcScheduleFile N s m n0 L S_hat u = S_hat := by
  let Jn := etcBatchCount N s * exploreSessionsPerBatch n0 L
  rw [etcScheduleFile_of_ge_explore S_hat (le_trans (Nat.le_add_right Jn _) hu)]
  refine moveAfterEdits_eq_target ?_
  have h1 : (etcBatch N s (etcBatchCount N s - 1) \ S_hat).card ≤ s :=
    (Finset.card_le_card Finset.sdiff_subset).trans (card_etcBatch_le N s _)
  have h2 : (S_hat \ etcBatch N s (etcBatchCount N s - 1)).card ≤ nB :=
    (Finset.card_le_card Finset.sdiff_subset).trans hCard
  have hDiv : moveEpochs s nB m ≤ (u - Jn) / L :=
    (Nat.le_div_iff_mul_le hL).mpr (by dsimp [Jn]; omega)
  exact (Nat.add_le_add h1 h2).trans
    ((le_moveEpochs_mul hm).trans (Nat.mul_le_mul_right m (Nat.le_succ_of_le hDiv)))

/-- Measurability of `etcScheduleFile` with respect to any measurable commit-file map. -/
theorem measurable_etcScheduleFile {Ω : Type*} [MeasurableSpace Ω] (N s m n0 L u : ℕ)
    {S_hat : Ω → Finset ℕ} (hS : Measurable S_hat) :
    Measurable fun ω ↦ etcScheduleFile N s m n0 L (S_hat ω) u :=
  (measurable_of_countable fun S ↦ etcScheduleFile N s m n0 L S u).comp hS

/-- Feasibility guarantee: when $B \ge 0$, costs are nonnegative, and `S_hat` is feasible for
`(B, N)`, every file played by `etcScheduleFile` is feasible for `(B, N)`. -/
theorem isFeasibleFile_etcScheduleFile {c : ℕ → ℝ} {N m n0 L : ℕ} {B : ℝ} {S_hat : Finset ℕ}
    (hB : 0 ≤ B) (hc : ∀ i, 0 ≤ c i) (hS_hat : IsFeasibleFile c B N S_hat) (u : ℕ) :
    IsFeasibleFile c B N
      (etcScheduleFile N (etcBatchSize m B (maxPoolCost c N)) m n0 L S_hat u) := by
  let s := etcBatchSize m B (maxPoolCost c N)
  rw [etcScheduleFile_def]; dsimp only; split_ifs
  · exact isFeasibleFile_etcBatch m hB (fun i _ ↦ hc i) _
  · rcases moveAfterEdits_subset (etcBatch N s (etcBatchCount N s - 1)) S_hat
        ((((u - etcBatchCount N s * exploreSessionsPerBatch n0 L) / L) + 1) * m) with hSub | hSub
    · exact (isFeasibleFile_etcBatch m hB (fun i _ ↦ hc i) _).subset_of_subset hc hSub
    · exact hS_hat.subset_of_subset hc hSub

/-- Symmetric-difference edit count at 0-indexed session `u` from initial file `∅`. -/
def stepEditCount (files : ℕ → Finset ℕ) : ℕ → ℕ
  | 0 => (files 0).card
  | u + 1 => (symmDiff (files u) (files (u + 1))).card
/-- Session-0 edit count `stepEditCount files 0 = (files 0).card`. -/
@[simp] theorem stepEditCount_zero (files : ℕ → Finset ℕ) :
    stepEditCount files 0 = (files 0).card := by unfold stepEditCount; rfl
/-- Transition edit count `stepEditCount files (u + 1) = |files u ∆ files (u + 1)|`. -/
@[simp] theorem stepEditCount_succ (files : ℕ → Finset ℕ) (u : ℕ) :
    stepEditCount files (u + 1) = (symmDiff (files u) (files (u + 1))).card := by
  unfold stepEditCount; rfl

/-- Congruence of epoch edit counts when two file trajectories agree on `[0, T)`. -/
theorem sum_epoch_stepEditCount_congr {L T e : ℕ} {files₁ files₂ : ℕ → Finset ℕ}
    (hEq : ∀ u < T, files₁ u = files₂ u) :
    ∑ u ∈ (Finset.range T).filter (fun u ↦ epochOfSession L u = e), stepEditCount files₁ u =
      ∑ u ∈ (Finset.range T).filter (fun u ↦ epochOfSession L u = e), stepEditCount files₂ u := by
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huLt : u < T := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
  cases u with
  | zero => simp [hEq 0 huLt]
  | succ v => simp [hEq v (Nat.lt_of_succ_lt huLt), hEq (v + 1) huLt]

private theorem etcScheduleFile_eq_of_div_eq {N s m n0 L u v : ℕ} (hL : 1 ≤ L)
    (S_hat : Finset ℕ) (hDiv : u / L = v / L) :
    etcScheduleFile N s m n0 L S_hat u = etcScheduleFile N s m n0 L S_hat v := by
  let J := etcBatchCount N s; let eExp := exploreEpochs n0 L; let n := exploreSessionsPerBatch n0 L
  have hJn : J * n = (J * eExp) * L := by dsimp [n]; rw [exploreSessionsPerBatch_def]; ring
  have hIff : u < J * n ↔ v < J * n := by
    rw [hJn, ← Nat.div_lt_iff_lt_mul hL, ← Nat.div_lt_iff_lt_mul hL, hDiv]
  by_cases hu : u < J * n
  · have hv : v < J * n := hIff.mp hu
    rw [etcScheduleFile_of_lt_explore S_hat hu, etcScheduleFile_of_lt_explore S_hat hv]
    have hDivN : ∀ w, w / n = (w / L) / eExp := fun w ↦ by
      rw [show n = L * eExp by dsimp [n]; rw [exploreSessionsPerBatch_def, mul_comm],
        Nat.div_div_eq_div_mul]
    rw [hDivN u, hDivN v, hDiv]
  · have hv : ¬ v < J * n := fun h ↦ hu (hIff.mpr h)
    rw [etcScheduleFile_of_ge_explore S_hat (not_lt.mp hu),
      etcScheduleFile_of_ge_explore S_hat (not_lt.mp hv)]
    have hSub : ∀ w, J * n ≤ w → (w - J * n) / L = w / L - J * eExp := fun w hw ↦ by
      have hAdd : (w - (J * eExp) * L) + (J * eExp) * L = w := Nat.sub_add_cancel (hJn ▸ hw)
      have hEq := congrArg (· / L) hAdd; rw [Nat.add_mul_div_right _ _ hL] at hEq
      rw [hJn, ← hEq, Nat.add_sub_cancel_right]
    dsimp [J, n] at hSub; rw [hSub u (not_lt.mp hu), hSub v (not_lt.mp hv), hDiv]

private theorem etcBatch_eq_empty_of_etcBatchCount_eq_zero {N s : ℕ}
    (hJ : etcBatchCount N s = 0) : etcBatch N s 0 = ∅ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [etcBatch_def]
  · have hN : N = 0 := by have := le_etcBatchCount_mul (N := N) hs; rw [hJ, zero_mul] at this; omega
    subst hN; simp [etcBatch_def]

/-- Per-epoch `m`-edit cap guarantee for `etcScheduleFile`: whenever $L \ge 1$, $n_0 \ge 1$, and
$2 s \le m$, the total symmetric-difference edits within every epoch `e ≥ 1` are at most `m`. -/
theorem epoch_edits_etcScheduleFile_le {N s m n0 L T : ℕ} (hL : 1 ≤ L) (hn0 : 1 ≤ n0)
    (hs : 2 * s ≤ m) (S_hat : Finset ℕ) {e : ℕ} (he : 1 ≤ e) :
    ∑ u ∈ (Finset.range T).filter (fun u ↦ epochOfSession L u = e),
      stepEditCount (etcScheduleFile N s m n0 L S_hat) u ≤ m := by
  let files := etcScheduleFile N s m n0 L S_hat
  let J := etcBatchCount N s; let eExp := exploreEpochs n0 L; let n := exploreSessionsPerBatch n0 L
  have hnPos : 1 ≤ n := Nat.mul_pos (one_le_exploreEpochs hn0 hL) hL
  let u₀ := (e - 1) * L; let epSet := (Finset.range T).filter fun u ↦ epochOfSession L u = e
  have hZero : ∀ u ∈ epSet, u ≠ u₀ → stepEditCount files u = 0 := fun u hu hne ↦ by
    have hEp : u / L + 1 = e := by
      simpa [epSet, epochOfSession_def] using (Finset.mem_filter.mp hu).2
    have huGe : u₀ ≤ u := by
      dsimp [u₀]; rw [show e - 1 = u / L by omega, mul_comm]; exact Nat.mul_div_le u L
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    have hvLt : v < ((e - 1) + 1) * L := by
      have : v + 1 < ((e - 1) + 1) * L := (Nat.div_lt_iff_lt_mul hL).mp (by omega); omega
    have hvEq : v / L = e - 1 := le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr hvLt))
      ((Nat.le_div_iff_mul_le hL).mpr (by dsimp [u₀] at huGe hne; omega))
    rw [stepEditCount_succ]; dsimp only [files]
    rw [etcScheduleFile_eq_of_div_eq hL S_hat (by omega : v / L = (v + 1) / L)]; simp
  have hSumLe : ∑ u ∈ epSet, stepEditCount files u ≤ stepEditCount files u₀ := by
    by_cases hMem : u₀ ∈ epSet
    · rw [Finset.sum_eq_single u₀ (fun u hu hne ↦ hZero u hu hne) fun hAbs ↦ absurd hMem hAbs]
    · rw [Finset.sum_eq_zero fun u hu ↦ hZero u hu fun hEq ↦ hMem (hEq ▸ hu)]; exact Nat.zero_le _
  refine hSumLe.trans ?_
  have hJn : J * n = (J * eExp) * L := by dsimp [n]; rw [exploreSessionsPerBatch_def]; ring
  rcases Nat.eq_zero_or_pos (e - 1) with he0 | hePos
  · have hu0 : u₀ = 0 := by dsimp [u₀]; rw [he0, zero_mul]
    rw [hu0, stepEditCount_zero]; dsimp only [files]
    by_cases h0Lt : 0 < J * n
    · rw [etcScheduleFile_of_lt_explore S_hat h0Lt, Nat.zero_div]
      exact (card_etcBatch_le N s 0).trans (by omega : s ≤ m)
    · have hJ0 : etcBatchCount N s = 0 := by
        dsimp [J] at h0Lt; rcases Nat.eq_zero_or_pos (etcBatchCount N s) with hJ | hJ
        · exact hJ
        · exact absurd (Nat.mul_pos hJ hnPos) h0Lt
      rw [etcScheduleFile_of_ge_explore S_hat (not_lt.mp h0Lt), hJ0, Nat.zero_sub,
        etcBatch_eq_empty_of_etcBatchCount_eq_zero hJ0]
      simp only [Nat.zero_sub, zero_mul, Nat.zero_div, zero_add, one_mul]
      have hEqEmpty : moveAfterEdits ∅ S_hat m =
          symmDiff (moveAfterEdits ∅ S_hat 0) (moveAfterEdits ∅ S_hat (0 + m)) := by
        rw [moveAfterEdits_zero, zero_add]; ext x; simp [Finset.mem_symmDiff]
      rw [hEqEmpty]; exact card_symmDiff_moveAfterEdits_le ∅ S_hat 0 m
  · obtain ⟨v, hv⟩ : ∃ v, u₀ = v + 1 := ⟨u₀ - 1, by dsimp [u₀]; have := Nat.mul_pos hePos hL; omega⟩
    rw [hv, stepEditCount_succ]
    rcases lt_trichotomy (e - 1) (J * eExp) with hLt | hEq | hGt
    · have hu0Lt : v + 1 < J * n := by
        dsimp [u₀] at hv; rw [← hv, hJn]; exact Nat.mul_lt_mul_of_pos_right hLt hL
      have hvLt : v < J * n := Nat.lt_of_succ_lt hu0Lt
      dsimp only [files]
      rw [etcScheduleFile_of_lt_explore S_hat hvLt, etcScheduleFile_of_lt_explore S_hat hu0Lt]
      have hSub : symmDiff (etcBatch N s (v / n)) (etcBatch N s ((v + 1) / n)) ⊆
          etcBatch N s (v / n) ∪ etcBatch N s ((v + 1) / n) := by
        intro x; simp only [Finset.mem_symmDiff, Finset.mem_union]; tauto
      exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add (card_etcBatch_le _ _ _) (card_etcBatch_le _ _ _)).trans
          (by omega : s + s ≤ m)))
    · have hu0Eq : v + 1 = J * n := by dsimp [u₀] at hv; rw [← hv, hEq, ← hJn]
      have hvLt : v < J * n := by omega
      have hJPos : 1 ≤ J := by
        rcases Nat.eq_zero_or_pos J with h0 | hP <;> [exfalso; exact hP]; simp [h0] at hu0Eq
      have hLo : (J - 1) * n ≤ v := by
        have hMul := congrArg (· * n) (Nat.sub_add_cancel hJPos); rw [add_mul, one_mul] at hMul
        omega
      have hvBatch : v / n = J - 1 := le_antisymm
        (Nat.le_of_lt_succ (by have := (Nat.div_lt_iff_lt_mul hnPos).mpr hvLt; omega))
        ((Nat.le_div_iff_mul_le hnPos).mpr hLo)
      dsimp only [files]
      rw [etcScheduleFile_of_lt_explore S_hat hvLt,
        etcScheduleFile_of_ge_explore S_hat (le_of_eq hu0Eq.symm)]
      change (symmDiff (etcBatch N s (v / n)) (moveAfterEdits (etcBatch N s (J - 1)) S_hat
        ((((v + 1 - J * n) / L) + 1) * m))).card ≤ m
      rw [hvBatch, hu0Eq, Nat.sub_self, Nat.zero_div, zero_add, one_mul]
      simpa using card_symmDiff_moveAfterEdits_le (etcBatch N s (J - 1)) S_hat 0 m
    · let r := e - 1 - J * eExp; have hrPos : 1 ≤ r := by dsimp [r]; omega
      have hu0Eq : v + 1 = J * n + r * L := by
        dsimp [u₀] at hv; rw [← hv, hJn, ← add_mul, show J * eExp + r = e - 1 by dsimp [r]; omega]
      have hvGe : J * n ≤ v := by have := Nat.le_mul_of_pos_left L hrPos; omega
      have hvSub : (v - J * n) / L + 1 = r := by
        have hrMul : (r - 1) * L + L = r * L := by
          have := congrArg (· * L) (Nat.sub_add_cancel hrPos); rwa [add_mul, one_mul] at this
        have hEqV : v - J * n = L * (r - 1) + (L - 1) := by rw [mul_comm L (r - 1)]; omega
        rw [hEqV, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega : L - 1 < L)]; omega
      have hu0Sub : (v + 1 - J * n) / L + 1 = r + 1 := by
        rw [hu0Eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hL]
      dsimp only [files]
      rw [etcScheduleFile_of_ge_explore S_hat hvGe,
        etcScheduleFile_of_ge_explore S_hat (Nat.le_succ_of_le hvGe)]
      change (symmDiff (moveAfterEdits (etcBatch N s (J - 1)) S_hat
          ((((v - J * n) / L) + 1) * m))
        (moveAfterEdits (etcBatch N s (J - 1)) S_hat
          ((((v + 1 - J * n) / L) + 1) * m))).card ≤ m
      rw [hvSub, hu0Sub, Nat.succ_mul]
      exact card_symmDiff_moveAfterEdits_le (etcBatch N s (J - 1)) S_hat (r * m) m

/-- Strict exploration session upper bound $J n < J (n_0 + L)$ when $J, L \ge 1$. -/
theorem mul_exploreSessionsPerBatch_lt {J n0 L : ℕ} (hJ : 1 ≤ J) (hL : 1 ≤ L) :
    J * exploreSessionsPerBatch n0 L < J * (n0 + L) :=
  Nat.mul_lt_mul_of_pos_left (exploreSessionsPerBatch_lt_add n0 hL) hJ

/-- Session-count decomposition bound:
$J n + \mathrm{moveEpochs} \cdot L \le L (J + \mathrm{moveEpochs}) + J n_0$. -/
theorem explore_add_move_sessions_le (J n0 L moveEp : ℕ) :
    J * exploreSessionsPerBatch n0 L + moveEp * L ≤ L * (J + moveEp) + J * n0 := by
  have hLe : exploreSessionsPerBatch n0 L ≤ L + n0 := by
    rw [exploreSessionsPerBatch_def, exploreEpochs_def]
    have := Nat.div_mul_le_self (n0 + L - 1) L; omega
  calc
    J * exploreSessionsPerBatch n0 L + moveEp * L
        ≤ J * (L + n0) + moveEp * L := Nat.add_le_add_right (Nat.mul_le_mul_left J hLe) _
    _ = L * (J + moveEp) + J * n0 := by ring

end Papers.arxiv_2610_11007
