module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas H. Barbara, Ruigang Wang, Ian R.
   Manchester, "Learning Over Contracting and Lipschitz Closed-Loops for Partially-Observed
   Nonlinear Systems (Extended Version)", arXiv:2304.06193 (v1),
   https://arxiv.org/abs/2304.06193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Signals, Norms, and Dynamical System Definitions (`arXiv:2304.06193v1`)

This module formalizes Section I-D (Notation) and Section I-E (Definitions 1–3) of:
* Nicholas H. Barbara, Ruigang Wang, and Ian R. Manchester,
  *"Learning Over Contracting and Lipschitz Closed-Loops for Partially-Observed Nonlinear Systems
  (Extended Version)"*, `arXiv:2304.06193v1` (2023).

## Main declarations
* `Euc`, `Signal`, `vecPair`, `vecFst`, `vecSnd`, `vecTriple`, `vecPairSignal`: Euclidean spaces,
  `ℓ_{2e}^n` signal sequences, and norm-preserving Euclidean vector stacking.
* `truncNorm`, `InL2`, `l2Norm`, `IsBoundedSignal`: truncated `ℓ_2` norm `‖x‖_T`, `ℓ_2`
  square-summable sequences, and bounded signals.
* `IsLipschitzMapWith`, `IsLipschitzMap`: Lipschitz continuous maps on normed spaces.
* `System`, `IsContracting`, `IsContractingWithTransientsAt`, `IsContractingWithTransients`,
  `IsLipschitzSystemWith`, `IsLipschitzSystem`, `HasIncrementalL2Gain`: discrete-time dynamical
  systems (`eqn:generic-system`) and Definitions 1–3.
-/

public section

namespace Papers.arxiv_2304_06193

open scoped NNReal

/-! ## Section I-D: Euclidean Spaces, Signal Spaces `ℓ_{2e}^n`, `ℓ_2`, and Truncated Norms -/

/-- Canonical Euclidean space `ℝ^n` equipped with the standard Euclidean `ℓ_2` norm. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Canonical linear isometry equivalence between `ℝ^{n+m}` and the `ℓ_2` product `ℝ^n ×₂ ℝ^m`. -/
noncomputable def eucAddEquivProdLp (n m : ℕ) :
    Euc (n + m) ≃ₗᵢ[ℝ] WithLp 2 (Euc n × Euc m) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin n ⊕ Fin m => ℝ))

/-- Stack two Euclidean vectors `x ∈ ℝ^n` and `y ∈ ℝ^m` into `(x^⊤, y^⊤)^⊤ ∈ ℝ^{n+m}`. -/
noncomputable def vecPair {n m : ℕ} (x : Euc n) (y : Euc m) : Euc (n + m) :=
  (eucAddEquivProdLp n m).symm (WithLp.toLp 2 (x, y))

/-- Extract the first `n` coordinates of a stacked vector in `ℝ^{n+m}`. -/
noncomputable def vecFst {n m : ℕ} (z : Euc (n + m)) : Euc n :=
  (WithLp.ofLp (eucAddEquivProdLp n m z)).1

/-- Extract the last `m` coordinates of a stacked vector in `ℝ^{n+m}`. -/
noncomputable def vecSnd {n m : ℕ} (z : Euc (n + m)) : Euc m :=
  (WithLp.ofLp (eucAddEquivProdLp n m z)).2

@[simp]
theorem vecFst_vecPair {n m : ℕ} (x : Euc n) (y : Euc m) :
    vecFst (vecPair x y) = x := by
  simp [vecFst, vecPair]

@[simp]
theorem vecSnd_vecPair {n m : ℕ} (x : Euc n) (y : Euc m) :
    vecSnd (vecPair x y) = y := by
  simp [vecSnd, vecPair]

@[simp]
theorem vecPair_vecFst_vecSnd {n m : ℕ} (z : Euc (n + m)) :
    vecPair (vecFst z) (vecSnd z) = z :=
  (eucAddEquivProdLp n m).symm_apply_apply z

@[simp]
theorem vecPair_zero {n m : ℕ} :
    vecPair (0 : Euc n) (0 : Euc m) = 0 := by
  change (eucAddEquivProdLp n m).symm 0 = 0
  exact map_zero _

@[simp]
theorem vecFst_zero {n m : ℕ} :
    vecFst (0 : Euc (n + m)) = 0 := by
  simp [vecFst]

@[simp]
theorem vecSnd_zero {n m : ℕ} :
    vecSnd (0 : Euc (n + m)) = 0 := by
  simp [vecSnd]

theorem vecPair_add {n m : ℕ} (x₁ x₂ : Euc n) (y₁ y₂ : Euc m) :
    vecPair (x₁ + x₂) (y₁ + y₂) = vecPair x₁ y₁ + vecPair x₂ y₂ := by
  change (eucAddEquivProdLp n m).symm (WithLp.toLp 2 (x₁, y₁) + WithLp.toLp 2 (x₂, y₂)) = _
  exact map_add _ _ _

theorem vecPair_sub {n m : ℕ} (x₁ x₂ : Euc n) (y₁ y₂ : Euc m) :
    vecPair (x₁ - x₂) (y₁ - y₂) = vecPair x₁ y₁ - vecPair x₂ y₂ := by
  change (eucAddEquivProdLp n m).symm (WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)) = _
  exact map_sub _ _ _

@[simp]
theorem vecFst_add {n m : ℕ} (z₁ z₂ : Euc (n + m)) :
    vecFst (z₁ + z₂) = vecFst z₁ + vecFst z₂ := by
  have h : eucAddEquivProdLp n m (z₁ + z₂) =
      eucAddEquivProdLp n m z₁ + eucAddEquivProdLp n m z₂ := map_add _ _ _
  simp [vecFst, h]

@[simp]
theorem vecSnd_add {n m : ℕ} (z₁ z₂ : Euc (n + m)) :
    vecSnd (z₁ + z₂) = vecSnd z₁ + vecSnd z₂ := by
  have h : eucAddEquivProdLp n m (z₁ + z₂) =
      eucAddEquivProdLp n m z₁ + eucAddEquivProdLp n m z₂ := map_add _ _ _
  simp [vecSnd, h]

@[simp]
theorem vecFst_sub {n m : ℕ} (z₁ z₂ : Euc (n + m)) :
    vecFst (z₁ - z₂) = vecFst z₁ - vecFst z₂ := by
  have h : eucAddEquivProdLp n m (z₁ - z₂) =
      eucAddEquivProdLp n m z₁ - eucAddEquivProdLp n m z₂ := map_sub _ _ _
  simp [vecFst, h]

@[simp]
theorem vecSnd_sub {n m : ℕ} (z₁ z₂ : Euc (n + m)) :
    vecSnd (z₁ - z₂) = vecSnd z₁ - vecSnd z₂ := by
  have h : eucAddEquivProdLp n m (z₁ - z₂) =
      eucAddEquivProdLp n m z₁ - eucAddEquivProdLp n m z₂ := map_sub _ _ _
  simp [vecSnd, h]

theorem norm_vecPair_sq {n m : ℕ} (x : Euc n) (y : Euc m) :
    ‖vecPair x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [vecPair, LinearIsometryEquiv.norm_map]
  exact WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, y))

theorem norm_sq_eq_vecFst_add_vecSnd {n m : ℕ} (z : Euc (n + m)) :
    ‖z‖ ^ 2 = ‖vecFst z‖ ^ 2 + ‖vecSnd z‖ ^ 2 := by
  conv_lhs => rw [← vecPair_vecFst_vecSnd z]
  exact norm_vecPair_sq (vecFst z) (vecSnd z)

theorem norm_vecFst_le {n m : ℕ} (z : Euc (n + m)) :
    ‖vecFst z‖ ≤ ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (vecFst z)), ← Real.sqrt_sq (norm_nonneg z)]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_eq_vecFst_add_vecSnd]
  linarith [sq_nonneg ‖vecSnd z‖]

theorem norm_vecSnd_le {n m : ℕ} (z : Euc (n + m)) :
    ‖vecSnd z‖ ≤ ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (vecSnd z)), ← Real.sqrt_sq (norm_nonneg z)]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_eq_vecFst_add_vecSnd]
  linarith [sq_nonneg ‖vecFst z‖]

theorem norm_vecPair_le_add {n m : ℕ} (x : Euc n) (y : Euc m) :
    ‖vecPair x y‖ ≤ ‖x‖ + ‖y‖ := by
  have hpos : 0 ≤ ‖x‖ + ‖y‖ := add_nonneg (norm_nonneg x) (norm_nonneg y)
  rw [← Real.sqrt_sq (norm_nonneg (vecPair x y)), ← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  rw [norm_vecPair_sq]
  nlinarith [norm_nonneg x, norm_nonneg y]

theorem norm_vecPair_zero_left {n m : ℕ} (b : Euc m) :
    ‖vecPair (0 : Euc n) b‖ = ‖b‖ := by
  have hsq : ‖vecPair (0 : Euc n) b‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [norm_vecPair_sq, norm_zero]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg b), hsq]

theorem norm_vecPair_zero_right {m₁ m₂ : ℕ} (a : Euc m₁) :
    ‖vecPair a (0 : Euc m₂)‖ = ‖a‖ := by
  have hsq : ‖vecPair a (0 : Euc m₂)‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [norm_vecPair_sq, norm_zero]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg a), hsq]

theorem norm_vecPair_sub_same_right {m₁ m₂ : ℕ} (u₁ u₂ : Euc m₁) (r : Euc m₂) :
    ‖vecPair u₁ r - vecPair u₂ r‖ = ‖u₁ - u₂‖ := by
  rw [← vecPair_sub, sub_self, norm_vecPair_zero_right]

theorem norm_vecPair_sub_same_left {m₁ m₂ : ℕ} (r : Euc m₁) (u₁ u₂ : Euc m₂) :
    ‖vecPair r u₁ - vecPair r u₂‖ = ‖u₁ - u₂‖ := by
  rw [← vecPair_sub, sub_self, norm_vecPair_zero_left]

/-- Stack three Euclidean vectors `x ∈ ℝ^n`, `y ∈ ℝ^m`, `z ∈ ℝ^q` into `ℝ^{(n+m)+q}`. -/
noncomputable def vecTriple {n m q : ℕ} (x : Euc n) (y : Euc m) (z : Euc q) :
    Euc (n + m + q) :=
  vecPair (vecPair x y) z

theorem vecTriple_def {n m q : ℕ} (x : Euc n) (y : Euc m) (z : Euc q) :
    vecTriple x y z = vecPair (vecPair x y) z := by rfl

@[simp]
theorem vecFst_vecTriple {n m q : ℕ} (x : Euc n) (y : Euc m) (z : Euc q) :
    vecFst (vecTriple x y z) = vecPair x y := by
  simp [vecTriple_def]

@[simp]
theorem vecSnd_vecTriple {n m q : ℕ} (x : Euc n) (y : Euc m) (z : Euc q) :
    vecSnd (vecTriple x y z) = z := by
  simp [vecTriple_def]

/-- Extended signal space `ℓ_{2e}^n = {x | x : ℕ → ℝ^n}` (Section I-D). -/
abbrev Signal (n : ℕ) : Type := ℕ → Euc n

/-- Stack two signals `x ∈ ℓ_{2e}^n` and `y ∈ ℓ_{2e}^m` pointwise into `ℓ_{2e}^{n+m}`. -/
noncomputable def vecPairSignal {n m : ℕ} (x : Signal n) (y : Signal m) : Signal (n + m) :=
  fun t => vecPair (x t) (y t)

theorem vecPairSignal_def {n m : ℕ} (x : Signal n) (y : Signal m) :
    vecPairSignal x y = fun t => vecPair (x t) (y t) := by rfl

@[simp]
theorem vecPairSignal_apply {n m : ℕ} (x : Signal n) (y : Signal m) (t : ℕ) :
    vecPairSignal x y t = vecPair (x t) (y t) := by rfl

/-- Stack three signals `x ∈ ℓ_{2e}^n`, `y ∈ ℓ_{2e}^m`, `z ∈ ℓ_{2e}^q` pointwise. -/
noncomputable def vecTripleSignal {n m q : ℕ} (x : Signal n) (y : Signal m) (z : Signal q) :
    Signal (n + m + q) :=
  fun t => vecTriple (x t) (y t) (z t)

theorem vecTripleSignal_def {n m q : ℕ} (x : Signal n) (y : Signal m) (z : Signal q) :
    vecTripleSignal x y z = fun t => vecTriple (x t) (y t) (z t) := by rfl

@[simp]
theorem vecTripleSignal_apply {n m q : ℕ} (x : Signal n) (y : Signal m) (z : Signal q) (t : ℕ) :
    vecTripleSignal x y z t = vecTriple (x t) (y t) (z t) := by rfl

/-- A signal `u ∈ ℓ_{2e}^m` is bounded if there exists `M > 0` such that `‖u_t‖ ≤ M` for all `t`. -/
def IsBoundedSignal {m : ℕ} (u : Signal m) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ t : ℕ, ‖u t‖ ≤ M

theorem isBoundedSignal_def {m : ℕ} (u : Signal m) :
    IsBoundedSignal u = ∃ M : ℝ, 0 < M ∧ ∀ t : ℕ, ‖u t‖ ≤ M := by rfl

/-- Truncated `ℓ_2` norm `‖x‖_T := √(∑_{t=0}^T |x_t|^2)` over `[0, T]` (Section I-D). -/
noncomputable def truncNorm {n : ℕ} (x : Signal n) (T : ℕ) : ℝ :=
  Real.sqrt (∑ t ∈ Finset.range (T + 1), ‖x t‖ ^ 2)

theorem truncNorm_def {n : ℕ} (x : Signal n) (T : ℕ) :
    truncNorm x T = Real.sqrt (∑ t ∈ Finset.range (T + 1), ‖x t‖ ^ 2) := by rfl

/-- Square-summable signal subset `ℓ_2 ⊂ ℓ_{2e}^n` (Section I-D). -/
def InL2 {n : ℕ} (x : Signal n) : Prop :=
  Summable (fun t : ℕ => ‖x t‖ ^ 2)

theorem inL2_def {n : ℕ} (x : Signal n) :
    InL2 x = Summable (fun t : ℕ => ‖x t‖ ^ 2) := by rfl

/-- The `ℓ_2` norm `‖x‖ := √(∑_{t=0}^∞ |x_t|^2)` of a sequence `x ∈ ℓ_{2e}^n`. -/
noncomputable def l2Norm {n : ℕ} (x : Signal n) : ℝ :=
  Real.sqrt (∑' t : ℕ, ‖x t‖ ^ 2)

theorem l2Norm_def {n : ℕ} (x : Signal n) :
    l2Norm x = Real.sqrt (∑' t : ℕ, ‖x t‖ ^ 2) := by rfl

theorem l2Norm_nonneg {n : ℕ} (x : Signal n) :
    0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

theorem truncNorm_nonneg {n : ℕ} (x : Signal n) (T : ℕ) :
    0 ≤ truncNorm x T :=
  Real.sqrt_nonneg _

theorem truncNorm_sq {n : ℕ} (x : Signal n) (T : ℕ) :
    truncNorm x T ^ 2 = ∑ t ∈ Finset.range (T + 1), ‖x t‖ ^ 2 := by
  rw [truncNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem truncNorm_le_l2Norm_of_inL2 {n : ℕ} {x : Signal n} (hx : InL2 x) (T : ℕ) :
    truncNorm x T ≤ l2Norm x := by
  rw [truncNorm_def, l2Norm_def]
  apply Real.sqrt_le_sqrt
  exact hx.sum_le_tsum (Finset.range (T + 1)) (fun t _ => sq_nonneg _)

@[simp]
theorem truncNorm_zero {n : ℕ} (T : ℕ) :
    truncNorm (0 : Signal n) T = 0 := by
  simp [truncNorm]

theorem truncNorm_neg {n : ℕ} (x : Signal n) (T : ℕ) :
    truncNorm (-x) T = truncNorm x T := by
  simp [truncNorm]

theorem truncNorm_sub_comm {n : ℕ} (x y : Signal n) (T : ℕ) :
    truncNorm (x - y) T = truncNorm (y - x) T := by
  have h : x - y = -(y - x) := by ext t; simp
  rw [h, truncNorm_neg]

/-- Auxiliary mapping viewing the truncation of `x` on `[0, T]` as an element of `PiLp 2`. -/
private noncomputable def toTruncPiLp {n : ℕ} (T : ℕ) (x : Signal n) :
    PiLp 2 (fun _ : Fin (T + 1) => Euc n) :=
  WithLp.toLp 2 (fun t : Fin (T + 1) => x t.val)

private theorem norm_toTruncPiLp {n : ℕ} (T : ℕ) (x : Signal n) :
    ‖toTruncPiLp T x‖ = truncNorm x T := by
  rw [PiLp.norm_eq_of_L2, truncNorm, ← Fin.sum_univ_eq_sum_range (fun t => ‖x t‖ ^ 2) (T + 1)]
  rfl

/-- Triangle (Minkowski) inequality for the truncated `ℓ_2` norm `‖x + y‖_T ≤ ‖x‖_T + ‖y‖_T`. -/
theorem truncNorm_add_le {n : ℕ} (x y : Signal n) (T : ℕ) :
    truncNorm (x + y) T ≤ truncNorm x T + truncNorm y T := by
  rw [← norm_toTruncPiLp T (x + y), ← norm_toTruncPiLp T x, ← norm_toTruncPiLp T y]
  have h : toTruncPiLp T (x + y) = toTruncPiLp T x + toTruncPiLp T y := rfl
  rw [h]
  exact norm_add_le _ _

theorem truncNorm_sub_triangle {n : ℕ} (x y z : Signal n) (T : ℕ) :
    truncNorm (x - z) T ≤ truncNorm (x - y) T + truncNorm (y - z) T := by
  have h : x - z = (x - y) + (y - z) := by
    funext t
    exact (sub_add_sub_cancel (x t) (y t) (z t)).symm
  rw [h]
  exact truncNorm_add_le (x - y) (y - z) T

theorem truncNorm_vecPairSignal_sq {n m : ℕ} (x : Signal n) (y : Signal m) (T : ℕ) :
    truncNorm (vecPairSignal x y) T ^ 2 = truncNorm x T ^ 2 + truncNorm y T ^ 2 := by
  rw [truncNorm_sq, truncNorm_sq, truncNorm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  exact norm_vecPair_sq (x t) (y t)

theorem truncNorm_vecFst_le {n m : ℕ} (z : Signal (n + m)) (T : ℕ) :
    truncNorm (fun t => vecFst (z t)) T ≤ truncNorm z T := by
  rw [truncNorm_def, truncNorm_def]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum (fun t _ => ?_)
  exact sq_le_sq' (by linarith [norm_nonneg (vecFst (z t)), norm_vecFst_le (z t)])
    (norm_vecFst_le (z t))

theorem truncNorm_vecSnd_le {n m : ℕ} (z : Signal (n + m)) (T : ℕ) :
    truncNorm (fun t => vecSnd (z t)) T ≤ truncNorm z T := by
  rw [truncNorm_def, truncNorm_def]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum (fun t _ => ?_)
  exact sq_le_sq' (by linarith [norm_nonneg (vecSnd (z t)), norm_vecSnd_le (z t)])
    (norm_vecSnd_le (z t))

theorem truncNorm_vecPairSignal_le_add {n m : ℕ} (x : Signal n) (y : Signal m) (T : ℕ) :
    truncNorm (vecPairSignal x y) T ≤ truncNorm x T + truncNorm y T := by
  have hpos : 0 ≤ truncNorm x T + truncNorm y T :=
    add_nonneg (truncNorm_nonneg x T) (truncNorm_nonneg y T)
  rw [← Real.sqrt_sq (truncNorm_nonneg (vecPairSignal x y) T), ← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  rw [truncNorm_vecPairSignal_sq]
  nlinarith [truncNorm_nonneg x T, truncNorm_nonneg y T]

theorem truncNorm_vecPair_zero_left {n m : ℕ} (u : Signal m) (T : ℕ) :
    truncNorm (fun t => vecPair (0 : Euc n) (u t)) T = truncNorm u T := by
  rw [truncNorm_def, truncNorm_def]
  congr 1
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [norm_vecPair_zero_left]

/-- A function `f : ℝ^n → ℝ^m` is Lipschitz continuous with constant `γ > 0` if
`‖f(a) - f(b)‖ ≤ γ ‖a - b‖` for all `a, b ∈ ℝ^n` (Section I-D). -/
def IsLipschitzMapWith {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    (γ : ℝ) (f : α → β) : Prop :=
  0 < γ ∧ ∀ a b : α, ‖f a - f b‖ ≤ γ * ‖a - b‖

theorem isLipschitzMapWith_def {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (γ : ℝ) (f : α → β) :
    IsLipschitzMapWith γ f = (0 < γ ∧ ∀ a b : α, ‖f a - f b‖ ≤ γ * ‖a - b‖) := by rfl

/-- A function `f : ℝ^n → ℝ^m` is Lipschitz continuous if there exists `γ ∈ ℝ⁺` such that
`‖f(a) - f(b)‖ ≤ γ ‖a - b‖` for all `a, b ∈ ℝ^n` (Section I-D). -/
def IsLipschitzMap {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    (f : α → β) : Prop :=
  ∃ γ : ℝ, IsLipschitzMapWith γ f

theorem isLipschitzMap_def {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (f : α → β) :
    IsLipschitzMap f = ∃ γ : ℝ, IsLipschitzMapWith γ f := by rfl

/-- Equivalence between `IsLipschitzMap` and Mathlib's `LipschitzWith`. -/
theorem isLipschitzMap_iff_exists_lipschitzWith
    {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β] (f : α → β) :
    IsLipschitzMap f ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  constructor
  · rintro ⟨γ, hγ, hf⟩
    refine ⟨Real.toNNReal γ, ?_⟩
    rw [lipschitzWith_iff_norm_sub_le]
    intro a b
    rw [Real.coe_toNNReal γ (le_of_lt hγ)]
    exact hf a b
  · rintro ⟨K, hK⟩
    rw [lipschitzWith_iff_norm_sub_le] at hK
    refine ⟨max (K : ℝ) 1, by positivity, fun a b => ?_⟩
    calc ‖f a - f b‖ ≤ (K : ℝ) * ‖a - b‖ := hK a b
      _ ≤ max (K : ℝ) 1 * ‖a - b‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Pointwise application of a Lipschitz function with bound `γ` scales `truncNorm`
by at most `γ`. -/
theorem truncNorm_comp_lipschitz_le {n m : ℕ} {g : Euc n → Euc m} {γ : ℝ}
    (hg : IsLipschitzMapWith γ g) (x₁ x₂ : Signal n) (T : ℕ) :
    truncNorm (fun t => g (x₁ t) - g (x₂ t)) T ≤ γ * truncNorm (x₁ - x₂) T := by
  rcases hg with ⟨hγ, hg⟩
  have hγ0 : 0 ≤ γ := le_of_lt hγ
  rw [truncNorm_def, truncNorm_def, ← Real.sqrt_sq hγ0, ← Real.sqrt_mul (sq_nonneg γ)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun t _ => ?_)
  have h1 : ‖g (x₁ t) - g (x₂ t)‖ ≤ γ * ‖x₁ t - x₂ t‖ := hg (x₁ t) (x₂ t)
  calc ‖g (x₁ t) - g (x₂ t)‖ ^ 2 ≤ (γ * ‖x₁ t - x₂ t‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (g (x₁ t) - g (x₂ t))]) h1
    _ = γ ^ 2 * ‖(x₁ - x₂) t‖ ^ 2 := by rw [Pi.sub_apply]; ring

/-- Partial geometric sum bound `∑_{t=0}^N r^t ≤ 1 / (1 - r)` for `r ∈ [0, 1)`. -/
theorem sum_geom_range_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (N : ℕ) :
    (∑ t ∈ Finset.range (N + 1), r ^ t) ≤ 1 / (1 - r) := by
  have hsub : 0 < 1 - r := sub_pos.mpr hr₁
  have hsub_ne : 1 - r ≠ 0 := ne_of_gt hsub
  have hid : ∀ k : ℕ,
      (∑ t ∈ Finset.range (k + 1), r ^ t) + r ^ (k + 1) / (1 - r) = 1 / (1 - r) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one]
      field_simp [hsub_ne]
      ring
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc, ← ih]
      congr 1
      rw [pow_succ' r (k + 1)]
      field_simp [hsub_ne]
      ring
  have hnonneg : 0 ≤ r ^ (N + 1) / (1 - r) :=
    div_nonneg (pow_nonneg hr₀ (N + 1)) (le_of_lt hsub)
  linarith [hid N]

/-- If `‖w_t‖ ≤ B α^t` for all `t ∈ ℕ` with `B ≥ 0` and `α ∈ [0, 1)`, then the truncated `ℓ_2`
norm satisfies `‖w‖_T ≤ B / √(1 - α^2)` uniformly for all `T ∈ ℕ` (`proof.tex` line 174). -/
theorem truncNorm_le_of_exp_decay {n : ℕ} {w : Signal n} {B α : ℝ}
    (hB : 0 ≤ B) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hw : ∀ t : ℕ, ‖w t‖ ≤ B * α ^ t) (T : ℕ) :
    truncNorm w T ≤ B / Real.sqrt (1 - α ^ 2) := by
  have hα2_nonneg : 0 ≤ α ^ 2 := sq_nonneg α
  have hα2_lt : α ^ 2 < 1 := by nlinarith
  have h1m : 0 < 1 - α ^ 2 := sub_pos.mpr hα2_lt
  have hrhs_nonneg : 0 ≤ B / Real.sqrt (1 - α ^ 2) := by positivity
  rw [← Real.sqrt_sq (truncNorm_nonneg w T), ← Real.sqrt_sq hrhs_nonneg]
  apply Real.sqrt_le_sqrt
  rw [truncNorm_sq]
  have hsum_le :
      (∑ t ∈ Finset.range (T + 1), ‖w t‖ ^ 2) ≤
        B ^ 2 * (∑ t ∈ Finset.range (T + 1), (α ^ 2) ^ t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun t _ => ?_)
    have hba : 0 ≤ B * α ^ t := mul_nonneg hB (pow_nonneg hα₀ t)
    have h1 : ‖w t‖ ^ 2 ≤ (B * α ^ t) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (w t)]) (hw t)
    calc ‖w t‖ ^ 2
        ≤ (B * α ^ t) ^ 2 := h1
      _ = B ^ 2 * (α ^ 2) ^ t := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 t]
  calc (∑ t ∈ Finset.range (T + 1), ‖w t‖ ^ 2)
      ≤ B ^ 2 * (∑ t ∈ Finset.range (T + 1), (α ^ 2) ^ t) := hsum_le
    _ ≤ B ^ 2 * (1 / (1 - α ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_geom_range_le hα2_nonneg hα2_lt T) (sq_nonneg B)
    _ = (B / Real.sqrt (1 - α ^ 2)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt h1m)]
        ring

/-! ## Section I-E: Discrete-Time Dynamical Systems and Definitions 1–3 -/

/-- A discrete-time nonlinear dynamical system `𝒯` (Equation 1, `eqn:generic-system`):
`x_{t+1} = f(x_t, u_t)` and `y_t = h(x_t, u_t)` with state `x_t ∈ ℝ^n`, input `u_t ∈ ℝ^m`,
and output `y_t ∈ ℝ^p`. -/
structure System (n m p : ℕ) where
  /-- State transition function `f : ℝ^n → ℝ^m → ℝ^n`. -/
  f : Euc n → Euc m → Euc n
  /-- Output measurement function `h : ℝ^n → ℝ^m → ℝ^p`. -/
  h : Euc n → Euc m → Euc p

namespace System

variable {n m p : ℕ}

/-- State trajectory `x ∈ ℓ_{2e}^n` of system `T` starting from initial state `x₀ ∈ ℝ^n` under
input sequence `u ∈ ℓ_{2e}^m`. -/
def stateTraj (T : System n m p) (x₀ : Euc n) (u : Signal m) : Signal n
  | 0 => x₀
  | t + 1 => T.f (T.stateTraj x₀ u t) (u t)

@[simp]
theorem stateTraj_zero (T : System n m p) (x₀ : Euc n) (u : Signal m) :
    T.stateTraj x₀ u 0 = x₀ := by rfl

@[simp]
theorem stateTraj_succ (T : System n m p) (x₀ : Euc n) (u : Signal m) (t : ℕ) :
    T.stateTraj x₀ u (t + 1) = T.f (T.stateTraj x₀ u t) (u t) := by rfl

/-- Output trajectory `y ∈ ℓ_{2e}^p` of system `T` starting from initial state `x₀ ∈ ℝ^n` under
input sequence `u ∈ ℓ_{2e}^m`. -/
def outputTraj (T : System n m p) (x₀ : Euc n) (u : Signal m) : Signal p :=
  fun t => T.h (T.stateTraj x₀ u t) (u t)

theorem outputTraj_def (T : System n m p) (x₀ : Euc n) (u : Signal m) :
    T.outputTraj x₀ u = fun t => T.h (T.stateTraj x₀ u t) (u t) := by rfl

@[simp]
theorem outputTraj_apply (T : System n m p) (x₀ : Euc n) (u : Signal m) (t : ℕ) :
    T.outputTraj x₀ u t = T.h (T.stateTraj x₀ u t) (u t) := by rfl

end System

/-- **Definition 1 (`dfn:contraction`, Contraction)**:
A system `T` is contracting if there exists a smooth (continuously differentiable, `C^1`) function
`V : ℝ^n × ℝ^n → ℝ` and constants `c₂ ≥ c₁ > 0` and `α ∈ [0, 1)` which, for any fixed input
sequence `u ∈ ℓ_{2e}^m` and any two initial states `x₀₁, x₀₂ ∈ ℝ^n`, satisfies Equations (2)–(3):
* `c₁ |x¹_t - x²_t|^2 ≤ V(x¹_t, x²_t) ≤ c₂ |x¹_t - x²_t|^2` (`eqn:contract-1`),
* `V(x¹_{t+1}, x²_{t+1}) ≤ α V(x¹_t, x²_t)` (`eqn:contract-2`). -/
def IsContracting {n m p : ℕ} (T : System n m p) : Prop :=
  ∃ (V : Euc n × Euc n → ℝ) (c₁ c₂ α : ℝ),
    ContDiff ℝ 1 V ∧
    0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ α ∧ α < 1 ∧
    ∀ (u : Signal m) (x₀₁ x₀₂ : Euc n) (t : ℕ),
      let x₁ := T.stateTraj x₀₁ u
      let x₂ := T.stateTraj x₀₂ u
      c₁ * ‖x₁ t - x₂ t‖ ^ 2 ≤ V (x₁ t, x₂ t) ∧
      V (x₁ t, x₂ t) ≤ c₂ * ‖x₁ t - x₂ t‖ ^ 2 ∧
      V (x₁ (t + 1), x₂ (t + 1)) ≤ α * V (x₁ t, x₂ t)

theorem isContracting_def {n m p : ℕ} (T : System n m p) :
    IsContracting T =
      (∃ (V : Euc n × Euc n → ℝ) (c₁ c₂ α : ℝ),
        ContDiff ℝ 1 V ∧
        0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ α ∧ α < 1 ∧
        ∀ (u : Signal m) (x₀₁ x₀₂ : Euc n) (t : ℕ),
          let x₁ := T.stateTraj x₀₁ u
          let x₂ := T.stateTraj x₀₂ u
          c₁ * ‖x₁ t - x₂ t‖ ^ 2 ≤ V (x₁ t, x₂ t) ∧
          V (x₁ t, x₂ t) ≤ c₂ * ‖x₁ t - x₂ t‖ ^ 2 ∧
          V (x₁ (t + 1), x₂ (t + 1)) ≤ α * V (x₁ t, x₂ t)) := by rfl

/-- Single-step characterization of `IsContracting`. -/
theorem isContracting_iff_step {n m p : ℕ} (T : System n m p) :
    IsContracting T ↔
      ∃ (V : Euc n × Euc n → ℝ) (c₁ c₂ α : ℝ),
        ContDiff ℝ 1 V ∧
        0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ α ∧ α < 1 ∧
        (∀ x₁ x₂ : Euc n,
          c₁ * ‖x₁ - x₂‖ ^ 2 ≤ V (x₁, x₂) ∧ V (x₁, x₂) ≤ c₂ * ‖x₁ - x₂‖ ^ 2) ∧
        (∀ (x₁ x₂ : Euc n) (u₀ : Euc m),
          V (T.f x₁ u₀, T.f x₂ u₀) ≤ α * V (x₁, x₂)) := by
  rw [isContracting_def]
  constructor
  · rintro ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, htraj⟩
    refine ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, ?_, ?_⟩
    · intro x₁ x₂
      have h0 := htraj (fun _ => 0) x₁ x₂ 0
      exact ⟨h0.1, h0.2.1⟩
    · intro x₁ x₂ u₀
      have h0 := htraj (fun _ => u₀) x₁ x₂ 0
      exact h0.2.2
  · rintro ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, hbounds, hstep⟩
    refine ⟨V, c₁, c₂, α, hV, hc₁, hc₁₂, hα₀, hα₁, fun u x₀₁ x₀₂ t => ?_⟩
    obtain ⟨hb1, hb2⟩ := hbounds (T.stateTraj x₀₁ u t) (T.stateTraj x₀₂ u t)
    exact ⟨hb1, hb2, hstep (T.stateTraj x₀₁ u t) (T.stateTraj x₀₂ u t) (u t)⟩

/-- **Definition 2 (`dfn:contraction-transients`, Contraction with transients at rate `α`)**:
A system `T` is contracting with transients at rate `α ∈ [0, 1)` if for any fixed input sequence
`u ∈ ℓ_{2e}^m` and any two initial conditions `x₀₁, x₀₂ ∈ ℝ^n`, there exists an overshoot function
`β : ℝ^n × ℝ^n → ℝ⁺` such that `|x¹_t - x²_t| ≤ β(x₀₁, x₀₂) · α^t` for all `t ∈ ℕ`
(Equation 4, `eqn:contraction`). -/
def IsContractingWithTransientsAt {n m p : ℕ} (T : System n m p) (α : ℝ) : Prop :=
  0 ≤ α ∧ α < 1 ∧
  ∃ (β : Euc n × Euc n → ℝ),
    (∀ x₀₁ x₀₂ : Euc n, 0 ≤ β (x₀₁, x₀₂)) ∧
    ∀ (u : Signal m) (x₀₁ x₀₂ : Euc n) (t : ℕ),
      ‖T.stateTraj x₀₁ u t - T.stateTraj x₀₂ u t‖ ≤ β (x₀₁, x₀₂) * α ^ t

theorem isContractingWithTransientsAt_def {n m p : ℕ} (T : System n m p) (α : ℝ) :
    IsContractingWithTransientsAt T α =
      (0 ≤ α ∧ α < 1 ∧
      ∃ (β : Euc n × Euc n → ℝ),
        (∀ x₀₁ x₀₂ : Euc n, 0 ≤ β (x₀₁, x₀₂)) ∧
        ∀ (u : Signal m) (x₀₁ x₀₂ : Euc n) (t : ℕ),
          ‖T.stateTraj x₀₁ u t - T.stateTraj x₀₂ u t‖ ≤ β (x₀₁, x₀₂) * α ^ t) := by rfl

/-- A system `T` is contracting with transients if there exists a rate `α ∈ [0, 1)` such that
`IsContractingWithTransientsAt T α` holds (Definition 2). -/
def IsContractingWithTransients {n m p : ℕ} (T : System n m p) : Prop :=
  ∃ α : ℝ, IsContractingWithTransientsAt T α

theorem isContractingWithTransients_def {n m p : ℕ} (T : System n m p) :
    IsContractingWithTransients T = ∃ α : ℝ, IsContractingWithTransientsAt T α := by rfl

/-- **Definition 3 (`dfn:lipschitz-sys`, Lipschitz with transients)**:
A system `T` is Lipschitz with transients with Lipschitz constant `γ ∈ ℝ⁺` if there exists
`κ : ℝ^n × ℝ^n → ℝ` with `κ(x₀₁, x₀₂) ≥ 0` such that for any two input sequences
`u₁, u₂ ∈ ℓ_{2e}^m` and initial conditions `x₀₁, x₀₂ ∈ ℝ^n`,
`‖y¹ - y²‖_T ≤ γ ‖u₁ - u₂‖_T + κ(x₀₁, x₀₂)` for all `T ∈ ℕ` (Equation 5, `eqn:lipschitz-sys`). -/
def IsLipschitzSystemWith {n m p : ℕ} (T : System n m p) (γ : ℝ) : Prop :=
  0 < γ ∧
  ∃ (κ : Euc n × Euc n → ℝ),
    (∀ x₀₁ x₀₂ : Euc n, 0 ≤ κ (x₀₁, x₀₂)) ∧
    ∀ (u₁ u₂ : Signal m) (x₀₁ x₀₂ : Euc n) (N : ℕ),
      truncNorm (T.outputTraj x₀₁ u₁ - T.outputTraj x₀₂ u₂) N ≤
        γ * truncNorm (u₁ - u₂) N + κ (x₀₁, x₀₂)

theorem isLipschitzSystemWith_def {n m p : ℕ} (T : System n m p) (γ : ℝ) :
    IsLipschitzSystemWith T γ =
      (0 < γ ∧
      ∃ (κ : Euc n × Euc n → ℝ),
        (∀ x₀₁ x₀₂ : Euc n, 0 ≤ κ (x₀₁, x₀₂)) ∧
        ∀ (u₁ u₂ : Signal m) (x₀₁ x₀₂ : Euc n) (N : ℕ),
          truncNorm (T.outputTraj x₀₁ u₁ - T.outputTraj x₀₂ u₂) N ≤
            γ * truncNorm (u₁ - u₂) N + κ (x₀₁, x₀₂)) := by rfl

/-- A system `T` is Lipschitz with transients (referred to simply as *Lipschitz* in the paper) if
there exists `γ > 0` such that `IsLipschitzSystemWith T γ` holds (Definition 3). -/
def IsLipschitzSystem {n m p : ℕ} (T : System n m p) : Prop :=
  ∃ γ : ℝ, IsLipschitzSystemWith T γ

theorem isLipschitzSystem_def {n m p : ℕ} (T : System n m p) :
    IsLipschitzSystem T = ∃ γ : ℝ, IsLipschitzSystemWith T γ := by rfl

/-- Incremental `ℓ^2` gain bound `γ > 0` (Section I-E remark after Definition 3):
a Lipschitz system whose transient term satisfies `κ(a, a) = 0` for all `a ∈ ℝ^n`. -/
def HasIncrementalL2Gain {n m p : ℕ} (T : System n m p) (γ : ℝ) : Prop :=
  0 < γ ∧
  ∃ (κ : Euc n × Euc n → ℝ),
    (∀ x₀₁ x₀₂ : Euc n, 0 ≤ κ (x₀₁, x₀₂)) ∧
    (∀ a : Euc n, κ (a, a) = 0) ∧
    ∀ (u₁ u₂ : Signal m) (x₀₁ x₀₂ : Euc n) (N : ℕ),
      truncNorm (T.outputTraj x₀₁ u₁ - T.outputTraj x₀₂ u₂) N ≤
        γ * truncNorm (u₁ - u₂) N + κ (x₀₁, x₀₂)

theorem hasIncrementalL2Gain_def {n m p : ℕ} (T : System n m p) (γ : ℝ) :
    HasIncrementalL2Gain T γ =
      (0 < γ ∧
      ∃ (κ : Euc n × Euc n → ℝ),
        (∀ x₀₁ x₀₂ : Euc n, 0 ≤ κ (x₀₁, x₀₂)) ∧
        (∀ a : Euc n, κ (a, a) = 0) ∧
        ∀ (u₁ u₂ : Signal m) (x₀₁ x₀₂ : Euc n) (N : ℕ),
          truncNorm (T.outputTraj x₀₁ u₁ - T.outputTraj x₀₂ u₂) N ≤
            γ * truncNorm (u₁ - u₂) N + κ (x₀₁, x₀₂)) := by rfl

theorem HasIncrementalL2Gain.isLipschitzSystemWith {n m p : ℕ} {T : System n m p} {γ : ℝ}
    (h : HasIncrementalL2Gain T γ) : IsLipschitzSystemWith T γ := by
  rcases h with ⟨hγ, κ, hκ₀, _, hlip⟩
  exact ⟨hγ, κ, hκ₀, hlip⟩

end Papers.arxiv_2304_06193
