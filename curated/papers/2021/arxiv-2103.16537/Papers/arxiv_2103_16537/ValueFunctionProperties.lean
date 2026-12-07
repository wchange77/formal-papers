module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.ValueFunctionMaximizer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Dynamic Programming, Regularity, and Landmark Total Value Function

Analytic and variational properties of the stationary dynamic programming value function $u$ and
the landmark-constrained total value function $u_{\mathrm{tot}}$ under standard Lean axioms:
inflow boundary vanishing, the Dynamic Programming Principle, optimality and trajectory ODE
characterisations, monotonicity, strict monotonicity, zero-locus characterisation, $1/2$-Hölder
continuity of $u$, Lipschitz continuity of $u^2$, and forward-plus-reversed decomposition and
flatness of $u_{\mathrm{tot}}$.

## Main declarations

* `Papers.arxiv_2103_16537.valueFunction_eq_zero_of_mem_inflowBoundary`,
  `valueFunction_vec2_zero_left`, `valueFunction_vec2_zero_right`: vanishing on $\partial_0[0,1]^2$.
* `Papers.arxiv_2103_16537.valueFunction_dpp`, `valueFunction_dpp_sub`,
  `valueFunction_ge_add_straightLine`: Dynamic Programming Principle on $[0, 1]^2$.
* `Papers.arxiv_2103_16537.variationalObjective_eq_valueFunction_iff_dpp_eq`,
  `optimal_path_action_ode_ae`, `optimal_path_hjb_ode`: optimality iff DPP equality and trajectory
  ODEs.
* `Papers.arxiv_2103_16537.valueFunction_mono`, `valueFunction_strictMono_of_pos`,
  `valueFunction_eq_zero_iff_forall_coordLe`: coordinatewise monotonicity and zero-locus.
* `Papers.arxiv_2103_16537.abs_valueFunction_sub_le_mul_sqrt_dist`,
  `holderOnWith_valueFunction`, `continuousOn_valueFunction`, `lipschitzOnWith_valueFunction_sq`:
  $1/2$-Hölder regularity of $u$ and Lipschitz regularity of $u^2$.
* `Papers.arxiv_2103_16537.IsLandmarkAdmissiblePath`, `totalValueFunction`, `reversedForcing`,
  `totalValueFunction_eq_add_reversed`, `totalValueFunction_le_valueFunction_one`,
  `totalValueFunction_eq_on_optimal_path`: landmark-constrained total value function.

## Source correspondence

* `chapters/value.tex`: inflow boundary, trajectory ODEs, monotonicity, and
  Hölder/Lipschitz regularity (lines 19–36).
* `chapters/dphjb.tex`: zero-locus characterisation on $(0, 1]^2$ (line 240).
* `chapters/experiments.tex`: `\label{se:localsols}` total value function $u_{\mathrm{tot}}$
  (lines 35–44).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 1: Inflow Boundary Vanishing -/

private lemma ae_mem_Ioo_unitInterval01 :
    ∀ᵐ s ∂volume.restrict unitInterval01, s ∈ Set.Ioo 0 1 := by
  rw [unitInterval01_def, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with s hs0 hs1 hs
  exact ⟨lt_of_le_of_ne hs.1 hs0.symm, lt_of_le_of_ne hs.2 hs1⟩

/-- For every point $x$ on the inflow boundary $\partial_0[0, 1]^2$ and every admissible trajectory
$\varphi \in \mathcal{A}(1, x)$, the product $\varphi_1'(s)\varphi_2'(s)$ vanishes almost
everywhere on $[0, 1]$. -/
theorem ae_deriv_mul_eq_zero_of_mem_inflowBoundary {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ inflowBoundary) {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsAdmissiblePathTo 1 x φ) :
    ∀ᵐ s ∂volume.restrict unitInterval01,
      deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s = 0 := by
  obtain ⟨i, hxi⟩ : ∃ i : Fin 2, x i = 0 :=
    (mem_inflowBoundary_iff.mp hx).2.elim (⟨0, ·⟩) (⟨1, ·⟩)
  have hzero : ∀ τ ∈ unitInterval01, φ τ i = 0 := fun τ hτ ↦ by
    have hle0 := hφ.monotoneOn_coord i (mem_unitInterval01_iff.mpr ⟨le_rfl, zero_le_one⟩)
      hτ (mem_unitInterval01_iff.mp hτ).1
    have hle1 := hφ.monotoneOn_coord i hτ (mem_unitInterval01_iff.mpr ⟨zero_le_one, le_rfl⟩)
      (mem_unitInterval01_iff.mp hτ).2
    rcases isAdmissiblePathTo_iff.mp hφ with ⟨_, hφ0, hφ1, _⟩
    dsimp only at hle0 hle1
    rw [hφ0, PiLp.zero_apply] at hle0
    rw [hφ1, hxi] at hle1
    exact le_antisymm hle1 hle0
  filter_upwards [ae_mem_Ioo_unitInterval01] with s hs
  fin_cases i
  · have hev : (fun τ ↦ φ τ 0) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦
        hzero τ (mem_unitInterval01_iff.mpr ⟨hτ.1.le, hτ.2.le⟩)
    rw [hev.deriv_eq, deriv_const, zero_mul]
  · have hev : (fun τ ↦ φ τ 1) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦
        hzero τ (mem_unitInterval01_iff.mpr ⟨hτ.1.le, hτ.2.le⟩)
    rw [hev.deriv_eq, deriv_const, mul_zero]

/-- The value function vanishes identically on the inflow boundary $\partial_0[0, 1]^2$. -/
theorem valueFunction_eq_zero_of_mem_inflowBoundary (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ inflowBoundary) :
    valueFunction f x = 0 := by
  have hact0 : ∀ {φ}, IsAdmissiblePathTo 1 x φ → pathActionOn f 0 1 φ = 0 := fun {φ} hφ ↦ by
    rw [pathActionOn_def, intervalIntegral.integral_of_le zero_le_one]
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ unitInterval01 := unitInterval01_def ▸ Ioc_subset_Icc_self
    have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 1),
        f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) = 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
        (ae_deriv_mul_eq_zero_of_mem_inflowBoundary hx hφ)] with s hs
      rw [hs, Real.sqrt_zero, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  obtain ⟨φ₀, hφ₀⟩ :=
    admissiblePathTo_nonempty ⟨zero_lt_one, le_rfl⟩ (mem_inflowBoundary_iff.mp hx).1
  rw [valueFunction_def, timeValueFunction_def, show pathActionOn f 0 1 ''
    {φ | IsAdmissiblePathTo 1 x φ} = {0} by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨φ, hφ, hr⟩ ↦ hr ▸ hact0 hφ, fun hr ↦ ⟨φ₀, hφ₀, hr ▸ hact0 hφ₀⟩⟩, csSup_singleton]

@[simp]
theorem valueFunction_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ) : valueFunction f 0 = 0 :=
  valueFunction_eq_zero_of_mem_inflowBoundary f (by simp [mem_inflowBoundary_iff, mem_box01_iff])

/-- Boundary condition $u(0, t) = 0$ for $t \in [0, 1]$. -/
theorem valueFunction_vec2_zero_left (f : EuclideanSpace ℝ (Fin 2) → ℝ) {t : ℝ}
    (ht : t ∈ unitInterval01) : valueFunction f (vec2 0 t) = 0 := by
  rcases mem_unitInterval01_iff.mp ht with ⟨ht0, ht1⟩
  exact valueFunction_eq_zero_of_mem_inflowBoundary f (by simp [ht0, ht1])

/-- Boundary condition $u(t, 0) = 0$ for $t \in [0, 1]$. -/
theorem valueFunction_vec2_zero_right (f : EuclideanSpace ℝ (Fin 2) → ℝ) {t : ℝ}
    (ht : t ∈ unitInterval01) : valueFunction f (vec2 t 0) = 0 := by
  rcases mem_unitInterval01_iff.mp ht with ⟨ht0, ht1⟩
  exact valueFunction_eq_zero_of_mem_inflowBoundary f (by simp [ht0, ht1])

/-- Combined inflow boundary condition $u(0, t) = 0 \wedge u(t, 0) = 0$ for $t \in [0, 1]$. -/
theorem valueFunction_vec2_zero_and_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ) {t : ℝ}
    (ht : t ∈ unitInterval01) :
    valueFunction f (vec2 0 t) = 0 ∧ valueFunction f (vec2 t 0) = 0 :=
  ⟨valueFunction_vec2_zero_left f ht, valueFunction_vec2_zero_right f ht⟩

/-! ### Section 2: Dynamic Programming Principle and Segment Concatenation -/

private lemma isAdmissiblePathTo_glue {c : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hac₁ : AbsolutelyContinuousOnInterval γ₁ 0 c)
    (hac₂ : AbsolutelyContinuousOnInterval γ₂ c 1)
    (h0 : γ₁ 0 = 0) (hmid : γ₁ c = γ₂ c) (h1 : γ₂ 1 = x)
    (hm₁ : ∀ i : Fin 2, MonotoneOn (fun τ ↦ γ₁ τ i) (Set.Icc 0 c))
    (hm₂ : ∀ i : Fin 2, MonotoneOn (fun τ ↦ γ₂ τ i) (Set.Icc c 1)) :
    IsAdmissiblePathTo 1 x (fun s ↦ if s ≤ c then γ₁ s else γ₂ s) := by
  let γ := fun s ↦ if s ≤ c then γ₁ s else γ₂ s
  have h1_ac : AbsolutelyContinuousOnInterval γ 0 c := hac₁.congr fun s hs ↦ by
    rw [uIcc_of_le hc0] at hs; exact (ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h).symm
  have h2_ac : AbsolutelyContinuousOnInterval γ c 1 := hac₂.congr fun s hs ↦ by
    rw [uIcc_of_le hc1] at hs; dsimp [γ]; split_ifs with hsc
    · rw [le_antisymm hsc hs.1, hmid]
    · rfl
  have hmono : ∀ i : Fin 2, MonotoneOn (fun τ ↦ γ τ i) unitInterval01 := fun i a ha b hb hab ↦ by
    rw [mem_unitInterval01_iff] at ha hb; dsimp [γ]; split_ifs with hac hbc hbc'
    · exact hm₁ i ⟨ha.1, hac⟩ ⟨hb.1, hbc⟩ hab
    · have hleft := hm₁ i ⟨ha.1, hac⟩ ⟨hc0, le_rfl⟩ hac
      have hright := hm₂ i ⟨le_rfl, hc1⟩ ⟨le_of_not_ge hbc, hb.2⟩ (le_of_not_ge hbc)
      dsimp only at hleft hright; rw [hmid] at hleft; exact hleft.trans hright
    · exact absurd (hab.trans hbc') hac
    · exact hm₂ i ⟨le_of_not_ge hac, ha.2⟩ ⟨le_of_not_ge hbc', hb.2⟩ hab
  refine isAdmissiblePathTo_iff.mpr ⟨h1_ac.trans h2_ac, by simp [hc0, h0], ?_,
    ae_deriv_nonneg_of_monotoneOn (hmono 0) (hmono 1)⟩
  split_ifs with h1c
  · rw [le_antisymm h1c hc1, hmid, ← le_antisymm h1c hc1, h1]
  · exact h1

private lemma ac_mono_comp_affine {z : EuclideanSpace ℝ (Fin 2)}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsAdmissiblePathTo 1 z ψ)
    {a b m d : ℝ} (hab : a ≤ b) (hm : 0 ≤ m)
    (hmap : MapsTo (fun s ↦ m * s + d) (Set.Icc a b) (Set.Icc 0 1)) :
    AbsolutelyContinuousOnInterval (fun s ↦ ψ (m * s + d)) a b ∧
      ∀ i : Fin 2, MonotoneOn (fun s ↦ ψ (m * s + d) i) (Set.Icc a b) :=
  ⟨(isAdmissiblePathTo_iff.mp hψ).1.comp_affine m d
      (by rwa [uIcc_of_le hab, uIcc_of_le zero_le_one]),
    fun i s₁ hs₁ s₂ hs₂ hs ↦ @IsAdmissiblePathTo.monotoneOn_coord _ _ _ hψ i
      (m * s₁ + d) (unitInterval01_def ▸ hmap hs₁)
      (m * s₂ + d) (unitInterval01_def ▸ hmap hs₂) (by nlinarith)⟩

/-- Dynamic Programming Principle on $[a, b] \subseteq [0, 1]$: for every admissible trajectory
$\varphi \in \mathcal{A}(1, x)$, $u(\varphi(a)) + \int_a^b f(\varphi)\sqrt{\varphi_1'\varphi_2'}
\le u(\varphi(b))$. -/
theorem valueFunction_dpp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo 1 x φ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    valueFunction f (φ a) + pathActionOn f a b φ ≤ valueFunction f (φ b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [pathActionOn_def]
  · have hb_pos : 0 < b := ha.trans_lt hlt
    have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
    have htb : b ∈ Set.Ioc 0 1 := ⟨hb_pos, hb1⟩
    have ha1 : a ≤ 1 := hlt.le.trans hb1
    have hφb_box : φ b ∈ box01 := (hφ.mem_box01_of_mem_Icc ht1 hx ⟨hb_pos.le, hb1⟩).1
    rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac_φ, hφ0, hφ1, hderiv_φ⟩
    have hφ' : IsAdmissiblePathTo 1 x φ := isAdmissiblePathTo_iff.mpr ⟨hac_φ, hφ0, hφ1, hderiv_φ⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [hφ0, valueFunction_zero, zero_add, ← timeValueFunction_eq_valueFunction hf htb hφb_box,
        timeValueFunction_def]
      exact le_csSup (bddAbove_pathActionOn_admissiblePathTo hf htb hφb_box)
        ⟨φ, isAdmissiblePathTo_iff.mpr ⟨hac_φ, hφ0, rfl, hderiv_φ⟩, rfl⟩
    · have hφa_box : φ a ∈ box01 := (hφ'.mem_box01_of_mem_Icc ht1 hx ⟨ha_pos.le, ha1⟩).1
      rw [← le_sub_iff_add_le, valueFunction_def, timeValueFunction_def]
      refine csSup_le ((admissiblePathTo_nonempty ht1 hφa_box).image _) ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      rw [le_sub_iff_add_le]
      rcases isAdmissiblePathTo_iff.mp hψ with ⟨_, hψ0, hψ1, _⟩
      obtain ⟨hac1, hm1⟩ := ac_mono_comp_affine hψ ha_pos.le (inv_nonneg.mpr ha_pos.le)
        fun s hs ↦ ⟨add_nonneg (mul_nonneg (inv_nonneg.mpr ha_pos.le) hs.1) le_rfl,
          by dsimp only; rw [add_zero, inv_mul_le_iff₀ ha_pos, mul_one]; exact hs.2⟩
      have hac2 : AbsolutelyContinuousOnInterval φ a 1 := hac_φ.mono
        (by rw [uIcc_of_le ha1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha_pos.le le_rfl)
      have hm2 : ∀ i : Fin 2, MonotoneOn (fun τ ↦ φ τ i) (Set.Icc a 1) := fun i s₁ hs₁ s₂ hs₂ hs ↦
        hφ'.monotoneOn_coord i (mem_unitInterval01_iff.mpr ⟨ha_pos.le.trans hs₁.1, hs₁.2⟩)
          (mem_unitInterval01_iff.mpr ⟨ha_pos.le.trans hs₂.1, hs₂.2⟩) hs
      let γ := fun s ↦ if s ≤ a then ψ (a⁻¹ * s + 0) else φ s
      have hγ1 : IsAdmissiblePathTo 1 x γ :=
        isAdmissiblePathTo_glue ha_pos.le ha1 hac1 hac2 (by simp [hψ0])
          (by simp [inv_mul_cancel₀ ha_pos.ne', hψ1]) hφ1 hm1 hm2
      rcases isAdmissiblePathTo_iff.mp hγ1 with ⟨hac_γ, hγ0, _, hderiv_γ⟩
      have hγb : IsAdmissiblePathTo b (φ b) γ := isAdmissiblePathTo_iff.mpr
        ⟨hac_γ, hγ0, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt), hderiv_γ⟩
      have hact1 : pathActionOn f 0 a γ = pathActionOn f 0 1 ψ :=
        (pathActionOn_congr_Ioo ha_pos.le fun s hs ↦ by
          dsimp [γ, Function.comp_def]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h]; congr 1; ring).trans
          (pathActionOn_affine_comp hf hψ ht1 hφa_box le_rfl zero_le_one le_rfl ha_pos)
      have hact2 : pathActionOn f a b γ = pathActionOn f a b φ :=
        pathActionOn_congr_Ioo hlt.le fun s hs ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1)
      have hact := pathActionOn_add_adjacent hf hγ1 ht1 hx (a := 0) (b := a) (c := b)
        le_rfl ha_pos.le hlt.le hb1
      rw [hact1, hact2] at hact
      rw [hact, ← timeValueFunction_eq_valueFunction hf htb hφb_box, timeValueFunction_def]
      exact le_csSup (bddAbove_pathActionOn_admissiblePathTo hf htb hφb_box) ⟨γ, hγb, rfl⟩

/-- Dynamic Programming Principle in increment form $u(\varphi(t - h)) +
\int_{t - h}^t f(\varphi)\sqrt{\varphi_1'\varphi_2'} \, ds \le u(\varphi(t))$ for
$0 \le h \le t \le 1$. -/
theorem valueFunction_dpp_sub {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo 1 x φ)
    {t h : ℝ} (hh : 0 ≤ h) (hht : h ≤ t) (ht1 : t ≤ 1) :
    valueFunction f (φ (t - h)) + pathActionOn f (t - h) t φ ≤ valueFunction f (φ t) :=
  valueFunction_dpp hf hx hφ (sub_nonneg.mpr hht) (sub_le_self t hh) ht1

/-- Straight-line segment Dynamic Programming Principle: for $x, y \in [0, 1]^2$ with $y \le x$,
$u(y) + \int_0^1 f(y + s(x - y))\sqrt{(x_1 - y_1)(x_2 - y_2)} \, ds \le u(x)$. -/
theorem valueFunction_ge_add_straightLine {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ box01) (hy : y ∈ box01) (hyx : CoordLe y x) :
    valueFunction f y +
      ∫ s in (0 : ℝ)..1,
        f (y + s • (x - y)) * Real.sqrt ((x 0 - y 0) * (x 1 - y 1)) ≤
      valueFunction f x := by
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (2 * s) • y
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ y + (2 * s - 1) • (x - y)
  have hac₁ : AbsolutelyContinuousOnInterval γ₁ 0 (1 / 2) :=
    (TauCeti.absolutelyContinuousOnInterval_add_smul 0 ((2 : ℝ) • y) 0 (1 / 2)).congr
      fun s _ ↦ by simp [γ₁, smul_smul, mul_comm]
  have hac₂ : AbsolutelyContinuousOnInterval γ₂ (1 / 2) 1 :=
    (TauCeti.absolutelyContinuousOnInterval_add_smul (y - (x - y)) ((2 : ℝ) • (x - y))
      (1 / 2) 1).congr fun s _ ↦ by
        ext i; simp only [γ₂, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hy_mem := mem_box01_iff.mp hy
  have hyx_mem := coordLe_iff.mp hyx
  have hm₁ : ∀ i : Fin 2, MonotoneOn (fun τ ↦ γ₁ τ i) (Set.Icc 0 (1 / 2)) := fun i a _ b _ hab ↦ by
    have hyi : 0 ≤ y i := by fin_cases i <;> [exact hy_mem.1.1; exact hy_mem.2.1]
    simpa [γ₁] using mul_le_mul_of_nonneg_right (by linarith : 2 * a ≤ 2 * b) hyi
  have hm₂ : ∀ i : Fin 2, MonotoneOn (fun τ ↦ γ₂ τ i) (Set.Icc (1 / 2) 1) := fun i a _ b _ hab ↦ by
    have hxyi : 0 ≤ x i - y i :=
      sub_nonneg.mpr (by fin_cases i <;> [exact hyx_mem.1; exact hyx_mem.2])
    simp only [γ₂, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * a - 1 ≤ 2 * b - 1) hxyi]
  let φ := fun s ↦ if s ≤ (1 / 2 : ℝ) then γ₁ s else γ₂ s
  have hφ_adm : IsAdmissiblePathTo 1 x φ :=
    isAdmissiblePathTo_glue (by norm_num) (by norm_num) hac₁ hac₂ (by simp [γ₁])
      (by dsimp [γ₁, γ₂]; norm_num) (by dsimp [γ₂]; norm_num) hm₁ hm₂
  have hdpp := valueFunction_dpp hf hx hφ_adm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl
  rw [show φ (1 / 2) = y by dsimp [φ, γ₁]; norm_num,
    show φ 1 = x by dsimp [φ, γ₂]; norm_num] at hdpp
  suffices hact : pathActionOn f (1 / 2) 1 φ =
      ∫ s in (0 : ℝ)..1, f (y + s • (x - y)) * Real.sqrt ((x 0 - y 0) * (x 1 - y 1)) by
    rwa [hact] at hdpp
  rw [pathActionOn_congr_Ioo (by norm_num) (ψ := γ₂) fun s hs ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1), pathActionOn_def]
  have hd_γ₂ : ∀ s : ℝ, ∀ i : Fin 2, deriv (fun τ ↦ γ₂ τ i) s = 2 * (x i - y i) := fun s i ↦ by
    simp [γ₂]
  have hint_eq : ∀ s : ℝ,
      f (γ₂ s) * Real.sqrt (deriv (fun τ ↦ γ₂ τ 0) s * deriv (fun τ ↦ γ₂ τ 1) s) =
        2 * (f (y + (2 * s - 1) • (x - y)) * Real.sqrt ((x 0 - y 0) * (x 1 - y 1))) := fun s ↦ by
    rw [hd_γ₂ s 0, hd_γ₂ s 1, show 2 * (x 0 - y 0) * (2 * (x 1 - y 1)) =
      (2 : ℝ) ^ 2 * ((x 0 - y 0) * (x 1 - y 1)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    dsimp [γ₂]; ring
  simp_rw [hint_eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_sub
      (f := fun u ↦ f (y + u • (x - y)) * Real.sqrt ((x 0 - y 0) * (x 1 - y 1)))]
  norm_num

/-! ### Section 3: Optimality Characterisation and Differential / HJB ODEs -/

/-- An admissible trajectory $\varphi \in \mathcal{A}(1, x)$ attains the value function $u(x)$ if
and only if the Dynamic Programming Principle holds with equality for all $0 \le h \le t \le 1$. -/
theorem variationalObjective_eq_valueFunction_iff_dpp_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo 1 x φ) :
    variationalObjective f φ = valueFunction f x ↔
      ∀ t h : ℝ, 0 ≤ h → h ≤ t → t ≤ 1 →
        valueFunction f (φ t) = valueFunction f (φ (t - h)) + pathActionOn f (t - h) t φ := by
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac, hφ0, hφ1, hderiv⟩
  have hφ' : IsAdmissiblePathTo 1 x φ := isAdmissiblePathTo_iff.mpr ⟨hac, hφ0, hφ1, hderiv⟩
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨fun hopt t h hh hht ht_le ↦ ?_, fun hdpp ↦ ?_⟩
  · rw [variationalObjective_def] at hopt
    have ha0 : 0 ≤ t - h := sub_nonneg.mpr hht
    have hab : t - h ≤ t := sub_le_self t hh
    have hdpp1 := valueFunction_dpp hf hx hφ' le_rfl ha0 (hab.trans ht_le)
    rw [hφ0, valueFunction_zero, zero_add] at hdpp1
    have hdpp2 := valueFunction_dpp hf hx hφ' ha0 hab ht_le
    have hdpp3 := valueFunction_dpp hf hx hφ' (ha0.trans hab) ht_le le_rfl
    rw [hφ1] at hdpp3
    linarith [pathActionOn_add_adjacent hf hφ' ht1 hx le_rfl ha0 hab ht_le,
      pathActionOn_add_adjacent hf hφ' ht1 hx le_rfl (ha0.trans hab) ht_le le_rfl]
  · have h11 := hdpp 1 1 zero_le_one le_rfl le_rfl
    rw [sub_self, hφ0, valueFunction_zero, zero_add, hφ1, ← variationalObjective_def] at h11
    exact h11.symm

/-- Along an optimal trajectory $\varphi \in \mathcal{A}(1, x)$, the value function equals the
accumulated action $u(\varphi(t)) = \int_0^t f(\varphi)\sqrt{\varphi_1'\varphi_2'} \, ds$ for all
$t \in [0, 1]$. -/
theorem valueFunction_eq_pathActionOn_of_optimal {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo 1 x φ)
    (hopt : variationalObjective f φ = valueFunction f x) {t : ℝ} (ht : t ∈ unitInterval01) :
    valueFunction f (φ t) = pathActionOn f 0 t φ := by
  rcases mem_unitInterval01_iff.mp ht with ⟨ht0, ht1⟩
  have hdpp :=
    (variationalObjective_eq_valueFunction_iff_dpp_eq hf hx hφ).mp hopt t t ht0 le_rfl ht1
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨_, hφ0, _, _⟩
  simpa [hφ0] using hdpp

/-- Almost-everywhere differential equation $-\frac{d}{dt} u(\varphi(t)) +
f(\varphi(t))\sqrt{\varphi_1'(t)\varphi_2'(t)} = 0$ along an optimal trajectory $\varphi$. -/
theorem optimal_path_action_ode_ae {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo 1 x φ)
    (hopt : variationalObjective f φ = valueFunction f x) :
    ∀ᵐ t ∂volume.restrict unitInterval01,
      -deriv (fun s ↦ valueFunction f (φ s)) t +
        f (φ t) * Real.sqrt (deriv (fun τ ↦ φ τ 0) t * deriv (fun τ ↦ φ τ 1) t) = 0 := by
  set g : ℝ → ℝ :=
    fun s ↦ f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s)
  have hg_int := hφ.intervalIntegrable_action hf ⟨zero_lt_one, le_rfl⟩ hx le_rfl zero_le_one le_rfl
  filter_upwards [ae_mem_Ioo_unitInterval01,
    ae_mono Measure.restrict_le_self hg_int.ae_hasDerivAt_integral] with t ht_Ioo ht_deriv
  have ht_uIcc : t ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
  have hev : (fun s ↦ valueFunction f (φ s)) =ᶠ[𝓝 t] fun s ↦ ∫ τ in (0 : ℝ)..s, g τ := by
    filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
    rw [valueFunction_eq_pathActionOn_of_optimal hf hx hφ hopt
      (mem_unitInterval01_iff.mpr ⟨hs.1.le, hs.2.le⟩), pathActionOn_def]
  rw [((ht_deriv ht_uIcc 0 left_mem_uIcc).congr_of_eventuallyEq hev).deriv]
  ring

private lemma optimal_path_hjb_upper {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo 1 x φ)
    (hopt : variationalObjective f φ = valueFunction f x)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {v : EuclideanSpace ℝ (Fin 2)}
    (hproj : ∀ i : Fin 2, HasDerivAt (fun s ↦ φ s i) (v i) t)
    (hcomp : HasDerivAt (fun s ↦ valueFunction f (φ s)) ⟪∇ (valueFunction f) (φ t), v⟫_ℝ t) :
    ⟪∇ (valueFunction f) (φ t), v⟫_ℝ ≤ f (φ t) * Real.sqrt (v 0 * v 1) := by
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hφt_box : φ t ∈ box01 := (hφ.mem_box01_of_mem_Icc ht1 hx ht_Icc).1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfφ_cont : ContinuousOn (fun s ↦ f (φ s)) (Set.Icc 0 1) :=
    hf.comp (by simpa [uIcc_of_le zero_le_one] using (isAdmissiblePathTo_iff.mp hφ).1.continuousOn)
      fun s hs ↦ (hφ.mem_box01_of_mem_Icc ht1 hx hs).1
  set η := ε / (Real.sqrt (v 0 * v 1) + 1)
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hfφ_cont t ht_Icc) η hη_pos
  have hsl_u := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsGT_le_nhdsNE t)
  have hsl_i : ∀ i : Fin 2, Tendsto (slope (fun s ↦ φ s i) t) (𝓝[>] t) (𝓝 (v i)) :=
    fun i ↦ (hasDerivAt_iff_tendsto_slope.mp (hproj i)).mono_left (nhdsGT_le_nhdsNE t)
  have hrhs_tend : Tendsto (fun s ↦ (f (φ t) + η) *
      Real.sqrt (slope (fun τ ↦ φ τ 0) t s * slope (fun τ ↦ φ τ 1) t s))
      (𝓝[>] t) (𝓝 ((f (φ t) + η) * Real.sqrt (v 0 * v 1))) :=
    tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp ((hsl_i 0).mul (hsl_i 1)))
  have hle_lim : ⟪∇ (valueFunction f) (φ t), v⟫_ℝ ≤ (f (φ t) + η) * Real.sqrt (v 0 * v 1) := by
    refine le_of_tendsto_of_tendsto hsl_u hrhs_tend ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min ht.2 (lt_add_of_pos_right t hδ_pos))] with s hs
    have hs1 : s ≤ 1 := hs.2.le.trans (min_le_left _ _)
    have hsδ : s < t + δ := hs.2.trans_le (min_le_right _ _)
    have hst_pos : 0 < s - t := sub_pos.mpr hs.1
    have hdpp_eq := (variationalObjective_eq_valueFunction_iff_dpp_eq hf hx hφ).mp hopt
      s (s - t) hst_pos.le (by linarith [ht.1]) hs1
    rw [sub_sub_cancel] at hdpp_eq
    have hcs := pathActionOn_le_mul_sqrt hf hφ ht1 hx ht.1.le hs.1.le hs1
      (add_nonneg (hf_nonneg _ hφt_box) hη_pos.le) fun τ hτ ↦ by
        have hclose := hδ ⟨ht.1.le.trans hτ.1, hτ.2.trans hs1⟩
          (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]; linarith [hτ.2])
        rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).2]
    rw [slope_def_field, show valueFunction f (φ s) - valueFunction f (φ t) =
      pathActionOn f t s φ by linarith]
    refine (div_le_div_of_nonneg_right hcs hst_pos.le).trans_eq ?_
    have hd : ∀ i : Fin 2, 0 ≤ φ s i - φ t i := fun i ↦ sub_nonneg.mpr
      (hφ.monotoneOn_coord i (mem_unitInterval01_iff.mpr ht_Icc)
        (mem_unitInterval01_iff.mpr ⟨ht.1.le.trans hs.1.le, hs1⟩) hs.1.le)
    rw [mul_div_assoc, ← Real.sqrt_sq hst_pos.le, ← Real.sqrt_div (mul_nonneg (hd 0) (hd 1))]
    simp only [slope_def_field]; congr 1; field_simp [hst_pos.ne']
  have hη_mul : η * Real.sqrt (v 0 * v 1) ≤ ε :=
    (mul_le_mul_of_nonneg_left (by linarith) hη_pos.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  linarith

/-- Pointwise Hamilton–Jacobi–Bellman relation $-\langle \nabla u(\varphi(t)), v \rangle +
f(\varphi(t))\sqrt{v_1 v_2} = 0$ along an optimal trajectory $\varphi$ at any interior time
$t \in (0, 1)$ where $\varphi$ has derivative $v$ and $u$ is differentiable at $\varphi(t)$. -/
theorem optimal_path_hjb_ode {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo 1 x φ)
    (hopt : variationalObjective f φ = valueFunction f x)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {v : EuclideanSpace ℝ (Fin 2)}
    (hφ_deriv : HasDerivAt φ v t)
    (hu_diff : DifferentiableAt ℝ (valueFunction f) (φ t)) :
    -⟪∇ (valueFunction f) (φ t), v⟫_ℝ + f (φ t) * Real.sqrt (v 0 * v 1) = 0 := by
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hφt_box : φ t ∈ box01 := (hφ.mem_box01_of_mem_Icc ht1 hx ht_Icc).1
  have hproj : ∀ i : Fin 2, HasDerivAt (fun s ↦ φ s i) (v i) t := fun i ↦ by
    simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hφ_deriv
  have hv_nonneg : ∀ i : Fin 2, 0 ≤ v i := fun i ↦ by
    rw [← (hproj i).deriv, ← derivWithin_of_mem_nhds (unitInterval01_def ▸ Icc_mem_nhds ht.1 ht.2)]
    exact (hφ.monotoneOn_coord i).derivWithin_nonneg
  have hcomp : HasDerivAt (fun s ↦ valueFunction f (φ s)) ⟪∇ (valueFunction f) (φ t), v⟫_ℝ t := by
    rw [inner_gradient_left]; exact hu_diff.hasFDerivAt.comp_hasDerivAt t hφ_deriv
  have h_upper := optimal_path_hjb_upper hf hf_nonneg hx hφ hopt ht hproj hcomp
  have hex_i : ∀ i : Fin 2, ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Icc 0 δ,
      0 ≤ φ t i + h * v i ∧ φ t i + h * v i ≤ 1 := fun i ↦ by
    have hbi : 0 ≤ φ t i ∧ φ t i ≤ 1 := by
      have hm := mem_box01_iff.mp hφt_box; fin_cases i <;> [exact hm.1; exact hm.2]
    rcases hbi.2.eq_or_lt with h1 | hlt1
    · have hv0 : v i = 0 := le_antisymm (le_of_tendsto
        ((hasDerivAt_iff_tendsto_slope.mp (hproj i)).mono_left (nhdsGT_le_nhdsNE t))
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht.2) fun s hs ↦ by
          have hb := mem_box01_iff.mp
            (hφ.mem_box01_of_mem_Icc ht1 hx ⟨ht.1.le.trans hs.1.le, hs.2.le⟩).1
          have hsi : φ s i ≤ 1 := by fin_cases i <;> [exact hb.1.2; exact hb.2.2]
          rw [slope_def_field, h1]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsi) (sub_pos.mpr hs.1).le))
        (hv_nonneg i)
      exact ⟨1, zero_lt_one, fun h _ ↦ by rw [hv0, h1]; simp⟩
    · refine ⟨(1 - φ t i) / (v i + 1), div_pos (sub_pos.mpr hlt1) (by linarith [hv_nonneg i]),
        fun h hh ↦ ⟨add_nonneg hbi.1 (mul_nonneg hh.1 (hv_nonneg i)), ?_⟩⟩
      nlinarith [(le_div_iff₀ (by linarith [hv_nonneg i])).mp hh.2, hh.1, hv_nonneg i]
  obtain ⟨δ₁, hδ₁, h1⟩ := hex_i 0
  obtain ⟨δ₂, hδ₂, h2⟩ := hex_i 1
  set δ₀ := min δ₁ δ₂
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ hδ₂
  have hδ₀_box : ∀ u ∈ Set.Icc 0 δ₀, φ t + u • v ∈ box01 := fun u hu ↦
    mem_box01_iff.mpr ⟨h1 u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩,
      h2 u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩⟩
  have hg_cont : ContinuousOn (fun u : ℝ ↦ f (φ t + u • v)) (Set.Icc 0 δ₀) :=
    hf.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hδ₀_box
  have h_lower : f (φ t) * Real.sqrt (v 0 * v 1) ≤ ⟪∇ (valueFunction f) (φ t), v⟫_ℝ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set η := ε / (Real.sqrt (v 0 * v 1) + 1)
    have hη_pos : 0 < η := by positivity
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont 0 ⟨le_rfl, hδ₀_pos.le⟩) η hη_pos
    have hray : HasDerivAt (fun h : ℝ ↦ valueFunction f (φ t + h • v))
        ⟪∇ (valueFunction f) (φ t), v⟫_ℝ 0 := by
      have haff : HasDerivAt (fun h : ℝ ↦ φ t + h • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ t)
      have hu0 : HasFDerivAt (valueFunction f) (fderiv ℝ (valueFunction f) (φ t))
          (φ t + (0 : ℝ) • v) := by simpa using hu_diff.hasFDerivAt
      rw [inner_gradient_left]; exact hu0.comp_hasDerivAt (0 : ℝ) haff
    have hsl_ray := (hasDerivAt_iff_tendsto_slope.mp hray).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have hge_lim : (f (φ t) - η) * Real.sqrt (v 0 * v 1) ≤ ⟪∇ (valueFunction f) (φ t), v⟫_ℝ := by
      refine ge_of_tendsto hsl_ray ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos hr_pos)] with h hh
      have hh_δ₀ : h ≤ δ₀ := hh.2.le.trans (min_le_left _ _)
      have hh_r : h < r := hh.2.trans_le (min_le_right _ _)
      have hseg := valueFunction_ge_add_straightLine hf (hδ₀_box h ⟨hh.1.le, hh_δ₀⟩) hφt_box
        (coordLe_iff.mpr ⟨le_add_of_nonneg_right (mul_nonneg hh.1.le (hv_nonneg 0)),
          le_add_of_nonneg_right (mul_nonneg hh.1.le (hv_nonneg 1))⟩)
      have hsq : Real.sqrt (((φ t + h • v) 0 - φ t 0) * ((φ t + h • v) 1 - φ t 1)) =
          h * Real.sqrt (v 0 * v 1) := by
        rw [show ((φ t + h • v) 0 - φ t 0) * ((φ t + h • v) 1 - φ t 1) = h ^ 2 * (v 0 * v 1) by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
          Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.1.le]
      rw [add_sub_cancel_left, hsq] at hseg
      have hs_cont : ContinuousOn (fun s : ℝ ↦ f (φ t + s • (h • v))) (uIcc 0 1) := by
        rw [uIcc_of_le (zero_le_one' ℝ)]
        have hlin : Continuous (fun s : ℝ ↦ φ t + s • (h • v)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        refine hf.comp hlin.continuousOn fun s hs ↦ ?_
        rw [smul_smul]
        exact hδ₀_box (s * h)
          ⟨mul_nonneg hs.1 hh.1.le, (mul_le_of_le_one_left hh.1.le hs.2).trans hh_δ₀⟩
      have hint : (f (φ t) - η) * (h * Real.sqrt (v 0 * v 1)) ≤
          ∫ s in (0 : ℝ)..1, f (φ t + s • (h • v)) * (h * Real.sqrt (v 0 * v 1)) := by
        rw [← show ∫ _s in (0 : ℝ)..1, (f (φ t) - η) * (h * Real.sqrt (v 0 * v 1)) =
          (f (φ t) - η) * (h * Real.sqrt (v 0 * v 1)) by simp]
        refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (hs_cont.mul continuousOn_const).intervalIntegrable fun s hs ↦
            mul_le_mul_of_nonneg_right ?_ (mul_nonneg hh.1.le (Real.sqrt_nonneg _))
        have hsh_le : s * h ≤ h := mul_le_of_le_one_left hh.1.le hs.2
        have hclose := hr ⟨mul_nonneg hs.1 hh.1.le, hsh_le.trans hh_δ₀⟩
          (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hs.1 hh.1.le)]; linarith)
        rw [Real.dist_eq, zero_smul, add_zero, ← smul_smul] at hclose
        linarith [(abs_lt.mp hclose).1]
      rw [slope_def_field, sub_zero, zero_smul, add_zero]
      calc (f (φ t) - η) * Real.sqrt (v 0 * v 1)
          = ((f (φ t) - η) * (h * Real.sqrt (v 0 * v 1))) / h := by field_simp [hh.1.ne']
        _ ≤ (valueFunction f (φ t + h • v) - valueFunction f (φ t)) / h :=
            div_le_div_of_nonneg_right (by linarith) hh.1.le
    have hη_mul : η * Real.sqrt (v 0 * v 1) ≤ ε :=
      (mul_le_mul_of_nonneg_left (by linarith) hη_pos.le).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    linarith
  linarith

/-! ### Section 4: Monotonicity, Strict Monotonicity, and Zero-Locus -/

private lemma segment_mem_box01 {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ box01) (hy : y ∈ box01) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    y + s • (x - y) ∈ box01 := by
  rw [mem_box01_iff] at hx hy ⊢
  have hconv : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      0 ≤ a + s * (b - a) ∧ a + s * (b - a) ≤ 1 := fun a b ha0 ha1 hb0 hb1 ↦ by
    rw [show a + s * (b - a) = (1 - s) * a + s * b by ring]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ha0) (mul_nonneg hs.1 hb0),
      by nlinarith [hs.1, hs.2]⟩
  exact ⟨hconv (y 0) (x 0) hy.1.1 hy.1.2 hx.1.1 hx.1.2,
    hconv (y 1) (x 1) hy.2.1 hy.2.2 hx.2.1 hx.2.2⟩

private lemma continuousOn_segment {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) (hy : y ∈ box01) :
    ContinuousOn (fun s : ℝ ↦ f (y + s • (x - y))) (Set.Icc 0 1) :=
  hf.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    fun _ hs ↦ segment_mem_box01 hx hy hs

/-- Coordinatewise monotonicity of the value function: if $y \le x$ in $[0, 1]^2$, then
$u(y) \le u(x)$. -/
theorem valueFunction_mono {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) (hy : y ∈ box01) (hyx : CoordLe y x) :
    valueFunction f y ≤ valueFunction f x := by
  have hseg := valueFunction_ge_add_straightLine hf hx hy hyx
  have hint : 0 ≤ ∫ s in (0 : ℝ)..1, f (y + s • (x - y)) * Real.sqrt ((x 0 - y 0) * (x 1 - y 1)) :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (hf_nonneg _ (segment_mem_box01 hx hy hs)) (Real.sqrt_nonneg _)
  linarith

/-- Strict coordinatewise monotonicity where $f(x) > 0$: if $x, y \in [0, 1]^2$, $y_1 < x_1$,
$y_2 < x_2$, and $f(x) > 0$, then $u(y) < u(x)$. -/
theorem valueFunction_strictMono_of_pos {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) (hy : y ∈ box01)
    (hyx : CoordLt y x) (hfx : 0 < f x) :
    valueFunction f y < valueFunction f x := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_segment hf hx hy 1 ⟨zero_le_one, le_rfl⟩) (f x / 2) (half_pos hfx)
  set θ := max (1 / 2 : ℝ) (1 - r / 2)
  have hθ0 : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _)
  have hθ_lt1 : θ < 1 := max_lt (by norm_num) (sub_lt_self 1 (half_pos hr_pos))
  let w : EuclideanSpace ℝ (Fin 2) := y + θ • (x - y)
  have hw_box : w ∈ box01 := segment_mem_box01 hx hy ⟨hθ0, hθ_lt1.le⟩
  rcases coordLt_iff.mp hyx with ⟨hyx0, hyx1⟩
  have hwx0 : w 0 < x 0 := by dsimp [w]; nlinarith [sub_pos.mpr hθ_lt1]
  have hwx1 : w 1 < x 1 := by dsimp [w]; nlinarith [sub_pos.mpr hθ_lt1]
  have hmono_yw := valueFunction_mono hf hf_nonneg hw_box hy (coordLe_iff.mpr
    ⟨le_add_of_nonneg_right (mul_nonneg hθ0 (sub_nonneg.mpr hyx0.le)),
      le_add_of_nonneg_right (mul_nonneg hθ0 (sub_nonneg.mpr hyx1.le))⟩)
  have hseg_wx := valueFunction_ge_add_straightLine hf hx hw_box
    (coordLe_iff.mpr ⟨hwx0.le, hwx1.le⟩)
  set C := Real.sqrt ((x 0 - w 0) * (x 1 - w 1))
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hwx0) (sub_pos.mpr hwx1))
  have hf_seg_cont : ContinuousOn (fun s : ℝ ↦ f (w + s • (x - w))) (uIcc 0 1) := by
    rw [uIcc_of_le (zero_le_one' ℝ)]; exact continuousOn_segment hf hx hw_box
  have hint_pos : f x / 2 * C ≤ ∫ s in (0 : ℝ)..1, f (w + s • (x - w)) * C := by
    rw [← show ∫ _s in (0 : ℝ)..1, f x / 2 * C = f x / 2 * C by simp]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hf_seg_cont.mul continuousOn_const).intervalIntegrable fun s hs ↦
        mul_le_mul_of_nonneg_right ?_ hC_pos.le
    have hpt : w + s • (x - w) = y + (θ + s * (1 - θ)) • (x - y) := by
      ext i; simp only [w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hu_mem : θ + s * (1 - θ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hs.1, hθ_lt1.le], by nlinarith [hs.2, hθ_lt1.le]⟩
    have hclose := hr hu_mem (by
      rw [Real.dist_eq, show θ + s * (1 - θ) - 1 = -((1 - s) * (1 - θ)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hθ_lt1.le))]
      nlinarith [hs.1, le_max_right (1 / 2 : ℝ) (1 - r / 2), hr_pos])
    rw [Real.dist_eq, one_smul, add_sub_cancel, ← hpt] at hclose
    linarith [(abs_lt.mp hclose).1]
  linarith [mul_pos (half_pos hfx) hC_pos]

/-- Zero-locus characterisation on $(0, 1]^2$: for $x \in (0, 1]^2$, $u(x) = 0$ if and only if
$f(y) = 0$ for all $y \in [0, 1]^2$ with $y \le x$. -/
theorem valueFunction_eq_zero_iff_forall_coordLe {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ hjbDomain) :
    valueFunction f x = 0 ↔ ∀ y ∈ box01, CoordLe y x → f y = 0 := by
  rcases mem_hjbDomain_iff.mp hx with ⟨⟨hx0_pos, hx0_le⟩, ⟨hx1_pos, hx1_le⟩⟩
  have hx_box : x ∈ box01 := mem_box01_iff.mpr ⟨⟨hx0_pos.le, hx0_le⟩, ⟨hx1_pos.le, hx1_le⟩⟩
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨fun hu0 y hy hyx ↦ ?_, fun hzero ↦ ?_⟩
  · by_contra hfy_ne
    have hfy_pos : 0 < f y := lt_of_le_of_ne (hf_nonneg y hy) (Ne.symm hfy_ne)
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp
      (continuousOn_segment hf hx_box hy 0 ⟨le_rfl, zero_le_one⟩) (f y / 2) (half_pos hfy_pos)
    set θ := min (1 : ℝ) (r / 2)
    have hθ_pos : 0 < θ := lt_min zero_lt_one (half_pos hr_pos)
    have hθ_le1 : θ ≤ 1 := min_le_left _ _
    let w : EuclideanSpace ℝ (Fin 2) := y + θ • (x - y)
    have hw_box : w ∈ box01 := segment_mem_box01 hx_box hy ⟨hθ_pos.le, hθ_le1⟩
    have hy_mem := mem_box01_iff.mp hy
    have hyx_mem := coordLe_iff.mp hyx
    have h0w_lt : CoordLt 0 w := coordLt_iff.mpr
      ⟨by simp only [w, PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]; nlinarith [hy_mem.1.1, sub_nonneg.mpr hθ_le1],
        by simp only [w, PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]; nlinarith [hy_mem.2.1, sub_nonneg.mpr hθ_le1]⟩
    have hwx_le : CoordLe w x := coordLe_iff.mpr
      ⟨by dsimp [w]; nlinarith [sub_nonneg.mpr hθ_le1, hyx_mem.1],
        by dsimp [w]; nlinarith [sub_nonneg.mpr hθ_le1, hyx_mem.2]⟩
    have hclose := hr ⟨hθ_pos.le, hθ_le1⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]; linarith [min_le_right (1 : ℝ) (r / 2)])
    rw [Real.dist_eq, zero_smul, add_zero] at hclose
    have hpos_w := valueFunction_strictMono_of_pos hf hf_nonneg hw_box
      (by simp [mem_box01_iff]) h0w_lt (by linarith [(abs_lt.mp hclose).1, half_pos hfy_pos])
    rw [valueFunction_zero] at hpos_w
    linarith [valueFunction_mono hf hf_nonneg hx_box hw_box hwx_le]
  · refine le_antisymm ?_ (valueFunction_nonneg hf hf_nonneg hx_box)
    rw [valueFunction_def, timeValueFunction_def]
    refine csSup_le ((admissiblePathTo_nonempty ht1 hx_box).image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [pathActionOn_def, intervalIntegral.integral_of_le zero_le_one]
    have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hmem := hφ.mem_box01_of_mem_Icc ht1 hx_box ⟨hs.1.le, hs.2⟩
      rw [hzero (φ s) hmem.1 hmem.2, zero_mul]
    rw [integral_congr_ae hae, integral_zero]

/-! ### Section 5: $1/2$-Hölder Continuity of $u$ and Lipschitz Continuity of $u^2$ -/

private lemma valueFunction_sub_le_mul_sqrt_dist_of_coordLe {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {M : ℝ} (hf_bound : ∀ w ∈ box01, 0 ≤ f w ∧ f w ≤ M)
    {z x : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ box01) (hx : x ∈ box01) (hzx : CoordLe z x) :
    valueFunction f x ≤ valueFunction f z + M * Real.sqrt (dist x z) := by
  have hf_nonneg : ∀ w ∈ box01, 0 ≤ f w := fun w hw ↦ (hf_bound w hw).1
  have hM0 : 0 ≤ M := (hf_bound z hz).1.trans (hf_bound z hz).2
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨φ, hφ, _, _, hopt⟩ := exists_maximizer_valueFunction hf hf_nonneg hx
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac, hφ0, hφ1, hderiv⟩
  have hφ' : IsAdmissiblePathTo 1 x φ := isAdmissiblePathTo_iff.mpr ⟨hac, hφ0, hφ1, hderiv⟩
  have hci : ∀ i : Fin 2, ContinuousOn (fun s ↦ φ s i) (Set.Icc 0 1) := fun i ↦
    (EuclideanSpace.proj i).continuous.comp_continuousOn
      (by simpa [uIcc_of_le zero_le_one] using hac.continuousOn)
  rcases mem_box01_iff.mp hz with ⟨⟨hz0, _⟩, ⟨hz1, _⟩⟩
  rcases coordLe_iff.mp hzx with ⟨hzx0, hzx1⟩
  obtain ⟨τ₀, hτ₀, hφτ₀⟩ := intermediate_value_Icc zero_le_one (hci 0)
    ⟨by simpa [hφ0] using hz0, by simpa [hφ1] using hzx0⟩
  obtain ⟨τ₁, hτ₁, hφτ₁⟩ := intermediate_value_Icc zero_le_one (hci 1)
    ⟨by simpa [hφ0] using hz1, by simpa [hφ1] using hzx1⟩
  set τ := min τ₀ τ₁
  have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hτ₀.1 hτ₁.1, (min_le_left _ _).trans hτ₀.2⟩
  have hτ_mem : τ ∈ unitInterval01 := unitInterval01_def ▸ hτ_Icc
  have hτ_le_z : CoordLe (φ τ) z := coordLe_iff.mpr
    ⟨hφτ₀ ▸ hφ'.monotoneOn_coord 0 hτ_mem (unitInterval01_def ▸ hτ₀) (min_le_left _ _),
      hφτ₁ ▸ hφ'.monotoneOn_coord 1 hτ_mem (unitInterval01_def ▸ hτ₁) (min_le_right _ _)⟩
  have hadj := pathActionOn_add_adjacent hf hφ' ht1 hx le_rfl hτ_Icc.1 hτ_Icc.2 le_rfl
  have hφτ_mem := hφ'.mem_box01_of_mem_Icc ht1 hx hτ_Icc
  have hact_left : pathActionOn f 0 τ φ ≤ valueFunction f z := by
    rw [← valueFunction_eq_pathActionOn_of_optimal hf hx hφ'
      (by rwa [variationalObjective_def]) hτ_mem]
    exact valueFunction_mono hf hf_nonneg hz hφτ_mem.1 hτ_le_z
  have hact_right : pathActionOn f τ 1 φ ≤ M * Real.sqrt (dist x z) := by
    have hcs := pathActionOn_le_mul_sqrt hf hφ' ht1 hx hτ_Icc.1 hτ_Icc.2 le_rfl hM0 fun s hs ↦
      (hf_bound (φ s) (hφ'.mem_box01_of_mem_Icc ht1 hx ⟨hτ_Icc.1.trans hs.1, hs.2⟩).1).2
    rw [hφ1] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hM0)
    rcases mem_box01_iff.mp hx with ⟨⟨_, hx0_le1⟩, ⟨_, hx1_le1⟩⟩
    rcases mem_box01_iff.mp hφτ_mem.1 with ⟨⟨hτ0_ge0, _⟩, ⟨hτ1_ge0, _⟩⟩
    dsimp only at hφτ₀ hφτ₁
    rcases min_choice τ₀ τ₁ with hmin | hmin
    · have hτ_eq : τ = τ₀ := hmin
      rw [hτ_eq] at hτ1_ge0 ⊢
      rw [hφτ₀]
      exact (mul_le_mul_of_nonneg_left (by linarith : x 1 - φ τ₀ 1 ≤ 1)
        (sub_nonneg.mpr hzx0)).trans
        (by rw [mul_one, ← Real.norm_of_nonneg (sub_nonneg.mpr hzx0), ← PiLp.sub_apply,
          dist_eq_norm]; exact PiLp.norm_apply_le (x - z) 0)
    · have hτ_eq : τ = τ₁ := hmin
      rw [hτ_eq] at hτ0_ge0 ⊢
      rw [hφτ₁]
      exact (mul_le_mul_of_nonneg_right (by linarith : x 0 - φ τ₁ 0 ≤ 1)
        (sub_nonneg.mpr hzx1)).trans
        (by rw [one_mul, ← Real.norm_of_nonneg (sub_nonneg.mpr hzx1), ← PiLp.sub_apply,
          dist_eq_norm]; exact PiLp.norm_apply_le (x - z) 1)
  linarith

/-- Quantitative $1/2$-Hölder estimate on $[0, 1]^2$: if $0 \le f \le M$ on $[0, 1]^2$, then
$|u(x) - u(y)| \le M \sqrt{\mathrm{dist}(x, y)}$ for all $x, y \in [0, 1]^2$. -/
theorem abs_valueFunction_sub_le_mul_sqrt_dist {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {M : ℝ} (hf_bound : ∀ z ∈ box01, 0 ≤ f z ∧ f z ≤ M)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) (hy : y ∈ box01) :
    |valueFunction f x - valueFunction f y| ≤ M * Real.sqrt (dist x y) := by
  have hf_nonneg : ∀ w ∈ box01, 0 ≤ f w := fun w hw ↦ (hf_bound w hw).1
  have hM0 : 0 ≤ M := (hf_bound x hx).1.trans (hf_bound x hx).2
  let z : EuclideanSpace ℝ (Fin 2) := vec2 (min (x 0) (y 0)) (min (x 1) (y 1))
  have hz_box : z ∈ box01 := by
    rcases mem_box01_iff.mp hx with ⟨⟨hx00, hx01⟩, ⟨hx10, hx11⟩⟩
    rcases mem_box01_iff.mp hy with ⟨⟨hy00, hy01⟩, ⟨hy10, hy11⟩⟩
    simp only [z, mem_box01_iff, vec2_zero_apply, vec2_one_apply]
    exact ⟨⟨le_min hx00 hy00, (min_le_left _ _).trans hx01⟩,
      ⟨le_min hx10 hy10, (min_le_left _ _).trans hx11⟩⟩
  have hzx : CoordLe z x := by simp [z, coordLe_iff]
  have hzy : CoordLe z y := by simp [z, coordLe_iff]
  have hmin_sq : ∀ a b : ℝ, ‖a - min a b‖ ^ 2 ≤ ‖a - b‖ ^ 2 ∧
      ‖b - min a b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, sub_self, norm_zero, norm_sub_rev, zero_pow two_ne_zero]
      exact ⟨sq_nonneg _, le_rfl⟩
    · rw [min_eq_right h, sub_self, norm_zero, zero_pow two_ne_zero]
      exact ⟨le_rfl, sq_nonneg _⟩
  have hdist_xz : dist x z ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [z, PiLp.sub_apply, vec2_zero_apply, vec2_one_apply]
    exact Real.sqrt_le_sqrt (add_le_add (hmin_sq (x 0) (y 0)).1 (hmin_sq (x 1) (y 1)).1)
  have hdist_yz : dist y z ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [z, PiLp.sub_apply, vec2_zero_apply, vec2_one_apply]
    exact Real.sqrt_le_sqrt (add_le_add (hmin_sq (x 0) (y 0)).2 (hmin_sq (x 1) (y 1)).2)
  have hmx := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist_xz) hM0
  have hmy := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist_yz) hM0
  rw [abs_le]
  exact ⟨by linarith [valueFunction_mono hf hf_nonneg hx hz_box hzx,
      valueFunction_sub_le_mul_sqrt_dist_of_coordLe hf hf_bound hz_box hy hzy],
    by linarith [valueFunction_mono hf hf_nonneg hy hz_box hzy,
      valueFunction_sub_le_mul_sqrt_dist_of_coordLe hf hf_bound hz_box hx hzx]⟩

/-- The value function $u$ is $1/2$-Hölder continuous on $[0, 1]^2$ with constant $M$ whenever
$0 \le f \le M$ on $[0, 1]^2$. -/
theorem holderOnWith_valueFunction {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {M : ℝ} (hf_bound : ∀ z ∈ box01, 0 ≤ f z ∧ f z ≤ M) :
    HolderOnWith (Real.toNNReal M) (1 / 2 : ℝ≥0) (valueFunction f) box01 := by
  have h0_box : (0 : EuclideanSpace ℝ (Fin 2)) ∈ box01 := by simp [mem_box01_iff]
  have hM0 : 0 ≤ M := (hf_bound 0 h0_box).1.trans (hf_bound 0 h0_box).2
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal M hM0, show dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) =
    Real.sqrt (dist x y) by rw [Real.sqrt_eq_rpow]; norm_num]
  exact abs_valueFunction_sub_le_mul_sqrt_dist hf hf_bound hx hy

/-- Continuity of the value function $u$ on $[0, 1]^2$ when $f$ is continuous and non-negative on
$[0, 1]^2$. -/
theorem continuousOn_valueFunction {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z) :
    ContinuousOn (valueFunction f) box01 := by
  obtain ⟨M, hM⟩ := isCompact_box01.exists_bound_of_continuousOn hf
  have hbound : ∀ z ∈ box01, 0 ≤ f z ∧ f z ≤ M := fun z hz ↦
    ⟨hf_nonneg z hz, (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)⟩
  exact (holderOnWith_valueFunction hf hbound).continuousOn (by norm_num : (0 : ℝ≥0) < 1 / 2)

private def swapVec2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (x 1) (x 0)

private lemma isometry_swapVec2 : Isometry swapVec2 := by
  rw [isometry_iff_dist_eq]; intro x y
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [swapVec2, PiLp.sub_apply, vec2_zero_apply, vec2_one_apply, add_comm]

private lemma swapVec2_involutive (x : EuclideanSpace ℝ (Fin 2)) : swapVec2 (swapVec2 x) = x := by
  simp only [swapVec2, vec2_zero_apply, vec2_one_apply, vec2_eta]

private lemma swapVec2_mem_box01 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) :
    swapVec2 x ∈ box01 := by
  rcases mem_box01_iff.mp hx with ⟨h0, h1⟩
  simp only [swapVec2, mem_box01_iff, vec2_zero_apply, vec2_one_apply]; exact ⟨h1, h0⟩

private lemma valueFunction_comp_swapVec2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    valueFunction (f ∘ swapVec2) (swapVec2 x) = valueFunction f x := by
  have hmap : ∀ z (ψ : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsAdmissiblePathTo 1 z ψ → IsAdmissiblePathTo 1 (swapVec2 z) (swapVec2 ∘ ψ) := fun z ψ hψ ↦ by
    rcases isAdmissiblePathTo_iff.mp hψ with ⟨hac, h0, h1, hd⟩
    refine isAdmissiblePathTo_iff.mpr
      ⟨isometry_swapVec2.lipschitzWith.comp_absolutelyContinuousOnInterval hac,
        by simp [swapVec2, h0], by simp [h1], ?_⟩
    filter_upwards [hd] with s hs; simpa [Function.comp_def, swapVec2] using hs.symm
  have hact : ∀ φ, pathActionOn (f ∘ swapVec2) 0 1 (swapVec2 ∘ φ) = pathActionOn f 0 1 φ :=
    fun φ ↦ by
      simp only [pathActionOn_def, Function.comp_def, swapVec2, vec2_zero_apply, vec2_one_apply,
        vec2_eta]
      congr 1; ext s; rw [mul_comm (deriv (fun τ ↦ φ τ 1) s)]
  rw [valueFunction_def, valueFunction_def, timeValueFunction_def, timeValueFunction_def]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ψ, hψ, hr⟩ ↦ ?_, fun ⟨φ, hφ, hr⟩ ↦ ⟨swapVec2 ∘ φ, hmap x φ hφ, hr ▸ hact φ⟩⟩
  have hcomp : swapVec2 ∘ swapVec2 ∘ ψ = ψ := funext fun s ↦ swapVec2_involutive (ψ s)
  exact ⟨swapVec2 ∘ ψ, by simpa [swapVec2_involutive] using hmap (swapVec2 x) ψ hψ,
    hr ▸ by have h2 := hact (swapVec2 ∘ ψ); rw [hcomp] at h2; exact h2.symm⟩

private lemma valueFunction_sq_sub_le_first_coord {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : ℝ≥0} (hf_lip : LipschitzOnWith K f box01) {M : ℝ}
    (hf_bound : ∀ z ∈ box01, 0 ≤ f z ∧ f z ≤ M)
    {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hc : c ∈ unitInterval01) :
    |(valueFunction f (vec2 b c)) ^ 2 - (valueFunction f (vec2 a c)) ^ 2| ≤
      (M + K) ^ 2 * (b - a) := by
  have hf_cont : ContinuousOn f box01 := hf_lip.continuousOn
  have hf_nonneg : ∀ z ∈ box01, 0 ≤ f z := fun z hz ↦ (hf_bound z hz).1
  rcases mem_unitInterval01_iff.mp hc with ⟨hc0, hc1⟩
  have hp_box : vec2 a c ∈ box01 := by simp [mem_box01_iff, ha0, hab.trans hb1, hc0, hc1]
  have hq_box : vec2 b c ∈ box01 := by simp [mem_box01_iff, ha0.trans hab, hb1, hc0, hc1]
  have hM0 : 0 ≤ M := (hf_bound _ hp_box).1.trans (hf_bound _ hp_box).2
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · set h := b - a
    have hh_pos : 0 < h := sub_pos.mpr hlt
    have hb_pos : 0 < b := ha0.trans_lt hlt
    have hup_nonneg : 0 ≤ valueFunction f (vec2 a c) :=
      valueFunction_nonneg hf_cont hf_nonneg hp_box
    have hup_le_uq : valueFunction f (vec2 a c) ≤ valueFunction f (vec2 b c) :=
      valueFunction_mono hf_cont hf_nonneg hq_box hp_box (by simp [coordLe_iff, hlt.le])
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hup_nonneg hup_le_uq 2))]
    have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
    obtain ⟨ψ, hψ, _, _, hψ_opt⟩ := exists_maximizer_valueFunction hf_cont hf_nonneg hq_box
    set r := a / b
    have hr0 : 0 ≤ r := div_nonneg ha0 hb_pos.le
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vec2 (r * ψ s 0) (ψ s 1)
    rcases isAdmissiblePathTo_iff.mp hψ with ⟨hac_ψ, hψ0, hψ1, hderiv_ψ⟩
    have hψ' : IsAdmissiblePathTo 1 (vec2 b c) ψ :=
      isAdmissiblePathTo_iff.mpr ⟨hac_ψ, hψ0, hψ1, hderiv_ψ⟩
    have hφ_adm : IsAdmissiblePathTo 1 (vec2 a c) φ := by
      have hac0 : AbsolutelyContinuousOnInterval (fun τ ↦ φ τ 0) 0 1 := by
        simpa [φ] using (ac_coord_of_ac hac_ψ 0).const_mul r
      have hac1 : AbsolutelyContinuousOnInterval (fun τ ↦ φ τ 1) 0 1 := by
        simpa [φ] using ac_coord_of_ac hac_ψ 1
      have hmono0 : MonotoneOn (fun τ ↦ φ τ 0) unitInterval01 := fun s₁ hs₁ s₂ hs₂ hs ↦ by
        simpa [φ] using mul_le_mul_of_nonneg_left (hψ'.monotoneOn_coord 0 hs₁ hs₂ hs) hr0
      have hmono1 : MonotoneOn (fun τ ↦ φ τ 1) unitInterval01 := by
        simpa [φ] using hψ'.monotoneOn_coord 1
      refine isAdmissiblePathTo_iff.mpr ⟨ac_of_ac_coords hac0 hac1, by simp [φ, hψ0], ?_,
        ae_deriv_nonneg_of_monotoneOn hmono0 hmono1⟩
      dsimp [φ]; rw [hψ1, vec2_zero_apply, vec2_one_apply, div_mul_cancel₀ a hb_pos.ne']
    have hφ_le_up : pathActionOn f 0 1 φ ≤ valueFunction f (vec2 a c) :=
      valueFunction_def f _ ▸ timeValueFunction_def f 1 _ ▸
        le_csSup (bddAbove_pathActionOn_admissiblePathTo hf_cont ht1 hp_box) ⟨φ, hφ_adm, rfl⟩
    have hsq_int : IntervalIntegrable
        (fun s ↦ Real.sqrt (deriv (fun τ ↦ ψ τ 0) s * deriv (fun τ ↦ ψ τ 1) s)) volume 0 1 := by
      simpa using hψ'.intervalIntegrable_action (continuousOn_const (c := (1 : ℝ)))
        ht1 hq_box le_rfl zero_le_one le_rfl
    have hsq_bound : ∫ s in (0 : ℝ)..1,
        Real.sqrt (deriv (fun τ ↦ ψ τ 0) s * deriv (fun τ ↦ ψ τ 1) s) ≤ Real.sqrt (b * c) := by
      simpa [pathActionOn_def] using pathActionOn_zero_t_le_mul_sqrt
        (continuousOn_const (c := (1 : ℝ))) hψ' ht1 hq_box (M := 1) fun _ _ ↦ by simp
    have haction_cmp : Real.sqrt r * pathActionOn f 0 1 ψ -
        (K : ℝ) * h * Real.sqrt r *
          ∫ s in (0 : ℝ)..1, Real.sqrt (deriv (fun τ ↦ ψ τ 0) s * deriv (fun τ ↦ ψ τ 1) s) ≤
        pathActionOn f 0 1 φ := by
      have hint1 := (hψ'.intervalIntegrable_action hf_cont ht1 hq_box le_rfl zero_le_one
        le_rfl).const_mul (Real.sqrt r)
      have hint2 := hsq_int.const_mul ((K : ℝ) * h * Real.sqrt r)
      have hint_φ := hφ_adm.intervalIntegrable_action hf_cont ht1 hp_box le_rfl zero_le_one le_rfl
      rw [pathActionOn_def, pathActionOn_def, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hint1.sub hint2) hint_φ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs_Icc
      have hψs_mem := hψ'.mem_box01_of_mem_Icc ht1 hq_box hs_Icc
      have hφs_mem := hφ_adm.mem_box01_of_mem_Icc ht1 hp_box hs_Icc
      have hdist_φψ : dist (φ s) (ψ s) ≤ h := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hd_c0 : (φ s - ψ s) 0 = -(h / b * ψ s 0) := by
          simp only [φ, PiLp.sub_apply, vec2_zero_apply, r, h]; field_simp [hb_pos.ne']; ring
        have hprod_pos : 0 ≤ h / b * ψ s 0 :=
          mul_nonneg (div_nonneg hh_pos.le hb_pos.le) (mem_box01_iff.mp hψs_mem.1).1.1
        have hψs0_le_b : ψ s 0 ≤ b := by simpa using (coordLe_iff.mp hψs_mem.2).1
        rw [hd_c0, show (φ s - ψ s) 1 = 0 by simp [φ]]
        simp only [norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, Real.norm_of_nonneg hprod_pos, Real.sqrt_sq hprod_pos]
        exact (mul_le_mul_of_nonneg_left hψs0_le_b
          (div_nonneg hh_pos.le hb_pos.le)).trans_eq (div_mul_cancel₀ h hb_pos.ne')
      have hkh := (lipschitzOnWith_iff_dist_le_mul.mp hf_lip (φ s) hφs_mem.1 (ψ s)
        hψs_mem.1).trans (mul_le_mul_of_nonneg_left hdist_φψ K.coe_nonneg)
      rw [Real.dist_eq] at hkh
      have hd_φ : deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s =
          r * (deriv (fun τ ↦ ψ τ 0) s * deriv (fun τ ↦ ψ τ 1) s) := by
        simp only [φ, vec2_zero_apply, vec2_one_apply, deriv_const_mul_field]; ring
      rw [hd_φ, Real.sqrt_mul hr0]
      set sq := Real.sqrt (deriv (fun τ ↦ ψ τ 0) s * deriv (fun τ ↦ ψ τ 1) s)
      calc Real.sqrt r * (f (ψ s) * sq) - (K : ℝ) * h * Real.sqrt r * sq
          = (f (ψ s) - (K : ℝ) * h) * (Real.sqrt r * sq) := by ring
        _ ≤ f (φ s) * (Real.sqrt r * sq) :=
            mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hkh).1]) (by positivity)
    rw [hψ_opt] at haction_cmp
    set δ := (K : ℝ) * h * Real.sqrt (a * c)
    have hδ_pos : 0 ≤ δ := by positivity
    have hr_bc : Real.sqrt r * Real.sqrt (b * c) = Real.sqrt (a * c) := by
      rw [← Real.sqrt_mul hr0]; congr 1; dsimp [r]; field_simp [hb_pos.ne']
    have hkey : Real.sqrt r * valueFunction f (vec2 b c) ≤ valueFunction f (vec2 a c) + δ := by
      have h1 := (mul_le_mul_of_nonneg_left hsq_bound
        (by positivity : 0 ≤ (K : ℝ) * h * Real.sqrt r)).trans_eq
        (by rw [mul_assoc ((K : ℝ) * h), hr_bc])
      linarith
    have hsq_key : r * (valueFunction f (vec2 b c)) ^ 2 ≤
        (valueFunction f (vec2 a c)) ^ 2 + 2 * valueFunction f (vec2 a c) * δ + δ ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
        (hup_nonneg.trans hup_le_uq)) hkey 2
      rw [mul_pow, Real.sq_sqrt hr0] at h1
      linarith [show (valueFunction f (vec2 a c) + δ) ^ 2 =
        (valueFunction f (vec2 a c)) ^ 2 + 2 * valueFunction f (vec2 a c) * δ + δ ^ 2 by ring]
    have hnorm_bound : ∀ z ∈ box01, ‖f z‖ ≤ M := fun z hz ↦
      (Real.norm_of_nonneg (hf_bound z hz).1).trans_le (hf_bound z hz).2
    have huq_bound : (valueFunction f (vec2 b c)) ^ 2 ≤ M ^ 2 * b := by
      have hsq := pow_le_pow_left₀ (hup_nonneg.trans hup_le_uq)
        (valueFunction_le_mul_sqrt hf_cont hq_box hnorm_bound) 2
      simp only [vec2_zero_apply, vec2_one_apply] at hsq
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hb_pos.le hc0), ← mul_assoc] at hsq
      exact hsq.trans (mul_le_of_le_one_right (by positivity) hc1)
    have hsq_ac : Real.sqrt (a * c) ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt
      ((mul_le_of_le_one_right ha0 hc1).trans (hlt.le.trans hb1))
    have hup_bound : valueFunction f (vec2 a c) ≤ M := by
      have h1 := valueFunction_le_mul_sqrt hf_cont hp_box hnorm_bound
      simp only [vec2_zero_apply, vec2_one_apply] at h1
      exact h1.trans (mul_le_of_le_one_right hM0 hsq_ac)
    have hδ_bound : δ ≤ (K : ℝ) * h := mul_le_of_le_one_right (by positivity) hsq_ac
    have hterm1 : h / b * (valueFunction f (vec2 b c)) ^ 2 ≤ M ^ 2 * h :=
      (mul_le_mul_of_nonneg_left huq_bound
        (div_nonneg hh_pos.le hb_pos.le)).trans_eq (by field_simp [hb_pos.ne'])
    have hterm2 : 2 * valueFunction f (vec2 a c) * δ ≤ 2 * M * (K : ℝ) * h := by
      have := mul_le_mul hup_bound hδ_bound hδ_pos hM0; linarith
    have hterm3 : δ ^ 2 ≤ (K : ℝ) ^ 2 * h := by
      have h1 : δ ^ 2 ≤ (K : ℝ) ^ 2 * h ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ hδ_pos hδ_bound 2
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_of_le_one_right hh_pos.le (by linarith)) (sq_nonneg _))
    have hr_sub : (valueFunction f (vec2 b c)) ^ 2 - h / b * (valueFunction f (vec2 b c)) ^ 2 =
        r * (valueFunction f (vec2 b c)) ^ 2 := by
      rw [← one_sub_mul]; congr 1; dsimp [r, h]; field_simp [hb_pos.ne']; ring
    linarith [show M ^ 2 * h + 2 * M * (K : ℝ) * h + (K : ℝ) ^ 2 * h = (M + K) ^ 2 * h by ring]

/-- Lipschitz regularity of the squared value function $v(x) = u(x)^2$ on $[0, 1]^2$ when $f$ is
Lipschitz and non-negative on $[0, 1]^2$. -/
theorem lipschitzOnWith_valueFunction_sq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : ℝ≥0} (hf_lip : LipschitzOnWith K f box01) {M : ℝ}
    (hf_bound : ∀ z ∈ box01, 0 ≤ f z ∧ f z ≤ M) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ (valueFunction f x) ^ 2) box01 := by
  have h0_box : (0 : EuclideanSpace ℝ (Fin 2)) ∈ box01 := by simp [mem_box01_iff]
  have hM0 : 0 ≤ M := (hf_bound 0 h0_box).1.trans (hf_bound 0 h0_box).2
  refine ⟨2 * (Real.toNNReal M + K) ^ 2, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  have hcoord0 : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ}, LipschitzOnWith K g box01 →
      (∀ z ∈ box01, 0 ≤ g z ∧ g z ≤ M) → ∀ p q c : ℝ,
      p ∈ unitInterval01 → q ∈ unitInterval01 → c ∈ unitInterval01 →
      |(valueFunction g (vec2 p c)) ^ 2 - (valueFunction g (vec2 q c)) ^ 2| ≤
        (M + K) ^ 2 * |p - q| := fun hg_lip hg_bd p q c hp hq hc ↦ by
    rcases mem_unitInterval01_iff.mp hp with ⟨hp0, hp1⟩
    rcases mem_unitInterval01_iff.mp hq with ⟨hq0, hq1⟩
    rcases le_total p q with hle | hle
    · rw [abs_sub_comm, abs_sub_comm p q, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact valueFunction_sq_sub_le_first_coord hg_lip hg_bd hp0 hle hq1 hc
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact valueFunction_sq_sub_le_first_coord hg_lip hg_bd hq0 hle hp1 hc
  have hf_swap_lip : LipschitzOnWith K (f ∘ swapVec2) box01 := by
    simpa using hf_lip.comp isometry_swapVec2.lipschitzWith.lipschitzOnWith
      fun z hz ↦ swapVec2_mem_box01 hz
  have hf_swap_bd : ∀ z ∈ box01, 0 ≤ (f ∘ swapVec2) z ∧ (f ∘ swapVec2) z ≤ M :=
    fun z hz ↦ hf_bound (swapVec2 z) (swapVec2_mem_box01 hz)
  rcases (box01_def ▸ hx) with ⟨hx0, hx1⟩
  rcases (box01_def ▸ hy) with ⟨hy0, hy1⟩
  have hd0 : |x 0 - y 0| ≤ dist x y := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hd1 : |x 1 - y 1| ≤ dist x y := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  rw [Real.dist_eq]; conv_lhs => rw [← vec2_eta x, ← vec2_eta y]
  have htri := dist_triangle ((valueFunction f (vec2 (x 0) (x 1))) ^ 2)
    ((valueFunction f (vec2 (y 0) (x 1))) ^ 2) ((valueFunction f (vec2 (y 0) (y 1))) ^ 2)
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at htri
  have h1 := hcoord0 hf_lip hf_bound (x 0) (y 0) (x 1) hx0 hy0 hx1
  have h2 := hcoord0 hf_swap_lip hf_swap_bd (x 1) (y 1) (y 0) hx1 hy1 hy0
  rw [show valueFunction (f ∘ swapVec2) (vec2 (x 1) (y 0)) = valueFunction f (vec2 (y 0) (x 1)) by
      simpa [swapVec2] using valueFunction_comp_swapVec2 f (vec2 (y 0) (x 1)),
    show valueFunction (f ∘ swapVec2) (vec2 (y 1) (y 0)) = valueFunction f (vec2 (y 0) (y 1)) by
      simpa [swapVec2] using valueFunction_comp_swapVec2 f (vec2 (y 0) (y 1))] at h2
  rw [show ((2 * (Real.toNNReal M + K) ^ 2 : ℝ≥0) : ℝ) = 2 * (M + K) ^ 2 by
    push_cast; rw [Real.coe_toNNReal M hM0]]
  linarith [mul_le_mul_of_nonneg_left hd0 (sq_nonneg (M + (K : ℝ))),
    mul_le_mul_of_nonneg_left hd1 (sq_nonneg (M + (K : ℝ)))]

/-! ### Section 6: Landmark-Constrained Total Value Function $u_{\mathrm{tot}}$ -/

/-- Landmark-constrained admissible path $\varphi \in \mathcal{A}(1, (1, 1))$ passing through $x$
at $t = 1 / 2$. -/
def IsLandmarkAdmissiblePath (x : EuclideanSpace ℝ (Fin 2))
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsAdmissiblePathTo 1 (vec2 1 1) φ ∧ φ (1 / 2) = x

/-- Definitional unfolding of `IsLandmarkAdmissiblePath`. -/
theorem isLandmarkAdmissiblePath_def (x : EuclideanSpace ℝ (Fin 2))
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsLandmarkAdmissiblePath x φ = (IsAdmissiblePathTo 1 (vec2 1 1) φ ∧ φ (1 / 2) = x) := by rfl

@[simp]
theorem isLandmarkAdmissiblePath_iff {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsLandmarkAdmissiblePath x φ ↔ IsAdmissiblePathTo 1 (vec2 1 1) φ ∧ φ (1 / 2) = x := by rfl

/-- Landmark-constrained total value function $u_{\mathrm{tot}}(x) =
\sup \{J(\varphi) : \varphi \in \mathcal{A}(1, (1, 1)), \varphi(1/2) = x\}$. -/
def totalValueFunction (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup (variationalObjective f '' {φ | IsLandmarkAdmissiblePath x φ})

/-- Definitional unfolding of `totalValueFunction`. -/
theorem totalValueFunction_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    totalValueFunction f x = sSup (variationalObjective f '' {φ | IsLandmarkAdmissiblePath x φ}) :=
  by rfl

/-- Reflected forcing function $f_{\mathrm{rev}}(y) = f(1 - y_1, 1 - y_2)$ on $[0, 1]^2$. -/
def reversedForcing (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  f (vec2 (1 - y 0) (1 - y 1))

/-- Definitional unfolding of `reversedForcing`. -/
theorem reversedForcing_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    reversedForcing f = fun y ↦ f (vec2 (1 - y 0) (1 - y 1)) := by rfl

@[simp]
theorem reversedForcing_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    reversedForcing f y = f (vec2 (1 - y 0) (1 - y 1)) := by rfl

private def revPt (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (1 - z 0) (1 - z 1)

private lemma revPt_involutive (z : EuclideanSpace ℝ (Fin 2)) : revPt (revPt z) = z := by
  simp only [revPt, vec2_zero_apply, vec2_one_apply, sub_sub_cancel, vec2_eta]

private lemma isometry_revPt : Isometry revPt := by
  rw [isometry_iff_dist_eq]; intro x y
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [revPt, PiLp.sub_apply, vec2_zero_apply, vec2_one_apply]
  rw [show 1 - x 0 - (1 - y 0) = -(x 0 - y 0) by ring,
    show 1 - x 1 - (1 - y 1) = -(x 1 - y 1) by ring, norm_neg, norm_neg]

private lemma revPt_mem_box01 {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ box01) :
    revPt z ∈ box01 := by
  rcases mem_box01_iff.mp hz with ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
  simp only [revPt, mem_box01_iff, vec2_zero_apply, vec2_one_apply]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma vec2_one_one_mem_box01 : vec2 1 1 ∈ box01 := by simp [mem_box01_iff]

private lemma reversed_tail_admissiblePath {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsLandmarkAdmissiblePath x φ) :
    let ψ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ revPt (φ (1 - u / 2))
    IsAdmissiblePathTo 1 (revPt x) ψ₂ ∧
      pathActionOn f (1 / 2) 1 φ = pathActionOn (reversedForcing f) 0 1 ψ₂ := by
  intro ψ₂
  rcases isLandmarkAdmissiblePath_iff.mp hφ with ⟨hφ_adm, hφ_half⟩
  rcases isAdmissiblePathTo_iff.mp hφ_adm with ⟨hac, _, hφ1, _⟩
  let θ : ℝ → ℝ := fun u ↦ (-1 / 2 : ℝ) * u + 1
  have hθ_eq : ∀ u, 1 - u / 2 = θ u := fun u ↦ by dsimp [θ]; ring
  have hθ_map : MapsTo θ (uIcc 0 1) (uIcc (1 / 2) 1) := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
    exact fun u hu ↦ ⟨by dsimp [θ]; linarith [hu.2], by dsimp [θ]; linarith [hu.1]⟩
  have hac_tail : AbsolutelyContinuousOnInterval φ (1 / 2) 1 := hac.mono
    (by rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc (by norm_num) le_rfl)
  have hac_ψ₂ : AbsolutelyContinuousOnInterval ψ₂ 0 1 :=
    isometry_revPt.lipschitzWith.comp_absolutelyContinuousOnInterval
      ((hac_tail.comp_affine (-1 / 2) 1 hθ_map).congr fun u _ ↦ congrArg φ (hθ_eq u).symm)
  have hψ₂_mono : ∀ i : Fin 2, MonotoneOn (fun τ ↦ ψ₂ τ i) unitInterval01 := by
    intro i u₁ hu₁ u₂ hu₂ hu
    rw [mem_unitInterval01_iff] at hu₁ hu₂
    have hm := @IsAdmissiblePathTo.monotoneOn_coord _ _ _ hφ_adm i
      (1 - u₂ / 2) (mem_unitInterval01_iff.mpr ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩)
      (1 - u₁ / 2) (mem_unitInterval01_iff.mpr ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩)
      (by linarith)
    dsimp only at hm; fin_cases i <;> simpa [ψ₂, revPt] using sub_le_sub_left hm 1
  refine ⟨isAdmissiblePathTo_iff.mpr ⟨hac_ψ₂,
    by dsimp [ψ₂, revPt]; rw [zero_div, sub_zero, hφ1]; simp,
    by dsimp [ψ₂]; norm_num [hφ_half],
    ae_deriv_nonneg_of_monotoneOn (hψ₂_mono 0) (hψ₂_mono 1)⟩, ?_⟩
  have hθ_ac : AbsolutelyContinuousOnInterval θ 0 1 :=
    (TauCeti.absolutelyContinuousOnInterval_add_smul (1 : ℝ) (-1 / 2 : ℝ) 0 1).congr
      fun u _ ↦ by dsimp [θ]; ring
  have hθ_anti : AntitoneOn θ (Set.Icc 0 1) := fun u₁ _ u₂ _ hu ↦ by dsimp [θ]; linarith
  have hθ_map' : MapsTo θ (Set.Icc 0 1) (uIcc (1 / 2) 1) := by
    simpa [uIcc_of_le zero_le_one] using hθ_map
  have hd_i : ∀ i : Fin 2, ∀ᵐ u, u ∈ uIcc 0 1 →
      HasDerivAt ((fun τ ↦ φ τ i) ∘ θ) (deriv θ u • deriv (fun τ ↦ φ τ i) (θ u)) u := fun i ↦
    (ac_coord_of_ac hac_tail i).ae_hasDerivAt_comp_of_antitoneOn hθ_ac zero_le_one hθ_anti hθ_map'
  set g : ℝ → ℝ :=
    fun s ↦ f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s)
  have hθ0 : θ 0 = 1 := by simp [θ]
  have hθ1 : θ 1 = 1 / 2 := by dsimp [θ]; ring
  have hg_int : IntervalIntegrable g volume (θ 0) (θ 1) := by
    rw [hθ0, hθ1]
    exact (hφ_adm.intervalIntegrable_action hf ⟨zero_lt_one, le_rfl⟩ vec2_one_one_mem_box01
      (by norm_num) (by norm_num) le_rfl).symm
  have hsub := hθ_ac.integral_deriv_smul_comp_of_antitoneOn zero_le_one hθ_anti hg_int
  rw [hθ0, hθ1, intervalIntegral.integral_symm (1 / 2) 1] at hsub
  have hθ_deriv : ∀ u : ℝ, deriv θ u = -1 / 2 := fun u ↦ by simp [θ]
  rw [pathActionOn_def, pathActionOn_def]
  have hcongr_int : ∫ u in (0 : ℝ)..1, reversedForcing f (ψ₂ u) *
        Real.sqrt (deriv (fun τ ↦ ψ₂ τ 0) u * deriv (fun τ ↦ ψ₂ τ 1) u) =
      -(∫ u in (0 : ℝ)..1, deriv θ u • g (θ u)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd_i 0, hd_i 1] with u hu0 hu1 hu_mem
    have hu_uIcc : u ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hu_mem
    have hd_ψ₂ : ∀ i : Fin 2, deriv (fun τ ↦ ψ₂ τ i) u = (1 / 2) * deriv (fun τ ↦ φ τ i) (θ u) :=
      fun i ↦ by
        have hc := (if hi : i = 0 then hi ▸ hu0 hu_uIcc else by
          fin_cases i <;> [exact absurd rfl hi; exact hu1 hu_uIcc]).const_sub 1
        rw [hθ_deriv u] at hc
        have heq : (fun τ ↦ 1 - ((fun s ↦ φ s i) ∘ θ) τ) = fun τ ↦ ψ₂ τ i := by
          ext τ; fin_cases i <;> simp [ψ₂, revPt, hθ_eq]
        rw [heq] at hc; have hd := hc.deriv; simp only [smul_eq_mul] at hd; linarith
    have hf_rev : reversedForcing f (ψ₂ u) = f (φ (θ u)) := by
      change f (revPt (revPt (φ (1 - u / 2)))) = _; rw [revPt_involutive, hθ_eq]
    rw [hf_rev, hd_ψ₂ 0, hd_ψ₂ 1, hθ_deriv u,
      show 1 / 2 * deriv (fun τ ↦ φ τ 0) (θ u) * (1 / 2 * deriv (fun τ ↦ φ τ 1) (θ u)) =
        (1 / 2 : ℝ) ^ 2 * (deriv (fun τ ↦ φ τ 0) (θ u) * deriv (fun τ ↦ φ τ 1) (θ u)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    dsimp [g]; ring
  rw [hcongr_int, hsub, neg_neg]

private lemma glue_landmark_admissiblePath {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hψ₁ : IsAdmissiblePathTo 1 x ψ₁) (hψ₂ : IsAdmissiblePathTo 1 (revPt x) ψ₂) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 2), IsLandmarkAdmissiblePath x φ ∧
      variationalObjective f φ =
        pathActionOn f 0 1 ψ₁ + pathActionOn (reversedForcing f) 0 1 ψ₂ := by
  rcases isAdmissiblePathTo_iff.mp hψ₁ with ⟨_, hψ₁0, hψ₁1, _⟩
  rcases isAdmissiblePathTo_iff.mp hψ₂ with ⟨hac₂, hψ₂0, hψ₂1, _⟩
  obtain ⟨hac_left, hm₁⟩ := ac_mono_comp_affine hψ₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 2) (d := 0) fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ revPt (ψ₂ ((-2 : ℝ) * s + 2))
  have hac_right : AbsolutelyContinuousOnInterval γ₂ (1 / 2) 1 :=
    isometry_revPt.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hac₂.comp_affine (-2) 2 (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
        exact fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩))
  have hm₂ : ∀ i : Fin 2, MonotoneOn (fun τ ↦ γ₂ τ i) (Set.Icc (1 / 2) 1) :=
    fun i a ha b hb hab ↦ by
      have h2 := @IsAdmissiblePathTo.monotoneOn_coord _ _ _ hψ₂ i
        ((-2 : ℝ) * b + 2) (mem_unitInterval01_iff.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩)
        ((-2 : ℝ) * a + 2) (mem_unitInterval01_iff.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩)
        (by linarith)
      dsimp only at h2; fin_cases i <;> simpa [γ₂, revPt] using sub_le_sub_left h2 1
  let φ := fun s ↦ if s ≤ (1 / 2 : ℝ) then ψ₁ (2 * s + 0) else γ₂ s
  have hφ_adm : IsAdmissiblePathTo 1 (vec2 1 1) φ :=
    isAdmissiblePathTo_glue (by norm_num) (by norm_num) hac_left hac_right (by simp [hψ₁0])
      (by dsimp [γ₂]; norm_num [hψ₁1, hψ₂1, revPt_involutive])
      (by dsimp [γ₂, revPt]; norm_num [hψ₂0]) hm₁ hm₂
  have hφ_land : IsLandmarkAdmissiblePath x φ :=
    isLandmarkAdmissiblePath_iff.mpr ⟨hφ_adm, by dsimp [φ]; norm_num [hψ₁1]⟩
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hact1 : pathActionOn f 0 (1 / 2) φ = pathActionOn f 0 1 ψ₁ :=
    (pathActionOn_congr_Ioo (by norm_num) fun s hs ↦ by
      dsimp [φ, Function.comp_def]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h]; congr 1; ring).trans
      (pathActionOn_affine_comp hf hψ₁ ht1 hx le_rfl zero_le_one le_rfl (by norm_num))
  have hact2 : pathActionOn f (1 / 2) 1 φ = pathActionOn (reversedForcing f) 0 1 ψ₂ := by
    rw [(reversed_tail_admissiblePath hf hφ_land).2]
    refine pathActionOn_congr_Ioo zero_le_one fun u hu ↦ ?_
    dsimp [φ, γ₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hu.2]), revPt_involutive]
    congr 1; ring
  refine ⟨φ, hφ_land, ?_⟩
  rw [variationalObjective_def, ← pathActionOn_add_adjacent hf hφ_adm ht1 vec2_one_one_mem_box01
    (a := 0) (b := 1 / 2) (c := 1) le_rfl (by norm_num) (by norm_num) le_rfl, hact1, hact2]

/-- The set of landmark-admissible trajectories through $x \in [0, 1]^2$ is non-empty. -/
theorem landmarkAdmissiblePath_nonempty {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) :
    {φ | IsLandmarkAdmissiblePath x φ}.Nonempty := by
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨φ, hφ, _⟩ := glue_landmark_admissiblePath (continuousOn_const (c := (0 : ℝ))) hx
    (isAdmissiblePathTo_straightLinePath ht1 hx)
    (isAdmissiblePathTo_straightLinePath ht1 (revPt_mem_box01 hx))
  exact ⟨φ, hφ⟩

/-- Boundedness above of the variational objective on landmark-admissible trajectories. -/
theorem bddAbove_variationalObjective_landmarkAdmissiblePath {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (x : EuclideanSpace ℝ (Fin 2)) :
    BddAbove (variationalObjective f '' {φ | IsLandmarkAdmissiblePath x φ}) := by
  refine (bddAbove_pathActionOn_admissiblePathTo hf ⟨zero_lt_one, le_rfl⟩
    vec2_one_one_mem_box01).mono ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨φ, (isLandmarkAdmissiblePath_iff.mp hφ).1, (variationalObjective_def f φ).symm⟩

/-- Decomposition of the total value function into standard plus reversed value functions:
$u_{\mathrm{tot}}(x) = u_f(x) + u_{f_{\mathrm{rev}}}(1 - x_1, 1 - x_2)$ for $x \in [0, 1]^2$. -/
theorem totalValueFunction_eq_add_reversed {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) :
    totalValueFunction f x =
      valueFunction f x + valueFunction (reversedForcing f) (vec2 (1 - x 0) (1 - x 1)) := by
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hf_rev : ContinuousOn (reversedForcing f) box01 :=
    hf.comp isometry_revPt.continuous.continuousOn fun z hz ↦ revPt_mem_box01 hz
  have hrx : revPt x ∈ box01 := revPt_mem_box01 hx
  change totalValueFunction f x = valueFunction f x + valueFunction (reversedForcing f) (revPt x)
  apply le_antisymm
  · rw [totalValueFunction_def]
    refine csSup_le ((landmarkAdmissiblePath_nonempty hx).image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rcases isLandmarkAdmissiblePath_iff.mp hφ with ⟨hφ_adm, hφ_half⟩
    rw [variationalObjective_def, ← pathActionOn_add_adjacent hf hφ_adm ht1 vec2_one_one_mem_box01
      (a := 0) (b := 1 / 2) (c := 1) le_rfl (by norm_num) (by norm_num) le_rfl]
    have hdpp := valueFunction_dpp hf vec2_one_one_mem_box01 hφ_adm le_rfl
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rcases isAdmissiblePathTo_iff.mp hφ_adm with ⟨_, hφ0, _, _⟩
    rw [hφ0, valueFunction_zero, zero_add, hφ_half] at hdpp
    obtain ⟨hψ₂, hact2⟩ := reversed_tail_admissiblePath hf hφ
    refine add_le_add hdpp ?_
    rw [hact2, valueFunction_def, timeValueFunction_def]
    exact le_csSup (bddAbove_pathActionOn_admissiblePathTo hf_rev ht1 hrx) ⟨_, hψ₂, rfl⟩
  · rw [← le_sub_iff_add_le, valueFunction_def, timeValueFunction_def]
    refine csSup_le ((admissiblePathTo_nonempty ht1 hx).image _) ?_
    rintro _ ⟨ψ₁, hψ₁, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, valueFunction_def, timeValueFunction_def]
    refine csSup_le ((admissiblePathTo_nonempty ht1 hrx).image _) ?_
    rintro _ ⟨ψ₂, hψ₂, rfl⟩
    rw [le_sub_iff_add_le, add_comm]
    obtain ⟨φ, hφ, hact⟩ := glue_landmark_admissiblePath hf hx hψ₁ hψ₂
    rw [← hact, totalValueFunction_def]
    exact le_csSup (bddAbove_variationalObjective_landmarkAdmissiblePath hf x) ⟨φ, hφ, rfl⟩

/-- The landmark-constrained total value function never exceeds the unconstrained optimal value
$u(1, 1)$ on $[0, 1]^2$. -/
theorem totalValueFunction_le_valueFunction_one {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) :
    totalValueFunction f x ≤ valueFunction f (vec2 1 1) := by
  rw [totalValueFunction_def, valueFunction_def, timeValueFunction_def]
  refine csSup_le ((landmarkAdmissiblePath_nonempty hx).image _) fun _ ⟨φ, hφ, hr⟩ ↦ ?_
  rw [← hr, variationalObjective_def]
  exact le_csSup (bddAbove_pathActionOn_admissiblePathTo hf ⟨zero_lt_one, le_rfl⟩
    vec2_one_one_mem_box01) ⟨φ, (isLandmarkAdmissiblePath_iff.mp hφ).1, rfl⟩

/-- Flatness of $u_{\mathrm{tot}}$ along optimal trajectories: for every trajectory
$\varphi \in \mathcal{A}(1, (1, 1))$ attaining $u(1, 1)$ and every $t \in [0, 1]$,
$u_{\mathrm{tot}}(\varphi(t)) = u(1, 1)$. -/
theorem totalValueFunction_eq_on_optimal_path {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsAdmissiblePathTo 1 (vec2 1 1) φ)
    (hopt : variationalObjective f φ = valueFunction f (vec2 1 1))
    {t : ℝ} (ht : t ∈ unitInterval01) :
    totalValueFunction f (φ t) = valueFunction f (vec2 1 1) := by
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  rcases mem_unitInterval01_iff.mp ht with ⟨ht0, ht_le1⟩
  have hφt_box : φ t ∈ box01 :=
    (hφ.mem_box01_of_mem_Icc ht1 vec2_one_one_mem_box01 ⟨ht0, ht_le1⟩).1
  apply le_antisymm (totalValueFunction_le_valueFunction_one hf hφt_box)
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨_, hφ0, hφ1, _⟩
  obtain ⟨hac1, hm₁⟩ := ac_mono_comp_affine hφ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by linarith : 0 ≤ 2 * t) fun s hs ↦
      ⟨add_nonneg (mul_nonneg (by linarith) hs.1) le_rfl, by nlinarith [hs.2]⟩
  obtain ⟨hac2, hm₂⟩ := ac_mono_comp_affine hφ (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by linarith : 0 ≤ 2 * (1 - t)) (d := 2 * t - 1) fun s hs ↦
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  let γ := fun s ↦ if s ≤ (1 / 2 : ℝ) then φ (2 * t * s + 0) else φ (2 * (1 - t) * s + (2 * t - 1))
  have hγ_adm : IsAdmissiblePathTo 1 (vec2 1 1) γ :=
    isAdmissiblePathTo_glue (by norm_num) (by norm_num) hac1 hac2 (by simp [hφ0])
      (by congr 1; ring) (by rw [show 2 * (1 - t) * 1 + (2 * t - 1) = 1 by ring, hφ1]) hm₁ hm₂
  have hγ_land : IsLandmarkAdmissiblePath (φ t) γ := isLandmarkAdmissiblePath_iff.mpr ⟨hγ_adm, by
    dsimp [γ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; congr 1; ring⟩
  have hact1 : pathActionOn f 0 (1 / 2) γ = pathActionOn f 0 t φ :=
    (pathActionOn_congr_Ioo (by norm_num) fun s hs ↦ by
      dsimp [γ, Function.comp_def]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h]; congr 1; ring).trans
      (pathActionOn_affine_comp hf hφ ht1 vec2_one_one_mem_box01 le_rfl ht0 ht_le1 (by norm_num))
  have hact2 : pathActionOn f (1 / 2) 1 γ = pathActionOn f t 1 φ :=
    (pathActionOn_congr_Ioo (by norm_num) fun s hs ↦ by
      dsimp [γ, Function.comp_def]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1)]; congr 1; ring).trans
      (pathActionOn_affine_comp hf hφ ht1 vec2_one_one_mem_box01 ht0 ht_le1 le_rfl (by norm_num))
  have hγ_obj : variationalObjective f γ = valueFunction f (vec2 1 1) := by
    rw [variationalObjective_def, ← pathActionOn_add_adjacent hf hγ_adm ht1 vec2_one_one_mem_box01
      (a := 0) (b := 1 / 2) (c := 1) le_rfl (by norm_num) (by norm_num) le_rfl, hact1, hact2,
      pathActionOn_add_adjacent hf hφ ht1 vec2_one_one_mem_box01 le_rfl ht0 ht_le1 le_rfl,
      ← variationalObjective_def, hopt]
  rw [← hγ_obj, totalValueFunction_def]
  exact le_csSup (bddAbove_variationalObjective_landmarkAdmissiblePath hf (φ t)) ⟨γ, hγ_land, rfl⟩

end Papers.arxiv_2103_16537
