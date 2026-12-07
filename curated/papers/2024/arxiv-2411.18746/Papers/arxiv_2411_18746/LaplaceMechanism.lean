module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengwei Tian, Ravi Tandon, "Inference
   Privacy: Properties and Mechanisms", arXiv:2411.18746 (v1), https://arxiv.org/abs/2411.18746.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Papers.arxiv_2411_18746.Properties

/-!
# Global Lipschitz Sensitivity and the Lap-Output Mechanism for Inference Privacy

This module formalizes the global $\ell_p$ Lipschitz sensitivity model (Section IV, equation (8)),
the Lap-Output mechanism (Definition 3, equation (9)), Theorem 1 and Appendix E, the Section V
$\alpha / \varepsilon$ ratio-invariance property for Laplace
perturbation, the Section VI.c hybrid split-model post-processing guarantee, and the counterexample
refuting the Section IV prose claim (line 370) that the $\ell_2$ global Lipschitz constant is
always at most the $\ell_1$ global Lipschitz constant in Fengwei Tian and Ravi Tandon, *Inference
Privacy: Properties and Mechanisms* (`arXiv:2411.18746v1`):

1. **Global $\ell_p$ Lipschitz constant and upper bounds (Section IV, equation (8))**:
   - `IsGlobalLpLipschitz`: $\Vert C(x) - C(x')\Vert \le \mu_C \Vert x - x'\Vert$ on normed/$\ell_p$
     spaces, with bridges to `LipschitzWith`, difference-quotient bounds
     $\Vert C(x) - C(x')\Vert / \Vert x - x'\Vert \le \mu_C$ for $x \neq x'$, identity
     $1$-Lipschitzness (Section IV, line 410), and composition of Lipschitz layers.
   - `globalLipschitzConst`: exact supremum $\mu_C = \sup_{x \neq x'}
     \frac{\Vert C(x) - C(x')\Vert}{\Vert x - x'\Vert}$ matching equation (8), exact evaluation
     `globalLipschitzConst_eq_of_isGlobalLpLipschitz`, and the counterexample
     `exists_globalLipschitzConst_l2_gt_l1` showing that $C(x_0, x_1) = x_0 + x_1$ has exact
     $\ell_1$ global Lipschitz constant $1 < \sqrt{2} = \mu_{C,2}$ (see
     `README.md#formalization-notes`).
2. **Definition 3 & Theorem 1: Lap-Output Mechanism**:
   - `lapOutputScale`: noise scale $b = \mu_C \alpha / \varepsilon$.
   - `lapOutputPiMechanism`, `lapOutputMechanism`: output perturbation
     $M_{\mathrm{Lo}}(x) = C(x) + Z_1$ where $Z_1$ has i.i.d.
     $\mathrm{Lap}(\mu_C \alpha / \varepsilon)$ coordinates, together with the additive noise
     pushforward identity $(P_{Z_1}).\mathrm{map}\,(C(x) + \cdot)$.
   - Appendix E joint Laplace density and pointwise likelihood ratio derivation (equations
     (34)–(40)): `prod_laplacePDFReal_zero_eq`, `abs_sub_sub_abs_sub_le`,
     `sum_abs_sub_le_mul_of_isGlobalLpLipschitz`, and `prod_laplacePDFReal_le_exp_mul`.
   - **Theorem 1**: `isPureInferencePrivate_lapOutputPiMechanism`,
     `isApproxInferencePrivate_lapOutputPiMechanism`,
     `isPureInferencePrivate_lapOutputMechanism`,
     `isApproxInferencePrivate_lapOutputMechanism`.
3. **Ratio invariance, hybrid split models, and non-vacuity witnesses**:
   - `lapOutputScale_mul_left`, `lapOutputMechanism_scale_invariant`: invariance of the mechanism
     under simultaneous rescaling $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$.
   - `isPureInferencePrivate_hybridLapOutput`: Section VI.c hybrid model $C = C_2 \circ C_1$ where
     only the initial segment $C_1$ is $\mu_{C_1}$-Lipschitz and $C_2$ is an arbitrary measurable
     map.
   - `exists_nontrivial_lapOutputMechanism`: concrete non-degenerate intended-domain witness on
     $\mathbb{R}^2 \to \mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2411_18746.IsGlobalLpLipschitz`,
  `Papers.arxiv_2411_18746.globalLipschitzConst`,
  `Papers.arxiv_2411_18746.globalLipschitzConst_eq_of_isGlobalLpLipschitz`,
  `Papers.arxiv_2411_18746.exists_globalLipschitzConst_l2_gt_l1`:
  global Lipschitz constant, upper-bound predicate (equation (8)), and $\ell_2$ vs. $\ell_1$
  Lipschitz counterexample (line 370).
- `Papers.arxiv_2411_18746.lapOutputScale`,
  `Papers.arxiv_2411_18746.lapOutputPiMechanism`,
  `Papers.arxiv_2411_18746.lapOutputMechanism`:
  Definition 3 (Lap-Output mechanism).
- `Papers.arxiv_2411_18746.prod_laplacePDFReal_zero_eq`,
  `Papers.arxiv_2411_18746.prod_laplacePDFReal_le_exp_mul`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_lapOutputPiMechanism`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_lapOutputPiMechanism`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_lapOutputMechanism`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_lapOutputMechanism`:
  Theorem 1 and Appendix E proof of $\{(\varepsilon, 0), \alpha\}$ Inference Privacy for the
  Lap-Output mechanism.
- `Papers.arxiv_2411_18746.lapOutputMechanism_scale_invariant`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_hybridLapOutput`,
  `Papers.arxiv_2411_18746.exists_nontrivial_lapOutputMechanism`:
  $\alpha / \varepsilon$ scale invariance, hybrid split-model guarantee, and intended-domain
  witness.

## Source correspondence

From `main.tex` (`arXiv:2411.18746v1`), Section IV, Section VI.c,
and Appendix E:

- Equation (8) and lines 332–345: `Papers.arxiv_2411_18746.IsGlobalLpLipschitz`,
  `Papers.arxiv_2411_18746.globalLipschitzConst`,
  `Papers.arxiv_2411_18746.IsGlobalLpLipschitz.div_norm_sub_le`,
  `Papers.arxiv_2411_18746.isGlobalLpLipschitz_id`,
  `Papers.arxiv_2411_18746.IsGlobalLpLipschitz.comp`,
  `Papers.arxiv_2411_18746.globalLipschitzConst_eq_of_isGlobalLpLipschitz`.
- Line 370 ($\ell_2$ vs. $\ell_1$ Lipschitz comparison):
  `Papers.arxiv_2411_18746.exists_globalLipschitzConst_l2_gt_l1`.
- Definition 3 (lines 350–358, equation (9)): `Papers.arxiv_2411_18746.lapOutputScale`,
  `Papers.arxiv_2411_18746.lapOutputPiMechanism`,
  `Papers.arxiv_2411_18746.lapOutputMechanism`,
  `Papers.arxiv_2411_18746.lapOutputPiMechanism_eq_map_add`.
- Theorem 1 & Appendix `\label{Lap-Output}` (lines 362–364, 732–782, equations (34)–(40)):
  `Papers.arxiv_2411_18746.prod_laplacePDFReal_zero_eq`,
  `Papers.arxiv_2411_18746.abs_sub_sub_abs_sub_le`,
  `Papers.arxiv_2411_18746.sum_abs_sub_le_mul_of_isGlobalLpLipschitz`,
  `Papers.arxiv_2411_18746.prod_laplacePDFReal_le_exp_mul`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_lapOutputPiMechanism`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_lapOutputPiMechanism`,
  `Papers.arxiv_2411_18746.isPureInferencePrivate_lapOutputMechanism`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_lapOutputMechanism`.
- Section VI.c (line 538): `Papers.arxiv_2411_18746.isPureInferencePrivate_hybridLapOutput`.

## Formalization Notes

See `exists_globalLipschitzConst_l2_gt_l1` and `README.md#formalization-notes` (Section 2)
regarding the Section IV prose remark (`main.tex` line 370) claiming that the $\ell_2$ global
Lipschitz constant is always less than or equal to the $\ell_1$ global Lipschitz constant.
-/

@[expose] public section

namespace Papers.arxiv_2411_18746

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

/-! ### Global $\ell_p$ Lipschitz Constant (Section IV, Equation (8)) -/

section GlobalLipschitz

variable {E₁ E₂ E₃ : Type*}
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [SeminormedAddCommGroup E₃]

/-- Global Lipschitz bound $\mu_C$ for a pre-trained model $C : E_1 \to E_2$ (Section IV, lines
332–337): $\Vert C(x) - C(x')\Vert \le \mu_C \Vert x - x'\Vert$ for all inputs $x, x' \in E_1$. -/
def IsGlobalLpLipschitz (C : E₁ → E₂) (μ_C : ℝ) : Prop :=
  ∀ x x' : E₁, ‖C x - C x'‖ ≤ μ_C * ‖x - x'‖

/-- Unfolding formula for `IsGlobalLpLipschitz`. -/
lemma isGlobalLpLipschitz_def (C : E₁ → E₂) (μ_C : ℝ) :
    IsGlobalLpLipschitz C μ_C = (∀ x x' : E₁, ‖C x - C x'‖ ≤ μ_C * ‖x - x'‖) := rfl

/-- Characterization of `IsGlobalLpLipschitz`. -/
@[grind =]
lemma isGlobalLpLipschitz_iff (C : E₁ → E₂) (μ_C : ℝ) :
    IsGlobalLpLipschitz C μ_C ↔ ∀ x x' : E₁, ‖C x - C x'‖ ≤ μ_C * ‖x - x'‖ :=
  Iff.rfl

/-- Bridge from Mathlib's `LipschitzWith K C` ($K \in \mathbb{R}_{\ge 0}$) to
`IsGlobalLpLipschitz C K`. -/
theorem isGlobalLpLipschitz_of_lipschitzWith {C : E₁ → E₂} {K : ℝ≥0}
    (hC : LipschitzWith K C) :
    IsGlobalLpLipschitz C (K : ℝ) := by
  intro x x'
  simpa [dist_eq_norm] using hC.dist_le_mul x x'

/-- Bridge from `IsGlobalLpLipschitz C μ_C` ($\mu_C \ge 0$) to Mathlib's
`LipschitzWith (NNReal.mk μ_C hμ) C`. -/
theorem IsGlobalLpLipschitz.lipschitzWith {C : E₁ → E₂} {μ_C : ℝ}
    (hC : IsGlobalLpLipschitz C μ_C) (hμ : 0 ≤ μ_C) :
    LipschitzWith (NNReal.mk μ_C hμ) C := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x x'
  simpa [dist_eq_norm, NNReal.coe_mk] using hC x x'

/-- Difference-quotient inequality (equation (8)): if $C$ has global Lipschitz constant $\mu_C$,
then $\frac{\Vert C(x) - C(x')\Vert}{\Vert x - x'\Vert} \le \mu_C$ for all $x, x'$ with
$\Vert x - x'\Vert \neq 0$. -/
theorem IsGlobalLpLipschitz.div_norm_sub_le {C : E₁ → E₂} {μ_C : ℝ}
    (hC : IsGlobalLpLipschitz C μ_C) {x x' : E₁} (hne : ‖x - x'‖ ≠ 0) :
    ‖C x - C x'‖ / ‖x - x'‖ ≤ μ_C :=
  (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) hne.symm)).mpr (hC x x')

/-- Within a ball of radius $\alpha$, a $\mu_C$-Lipschitz model changes by at most
$\Vert C(x_a) - C(x_b)\Vert \le \alpha \mu_C$ (Appendix E, equation (40) and Appendix F,
equation (52)). -/
theorem IsGlobalLpLipschitz.norm_sub_le_mul_of_dist_le {C : E₁ → E₂} {μ_C α : ℝ}
    (hC : IsGlobalLpLipschitz C μ_C) (hμ : 0 ≤ μ_C) {x_a x_b : E₁}
    (hdist : dist x_a x_b ≤ α) :
    ‖C x_a - C x_b‖ ≤ α * μ_C := by
  rw [dist_eq_norm] at hdist
  calc
    ‖C x_a - C x_b‖ ≤ μ_C * ‖x_a - x_b‖ := hC x_a x_b
    _ ≤ μ_C * α := mul_le_mul_of_nonneg_left hdist hμ
    _ = α * μ_C := mul_comm _ _

/-- The identity mapping $A(x) = x$ has global Lipschitz constant $1$ regardless of $x$
(Section IV, lines 405–410). -/
theorem isGlobalLpLipschitz_id : IsGlobalLpLipschitz (id : E₁ → E₁) 1 := by
  intro x x'
  simp

/-- Composition of a $\mu_1$-Lipschitz map $C_1 : E_1 \to E_2$ and a $\mu_2$-Lipschitz map
$C_2 : E_2 \to E_3$ (with $\mu_2 \ge 0$) is $(\mu_2 \mu_1)$-Lipschitz; in particular, a deep
network composed of $1$-Lipschitz layers is $1$-Lipschitz (Section IV, lines 339–344). -/
theorem IsGlobalLpLipschitz.comp {C₁ : E₁ → E₂} {C₂ : E₂ → E₃} {μ₁ μ₂ : ℝ}
    (h₂ : IsGlobalLpLipschitz C₂ μ₂) (h₁ : IsGlobalLpLipschitz C₁ μ₁) (hμ₂ : 0 ≤ μ₂) :
    IsGlobalLpLipschitz (C₂ ∘ C₁) (μ₂ * μ₁) := by
  intro x x'
  calc
    ‖C₂ (C₁ x) - C₂ (C₁ x')‖ ≤ μ₂ * ‖C₁ x - C₁ x'‖ := h₂ (C₁ x) (C₁ x')
    _ ≤ μ₂ * (μ₁ * ‖x - x'‖) := mul_le_mul_of_nonneg_left (h₁ x x') hμ₂
    _ = (μ₂ * μ₁) * ‖x - x'‖ := (mul_assoc _ _ _).symm

end GlobalLipschitz

section GlobalLipschitzConst

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- Exact global Lipschitz constant $\mu_C = \sup_{x \neq x'}
\frac{\Vert C(x) - C(x')\Vert}{\Vert x - x'\Vert}$ (Section IV, equation (8), line 335). -/
noncomputable def globalLipschitzConst (C : E₁ → E₂) : ℝ :=
  sSup {r : ℝ | ∃ x x' : E₁, x ≠ x' ∧ r = ‖C x - C x'‖ / ‖x - x'‖}

/-- Unfolding formula for `globalLipschitzConst`. -/
lemma globalLipschitzConst_def (C : E₁ → E₂) :
    globalLipschitzConst C =
      sSup {r : ℝ | ∃ x x' : E₁, x ≠ x' ∧ r = ‖C x - C x'‖ / ‖x - x'‖} := rfl

/-- Any upper bound $\mu_C \ge \mathrm{globalLipschitzConst}\,C$ on a bounded difference-quotient
set satisfies `IsGlobalLpLipschitz C μ_C` (Section IV, line 337). -/
theorem isGlobalLpLipschitz_of_globalLipschitzConst_le {C : E₁ → E₂} {μ_C : ℝ}
    (hbdd : BddAbove {r : ℝ | ∃ x x' : E₁, x ≠ x' ∧ r = ‖C x - C x'‖ / ‖x - x'‖})
    (hμ : globalLipschitzConst C ≤ μ_C) :
    IsGlobalLpLipschitz C μ_C := by
  intro x x'
  by_cases hEq : x = x'
  · subst hEq
    simp
  · have hpos : 0 < ‖x - x'‖ := norm_sub_pos_iff.mpr hEq
    have hmem : ‖C x - C x'‖ / ‖x - x'‖ ∈
        {r : ℝ | ∃ a b : E₁, a ≠ b ∧ r = ‖C a - C b‖ / ‖a - b‖} :=
      ⟨x, x', hEq, rfl⟩
    have hle : ‖C x - C x'‖ / ‖x - x'‖ ≤ μ_C :=
      (le_csSup hbdd hmem).trans hμ
    exact (div_le_iff₀ hpos).mp hle

/-- If `IsGlobalLpLipschitz C μ_C` holds and the difference quotient attains $\mu_C$ at some pair
$x_0 \neq x_1$, then the exact supremum `globalLipschitzConst C` equals $\mu_C$. -/
theorem globalLipschitzConst_eq_of_isGlobalLpLipschitz {C : E₁ → E₂} {μ_C : ℝ}
    (hC : IsGlobalLpLipschitz C μ_C) {x₀ x₁ : E₁} (hne : x₀ ≠ x₁)
    (hattain : ‖C x₀ - C x₁‖ / ‖x₀ - x₁‖ = μ_C) :
    globalLipschitzConst C = μ_C := by
  let S : Set ℝ := {r : ℝ | ∃ x x' : E₁, x ≠ x' ∧ r = ‖C x - C x'‖ / ‖x - x'‖}
  have hmem : μ_C ∈ S := ⟨x₀, x₁, hne, hattain.symm⟩
  have hbdd : BddAbove S := by
    refine ⟨μ_C, ?_⟩
    rintro r ⟨x, x', hxx', rfl⟩
    exact hC.div_norm_sub_le (norm_sub_pos_iff.mpr hxx').ne'
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  exact csSup_le ⟨μ_C, hmem⟩ fun r hr ↦ by
    rcases hr with ⟨x, x', hxx', rfl⟩
    exact hC.div_norm_sub_le (norm_sub_pos_iff.mpr hxx').ne'

/-- **Counterexample to the Section IV $\ell_2 \le \ell_1$ Lipschitz claim (`main.tex` line 370,
`README.md#formalization-notes` Section 2)**:
the linear coordinate-sum model $f : \mathbb{R}^2 \to \mathbb{R}^1$, $f(x_0, x_1) = (x_0 + x_1)$,
has exact $\ell_1$ global Lipschitz constant $\mu_{C,1} = 1$ and exact $\ell_2$ global Lipschitz
constant $\mu_{C,2} = \sqrt{2} > 1$, disproving the prose assertion that the $\ell_2$ global
Lipschitz constant is always at most the $\ell_1$ global Lipschitz constant. -/
theorem exists_globalLipschitzConst_l2_gt_l1 :
    ∃ (f : (Fin 2 → ℝ) → (Fin 1 → ℝ)),
      let C₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 1 ↦ ℝ) :=
        fun x ↦ WithLp.toLp 1 (f (WithLp.ofLp x))
      let C₂ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 1 ↦ ℝ) :=
        fun x ↦ WithLp.toLp 2 (f (WithLp.ofLp x))
      IsGlobalLpLipschitz C₁ 1 ∧
      IsGlobalLpLipschitz C₂ (Real.sqrt 2) ∧
      globalLipschitzConst C₁ = 1 ∧
      globalLipschitzConst C₂ = Real.sqrt 2 ∧
      globalLipschitzConst C₁ < globalLipschitzConst C₂ := by
  refine ⟨fun x _ ↦ x 0 + x 1, ?_⟩
  dsimp only
  let C₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 1 ↦ ℝ) :=
    fun x ↦ WithLp.toLp 1 (fun _ ↦ x 0 + x 1)
  let C₂ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 1 ↦ ℝ) :=
    fun x ↦ WithLp.toLp 2 (fun _ ↦ x 0 + x 1)
  have hC₁_lip : IsGlobalLpLipschitz C₁ 1 := by
    intro x x'
    rw [one_mul, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, C₁]
    have hrew : (x 0 + x 1) - (x' 0 + x' 1) = (x 0 - x' 0) + (x 1 - x' 1) := by ring
    rw [hrew]
    exact abs_add_le (x 0 - x' 0) (x 1 - x' 1)
  have hC₂_lip : IsGlobalLpLipschitz C₂ (Real.sqrt 2) := by
    intro x x'
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, C₂]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg ((x 0 - x' 0) - (x 1 - x' 1))]
  have hC₁_eq : globalLipschitzConst C₁ = 1 := by
    let x₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
    have hne : x₀ ≠ 0 := by
      intro h
      have h0 : x₀ 0 = (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 0 := congrArg (fun v ↦ v 0) h
      simp [x₀] at h0
    refine globalLipschitzConst_eq_of_isGlobalLpLipschitz hC₁_lip hne ?_
    rw [sub_zero, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    simp [C₁, x₀]
  have hC₂_eq : globalLipschitzConst C₂ = Real.sqrt 2 := by
    let x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, 1]
    have hne : x₀ ≠ 0 := by
      intro h
      have h0 : x₀ 0 = (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) 0 := congrArg (fun v ↦ v 0) h
      simp [x₀] at h0
    refine globalLipschitzConst_eq_of_isGlobalLpLipschitz hC₂_lip hne ?_
    rw [sub_zero, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      C₂, x₀, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero,
      one_pow]
    have hnum : Real.sqrt ((1 + 1 : ℝ) ^ 2) = 2 := by
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hden : Real.sqrt (1 + 1 : ℝ) = Real.sqrt 2 := by norm_num
    rw [hnum, hden]
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_iff hpos.ne', Real.mul_self_sqrt (by norm_num)]
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact ⟨hC₁_lip, hC₂_lip, hC₁_eq, hC₂_eq, by rw [hC₁_eq, hC₂_eq]; exact hlt⟩

end GlobalLipschitzConst

/-! ### Definition 3 & Theorem 1: Lap-Output Mechanism -/

section LapOutputMechanism

variable {ι₁ ι₂ : Type*} [Fintype ι₂]

/-- Coordinatewise noise scale $b = \frac{\mu_C \alpha}{\varepsilon}$ of the Lap-Output mechanism
(Definition 3, line 357). -/
noncomputable def lapOutputScale (μ_C α ε : ℝ) : ℝ :=
  μ_C * α / ε

/-- Unfolding formula for `lapOutputScale`. -/
lemma lapOutputScale_def (μ_C α ε : ℝ) :
    lapOutputScale μ_C α ε = μ_C * α / ε := rfl

/-- Positivity of `lapOutputScale` when $\mu_C, \alpha, \varepsilon > 0$. -/
lemma lapOutputScale_pos {μ_C α ε : ℝ} (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε) :
    0 < lapOutputScale μ_C α ε :=
  div_pos (mul_pos hμ hα) hε

/-- **Definition 3 (Lap-Output Mechanism on $\mathbb{R}^k$ coordinates, lines 350–358)**:
given a pre-trained model $C : \mathrm{PiLp}\,1\,(\text{fun } _ : \iota_1 \mapsto \mathbb{R}) \to
(\iota_2 \to \mathbb{R})$, `lapOutputPiMechanism C μ_C α ε x` releases $C(x) + Z_1$ where $Z_1$ has
independent $\mathrm{Lap}(\mu_C \alpha / \varepsilon)$ entries
(`InformationTheory.laplacePiMeasure`). -/
noncomputable def lapOutputPiMechanism
    (C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → (ι₂ → ℝ)) (μ_C α ε : ℝ)
    (x : PiLp 1 (fun _ : ι₁ ↦ ℝ)) : Measure (ι₂ → ℝ) :=
  laplacePiMeasure (C x) (lapOutputScale μ_C α ε)

/-- Unfolding formula for `lapOutputPiMechanism`. -/
lemma lapOutputPiMechanism_def
    (C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → (ι₂ → ℝ)) (μ_C α ε : ℝ)
    (x : PiLp 1 (fun _ : ι₁ ↦ ℝ)) :
    lapOutputPiMechanism C μ_C α ε x =
      laplacePiMeasure (C x) (lapOutputScale μ_C α ε) := rfl

/-- **Definition 3 (Lap-Output Mechanism on $\ell_1$-normed output space `PiLp 1`, lines 350–358)**:
given a pre-trained model $C : \mathrm{PiLp}\,1\,(\text{fun } _ : \iota_1 \mapsto \mathbb{R}) \to
\mathrm{PiLp}\,1\,(\text{fun } _ : \iota_2 \mapsto \mathbb{R})$, `lapOutputMechanism C μ_C α ε x` is
the distribution of $C(x) + Z_1$ in `PiLp 1 (fun _ : ι₂ ↦ ℝ)`. -/
noncomputable def lapOutputMechanism
    (C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → PiLp 1 (fun _ : ι₂ ↦ ℝ)) (μ_C α ε : ℝ)
    (x : PiLp 1 (fun _ : ι₁ ↦ ℝ)) : Measure (PiLp 1 (fun _ : ι₂ ↦ ℝ)) :=
  (laplacePiMeasure (WithLp.ofLp (C x)) (lapOutputScale μ_C α ε)).map
    (WithLp.toLp 1)

/-- Unfolding formula for `lapOutputMechanism`. -/
lemma lapOutputMechanism_def
    (C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → PiLp 1 (fun _ : ι₂ ↦ ℝ)) (μ_C α ε : ℝ)
    (x : PiLp 1 (fun _ : ι₁ ↦ ℝ)) :
    lapOutputMechanism C μ_C α ε x =
      (laplacePiMeasure (WithLp.ofLp (C x)) (lapOutputScale μ_C α ε)).map
        (WithLp.toLp 1) := rfl

/-- When $\mu_C, \alpha, \varepsilon > 0$, every output distribution of `lapOutputPiMechanism` is a
probability measure. -/
lemma isProbabilityMeasure_lapOutputPiMechanism
    (C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → (ι₂ → ℝ)) {μ_C α ε : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε) (x : PiLp 1 (fun _ : ι₁ ↦ ℝ)) :
    IsProbabilityMeasure (lapOutputPiMechanism C μ_C α ε x) :=
  isProbabilityMeasure_laplacePiMeasure (lapOutputScale_pos hμ hα hε) (C x)

/-- When $\mu_C, \alpha, \varepsilon > 0$, every output distribution of `lapOutputMechanism` is a
probability measure. -/
lemma isProbabilityMeasure_lapOutputMechanism
    (C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → PiLp 1 (fun _ : ι₂ ↦ ℝ)) {μ_C α ε : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε) (x : PiLp 1 (fun _ : ι₁ ↦ ℝ)) :
    IsProbabilityMeasure (lapOutputMechanism C μ_C α ε x) := by
  have _ : IsProbabilityMeasure
      (laplacePiMeasure (WithLp.ofLp (C x)) (lapOutputScale μ_C α ε)) :=
    isProbabilityMeasure_laplacePiMeasure (lapOutputScale_pos hμ hα hε) (WithLp.ofLp (C x))
  rw [lapOutputMechanism_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 1 (ι₂ → ℝ)).aemeasurable).mpr inferInstance

/-- Additive-noise representation of `lapOutputPiMechanism` (equation (9) and equation (34)):
$M_{\mathrm{Lo}}(x)$ is the distribution of $C(x) + Z_1$ where $Z_1 \sim
\mathrm{Lap}(0, \mu_C \alpha / \varepsilon)^{\otimes \iota_2}$. -/
theorem lapOutputPiMechanism_eq_map_add
    (C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → (ι₂ → ℝ)) (μ_C α ε : ℝ)
    (x : PiLp 1 (fun _ : ι₁ ↦ ℝ)) :
    lapOutputPiMechanism C μ_C α ε x =
      (laplacePiMeasure 0 (lapOutputScale μ_C α ε)).map (fun z ↦ C x + z) := by
  have h := laplacePiMeasure_map_add_const (0 : ι₂ → ℝ) (C x) (lapOutputScale μ_C α ε)
  have hfun : (fun z : ι₂ → ℝ ↦ z + C x) = (fun z : ι₂ → ℝ ↦ C x + z) :=
    funext fun z ↦ add_comm z (C x)
  simpa [lapOutputPiMechanism_def, hfun, zero_add] using h.symm

/-- Appendix E joint Laplace noise density formula (equation (36), line 762): for
$\mu_C, \alpha, \varepsilon > 0$, the product density of $Z_1 \sim
\mathrm{Lap}(0, \mu_C \alpha / \varepsilon)^{\otimes \iota_2}$ at $z \in \mathbb{R}^{\iota_2}$ is
$\prod_{i \in \iota_2} \frac{\varepsilon}{2 \mu_C \alpha}
\exp\bigl(-\frac{\varepsilon |z_i|}{\alpha \mu_C}\bigr)$. -/
theorem prod_laplacePDFReal_zero_eq {μ_C α ε : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε) (z : ι₂ → ℝ) :
    ∏ i : ι₂, TauCeti.Probability.laplacePDFReal 0 (lapOutputScale μ_C α ε) (z i) =
      ∏ i : ι₂, (ε / (2 * μ_C * α)) * Real.exp (-(ε * |z i|) / (α * μ_C)) := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.laplacePDFReal_of_pos (lapOutputScale_pos hμ hα hε),
    sub_zero, lapOutputScale_def]
  congr 1
  · field_simp
  · congr 1
    field_simp

/-- Appendix E reverse triangle inequality on each output coordinate (equation (39), line 774):
$|C(x_b)_i - y_i| - |C(x_a)_i - y_i| \le |C(x_a)_i - C(x_b)_i|$. -/
theorem abs_sub_sub_abs_sub_le (a b y : ℝ) :
    |b - y| - |a - y| ≤ |a - b| := by
  have htri : |b - y| ≤ |b - a| + |a - y| := abs_sub_le b a y
  rw [abs_sub_comm b a] at htri
  linarith

/-- Appendix E $\ell_1$-sensitivity bound (equation (40), line 778): for a $\mu_C$-Lipschitz model
$C : \mathrm{PiLp}\,1\,(\text{fun } _ : \iota_1 \mapsto \mathbb{R}) \to
\mathrm{PiLp}\,1\,(\text{fun } _ : \iota_2 \mapsto \mathbb{R})$ with $\mu_C \ge 0$, any inputs
$x_a, x_b$ with $\Vert x_a - x_b\Vert_1 \le \alpha$ satisfy
$\sum_{i \in \iota_2} |C(x_a)_i - C(x_b)_i| \le \alpha \mu_C$. -/
theorem sum_abs_sub_le_mul_of_isGlobalLpLipschitz [Fintype ι₁]
    {C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → PiLp 1 (fun _ : ι₂ ↦ ℝ)} {μ_C α : ℝ}
    (hC : IsGlobalLpLipschitz C μ_C) (hμ : 0 ≤ μ_C)
    {x_a x_b : PiLp 1 (fun _ : ι₁ ↦ ℝ)} (hdist : dist x_a x_b ≤ α) :
    ∑ i : ι₂, |C x_a i - C x_b i| ≤ α * μ_C := by
  have hnorm : ∑ i : ι₂, |C x_a i - C x_b i| = ‖C x_a - C x_b‖ := by
    rw [PiLp.norm_eq_of_L1]
    simp [Real.norm_eq_abs]
  rw [hnorm]
  exact hC.norm_sub_le_mul_of_dist_le hμ hdist

/-- Appendix E pointwise joint Laplace density ratio inequality (equations (37)–(38), lines
766–770): for $\mu_C, \alpha, \varepsilon > 0$ and $\sum_{i \in \iota_2} |C(x_a)_i - C(x_b)_i|
\le \alpha \mu_C$, every output vector $y \in \mathbb{R}^{\iota_2}$ satisfies
$\prod_{i \in \iota_2} f_{\mathrm{Lap}}(C(x_a)_i, \frac{\mu_C \alpha}{\varepsilon})(y_i) \le
e^\varepsilon \prod_{i \in \iota_2} f_{\mathrm{Lap}}(C(x_b)_i,
\frac{\mu_C \alpha}{\varepsilon})(y_i)$. -/
theorem prod_laplacePDFReal_le_exp_mul {μ_C α ε : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε)
    {u v : ι₂ → ℝ} (huv : ∑ i : ι₂, |u i - v i| ≤ α * μ_C) (y : ι₂ → ℝ) :
    ∏ i : ι₂, TauCeti.Probability.laplacePDFReal (u i) (lapOutputScale μ_C α ε) (y i) ≤
      Real.exp ε *
        ∏ i : ι₂, TauCeti.Probability.laplacePDFReal (v i) (lapOutputScale μ_C α ε) (y i) := by
  have hb : 0 < lapOutputScale μ_C α ε := lapOutputScale_pos hμ hα hε
  have hcoord : ∀ i : ι₂,
      TauCeti.Probability.laplacePDFReal (u i) (lapOutputScale μ_C α ε) (y i) ≤
        Real.exp (|u i - v i| / lapOutputScale μ_C α ε) *
          TauCeti.Probability.laplacePDFReal (v i) (lapOutputScale μ_C α ε) (y i) := by
    intro i
    rw [TauCeti.Probability.laplacePDFReal_of_pos hb,
      TauCeti.Probability.laplacePDFReal_of_pos hb]
    have hexp : -|y i - u i| / lapOutputScale μ_C α ε ≤
        |u i - v i| / lapOutputScale μ_C α ε + (-|y i - v i| / lapOutputScale μ_C α ε) := by
      have htri : |y i - v i| ≤ |y i - u i| + |u i - v i| := abs_sub_le (y i) (u i) (v i)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hb.le
    calc
      (2 * lapOutputScale μ_C α ε)⁻¹ * Real.exp (-|y i - u i| / lapOutputScale μ_C α ε)
          ≤ (2 * lapOutputScale μ_C α ε)⁻¹ *
              Real.exp (|u i - v i| / lapOutputScale μ_C α ε +
                (-|y i - v i| / lapOutputScale μ_C α ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = Real.exp (|u i - v i| / lapOutputScale μ_C α ε) *
            ((2 * lapOutputScale μ_C α ε)⁻¹ *
              Real.exp (-|y i - v i| / lapOutputScale μ_C α ε)) := by
        rw [Real.exp_add]; ring
  calc
    ∏ i : ι₂, TauCeti.Probability.laplacePDFReal (u i) (lapOutputScale μ_C α ε) (y i)
        ≤ ∏ i : ι₂, (Real.exp (|u i - v i| / lapOutputScale μ_C α ε) *
            TauCeti.Probability.laplacePDFReal (v i) (lapOutputScale μ_C α ε) (y i)) := by
      gcongr with i
      · exact fun i _ ↦ TauCeti.Probability.laplacePDFReal_nonneg _ _ _
      · exact hcoord i
    _ = (∏ i : ι₂, Real.exp (|u i - v i| / lapOutputScale μ_C α ε)) *
          ∏ i : ι₂, TauCeti.Probability.laplacePDFReal (v i) (lapOutputScale μ_C α ε) (y i) :=
      Finset.prod_mul_distrib
    _ = Real.exp ((∑ i : ι₂, |u i - v i|) / lapOutputScale μ_C α ε) *
          ∏ i : ι₂, TauCeti.Probability.laplacePDFReal (v i) (lapOutputScale μ_C α ε) (y i) := by
      rw [← Real.exp_sum, ← Finset.sum_div]
    _ ≤ Real.exp ε *
          ∏ i : ι₂, TauCeti.Probability.laplacePDFReal (v i) (lapOutputScale μ_C α ε) (y i) := by
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (Finset.prod_nonneg fun i _ ↦ TauCeti.Probability.laplacePDFReal_nonneg _ _ _)
      rw [div_le_iff₀ hb]
      calc
        ∑ i : ι₂, |u i - v i| ≤ α * μ_C := huv
        _ = ε * lapOutputScale μ_C α ε := by
          rw [lapOutputScale_def]
          field_simp [hε.ne']

/-- **Theorem 1 (Lap-Output Mechanism satisfies pure $\{\varepsilon, \alpha\}$ Inference Privacy on
$\mathbb{R}^k$ coordinates, lines 362–364 & Appendix E)**:
for $\mu_C, \alpha, \varepsilon > 0$ and any pre-trained model
$C : \mathrm{PiLp}\,1\,(\text{fun } _ : \iota_1 \mapsto \mathbb{R}) \to (\iota_2 \to \mathbb{R})$
with $\ell_1$ Lipschitz constant $\mu_C$, `lapOutputPiMechanism C μ_C α ε` satisfies pure
$\{\varepsilon, \alpha\}$ Inference Privacy. -/
theorem isPureInferencePrivate_lapOutputPiMechanism [Fintype ι₁]
    {C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → (ι₂ → ℝ)} {μ_C α ε : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε)
    (hC : ∀ x x' : PiLp 1 (fun _ : ι₁ ↦ ℝ),
      ∑ i : ι₂, |C x i - C x' i| ≤ μ_C * ‖x - x'‖) :
    IsPureInferencePrivate (lapOutputPiMechanism C μ_C α ε) ε α := by
  intro x_a x_b hdist
  have hb : 0 < lapOutputScale μ_C α ε := lapOutputScale_pos hμ hα hε
  have hle : (∑ i : ι₂, |C x_a i - C x_b i|) / lapOutputScale μ_C α ε ≤ ε := by
    rw [div_le_iff₀ hb]
    rw [dist_eq_norm] at hdist
    calc
      ∑ i : ι₂, |C x_a i - C x_b i| ≤ μ_C * ‖x_a - x_b‖ := hC x_a x_b
      _ ≤ μ_C * α := mul_le_mul_of_nonneg_left hdist hμ.le
      _ = ε * lapOutputScale μ_C α ε := by
        rw [lapOutputScale_def]
        field_simp [hε.ne']
  exact (isApproxIndistinguishable_laplacePiMeasure hb (C x_a) (C x_b)).mono hle le_rfl

/-- **Theorem 1 (Lap-Output Mechanism satisfies $\{(\varepsilon, 0), \alpha\}$ Inference Privacy on
$\mathbb{R}^k$ coordinates)**:
for $\mu_C, \alpha, \varepsilon > 0$ and any model $C$ with $\ell_1$ Lipschitz constant $\mu_C$,
`lapOutputPiMechanism C μ_C α ε` satisfies $\{(\varepsilon, 0), \alpha\}$ Inference Privacy. -/
theorem isApproxInferencePrivate_lapOutputPiMechanism [Fintype ι₁]
    {C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → (ι₂ → ℝ)} {μ_C α ε : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε)
    (hC : ∀ x x' : PiLp 1 (fun _ : ι₁ ↦ ℝ),
      ∑ i : ι₂, |C x i - C x' i| ≤ μ_C * ‖x - x'‖) :
    IsApproxInferencePrivate (lapOutputPiMechanism C μ_C α ε) ε 0 α :=
  isPureInferencePrivate_lapOutputPiMechanism hμ hα hε hC

/-- **Theorem 1 (Lap-Output Mechanism satisfies pure $\{\varepsilon, \alpha\}$ Inference Privacy on
$\ell_1$-normed spaces, lines 362–364 & Appendix E)**:
for $\mu_C, \alpha, \varepsilon > 0$ and any model
$C : \mathrm{PiLp}\,1\,(\text{fun } _ : \iota_1 \mapsto \mathbb{R}) \to
\mathrm{PiLp}\,1\,(\text{fun } _ : \iota_2 \mapsto \mathbb{R})$ satisfying
`IsGlobalLpLipschitz C μ_C`, `lapOutputMechanism C μ_C α ε` satisfies pure
$\{\varepsilon, \alpha\}$ Inference Privacy. -/
theorem isPureInferencePrivate_lapOutputMechanism [Fintype ι₁]
    {C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → PiLp 1 (fun _ : ι₂ ↦ ℝ)} {μ_C α ε : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε)
    (hC : IsGlobalLpLipschitz C μ_C) :
    IsPureInferencePrivate (lapOutputMechanism C μ_C α ε) ε α := by
  have hpi : IsPureInferencePrivate
      (lapOutputPiMechanism (fun x ↦ WithLp.ofLp (C x)) μ_C α ε) ε α := by
    refine isPureInferencePrivate_lapOutputPiMechanism hμ hα hε fun x x' ↦ ?_
    have hnorm : ∑ i : ι₂, |C x i - C x' i| = ‖C x - C x'‖ := by
      rw [PiLp.norm_eq_of_L1]
      simp [Real.norm_eq_abs]
    simpa [hnorm] using hC x x'
  exact hpi.map (WithLp.measurable_toLp 1 (ι₂ → ℝ))

/-- **Theorem 1 (Lap-Output Mechanism satisfies $\{(\varepsilon, 0), \alpha\}$ Inference Privacy on
$\ell_1$-normed spaces, line 363)**:
for $\mu_C, \alpha, \varepsilon > 0$ and any $\ell_1$ $\mu_C$-Lipschitz model $C$,
`lapOutputMechanism C μ_C α ε` satisfies $\{(\varepsilon, 0), \alpha\}$ Inference Privacy. -/
theorem isApproxInferencePrivate_lapOutputMechanism [Fintype ι₁]
    {C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → PiLp 1 (fun _ : ι₂ ↦ ℝ)} {μ_C α ε : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε)
    (hC : IsGlobalLpLipschitz C μ_C) :
    IsApproxInferencePrivate (lapOutputMechanism C μ_C α ε) ε 0 α :=
  isPureInferencePrivate_lapOutputMechanism hμ hα hε hC

/-! ### Ratio Invariance, Hybrid Split Models, and Non-Vacuity Witness -/

/-- Simultaneous rescaling $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$ for $c \neq 0$
leaves the Laplace noise scale $\mu_C \alpha / \varepsilon$ invariant (Section V, lines 506–509). -/
@[simp, grind =]
theorem lapOutputScale_mul_left (μ_C α ε : ℝ) {c : ℝ} (hc : c ≠ 0) :
    lapOutputScale μ_C (c * α) (c * ε) = lapOutputScale μ_C α ε := by
  simp only [lapOutputScale_def]
  field_simp [hc]

/-- Simultaneous rescaling $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$ for $c \neq 0$
leaves the Lap-Output mechanism distribution identical. -/
theorem lapOutputMechanism_scale_invariant
    (C : PiLp 1 (fun _ : ι₁ ↦ ℝ) → PiLp 1 (fun _ : ι₂ ↦ ℝ)) (μ_C α ε : ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    lapOutputMechanism C μ_C (c * α) (c * ε) = lapOutputMechanism C μ_C α ε := by
  ext x : 1
  simp [lapOutputMechanism_def, lapOutputScale_mul_left μ_C α ε hc]

/-- **Section VI.c Hybrid Split-Model Corollary (line 538)**:
if a hybrid model factors as $C = C_2 \circ C_1$ where the initial segment
$C_1 : \mathrm{PiLp}\,1\,(\text{fun } _ : \iota_1 \mapsto \mathbb{R}) \to
\mathrm{PiLp}\,1\,(\text{fun } _ : \iota_2 \mapsto \mathbb{R})$ has $\ell_1$ Lipschitz constant
$\mu_{C_1} > 0$ (e.g., $\mu_{C_1} = 1$) and the second half $C_2 :
\mathrm{PiLp}\,1\,(\text{fun } _ : \iota_2 \mapsto \mathbb{R}) \to Y$ is an arbitrary measurable
map (not required to have finite Lipschitz constant), then injecting Laplace noise after $C_1$ and
post-processing by $C_2$ satisfies $\{(\varepsilon, 0), \alpha\}$ Inference Privacy. -/
theorem isPureInferencePrivate_hybridLapOutput [Fintype ι₁] {Y : Type*} [MeasurableSpace Y]
    {C₁ : PiLp 1 (fun _ : ι₁ ↦ ℝ) → PiLp 1 (fun _ : ι₂ ↦ ℝ)}
    {C₂ : PiLp 1 (fun _ : ι₂ ↦ ℝ) → Y} {μ₁ α ε : ℝ}
    (hμ₁ : 0 < μ₁) (hα : 0 < α) (hε : 0 < ε)
    (hC₁ : IsGlobalLpLipschitz C₁ μ₁) (hC₂ : Measurable C₂) :
    IsPureInferencePrivate
      (fun x ↦ (lapOutputMechanism C₁ μ₁ α ε x).map C₂) ε α :=
  (isPureInferencePrivate_lapOutputMechanism hμ₁ hα hε hC₁).map hC₂

/-- Concrete intended-domain non-vacuity witness for Theorem 1: on the $2$-dimensional $\ell_1$
space $\mathrm{PiLp}\,1\,(\text{fun } _ : \mathrm{Fin}\,2 \mapsto \mathbb{R})$ with the
non-constant $1$-Lipschitz identity classifier $C = \mathrm{id}$, radius $\alpha = 1 / 10$, and
privacy budget $\varepsilon = 1$, the Lap-Output mechanism is a non-constant probability-measure
mechanism satisfying $\{(\varepsilon, 0), \alpha\}$ Inference Privacy. -/
theorem exists_nontrivial_lapOutputMechanism :
    ∃ (C : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ))
      (μ_C α ε : ℝ),
      0 < μ_C ∧ 0 < α ∧ 0 < ε ∧
      Function.Injective C ∧
      IsGlobalLpLipschitz C μ_C ∧
      (∀ x, IsProbabilityMeasure (lapOutputMechanism C μ_C α ε x)) ∧
      IsApproxInferencePrivate (lapOutputMechanism C μ_C α ε) ε 0 α := by
  refine ⟨id, 1, 1 / 10, 1, zero_lt_one, by norm_num, zero_lt_one,
    Function.injective_id, isGlobalLpLipschitz_id,
    isProbabilityMeasure_lapOutputMechanism id zero_lt_one (by norm_num) zero_lt_one,
    isApproxInferencePrivate_lapOutputMechanism zero_lt_one (by norm_num) zero_lt_one
      isGlobalLpLipschitz_id⟩

end LapOutputMechanism

end Papers.arxiv_2411_18746
