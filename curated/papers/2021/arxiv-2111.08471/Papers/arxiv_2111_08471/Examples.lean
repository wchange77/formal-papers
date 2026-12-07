module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang,
   "Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
   Directed Networks", arXiv:2111.08471 (v1), https://arxiv.org/abs/2111.08471, DOI:
   https://doi.org/10.1109/TCYB.2022.3191938. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2111_08471.Defs
public import Papers.arxiv_2111_08471.DigraphLaplacian
public import Papers.arxiv_2111_08471.ProblemAndEquilibrium

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Illustrative Examples and Numerical Discrepancies for `arXiv:2111.08471v1`

Formal verification and real-carrier counterexample analysis of Section V (Examples 1 and 2) of
Jin Zhang, Lu Liu, Haibo Ji, and Xinghu Wang, *Optimal Output Consensus of Heterogeneous Linear
Multi-Agent Systems Over Weight-Unbalanced Directed Networks* (`arXiv:2111.08471v1`).

## Main declarations

### Example 1 (RLC networks, `arXiv.tex:559-689`)
* `rlcR1`, `rlcR2`, `rlcL`, `rlcC1`, `rlcC2`, `rlcA`, `rlcB_kvl`, `rlcB_printed`, `rlcC`,
  `ex1Sys_kvl`, `ex1Sys_printed`: Table 1 parameters and RLC state-space matrices.
* `rlc_kvl_matches_dynamics`, `rlc_kvl_iff_dynamics`, `rlcB_printed_fails_kvl`: Proof that
  `rlcB_kvl` matches the KCL/KVL equations and `rlcB_printed` (`(2,1)` entry `1 / L_i` instead of
  `R_{i2} / L_i`) violates the inductor KVL equation at agent `2`.
* `ex1Adj`, `ex1Graph_assump`, `ex1Graph_not_weightBalanced`, `ex1_leftEigenvector`: Digraph
  `Fig_topology1` satisfies `AssumpGraph`, is not weight-balanced, and has normalized left Perron
  eigenvector `![1 / 5, 1 / 5, 2 / 5, 1 / 5]`.
* `ex1Cost`, `ex1Cost_assump`, `ex1_yStar_eq`, `ex1_yStar_ne_printed`: Verification of Assumption 1
  for the quadratic costs and proof that `y* = 3 / 4` rather than the printed `1.5`.
* `ex1_printed_triplets_fail`, `ex1_valid_triplets`, `ex1_printed_K1_not_hurwitz`,
  `ex1_printed_K_tail_hurwitz`, `ex1K_valid_hurwitz`, `ex1Sys_kvl_assumpRegulator`,
  `ex1Sys_printed_assumpRegulator`, `ex1_stateFeedbackParams`: Disproof of the printed regulator
  triplets (all four agents violate `B_i Υ_i = Ψ_i`) and printed `K_1` (`A_1 - B_1 K_1` violates
  the cubic Routh-Hurwitz criterion), together with exact valid triplets, Hurwitz gain
  `ex1K1_valid`, and `AssumpRegulator`.

### Example 2 (Six-agent output-feedback network, `arXiv.tex:662-746`)
* `ex2Adj`, `ex2Graph_assump`, `ex2Graph_not_weightBalanced`, `ex2_leftEigenvector`: Digraph
  `Fig_topology` satisfies `AssumpGraph`, is not weight-balanced, and has left eigenvector
  `![1 / 7, 2 / 7, 1 / 7, 1 / 7, 1 / 7, 1 / 7]`.
* `ex2Sys`, `ex2Ups`, `ex2Phi`, `ex2Psi`, `ex2K`, `ex2H`, `ex2_printed_triplet_valid`,
  `ex2K_hurwitz`, `ex2H_hurwitz`, `ex2Sys_assumpRegulator`, `ex2Sys_detectable`: Verification of
  the printed regulator triplets, Hurwitz gains `K_i` and `H_i`, Assumption 3, and detectability.
* `ex2Cost1`–`ex2Cost6`, `ex2Cost3_valid`, `ex2Cost1_not_convex`, `ex2Cost2_not_convex`,
  `ex2Cost6_not_convex`, `ex2Cost4_not_lipschitzGrad`, `ex2Cost5_not_lipschitzGrad`,
  `ex2Cost_printed_fails_assump`: Proof that `f_3` satisfies Assumption 1 globally while `f_1, f_2,
  f_6` fail global convexity and `f_4, f_5` fail global gradient Lipschitzness.
* `ex2Cost_repaired`, `ex2Cost_repaired_assump`, `ex2_repaired_yStar_eq`,
  `ex2OutputFeedbackParams`: Repaired quadratic costs satisfying Assumption 1 and admissible
  output-feedback controller parameters for `ex2Sys` with `(γ₁, γ₂) = (8, 1)`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_08471

section Helpers

private noncomputable def qfn (a b c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a * y 0 ^ 2 + b * y 0 + c

private def e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

private lemma e1_inner (y : EuclideanSpace ℝ (Fin 1)) : ⟪e1, y⟫ = y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp [e1]

private lemma norm_sq_fin1 (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ ^ 2 = y 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_one]
  simp [sq]

private lemma hasGradientAt_of_hasDerivAt_coord {g : ℝ → ℝ} {dg : ℝ}
    {y : EuclideanSpace ℝ (Fin 1)} (hg : HasDerivAt g dg (y 0)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) (WithLp.toLp 2 ![dg]) y := by
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp := hg.comp_hasFDerivAt y hproj
  have hlin : dg • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) =
      innerSL ℝ (WithLp.toLp 2 ![dg]) := by
    ext v
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hlin] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![dg]) =
      innerSL ℝ (WithLp.toLp 2 ![dg]) := by
    ext v
    simp
  rwa [hdual]

private lemma gradient_of_hasDerivAt_coord {g : ℝ → ℝ} {dg : ℝ}
    {y : EuclideanSpace ℝ (Fin 1)} (hg : HasDerivAt g dg (y 0)) :
    gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) y = WithLp.toLp 2 ![dg] :=
  (hasGradientAt_of_hasDerivAt_coord hg).gradient

private lemma hasDerivAt_qfn_scalar (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c) (2 * a * t + b) t := by
  have h1 := ((hasDerivAt_pow 2 t).const_mul a).add ((hasDerivAt_id t).const_mul b)
  simpa [mul_assoc, mul_left_comm, mul_comm] using h1.add_const c

private lemma gradient_qfn (a b c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    gradient (qfn a b c) y = WithLp.toLp 2 ![2 * a * y 0 + b] :=
  gradient_of_hasDerivAt_coord (hasDerivAt_qfn_scalar a b c (y 0))

private lemma contDiff_qfn (a b c : ℝ) : ContDiff ℝ 1 (qfn a b c) := by
  have hcoord : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact ((contDiff_const.mul (hcoord.pow 2)).add (contDiff_const.mul hcoord)).add contDiff_const

private lemma strongConvexOn_qfn {a b c : ℝ} :
    StrongConvexOn Set.univ (2 * a) (qfn a b c) := by
  rw [strongConvexOn_iff_convex]
  have hlin : (fun x : EuclideanSpace ℝ (Fin 1) ↦ qfn a b c x - (2 * a) / 2 * ‖x‖ ^ 2) =
      fun x ↦ b * x 0 + c := by
    ext x
    rw [qfn, norm_sq_fin1]
    ring
  rw [hlin]
  refine ⟨convex_univ, fun x _ y _ t s _ _ hts ↦ ?_⟩
  simp only [smul_eq_mul]
  have h0 : (t • x + s • y) 0 = t * x 0 + s * y 0 := by simp [smul_eq_mul]
  rw [h0]
  have hadd : b * (t * x 0 + s * y 0) + c = t * (b * x 0 + c) + s * (b * y 0 + c) := by
    calc b * (t * x 0 + s * y 0) + c = t * (b * x 0) + s * (b * y 0) + (t + s) * c := by
          rw [hts, one_mul]; ring
      _ = t * (b * x 0 + c) + s * (b * y 0 + c) := by ring
  exact hadd.le

private lemma hasLipschitzGrad_qfn {a b c : ℝ} (ha : 0 ≤ a) :
    TauCeti.HasLipschitzGrad (2 * a) (qfn a b c) (gradient (qfn a b c)) := by
  refine ⟨by linarith, fun y ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_qfn]
    exact hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_of_hasDerivAt_coord (hasDerivAt_qfn_scalar a b c (y 0)))
  · rw [gradient_qfn, gradient_qfn, ← WithLp.toLp_sub]
    have hdiff :
        ![2 * a * x 0 + b] - ![2 * a * y 0 + b] = ![2 * a * (x 0 - y 0)] := by
      ext i
      fin_cases i
      simp
      ring
    rw [hdiff]
    have hn1 : ‖WithLp.toLp 2 ![2 * a * (x 0 - y 0)]‖ = 2 * a * |x 0 - y 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg ha]
    have hn2 : ‖x - y‖ = |x 0 - y 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [hn1, hn2]

private lemma assumpCost_of_quad {N : ℕ} (a b c : Fin N → ℝ) (ha : ∀ i, 0 < a i) :
    AssumpCost (fun i ↦ qfn (a i) (b i) (c i)) (fun i ↦ 2 * a i) (fun i ↦ 2 * a i) where
  m_pos i := by linarith [ha i]
  M_pos i := by linarith [ha i]
  contDiff i := contDiff_qfn (a i) (b i) (c i)
  strongConvex i := strongConvexOn_qfn
  lipschitzGrad i := hasLipschitzGrad_qfn (ha i).le

private lemma rank_eq_card_of_mul_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) (R : Matrix n m ℝ) (h : M * R = 1) : M.rank = Fintype.card m := by
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mp
  intro v
  exact ⟨R *ᵥ v, by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]⟩

private lemma not_convexOn_of_midpoint_gt {f : EuclideanSpace ℝ (Fin 1) → ℝ} (x z : ℝ)
    (h : (1 / 2 : ℝ) * f (WithLp.toLp 2 ![x]) + (1 / 2 : ℝ) * f (WithLp.toLp 2 ![z]) <
      f (WithLp.toLp 2 ![(x + z) / 2])) :
    ¬ ConvexOn ℝ Set.univ f := by
  intro hc
  have hmid := hc.2 (Set.mem_univ (WithLp.toLp 2 ![x])) (Set.mem_univ (WithLp.toLp 2 ![z]))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • WithLp.toLp 2 ![x] + (1 / 2 : ℝ) • WithLp.toLp 2 ![z] =
      WithLp.toLp 2 ![(x + z) / 2] := by
    ext i
    fin_cases i
    simp [smul_eq_mul]
    ring
  rw [hpt, smul_eq_mul, smul_eq_mul] at hmid
  linarith

private lemma not_strongConvexOn_of_not_convexOn {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hnc : ¬ ConvexOn ℝ Set.univ f) {m : ℝ} (hm : 0 ≤ m) :
    ¬ StrongConvexOn Set.univ m f := by
  intro hsc
  apply hnc
  refine ⟨hsc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := hsc.2 hx hy ha hb hab
  have hnonneg : 0 ≤ m / 2 * a * b * ‖x - y‖ ^ 2 := by positivity
  simp only [smul_eq_mul] at hle ⊢
  linarith

end Helpers

section Example1

/-- First resistor values `R_{i1}` from Table 1 (`arXiv.tex:625-633`). -/
noncomputable def rlcR1 : Fin 4 → ℝ := ![2, 1, 1 / 2, 3]

/-- Second resistor values `R_{i2}` from Table 1 (`arXiv.tex:625-633`). -/
noncomputable def rlcR2 : Fin 4 → ℝ := ![1, 2, 2, 1 / 2]

/-- Inductor values `L_i` from Table 1 (`arXiv.tex:625-633`). -/
def rlcL : Fin 4 → ℝ := ![3, 2, 1, 2]

/-- First capacitor values `C_{i1}` from Table 1 (`arXiv.tex:625-633`). -/
noncomputable def rlcC1 : Fin 4 → ℝ := ![1, 3, 1 / 2, 1]

/-- Second capacitor values `C_{i2}` from Table 1 (`arXiv.tex:625-633`). -/
noncomputable def rlcC2 : Fin 4 → ℝ := ![2, 1, 3, 1 / 2]

/-- RLC state matrix `A_i` from `(32)` (`arXiv.tex:573-577`). -/
noncomputable def rlcA (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(1 / (rlcC1 i * rlcR1 i)), 0, -(1 / rlcC1 i);
    0, 0, 1 / rlcC2 i;
    1 / rlcL i, -(1 / rlcL i), -(rlcR2 i / rlcL i)]

/-- Definitional expansion of `rlcA`. -/
theorem rlcA_def (i : Fin 4) :
    rlcA i = !![-(1 / (rlcC1 i * rlcR1 i)), 0, -(1 / rlcC1 i);
      0, 0, 1 / rlcC2 i;
      1 / rlcL i, -(1 / rlcL i), -(rlcR2 i / rlcL i)] := by
  rfl

/-- True KVL-derived RLC input matrix `B_i` with `(2, 1)` entry `R_{i2} / L_i`
from `x_{i1} = x_{i2} + L_i ẋ_{i3} + R_{i2}(x_{i3} - u_{i2})` (`arXiv.tex:565`, `RLC.pdf`). -/
noncomputable def rlcB_kvl (i : Fin 4) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1 / (rlcC1 i * rlcR1 i), 1 / rlcC1 i;
    0, -(1 / rlcC2 i);
    0, rlcR2 i / rlcL i]

/-- Definitional expansion of `rlcB_kvl`. -/
theorem rlcB_kvl_def (i : Fin 4) :
    rlcB_kvl i = !![1 / (rlcC1 i * rlcR1 i), 1 / rlcC1 i;
      0, -(1 / rlcC2 i);
      0, rlcR2 i / rlcL i] := by
  rfl

/-- Printed RLC input matrix `B_i` from `(32)` (`arXiv.tex:578-582`), which prints `1 / L_i`
instead of `R_{i2} / L_i` in the `(2, 1)` entry. -/
noncomputable def rlcB_printed (i : Fin 4) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1 / (rlcC1 i * rlcR1 i), 1 / rlcC1 i;
    0, -(1 / rlcC2 i);
    0, 1 / rlcL i]

/-- Definitional expansion of `rlcB_printed`. -/
theorem rlcB_printed_def (i : Fin 4) :
    rlcB_printed i = !![1 / (rlcC1 i * rlcR1 i), 1 / rlcC1 i;
      0, -(1 / rlcC2 i);
      0, 1 / rlcL i] := by
  rfl

/-- RLC output matrix `C_i = [1, 0, 0]` from `(32)` (`arXiv.tex:583-585`). -/
def rlcC : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]

/-- Definitional expansion of `rlcC`. -/
theorem rlcC_def : rlcC = !![1, 0, 0] := by
  rfl

/-- Four-agent RLC heterogeneous MAS using the true KVL input matrices `rlcB_kvl`. -/
noncomputable def ex1Sys_kvl : HeteroMAS 4 (fun _ ↦ 2) (fun _ ↦ 3) 1 where
  A := rlcA
  B := rlcB_kvl
  C := fun _ ↦ rlcC

/-- Four-agent RLC heterogeneous MAS using the printed input matrices `rlcB_printed`. -/
noncomputable def ex1Sys_printed : HeteroMAS 4 (fun _ ↦ 2) (fun _ ↦ 3) 1 where
  A := rlcA
  B := rlcB_printed
  C := fun _ ↦ rlcC

/-- `rlcA i *ᵥ x + rlcB_kvl i *ᵥ u` satisfies the three KCL/KVL equations (`arXiv.tex:563-566`)
and output relation `y_i = x_{i1}` for every agent `i : Fin 4`. -/
theorem rlc_kvl_matches_dynamics (i : Fin 4) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    let xdot := rlcA i *ᵥ x + rlcB_kvl i *ᵥ u
    x 2 = (u 0 - x 0) / rlcR1 i - rlcC1 i * xdot 0 + u 1 ∧
      x 2 = rlcC2 i * xdot 1 + u 1 ∧
      x 0 = x 1 + rlcL i * xdot 2 + rlcR2 i * (x 2 - u 1) ∧
      (rlcC *ᵥ x) 0 = x 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;>
    simp [rlcA_def, rlcB_kvl_def, rlcC_def, rlcR1, rlcR2, rlcL, rlcC1, rlcC2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;>
    ring

/-- Equivalence between the KCL/KVL circuit laws (`arXiv.tex:563-565`) and the state-space
dynamics `xdot = rlcA i *ᵥ x + rlcB_kvl i *ᵥ u` for all four Table 1 circuits. -/
theorem rlc_kvl_iff_dynamics (i : Fin 4) (x xdot : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (x 2 = (u 0 - x 0) / rlcR1 i - rlcC1 i * xdot 0 + u 1 ∧
      x 2 = rlcC2 i * xdot 1 + u 1 ∧
      x 0 = x 1 + rlcL i * xdot 2 + rlcR2 i * (x 2 - u 1)) ↔
    xdot = rlcA i *ᵥ x + rlcB_kvl i *ᵥ u := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext k
    fin_cases k <;> fin_cases i <;>
      simp [rlcA_def, rlcB_kvl_def, rlcR1, rlcR2, rlcL, rlcC1, rlcC2,
        dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] at h1 h2 h3 ⊢ <;>
      norm_num at h1 h2 h3 ⊢ <;> linarith
  · rintro rfl
    have h := rlc_kvl_matches_dynamics i x u
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Witness showing that printed `rlcB_printed 1` (where `R_{2,2} = 2 ≠ 1`, `L_2 = 2`) violates
the KVL inductor equation `x_{21} = x_{22} + L_2 ẋ_{23} + R_{22}(x_{23} - u_{22})` at
`x = 0, u = ![0, 1]`. -/
theorem rlcB_printed_fails_kvl :
    let x : Fin 3 → ℝ := 0
    let u : Fin 2 → ℝ := ![0, 1]
    let xdot := rlcA 1 *ᵥ x + rlcB_printed 1 *ᵥ u
    xdot 2 ≠ rlcR2 1 / rlcL 1 * u 1 ∧
      x 0 ≠ x 1 + rlcL 1 * xdot 2 + rlcR2 1 * (x 2 - u 1) := by
  simp [rlcA_def, rlcB_printed_def, rlcR1, rlcR2, rlcL, rlcC1, rlcC2]
  norm_num

/-- Adjacency matrix of `Fig_topology1` (`arXiv.tex:589-612`), where `a_{ij} = 1` iff `(j, i) ∈ E`
for edges `3→1`, `1→2`, `2→3`, `3→4`, `4→2`. -/
def ex1Adj : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
    1, 0, 0, 1;
    0, 1, 0, 0;
    0, 0, 1, 0]

/-- Definitional expansion of `ex1Adj`. -/
theorem ex1Adj_def :
    ex1Adj = !![0, 0, 1, 0;
      1, 0, 0, 1;
      0, 1, 0, 0;
      0, 0, 1, 0] := by
  rfl

/-- `Fig_topology1` satisfies Assumption 2 (`AssumpGraph ex1Adj`). -/
theorem ex1Graph_assump : AssumpGraph ex1Adj where
  nonempty_agents := ⟨0⟩
  nonneg i j := by
    fin_cases i <;> fin_cases j <;> simp [ex1Adj_def]
  zero_diag i := by
    fin_cases i <;> simp [ex1Adj_def]
  stronglyConnected := by
    have h02 : ex1Adj.supportDigraph.Adj 0 2 := by simp [ex1Adj_def]
    have h10 : ex1Adj.supportDigraph.Adj 1 0 := by simp [ex1Adj_def]
    have h13 : ex1Adj.supportDigraph.Adj 1 3 := by simp [ex1Adj_def]
    have h21 : ex1Adj.supportDigraph.Adj 2 1 := by simp [ex1Adj_def]
    have h32 : ex1Adj.supportDigraph.Adj 3 2 := by simp [ex1Adj_def]
    have hfrom0 : ∀ j : Fin 4, Relation.ReflTransGen ex1Adj.supportDigraph.Adj 0 j := by
      intro j; fin_cases j
      · exact .refl
      · exact .tail (.single h02) h21
      · exact .single h02
      · exact .tail (.tail (.single h02) h21) h13
    have hto0 : ∀ i : Fin 4, Relation.ReflTransGen ex1Adj.supportDigraph.Adj i 0 := by
      intro i; fin_cases i
      · exact .refl
      · exact .single h10
      · exact .tail (.single h21) h10
      · exact .tail (.tail (.single h32) h21) h10
    intro i j
    exact (hto0 i).trans (hfrom0 j)

/-- `Fig_topology1` is weight-unbalanced (`outWeight 1 = 2 ≠ 1 = inWeight 1`). -/
theorem ex1Graph_not_weightBalanced : ¬ ex1Adj.IsWeightBalanced := by
  intro h
  have h1 := h 1
  simp [Matrix.outWeight_def, Matrix.inWeight_def, ex1Adj_def, Fin.sum_univ_four] at h1

/-- Exact normalized left Perron zero-eigenvector of `ex1Adj.outLaplacian`. -/
theorem ex1_leftEigenvector :
    leftEigenvector ex1Adj = ![1 / 5, 1 / 5, 2 / 5, 1 / 5] := by
  symm
  refine leftEigenvector_unique ex1Graph_assump ?_ ?_
  · ext j
    fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, ex1Adj_def, Matrix.outWeight_def,
        Fin.sum_univ_four] <;> norm_num
  · simp [Fin.sum_univ_four]; norm_num

private noncomputable def ex1QuadA : Fin 4 → ℝ := ![1 / 5, 2 / 5, 3 / 5, 4 / 5]
private def ex1QuadB : Fin 4 → ℝ := ![-2, 1, -3, 1]
private def ex1QuadC : Fin 4 → ℝ := ![1, 2, -1, 1]

/-- Local quadratic cost functions for Example 1 (`arXiv.tex:617-618`). -/
noncomputable def ex1Cost (i : Fin 4) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  qfn (ex1QuadA i) (ex1QuadB i) (ex1QuadC i) y

/-- Coordinate formula for `ex1Cost`. -/
@[simp, grind =]
theorem ex1Cost_apply (i : Fin 4) (y : EuclideanSpace ℝ (Fin 1)) :
    ex1Cost i y =
      (![1 / 5, 2 / 5, 3 / 5, 4 / 5] i : ℝ) * y 0 ^ 2 +
        (![-2, 1, -3, 1] i : ℝ) * y 0 + (![1, 2, -1, 1] i : ℝ) := by
  rfl

/-- Example 1 local cost functions satisfy Assumption 1 with `m_i = M_i = 0.4, 0.8, 1.2, 1.6`. -/
theorem ex1Cost_assump :
    AssumpCost ex1Cost ![2 / 5, 4 / 5, 6 / 5, 8 / 5] ![2 / 5, 4 / 5, 6 / 5, 8 / 5] := by
  have ha : ∀ i : Fin 4, 0 < ex1QuadA i := fun i ↦ by
    fin_cases i <;> simp [ex1QuadA]
  have h := assumpCost_of_quad ex1QuadA ex1QuadB ex1QuadC ha
  have hm : (fun i : Fin 4 ↦ 2 * ex1QuadA i) = ![2 / 5, 4 / 5, 6 / 5, 8 / 5] := by
    ext i; fin_cases i <;> simp [ex1QuadA] <;> norm_num
  rwa [hm] at h

/-- The exact global minimizer of Example 1 is `y* = 3 / 4` (since `∑ f_i(y) = 2 y^2 - 3 y + 3`),
disproving the paper's printed value `y* = 1.5` (`arXiv.tex:636, 689`). -/
theorem ex1_yStar_eq : yStar ex1Cost ex1Cost_assump = WithLp.toLp 2 ![3 / 4] := by
  symm
  refine eq_yStar_of_sum_gradient_eq_zero ex1Cost_assump ?_
  have hgrad : ∀ i : Fin 4, gradient (ex1Cost i) (WithLp.toLp 2 ![3 / 4]) =
      WithLp.toLp 2 ![2 * ex1QuadA i * (3 / 4 : ℝ) + ex1QuadB i] := fun i ↦ by
    rw [show ex1Cost i = qfn (ex1QuadA i) (ex1QuadB i) (ex1QuadC i) from rfl]
    exact gradient_qfn (ex1QuadA i) (ex1QuadB i) (ex1QuadC i) (WithLp.toLp 2 ![3 / 4])
  ext k
  fin_cases k
  simp [Fin.sum_univ_four, hgrad, ex1QuadA, ex1QuadB]
  norm_num

/-- The exact Example 1 global minimizer differs from the paper's printed `y* = 1.5`. -/
theorem ex1_yStar_ne_printed : yStar ex1Cost ex1Cost_assump ≠ WithLp.toLp 2 ![3 / 2] := by
  rw [ex1_yStar_eq]
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  norm_num at h0

/-- Printed regulator input matrices `Υ_i` for Example 1 (`arXiv.tex:638-639`). -/
noncomputable def ex1_printed_Ups : Fin 4 → Matrix (Fin 2) (Fin 1) ℝ
  | 0 => !![8; -1]
  | 1 => !![1 / 2; 3 / 2]
  | 2 => !![4 / 5; -3 / 5]
  | 3 => !![15 / 2; -1 / 2]

/-- Printed regulator feed-forward matrices `Φ_i` for Example 1 (`arXiv.tex:639-641`). -/
noncomputable def ex1_printed_Phi : Fin 4 → Matrix (Fin 2) (Fin 1) ℝ
  | 0 => !![-1; 1 / 2]
  | 1 => !![-1; -3 / 2]
  | 2 => !![-1; 1 / 5]
  | 3 => !![-1; 1]

/-- Printed regulator output injection matrices `Ψ_i` for Example 1 (`arXiv.tex:641-644`). -/
noncomputable def ex1_printed_Psi : Fin 4 → Matrix (Fin 3) (Fin 1) ℝ
  | 0 => !![1; 1; -1 / 2]
  | 1 => !![1; -1 / 2; 3 / 2]
  | 2 => !![1; 6 / 5; -1 / 5]
  | 3 => !![1; 1 / 2; -1]

/-- Every printed Example 1 triplet `(Υ_i, Φ_i, Ψ_i)` violates `B_i Υ_i = Ψ_i` under both
`rlcB_kvl` and `rlcB_printed`, hence fails `IsRegulatorTriplet`. -/
theorem ex1_printed_triplets_fail :
    (∀ i : Fin 4, ex1Sys_kvl.B i * ex1_printed_Ups i ≠ ex1_printed_Psi i) ∧
      (∀ i : Fin 4, ex1Sys_printed.B i * ex1_printed_Ups i ≠ ex1_printed_Psi i) ∧
      ¬ IsRegulatorTriplet ex1Sys_kvl ex1_printed_Ups ex1_printed_Phi ex1_printed_Psi ∧
      ¬ IsRegulatorTriplet ex1Sys_printed ex1_printed_Ups ex1_printed_Phi ex1_printed_Psi := by
  have hkvl : ∀ i : Fin 4, ex1Sys_kvl.B i * ex1_printed_Ups i ≠ ex1_printed_Psi i := by
    intro i h
    have h0 := congrFun₂ h 0 0
    fin_cases i <;>
      simp [ex1Sys_kvl, rlcB_kvl_def, ex1_printed_Ups, ex1_printed_Psi, rlcC1, rlcR1] at h0 <;>
      norm_num at h0
  have hprt : ∀ i : Fin 4, ex1Sys_printed.B i * ex1_printed_Ups i ≠ ex1_printed_Psi i := by
    intro i h
    have h0 := congrFun₂ h 0 0
    fin_cases i <;>
      simp [ex1Sys_printed, rlcB_printed_def, ex1_printed_Ups, ex1_printed_Psi,
        rlcC1, rlcR1] at h0 <;>
      norm_num at h0
  exact ⟨hkvl, hprt, fun ht ↦ hkvl 0 (ht.inputEq 0), fun ht ↦ hprt 0 (ht.inputEq 0)⟩

/-- Exact valid `Υ_i` for `ex1Sys_kvl`: `![[R_{i1}(C_{i1}+C_{i2})], [-C_{i2}]]`. -/
noncomputable def ex1_valid_Ups (i : Fin 4) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![rlcR1 i * (rlcC1 i + rlcC2 i); -rlcC2 i]

/-- Exact valid `Φ_i` for `ex1Sys_kvl`: `![[-1], [C_{i2} R_{i2} / L_i]]`. -/
noncomputable def ex1_valid_Phi (i : Fin 4) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![-1; rlcC2 i * rlcR2 i / rlcL i]

/-- Exact valid `Ψ_i` for `ex1Sys_kvl`: `![[1], [1], [-C_{i2} R_{i2} / L_i]]`. -/
noncomputable def ex1_valid_Psi (i : Fin 4) : Matrix (Fin 3) (Fin 1) ℝ :=
  !![1; 1; -(rlcC2 i * rlcR2 i / rlcL i)]

/-- Exact valid regulator triplets satisfying `IsRegulatorTriplet` for `ex1Sys_kvl`. -/
theorem ex1_valid_triplets :
    IsRegulatorTriplet ex1Sys_kvl ex1_valid_Ups ex1_valid_Phi ex1_valid_Psi where
  outputEq i := by
    ext a b
    fin_cases a; fin_cases b
    simp [ex1Sys_kvl, rlcC_def, ex1_valid_Psi]
  stateEq i := by
    ext a b
    fin_cases b; fin_cases a <;> fin_cases i <;>
      simp [ex1Sys_kvl, rlcA_def, rlcB_kvl_def, ex1_valid_Phi, ex1_valid_Psi,
        rlcR1, rlcR2, rlcL, rlcC1, rlcC2]
  inputEq i := by
    ext a b
    fin_cases b; fin_cases a <;> fin_cases i <;>
      simp [ex1Sys_kvl, rlcB_kvl_def, ex1_valid_Ups, ex1_valid_Psi,
        rlcR1, rlcR2, rlcL, rlcC1, rlcC2] <;>
      norm_num

/-- Printed state-feedback gains `K_i` for Example 1 (`arXiv.tex:648-651`). -/
noncomputable def ex1K_printed : Fin 4 → Matrix (Fin 2) (Fin 3) ℝ
  | 0 => !![1, 2, -2; -1, 0, 1]
  | 1 => !![1 / 2, 2, -1; -2, 0, 2]
  | 2 => !![2, -1, -2; 0, -3, 3]
  | 3 => !![-2, 1, 2; 0, -1, 2]

/-- Valid stabilizing state-feedback gain replacing `K_1` (`i = 0`) in Example 1. -/
def ex1K1_valid : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, -2, 2]

/-- Repaired state-feedback gains `K_i` for Example 1 using `ex1K1_valid` at `i = 0`. -/
noncomputable def ex1K_valid : Fin 4 → Matrix (Fin 2) (Fin 3) ℝ
  | 0 => ex1K1_valid
  | 1 => ex1K_printed 1
  | 2 => ex1K_printed 2
  | 3 => ex1K_printed 3

/-- Printed `K_1` (`i = 0`) fails Hurwitz stability under both `rlcB_kvl` and `rlcB_printed`:
`A_1 - B_1 K_1` has `trace = -2 / 3`, `principalMinorSum 2 = 1 / 2`, and `det = -1 / 2`, so
`trace * principalMinorSum 2 = -1 / 3 > -1 / 2 = det` violates the cubic Routh-Hurwitz
criterion (`arXiv.tex:648`). -/
theorem ex1_printed_K1_not_hurwitz :
    ¬ (ex1Sys_kvl.A 0 - ex1Sys_kvl.B 0 * ex1K_printed 0).IsHurwitzStable ∧
      ¬ (ex1Sys_printed.A 0 - ex1Sys_printed.B 0 * ex1K_printed 0).IsHurwitzStable := by
  have hB0 : ex1Sys_kvl.B 0 = ex1Sys_printed.B 0 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex1Sys_kvl, ex1Sys_printed, rlcB_kvl_def, rlcB_printed_def, rlcR2]
  have hnot : ¬ (ex1Sys_kvl.A 0 - ex1Sys_kvl.B 0 * ex1K_printed 0).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three, Matrix.det_fin_three]
    simp [ex1Sys_kvl, rlcA_def, rlcB_kvl_def, ex1K_printed, rlcR1, rlcR2, rlcL, rlcC1, rlcC2]
    norm_num
  refine ⟨hnot, ?_⟩
  rwa [← hB0]

/-- Printed gains `K_2, K_3, K_4` (`i ≠ 0`) are Hurwitz stable under both `rlcB_kvl` and
`rlcB_printed`. -/
theorem ex1_printed_K_tail_hurwitz :
    (∀ i : Fin 4, i ≠ 0 → (ex1Sys_kvl.A i - ex1Sys_kvl.B i * ex1K_printed i).IsHurwitzStable) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (ex1Sys_printed.A i - ex1Sys_printed.B i * ex1K_printed i).IsHurwitzStable) := by
  constructor
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    all_goals
      rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three,
        Matrix.det_fin_three]
      simp [ex1Sys_kvl, rlcA_def, rlcB_kvl_def, ex1K_printed, rlcR1, rlcR2, rlcL, rlcC1, rlcC2]
      norm_num
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    all_goals
      rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three,
        Matrix.det_fin_three]
      simp [ex1Sys_printed, rlcA_def, rlcB_printed_def, ex1K_printed, rlcR1, rlcR2, rlcL, rlcC1,
        rlcC2]
      norm_num

/-- Repaired gains `ex1K_valid` make `A_i - B_i K_i` Hurwitz stable for every `i : Fin 4` under
both `rlcB_kvl` and `rlcB_printed`. -/
theorem ex1K_valid_hurwitz :
    (∀ i : Fin 4, (ex1Sys_kvl.A i - ex1Sys_kvl.B i * ex1K_valid i).IsHurwitzStable) ∧
      (∀ i : Fin 4, (ex1Sys_printed.A i - ex1Sys_printed.B i * ex1K_valid i).IsHurwitzStable) := by
  have hk0 : (ex1Sys_kvl.A 0 - ex1Sys_kvl.B 0 * ex1K1_valid).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three, Matrix.det_fin_three]
    simp [ex1Sys_kvl, rlcA_def, rlcB_kvl_def, ex1K1_valid, rlcR1, rlcR2, rlcL, rlcC1, rlcC2]
    norm_num
  have hp0 : (ex1Sys_printed.A 0 - ex1Sys_printed.B 0 * ex1K1_valid).IsHurwitzStable := by
    have hA0 : ex1Sys_printed.A 0 = ex1Sys_kvl.A 0 := rfl
    have hB0 : ex1Sys_printed.B 0 = ex1Sys_kvl.B 0 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [ex1Sys_kvl, ex1Sys_printed, rlcB_kvl_def, rlcB_printed_def, rlcR2]
    rw [hA0, hB0]
    exact hk0
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact hk0
    · exact ex1_printed_K_tail_hurwitz.1 1 (by decide)
    · exact ex1_printed_K_tail_hurwitz.1 2 (by decide)
    · exact ex1_printed_K_tail_hurwitz.1 3 (by decide)
  · fin_cases i
    · exact hp0
    · exact ex1_printed_K_tail_hurwitz.2 1 (by decide)
    · exact ex1_printed_K_tail_hurwitz.2 2 (by decide)
    · exact ex1_printed_K_tail_hurwitz.2 3 (by decide)

private noncomputable def ex1RightInvKvl : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 3) ℝ
  | 0 => Matrix.fromBlocks !![6; -2] !![0, 8, 12; 0, -4, -6]
      !![-1; 2 / 3] !![2, 4, 0; 0, -2 / 3, 2]
  | 1 => Matrix.fromBlocks !![4; -1] !![0, 2, 2; 0, -2, -2]
      !![-1; 1] !![3, 1, 0; 0, 1, 2]
  | 2 => Matrix.fromBlocks !![7 / 4; -3] !![0, 9, 3 / 2; 0, -18, -3]
      !![-1; 6] !![1 / 4, 3 / 2, 0; 0, 33, 6]
  | 3 => Matrix.fromBlocks !![9 / 2; -1 / 2] !![0, 3 / 8, 3; 0, -1 / 8, -1]
      !![-1; 1 / 8] !![3, 3 / 2, 0; 0, -15 / 32, 1 / 4]

private noncomputable def ex1RightInvPrinted :
    Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 3) ℝ
  | 0 => Matrix.fromBlocks !![6; -2] !![0, 8, 12; 0, -4, -6]
      !![-1; 2 / 3] !![2, 4, 0; 0, -2 / 3, 2]
  | 1 => Matrix.fromBlocks !![5; -2] !![0, 2, 4; 0, -2, -4]
      !![-1; 1] !![3, 1, 0; 0, 0, 2]
  | 2 => Matrix.fromBlocks !![-1 / 2; 3 / 2] !![0, -9 / 4, -3 / 4; 0, 9 / 2, 3 / 2]
      !![-1; -3 / 2] !![1 / 4, 3 / 2, 0; 0, -15 / 2, -3 / 2]
  | 3 => Matrix.fromBlocks !![13 / 3; -4 / 9] !![0, 2 / 3, 8 / 3; 0, -2 / 9, -8 / 9]
      !![-1; 2 / 9] !![3, 3 / 2, 0; 0, -7 / 18, 4 / 9]

/-- The RLC system `ex1Sys_kvl` satisfies Assumption 3 (`AssumpRegulator ex1Sys_kvl`). -/
theorem ex1Sys_kvl_assumpRegulator : AssumpRegulator ex1Sys_kvl where
  stabilizable i := Matrix.isContinuousStabilizable_iff.mpr ⟨-ex1K_valid i, by
    simpa [Matrix.mul_neg, sub_eq_add_neg] using ex1K_valid_hurwitz.1 i⟩
  fullRank i := by
    have hmul :
        Matrix.fromBlocks (ex1Sys_kvl.C i * ex1Sys_kvl.B i) 0
          (-(ex1Sys_kvl.A i * ex1Sys_kvl.B i)) (ex1Sys_kvl.B i) * ex1RightInvKvl i = 1 := by
      ext a b
      fin_cases i <;> rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;>
        simp [ex1Sys_kvl, rlcA_def, rlcB_kvl_def, rlcC_def, ex1RightInvKvl,
          rlcR1, rlcR2, rlcL, rlcC1, rlcC2, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_two] <;>
        norm_num
    have hr := rank_eq_card_of_mul_eq_one _ _ hmul
    simpa [Fintype.card_sum, Nat.add_comm] using hr

/-- The printed RLC system `ex1Sys_printed` also satisfies Assumption 3. -/
theorem ex1Sys_printed_assumpRegulator : AssumpRegulator ex1Sys_printed where
  stabilizable i := Matrix.isContinuousStabilizable_iff.mpr ⟨-ex1K_valid i, by
    simpa [Matrix.mul_neg, sub_eq_add_neg] using ex1K_valid_hurwitz.2 i⟩
  fullRank i := by
    have hmul :
        Matrix.fromBlocks (ex1Sys_printed.C i * ex1Sys_printed.B i) 0
          (-(ex1Sys_printed.A i * ex1Sys_printed.B i)) (ex1Sys_printed.B i) *
          ex1RightInvPrinted i = 1 := by
      ext a b
      fin_cases i <;> rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;>
        simp [ex1Sys_printed, rlcA_def, rlcB_printed_def, rlcC_def, ex1RightInvPrinted,
          rlcR1, rlcR2, rlcL, rlcC1, rlcC2, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_two] <;>
        norm_num
    have hr := rank_eq_card_of_mul_eq_one _ _ hmul
    simpa [Fintype.card_sum, Nat.add_comm] using hr

/-- Admissible state-feedback controller parameters for `ex1Sys_kvl`. -/
noncomputable def ex1_stateFeedbackParams : StateFeedbackParams ex1Sys_kvl where
  Ups := ex1_valid_Ups
  Phi := ex1_valid_Phi
  Psi := ex1_valid_Psi
  K := ex1K_valid
  γ₁ := 1
  γ₂ := 1
  triplet_valid := ex1_valid_triplets
  hurwitz_K := ex1K_valid_hurwitz.1
  γ₁_pos := zero_lt_one
  γ₂_pos := zero_lt_one

end Example1

section Example2

/-- Adjacency matrix of `Fig_topology` (`arXiv.tex:662-687`) on `Fin 6`, where `a_{ij} = 1` iff
`(j, i) ∈ E` for edges `1→3`, `2→1`, `2→4`, `3→2`, `4→5`, `5→6`, `6→3`. -/
def ex2Adj : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0;
    1, 0, 0, 0, 0, 1;
    0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0]

/-- Definitional expansion of `ex2Adj`. -/
theorem ex2Adj_def :
    ex2Adj = !![0, 1, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0;
      1, 0, 0, 0, 0, 1;
      0, 1, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 1, 0] := by
  rfl

/-- `Fig_topology` satisfies Assumption 2 (`AssumpGraph ex2Adj`). -/
theorem ex2Graph_assump : AssumpGraph ex2Adj where
  nonempty_agents := ⟨0⟩
  nonneg i j := by
    fin_cases i <;> fin_cases j <;> simp [ex2Adj_def]
  zero_diag i := by
    fin_cases i <;> simp [ex2Adj_def]
  stronglyConnected := by
    have h01 : ex2Adj.supportDigraph.Adj 0 1 := by simp [ex2Adj_def]
    have h12 : ex2Adj.supportDigraph.Adj 1 2 := by simp [ex2Adj_def]
    have h20 : ex2Adj.supportDigraph.Adj 2 0 := by simp [ex2Adj_def]
    have h25 : ex2Adj.supportDigraph.Adj 2 5 := by simp [ex2Adj_def]
    have h31 : ex2Adj.supportDigraph.Adj 3 1 := by simp [ex2Adj_def]
    have h43 : ex2Adj.supportDigraph.Adj 4 3 := by simp [ex2Adj_def]
    have h54 : ex2Adj.supportDigraph.Adj 5 4 := by simp [ex2Adj_def]
    have hfrom0 : ∀ j : Fin 6, Relation.ReflTransGen ex2Adj.supportDigraph.Adj 0 j := by
      intro j; fin_cases j
      · exact .refl
      · exact .single h01
      · exact .tail (.single h01) h12
      · exact .tail (.tail (.tail (.tail (.single h01) h12) h25) h54) h43
      · exact .tail (.tail (.tail (.single h01) h12) h25) h54
      · exact .tail (.tail (.single h01) h12) h25
    have hto0 : ∀ i : Fin 6, Relation.ReflTransGen ex2Adj.supportDigraph.Adj i 0 := by
      intro i; fin_cases i
      · exact .refl
      · exact .tail (.single h12) h20
      · exact .single h20
      · exact .tail (.tail (.single h31) h12) h20
      · exact .tail (.tail (.tail (.single h43) h31) h12) h20
      · exact .tail (.tail (.tail (.tail (.single h54) h43) h31) h12) h20
    intro i j
    exact (hto0 i).trans (hfrom0 j)

/-- `Fig_topology` is weight-unbalanced (`outWeight 2 = 2 ≠ 1 = inWeight 2`). -/
theorem ex2Graph_not_weightBalanced : ¬ ex2Adj.IsWeightBalanced := by
  intro h
  have h2 := h 2
  simp [Matrix.outWeight_def, Matrix.inWeight_def, ex2Adj_def, Fin.sum_univ_six] at h2

/-- Exact normalized left Perron zero-eigenvector of `ex2Adj.outLaplacian`. -/
theorem ex2_leftEigenvector :
    leftEigenvector ex2Adj = ![1 / 7, 2 / 7, 1 / 7, 1 / 7, 1 / 7, 1 / 7] := by
  symm
  refine leftEigenvector_unique ex2Graph_assump ?_ ?_
  · ext j
    fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, ex2Adj_def, Matrix.outWeight_def,
        Fin.sum_univ_six] <;> norm_num
  · simp [Fin.sum_univ_six]; norm_num

/-- Input dimensions for Example 2 (`p_i = 2` for all `i`). -/
abbrev ex2P (_ : Fin 6) : ℕ := 2

/-- State dimensions for Example 2 (`n = ![2, 2, 2, 2, 3, 3]`). -/
abbrev ex2N : Fin 6 → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 3

private lemma forall_fin6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro i
  fin_cases i <;> assumption

private noncomputable def ex2A : ∀ i : Fin 6, Matrix (Fin (ex2N i)) (Fin (ex2N i)) ℝ
  | 0 => !![0, 1; 0, 0]
  | 1 => !![0, 1; 0, 0]
  | 2 => !![0, -1; 1, -2]
  | 3 => !![0, -1; 1, -2]
  | 4 => !![0, 1, 0; 0, 0, 1; 1 / 2, 1, -2]
  | 5 => !![0, 1, 0; 0, 0, 1; 1 / 2, 1, -2]

private def ex2B : ∀ i : Fin 6, Matrix (Fin (ex2N i)) (Fin (ex2P i)) ℝ
  | 0 => !![0, 1; 1, -2]
  | 1 => !![0, 1; 1, -2]
  | 2 => !![1, 0; 3, -1]
  | 3 => !![1, 0; 3, -1]
  | 4 => !![1, 0; 0, 1; 1, 0]
  | 5 => !![1, 0; 0, 1; 1, 0]

private def ex2C : ∀ i : Fin 6, Matrix (Fin 1) (Fin (ex2N i)) ℝ
  | 0 => !![1, 1]
  | 1 => !![1, 1]
  | 2 => !![-1, 1]
  | 3 => !![-1, 1]
  | 4 => !![1, -1, 1]
  | 5 => !![1, -1, 1]

/-- Six-agent heterogeneous linear multi-agent system of Example 2 (`arXiv.tex:704-711`). -/
noncomputable def ex2Sys : HeteroMAS 6 ex2P ex2N 1 where
  A := ex2A
  B := ex2B
  C := ex2C

/-- Printed regulator input matrices `Υ_i` for Example 2 (`arXiv.tex:715-716`). -/
noncomputable def ex2Ups : ∀ i : Fin 6, Matrix (Fin (ex2P i)) (Fin 1) ℝ
  | 0 => !![3 / 2; 1 / 2]
  | 1 => !![3 / 2; 1 / 2]
  | 2 => !![-1 / 2; -2]
  | 3 => !![-1 / 2; -2]
  | 4 => !![0; -1]
  | 5 => !![0; -1]

/-- Printed regulator feed-forward matrices `Φ_i` for Example 2 (`arXiv.tex:716-717`). -/
noncomputable def ex2Phi : ∀ i : Fin 6, Matrix (Fin (ex2P i)) (Fin 1) ℝ
  | 0 => !![1; 1 / 2]
  | 1 => !![1; 1 / 2]
  | 2 => !![-1 / 2; 0]
  | 3 => !![-1 / 2; 0]
  | 4 => !![-1; 0]
  | 5 => !![-1; 0]

/-- Printed regulator output injection matrices `Ψ_i` for Example 2 (`arXiv.tex:718-719`). -/
noncomputable def ex2Psi : ∀ i : Fin 6, Matrix (Fin (ex2N i)) (Fin 1) ℝ
  | 0 => !![1 / 2; 1 / 2]
  | 1 => !![1 / 2; 1 / 2]
  | 2 => !![-1 / 2; 1 / 2]
  | 3 => !![-1 / 2; 1 / 2]
  | 4 => !![0; -1; 0]
  | 5 => !![0; -1; 0]

/-- Printed state-feedback gain matrices `K_i` for Example 2 (`arXiv.tex:724-725`). -/
noncomputable def ex2K : ∀ i : Fin 6, Matrix (Fin (ex2P i)) (Fin (ex2N i)) ℝ
  | 0 => !![3, 5; 3 / 2, 1]
  | 1 => !![3, 5; 3 / 2, 1]
  | 2 => !![3 / 4, -1; 5 / 4, -4]
  | 3 => !![3 / 4, -1; 5 / 4, -4]
  | 4 => !![2167 / 1000, 1, 333 / 1000; 0, 3, 1]
  | 5 => !![2167 / 1000, 1, 333 / 1000; 0, 3, 1]

/-- Printed observer gain matrices `H_i` for Example 2 (`arXiv.tex:725-726`). -/
def ex2H : ∀ i : Fin 6, Matrix (Fin (ex2N i)) (Fin 1) ℝ
  | 0 => !![1; 2]
  | 1 => !![1; 2]
  | 2 => !![-2; -1]
  | 3 => !![-2; -1]
  | 4 => !![4; 3; 2]
  | 5 => !![4; 3; 2]

/-- The printed Example 2 regulator triplets `(Υ_i, Φ_i, Ψ_i)` satisfy `(5)`. -/
theorem ex2_printed_triplet_valid :
    IsRegulatorTriplet ex2Sys ex2Ups ex2Phi ex2Psi where
  outputEq := forall_fin6
    (by ext a b; fin_cases a; fin_cases b; simp [ex2Sys, ex2C, ex2Psi]; norm_num)
    (by ext a b; fin_cases a; fin_cases b; simp [ex2Sys, ex2C, ex2Psi]; norm_num)
    (by ext a b; fin_cases a; fin_cases b; simp [ex2Sys, ex2C, ex2Psi]; norm_num)
    (by ext a b; fin_cases a; fin_cases b; simp [ex2Sys, ex2C, ex2Psi]; norm_num)
    (by ext a b; fin_cases a; fin_cases b; simp [ex2Sys, ex2C, ex2Psi])
    (by ext a b; fin_cases a; fin_cases b; simp [ex2Sys, ex2C, ex2Psi])
  stateEq := forall_fin6
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2A, ex2B, ex2Phi, ex2Psi])
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2A, ex2B, ex2Phi, ex2Psi])
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2A, ex2B, ex2Phi, ex2Psi] <;> norm_num)
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2A, ex2B, ex2Phi, ex2Psi] <;> norm_num)
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2A, ex2B, ex2Phi, ex2Psi])
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2A, ex2B, ex2Phi, ex2Psi])
  inputEq := forall_fin6
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2B, ex2Ups, ex2Psi]; norm_num)
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2B, ex2Ups, ex2Psi]; norm_num)
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2B, ex2Ups, ex2Psi]; norm_num)
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2B, ex2Ups, ex2Psi]; norm_num)
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2B, ex2Ups, ex2Psi])
    (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ex2Sys, ex2B, ex2Ups, ex2Psi])

/-- Each closed-loop matrix `A_i - B_i K_i` in Example 2 is Hurwitz stable. -/
theorem ex2K_hurwitz : ∀ i : Fin 6, (ex2Sys.A i - ex2Sys.B i * ex2K i).IsHurwitzStable :=
  forall_fin6
    (by rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
        simp [ex2Sys, ex2A, ex2B, ex2K]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
        simp [ex2Sys, ex2A, ex2B, ex2K]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
        simp [ex2Sys, ex2A, ex2B, ex2K]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
        simp [ex2Sys, ex2A, ex2B, ex2K]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three,
          Matrix.det_fin_three]
        simp [ex2Sys, ex2A, ex2B, ex2K]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three,
          Matrix.det_fin_three]
        simp [ex2Sys, ex2A, ex2B, ex2K]; norm_num)

/-- Each observer error matrix `A_i - H_i C_i` in Example 2 is Hurwitz stable. -/
theorem ex2H_hurwitz : ∀ i : Fin 6, (ex2Sys.A i - ex2H i * ex2Sys.C i).IsHurwitzStable :=
  forall_fin6
    (by rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
        simp [ex2Sys, ex2A, ex2C, ex2H]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
        simp [ex2Sys, ex2A, ex2C, ex2H]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
        simp [ex2Sys, ex2A, ex2C, ex2H]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
        simp [ex2Sys, ex2A, ex2C, ex2H]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three,
          Matrix.det_fin_three]
        simp [ex2Sys, ex2A, ex2C, ex2H]; norm_num)
    (by rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three,
          Matrix.det_fin_three]
        simp [ex2Sys, ex2A, ex2C, ex2H]; norm_num)

private noncomputable def ex2RightInv :
    ∀ i : Fin 6, Matrix (Fin (ex2P i) ⊕ Fin (ex2P i)) (Fin 1 ⊕ Fin (ex2N i)) ℝ
  | 0 => Matrix.fromBlocks !![2; 1] !![1, 0; 1, 0] !![0; 0] !![0, 1; 0, 0]
  | 1 => Matrix.fromBlocks !![2; 1] !![1, 0; 1, 0] !![0; 0] !![0, 1; 0, 0]
  | 2 => Matrix.fromBlocks !![0; -1] !![0, 0; 0, 0] !![-1; -1] !![1, 0; 3, -1]
  | 3 => Matrix.fromBlocks !![0; -1] !![0, 0; 0, 0] !![-1; -1] !![1, 0; 3, -1]
  | 4 => Matrix.fromBlocks !![0; -1] !![-2 / 3, 0, 2 / 3; -4 / 3, 0, 4 / 3]
      !![-1; 0] !![-1 / 3, 0, 4 / 3; -2 / 3, 1, 2 / 3]
  | 5 => Matrix.fromBlocks !![0; -1] !![-2 / 3, 0, 2 / 3; -4 / 3, 0, 4 / 3]
      !![-1; 0] !![-1 / 3, 0, 4 / 3; -2 / 3, 1, 2 / 3]

/-- Example 2 satisfies Assumption 3 (`AssumpRegulator ex2Sys`). -/
theorem ex2Sys_assumpRegulator : AssumpRegulator ex2Sys where
  stabilizable i := Matrix.isContinuousStabilizable_iff.mpr ⟨-ex2K i, by
    simpa [Matrix.mul_neg, sub_eq_add_neg] using ex2K_hurwitz i⟩
  fullRank := forall_fin6
    (by have hmul :
            Matrix.fromBlocks (ex2Sys.C 0 * ex2Sys.B 0) 0
              (-(ex2Sys.A 0 * ex2Sys.B 0)) (ex2Sys.B 0) * ex2RightInv 0 = 1 := by
          ext a b
          rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [ex2Sys, ex2A, ex2B, ex2C, ex2RightInv, Matrix.mul_apply,
              Fintype.sum_sum_type] <;> norm_num
        simpa [Fintype.card_sum, Nat.add_comm] using rank_eq_card_of_mul_eq_one _ _ hmul)
    (by have hmul :
            Matrix.fromBlocks (ex2Sys.C 1 * ex2Sys.B 1) 0
              (-(ex2Sys.A 1 * ex2Sys.B 1)) (ex2Sys.B 1) * ex2RightInv 1 = 1 := by
          ext a b
          rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [ex2Sys, ex2A, ex2B, ex2C, ex2RightInv, Matrix.mul_apply,
              Fintype.sum_sum_type] <;> norm_num
        simpa [Fintype.card_sum, Nat.add_comm] using rank_eq_card_of_mul_eq_one _ _ hmul)
    (by have hmul :
            Matrix.fromBlocks (ex2Sys.C 2 * ex2Sys.B 2) 0
              (-(ex2Sys.A 2 * ex2Sys.B 2)) (ex2Sys.B 2) * ex2RightInv 2 = 1 := by
          ext a b
          rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [ex2Sys, ex2A, ex2B, ex2C, ex2RightInv, Matrix.mul_apply,
              Fintype.sum_sum_type]; norm_num
        simpa [Fintype.card_sum, Nat.add_comm] using rank_eq_card_of_mul_eq_one _ _ hmul)
    (by have hmul :
            Matrix.fromBlocks (ex2Sys.C 3 * ex2Sys.B 3) 0
              (-(ex2Sys.A 3 * ex2Sys.B 3)) (ex2Sys.B 3) * ex2RightInv 3 = 1 := by
          ext a b
          rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [ex2Sys, ex2A, ex2B, ex2C, ex2RightInv, Matrix.mul_apply,
              Fintype.sum_sum_type]; norm_num
        simpa [Fintype.card_sum, Nat.add_comm] using rank_eq_card_of_mul_eq_one _ _ hmul)
    (by have hmul :
            Matrix.fromBlocks (ex2Sys.C 4 * ex2Sys.B 4) 0
              (-(ex2Sys.A 4 * ex2Sys.B 4)) (ex2Sys.B 4) * ex2RightInv 4 = 1 := by
          ext a b
          rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [ex2Sys, ex2A, ex2B, ex2C, ex2RightInv, Matrix.mul_apply,
              Fintype.sum_sum_type] <;> norm_num
        simpa [Fintype.card_sum, Nat.add_comm] using rank_eq_card_of_mul_eq_one _ _ hmul)
    (by have hmul :
            Matrix.fromBlocks (ex2Sys.C 5 * ex2Sys.B 5) 0
              (-(ex2Sys.A 5 * ex2Sys.B 5)) (ex2Sys.B 5) * ex2RightInv 5 = 1 := by
          ext a b
          rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [ex2Sys, ex2A, ex2B, ex2C, ex2RightInv, Matrix.mul_apply,
              Fintype.sum_sum_type] <;> norm_num
        simpa [Fintype.card_sum, Nat.add_comm] using rank_eq_card_of_mul_eq_one _ _ hmul)

/-- Every agent `(A_i, C_i)` in Example 2 is continuous-time detectable. -/
theorem ex2Sys_detectable :
    ∀ i : Fin 6, Matrix.IsContinuousDetectable (ex2Sys.A i) (ex2Sys.C i) := fun i ↦
  Matrix.isContinuousDetectable_iff.mpr ⟨-ex2H i, by
    simpa [Matrix.neg_mul, sub_eq_add_neg] using ex2H_hurwitz i⟩

/-- Printed cost `f_1(y) = sin(0.2 y - π / 2)` for Example 2 (`arXiv.tex:697`). -/
noncomputable def ex2Cost1 (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sin ((1 / 5 : ℝ) * y 0 - Real.pi / 2)

/-- Printed cost `f_2(y) = 0.2 cos(ln(y^2 + 4) - 0.2)` for Example 2 (`arXiv.tex:697`). -/
noncomputable def ex2Cost2 (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 5 : ℝ) * Real.cos (Real.log (y 0 ^ 2 + 4) - 1 / 5)

/-- Printed cost `f_3(y) = 0.1(y + 0.3)^2 + 0.2(y - 2)^2` for Example 2 (`arXiv.tex:698`). -/
noncomputable def ex2Cost3 (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 10 : ℝ) * (y 0 + 3 / 10) ^ 2 + (1 / 5 : ℝ) * (y 0 - 2) ^ 2

/-- Printed cost `f_4(y) = 0.4 y^2 ln(5 + y^2)` for Example 2 (`arXiv.tex:698`). -/
noncomputable def ex2Cost4 (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (2 / 5 : ℝ) * y 0 ^ 2 * Real.log (5 + y 0 ^ 2)

/-- Printed cost `f_5(y) = 0.2 y^2 (ln(y^2 + 1) + 1)` for Example 2 (`arXiv.tex:699`). -/
noncomputable def ex2Cost5 (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 5 : ℝ) * y 0 ^ 2 * (Real.log (y 0 ^ 2 + 1) + 1)

/-- Printed cost `f_6(y) = 0.3 y^2 / √(y^2 + 5)` for Example 2 (`arXiv.tex:699`). -/
noncomputable def ex2Cost6 (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (3 / 10 : ℝ) * y 0 ^ 2 / Real.sqrt (y 0 ^ 2 + 5)

@[simp, grind =]
theorem ex2Cost1_apply (y : EuclideanSpace ℝ (Fin 1)) :
    ex2Cost1 y = Real.sin ((1 / 5 : ℝ) * y 0 - Real.pi / 2) := by
  rfl

@[simp, grind =]
theorem ex2Cost2_apply (y : EuclideanSpace ℝ (Fin 1)) :
    ex2Cost2 y = (1 / 5 : ℝ) * Real.cos (Real.log (y 0 ^ 2 + 4) - 1 / 5) := by
  rfl

@[simp, grind =]
theorem ex2Cost3_apply (y : EuclideanSpace ℝ (Fin 1)) :
    ex2Cost3 y = (1 / 10 : ℝ) * (y 0 + 3 / 10) ^ 2 + (1 / 5 : ℝ) * (y 0 - 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem ex2Cost4_apply (y : EuclideanSpace ℝ (Fin 1)) :
    ex2Cost4 y = (2 / 5 : ℝ) * y 0 ^ 2 * Real.log (5 + y 0 ^ 2) := by
  rfl

@[simp, grind =]
theorem ex2Cost5_apply (y : EuclideanSpace ℝ (Fin 1)) :
    ex2Cost5 y = (1 / 5 : ℝ) * y 0 ^ 2 * (Real.log (y 0 ^ 2 + 1) + 1) := by
  rfl

@[simp, grind =]
theorem ex2Cost6_apply (y : EuclideanSpace ℝ (Fin 1)) :
    ex2Cost6 y = (3 / 10 : ℝ) * y 0 ^ 2 / Real.sqrt (y 0 ^ 2 + 5) := by
  rfl

/-- Collected family of the six printed Example 2 cost functions. -/
noncomputable def ex2Cost : Fin 6 → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0 => ex2Cost1
  | 1 => ex2Cost2
  | 2 => ex2Cost3
  | 3 => ex2Cost4
  | 4 => ex2Cost5
  | 5 => ex2Cost6

/-- Positive verification: `ex2Cost3` is `C^1`, `0.6`-strongly convex, and has `0.6`-Lipschitz
gradient on `ℝ`. -/
theorem ex2Cost3_valid :
    ContDiff ℝ 1 ex2Cost3 ∧
      StrongConvexOn Set.univ (3 / 5 : ℝ) ex2Cost3 ∧
      TauCeti.HasLipschitzGrad (3 / 5 : ℝ) ex2Cost3 (gradient ex2Cost3) := by
  have heq : ex2Cost3 = qfn (3 / 10) (-37 / 50) (809 / 1000) := by
    ext y
    simp only [ex2Cost3_apply, qfn]
    ring
  rw [heq]
  refine ⟨contDiff_qfn _ _ _, ?_, ?_⟩
  · simpa only [show 2 * (3 / 10 : ℝ) = 3 / 5 by norm_num] using
      (@strongConvexOn_qfn (3 / 10) (-37 / 50) (809 / 1000))
  · simpa only [show 2 * (3 / 10 : ℝ) = 3 / 5 by norm_num] using
      hasLipschitzGrad_qfn (by norm_num : (0 : ℝ) ≤ 3 / 10)

/-- Disproof: `ex2Cost1` is not convex on `ℝ` (`f_1(0) = f_1(10π) = -1 < 1 = f_1(5π)`). -/
theorem ex2Cost1_not_convex : ¬ ConvexOn ℝ Set.univ ex2Cost1 := by
  apply not_convexOn_of_midpoint_gt 0 (10 * Real.pi)
  have hmid : (0 + 10 * Real.pi) / 2 = 5 * Real.pi := by ring
  have hv0 : ex2Cost1 (WithLp.toLp 2 ![0]) = -1 := by
    simp [ex2Cost1_apply]
  have hv1 : ex2Cost1 (WithLp.toLp 2 ![10 * Real.pi]) = -1 := by
    rw [ex2Cost1_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      show (1 / 5 : ℝ) * (10 * Real.pi) - Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi by ring]
    simp
  have hvm : ex2Cost1 (WithLp.toLp 2 ![(0 + 10 * Real.pi) / 2]) = 1 := by
    rw [hmid, ex2Cost1_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      show (1 / 5 : ℝ) * (5 * Real.pi) - Real.pi / 2 = Real.pi / 2 by ring]
    simp
  linarith

/-- Disproof: `ex2Cost1` is not strongly convex on `ℝ` for any `m ≥ 0`. -/
theorem ex2Cost1_not_strongConvex (m : ℝ) (hm : 0 ≤ m) :
    ¬ StrongConvexOn Set.univ m ex2Cost1 :=
  not_strongConvexOn_of_not_convexOn ex2Cost1_not_convex hm

/-- Disproof: `ex2Cost2` is not convex on `ℝ`, comparing `±√(exp(π + 0.2) - 4)` against `0`. -/
theorem ex2Cost2_not_convex : ¬ ConvexOn ℝ Set.univ ex2Cost2 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hexppi : (4 : ℝ) < Real.exp (Real.pi + 1 / 5) :=
    hexp2.trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three]))
  set r : ℝ := Real.sqrt (Real.exp (Real.pi + 1 / 5) - 4)
  have hr_sq : r ^ 2 + 4 = Real.exp (Real.pi + 1 / 5) := by
    rw [Real.sq_sqrt (by linarith)]; ring
  apply not_convexOn_of_midpoint_gt (-r) r
  have hmid : (-r + r) / 2 = 0 := by ring
  have hvr : ex2Cost2 (WithLp.toLp 2 ![r]) = -1 / 5 := by
    simp [ex2Cost2_apply, hr_sq]
    norm_num
  have hvnr : ex2Cost2 (WithLp.toLp 2 ![-r]) = -1 / 5 := by
    simp [ex2Cost2_apply, hr_sq]
    norm_num
  have hv0 : 0 < ex2Cost2 (WithLp.toLp 2 ![(-r + r) / 2]) := by
    rw [hmid]
    simp only [ex2Cost2_apply, Matrix.cons_val_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlo : -(Real.pi / 2) < Real.log 4 - 1 / 5 := by
      rw [hlog4]; linarith [Real.log_two_gt_d9, Real.pi_gt_three]
    have hhi : Real.log 4 - 1 / 5 < Real.pi / 2 := by
      rw [hlog4]; linarith [Real.log_two_lt_d9, Real.pi_gt_three]
    exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩)
  linarith

/-- Disproof: `ex2Cost2` is not strongly convex on `ℝ` for any `m ≥ 0`. -/
theorem ex2Cost2_not_strongConvex (m : ℝ) (hm : 0 ≤ m) :
    ¬ StrongConvexOn Set.univ m ex2Cost2 :=
  not_strongConvexOn_of_not_convexOn ex2Cost2_not_convex hm

/-- Disproof: `ex2Cost6` is not convex on `ℝ` (`2 f_6(6) > f_6(2) + f_6(10)`). -/
theorem ex2Cost6_not_convex : ¬ ConvexOn ℝ Set.univ ex2Cost6 := by
  apply not_convexOn_of_midpoint_gt 2 10
  have hmid : ((2 : ℝ) + 10) / 2 = 6 := by norm_num
  have hv2 : ex2Cost6 (WithLp.toLp 2 ![2]) = 2 / 5 := by
    simp [ex2Cost6_apply, show (2 : ℝ) ^ 2 + 5 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hsqrt41 : Real.sqrt 41 < 641 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt105 : (1024 / 100 : ℝ) < Real.sqrt 105 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt41_pos : 0 < Real.sqrt 41 := Real.sqrt_pos.mpr (by norm_num)
  have hv6 : (3 / 10 : ℝ) * 36 / (641 / 100) < ex2Cost6 (WithLp.toLp 2 ![6]) := by
    simp only [ex2Cost6_apply, Matrix.cons_val_zero]
    rw [show (6 : ℝ) ^ 2 + 5 = 41 by norm_num, show (6 : ℝ) ^ 2 = 36 by norm_num]
    exact div_lt_div_of_pos_left (by norm_num) hsqrt41_pos hsqrt41
  have hv10 : ex2Cost6 (WithLp.toLp 2 ![10]) < (3 / 10 : ℝ) * 100 / (1024 / 100) := by
    simp only [ex2Cost6_apply, Matrix.cons_val_zero]
    rw [show (10 : ℝ) ^ 2 + 5 = 105 by norm_num, show (10 : ℝ) ^ 2 = 100 by norm_num]
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt105
  rw [hmid]
  linarith

/-- Disproof: `ex2Cost6` is not strongly convex on `ℝ` for any `m ≥ 0`. -/
theorem ex2Cost6_not_strongConvex (m : ℝ) (hm : 0 ≤ m) :
    ¬ StrongConvexOn Set.univ m ex2Cost6 :=
  not_strongConvexOn_of_not_convexOn ex2Cost6_not_convex hm

private lemma hasDerivAt_ex2Cost4_scalar (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 / 5 : ℝ) * s ^ 2 * Real.log (5 + s ^ 2))
      ((4 / 5 : ℝ) * t * Real.log (5 + t ^ 2) + (4 / 5 : ℝ) * t ^ 3 / (5 + t ^ 2)) t := by
  have h5 : 5 + t ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ (2 / 5 : ℝ) * s ^ 2) ((4 / 5 : ℝ) * t) t :=
    ((hasDerivAt_pow 2 t).const_mul (2 / 5 : ℝ)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (5 + s ^ 2)) (2 * t / (5 + t ^ 2)) t := by
    have hinner : HasDerivAt (fun s : ℝ ↦ (5 : ℝ) + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (5 : ℝ)
    exact hinner.log h5
  have hprod := hsq.mul hlog
  refine hprod.congr_deriv ?_
  ring

/-- Disproof: `gradient ex2Cost4` is not globally Lipschitz on `ℝ` for any `M`. -/
theorem ex2Cost4_not_lipschitzGrad (M : ℝ) :
    ¬ TauCeti.HasLipschitzGrad M ex2Cost4 (gradient ex2Cost4) := by
  intro hL
  have hM : 0 ≤ M := hL.nonneg
  let t : ℝ := Real.exp (M + 1)
  have ht_pos : 0 < t := Real.exp_pos (M + 1)
  have hex4 : ex2Cost4 = fun x : EuclideanSpace ℝ (Fin 1) ↦
      (2 / 5 : ℝ) * x 0 ^ 2 * Real.log (5 + x 0 ^ 2) := by
    ext x; exact ex2Cost4_apply x
  have hg0 : gradient ex2Cost4 0 = WithLp.toLp 2 ![0] := by
    have hd0 := hasDerivAt_ex2Cost4_scalar 0
    have h0 : (4 / 5 : ℝ) * 0 * Real.log (5 + 0 ^ 2) + (4 / 5 : ℝ) * 0 ^ 3 / (5 + 0 ^ 2) = 0 := by
      norm_num
    rw [h0] at hd0
    rw [hex4]
    exact gradient_of_hasDerivAt_coord (y := (0 : EuclideanSpace ℝ (Fin 1))) hd0
  have hgt : gradient ex2Cost4 (WithLp.toLp 2 ![t]) =
      WithLp.toLp 2 ![(4 / 5 : ℝ) * t * Real.log (5 + t ^ 2) +
        (4 / 5 : ℝ) * t ^ 3 / (5 + t ^ 2)] := by
    rw [hex4]
    exact gradient_of_hasDerivAt_coord
      (y := WithLp.toLp 2 ![t]) (hasDerivAt_ex2Cost4_scalar t)
  have hlip := hL.lipschitz (WithLp.toLp 2 ![t]) 0
  rw [hgt, hg0, sub_zero] at hlip
  have hlog : 2 * (M + 1) < Real.log (5 + t ^ 2) := by
    have hexp2 : Real.exp (2 * (M + 1)) = t ^ 2 := by
      dsimp [t]; rw [← Real.exp_nat_mul]; ring_nf
    rw [← Real.log_exp (2 * (M + 1)), hexp2]
    exact Real.log_lt_log (pow_pos ht_pos 2) (by linarith)
  have hterm : 0 ≤ (4 / 5 : ℝ) * t ^ 3 / (5 + t ^ 2) := by positivity
  have hval : M * t < (4 / 5 : ℝ) * t * Real.log (5 + t ^ 2) +
      (4 / 5 : ℝ) * t ^ 3 / (5 + t ^ 2) := by
    have h1 : (4 / 5 : ℝ) * t * (2 * (M + 1)) < (4 / 5 : ℝ) * t * Real.log (5 + t ^ 2) :=
      mul_lt_mul_of_pos_left hlog (by positivity)
    nlinarith
  have hn1 : ‖WithLp.toLp 2 ![(4 / 5 : ℝ) * t * Real.log (5 + t ^ 2) +
      (4 / 5 : ℝ) * t ^ 3 / (5 + t ^ 2)] - WithLp.toLp 2 ![0]‖ =
      (4 / 5 : ℝ) * t * Real.log (5 + t ^ 2) + (4 / 5 : ℝ) * t ^ 3 / (5 + t ^ 2) := by
    rw [← WithLp.toLp_sub]
    have hsub : ![((4 / 5 : ℝ) * t * Real.log (5 + t ^ 2) +
        (4 / 5 : ℝ) * t ^ 3 / (5 + t ^ 2))] - ![0] =
        ![((4 / 5 : ℝ) * t * Real.log (5 + t ^ 2) + (4 / 5 : ℝ) * t ^ 3 / (5 + t ^ 2))] := by
      ext i; fin_cases i; simp
    rw [hsub, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos (lt_of_le_of_lt (by positivity) hval)]
  have hn2 : ‖(WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))‖ = t := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos ht_pos]
  rw [hn1, hn2] at hlip
  linarith

private lemma hasDerivAt_ex2Cost5_scalar (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 5 : ℝ) * s ^ 2 * (Real.log (s ^ 2 + 1) + 1))
      ((2 / 5 : ℝ) * t * (Real.log (t ^ 2 + 1) + 1) +
        (2 / 5 : ℝ) * t ^ 3 / (t ^ 2 + 1)) t := by
  have h1 : t ^ 2 + 1 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 5 : ℝ) * s ^ 2) ((2 / 5 : ℝ) * t) t :=
    ((hasDerivAt_pow 2 t).const_mul (1 / 5 : ℝ)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ 2 + 1) + 1) (2 * t / (t ^ 2 + 1)) t := by
    have hinner : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
    exact (hinner.log h1).add_const (1 : ℝ)
  have hprod := hsq.mul hlog
  refine hprod.congr_deriv ?_
  ring

/-- Disproof: `gradient ex2Cost5` is not globally Lipschitz on `ℝ` for any `M`. -/
theorem ex2Cost5_not_lipschitzGrad (M : ℝ) :
    ¬ TauCeti.HasLipschitzGrad M ex2Cost5 (gradient ex2Cost5) := by
  intro hL
  have hM : 0 ≤ M := hL.nonneg
  let t : ℝ := Real.exp (2 * (M + 1))
  have ht_pos : 0 < t := Real.exp_pos (2 * (M + 1))
  have hex5 : ex2Cost5 = fun x : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 5 : ℝ) * x 0 ^ 2 * (Real.log (x 0 ^ 2 + 1) + 1) := by
    ext x; exact ex2Cost5_apply x
  have hg0 : gradient ex2Cost5 0 = WithLp.toLp 2 ![0] := by
    have hd0 := hasDerivAt_ex2Cost5_scalar 0
    have h0 : (2 / 5 : ℝ) * 0 * (Real.log (0 ^ 2 + 1) + 1) +
        (2 / 5 : ℝ) * 0 ^ 3 / (0 ^ 2 + 1) = 0 := by norm_num
    rw [h0] at hd0
    rw [hex5]
    exact gradient_of_hasDerivAt_coord (y := (0 : EuclideanSpace ℝ (Fin 1))) hd0
  have hgt : gradient ex2Cost5 (WithLp.toLp 2 ![t]) =
      WithLp.toLp 2 ![(2 / 5 : ℝ) * t * (Real.log (t ^ 2 + 1) + 1) +
        (2 / 5 : ℝ) * t ^ 3 / (t ^ 2 + 1)] := by
    rw [hex5]
    exact gradient_of_hasDerivAt_coord
      (y := WithLp.toLp 2 ![t]) (hasDerivAt_ex2Cost5_scalar t)
  have hlip := hL.lipschitz (WithLp.toLp 2 ![t]) 0
  rw [hgt, hg0, sub_zero] at hlip
  have hlog : 4 * (M + 1) < Real.log (t ^ 2 + 1) := by
    have hexp4 : Real.exp (4 * (M + 1)) = t ^ 2 := by
      dsimp [t]; rw [← Real.exp_nat_mul]; ring_nf
    rw [← Real.log_exp (4 * (M + 1)), hexp4]
    exact Real.log_lt_log (pow_pos ht_pos 2) (by linarith)
  have hterm : 0 ≤ (2 / 5 : ℝ) * t ^ 3 / (t ^ 2 + 1) := by positivity
  have hval : M * t < (2 / 5 : ℝ) * t * (Real.log (t ^ 2 + 1) + 1) +
      (2 / 5 : ℝ) * t ^ 3 / (t ^ 2 + 1) := by
    have h1 : (2 / 5 : ℝ) * t * (4 * (M + 1) + 1) <
        (2 / 5 : ℝ) * t * (Real.log (t ^ 2 + 1) + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    nlinarith
  have hn1 : ‖WithLp.toLp 2 ![(2 / 5 : ℝ) * t * (Real.log (t ^ 2 + 1) + 1) +
      (2 / 5 : ℝ) * t ^ 3 / (t ^ 2 + 1)] - WithLp.toLp 2 ![0]‖ =
      (2 / 5 : ℝ) * t * (Real.log (t ^ 2 + 1) + 1) + (2 / 5 : ℝ) * t ^ 3 / (t ^ 2 + 1) := by
    rw [← WithLp.toLp_sub]
    have hsub : ![((2 / 5 : ℝ) * t * (Real.log (t ^ 2 + 1) + 1) +
        (2 / 5 : ℝ) * t ^ 3 / (t ^ 2 + 1))] - ![0] =
        ![((2 / 5 : ℝ) * t * (Real.log (t ^ 2 + 1) + 1) +
          (2 / 5 : ℝ) * t ^ 3 / (t ^ 2 + 1))] := by
      ext i; fin_cases i; simp
    rw [hsub, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos (lt_of_le_of_lt (by positivity) hval)]
  have hn2 : ‖(WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))‖ = t := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos ht_pos]
  rw [hn1, hn2] at hlip
  linarith

/-- The six printed Example 2 cost functions fail Assumption 1 (`AssumpCost ex2Cost m M`) for
all parameters `m, M : Fin 6 → ℝ`. -/
theorem ex2Cost_printed_fails_assump (m M : Fin 6 → ℝ) : ¬ AssumpCost ex2Cost m M := by
  intro h
  exact ex2Cost1_not_strongConvex (m 0) (h.m_pos 0).le (h.strongConvex 0)

private noncomputable def ex2RepQuadA : Fin 6 → ℝ :=
  ![1 / 5, 1 / 5, 3 / 10, 1 / 2, 1 / 2, 3 / 10]
private noncomputable def ex2RepQuadB : Fin 6 → ℝ := ![0, 0, -37 / 50, 0, 0, 0]
private noncomputable def ex2RepQuadC : Fin 6 → ℝ := ![0, 0, 809 / 1000, 0, 0, 0]

/-- Repaired strongly convex smooth quadratic cost functions for Example 2, preserving `ex2Cost3`
and replacing `f_1, f_2, f_4, f_5, f_6` with globally `C^{1,1}` strongly convex quadratics. -/
noncomputable def ex2Cost_repaired (i : Fin 6) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  qfn (ex2RepQuadA i) (ex2RepQuadB i) (ex2RepQuadC i) y

/-- At `i = 2`, `ex2Cost_repaired 2` coincides identically with `ex2Cost3`. -/
theorem ex2Cost_repaired_two_eq : ex2Cost_repaired 2 = ex2Cost3 := by
  ext y
  simp [ex2Cost_repaired, ex2RepQuadA, ex2RepQuadB, ex2RepQuadC, qfn, ex2Cost3_apply]
  ring

/-- The repaired Example 2 cost functions satisfy Assumption 1 (`AssumpCost`). -/
theorem ex2Cost_repaired_assump :
    AssumpCost ex2Cost_repaired
      ![2 / 5, 2 / 5, 3 / 5, 1, 1, 3 / 5]
      ![2 / 5, 2 / 5, 3 / 5, 1, 1, 3 / 5] := by
  have ha : ∀ i : Fin 6, 0 < ex2RepQuadA i := fun i ↦ by
    fin_cases i <;> simp [ex2RepQuadA]
  have h := assumpCost_of_quad ex2RepQuadA ex2RepQuadB ex2RepQuadC ha
  have hm : (fun i : Fin 6 ↦ 2 * ex2RepQuadA i) = ![2 / 5, 2 / 5, 3 / 5, 1, 1, 3 / 5] := by
    ext i; fin_cases i <;> simp [ex2RepQuadA] <;> norm_num
  rwa [hm] at h

/-- Exact global minimizer of the repaired Example 2 objective (`y* = 37 / 200`). -/
theorem ex2_repaired_yStar_eq :
    yStar ex2Cost_repaired ex2Cost_repaired_assump = WithLp.toLp 2 ![37 / 200] := by
  symm
  refine eq_yStar_of_sum_gradient_eq_zero ex2Cost_repaired_assump ?_
  have hgrad : ∀ i : Fin 6, gradient (ex2Cost_repaired i) (WithLp.toLp 2 ![37 / 200]) =
      WithLp.toLp 2 ![2 * ex2RepQuadA i * (37 / 200 : ℝ) + ex2RepQuadB i] := fun i ↦ by
    rw [show ex2Cost_repaired i = qfn (ex2RepQuadA i) (ex2RepQuadB i) (ex2RepQuadC i) from rfl]
    exact gradient_qfn (ex2RepQuadA i) (ex2RepQuadB i) (ex2RepQuadC i)
      (WithLp.toLp 2 ![37 / 200])
  ext k
  fin_cases k
  simp [Fin.sum_univ_six, hgrad, ex2RepQuadA, ex2RepQuadB]
  norm_num

/-- Admissible observer-based output-feedback parameters for Example 2 (`arXiv.tex:715-727, 745`)
with coupling gains `(γ₁, γ₂) = (8, 1)`. -/
noncomputable def ex2OutputFeedbackParams : OutputFeedbackParams ex2Sys where
  Ups := ex2Ups
  Phi := ex2Phi
  Psi := ex2Psi
  K := ex2K
  γ₁ := 8
  γ₂ := 1
  triplet_valid := ex2_printed_triplet_valid
  hurwitz_K := ex2K_hurwitz
  γ₁_pos := by norm_num
  γ₂_pos := zero_lt_one
  H := ex2H
  hurwitz_H := ex2H_hurwitz

end Example2

end Papers.arxiv_2111_08471
