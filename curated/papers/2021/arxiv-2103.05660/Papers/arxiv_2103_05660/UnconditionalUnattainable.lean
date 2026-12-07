module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05660.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Unattainability of Unconditional and Structural Identifiability for Linear ODEs

Sharp dimension thresholds and measure-theoretic obstructions for unconditional identifiability and
structural identifiability of homogeneous linear ODE systems $D\mathbf{x}(t) = A\mathbf{x}(t)$,
together with open dense matrix subsets of arbitrarily small Lebesgue and Ginibre measure, from
Section 1 and Supplementary Sections S1 and S8 of Qiu, Xu, Soltanalizadeh, and Wu,
*Identifiability Analysis of Linear Ordinary Differential Equation Systems with a Single Trajectory*
(`arXiv:2103.05660v1`):

1. **Boundary cases at $\Omega = \emptyset$, $d = 0$, and $d = 1$**: vacuous unconditional
   identifiability on $\emptyset$ and $M_{0 \times 0}(\mathbb{R})$, genuine unconditional
   identifiability on all of $M_{1 \times 1}(\mathbb{R})$ over any $T > 0$
   (`isUnconditionallyIdentifiableOn_univ_fin_one`), and structural identifiability for
   $d \le 1$ (`isStructurallyIdentifiable_zero`, `isStructurallyIdentifiable_one`).
2. **Real-eigenvalue open-set obstruction and odd dimensions $d \ge 3$**: whenever $d \ge 2$ and
   an open set $\Omega \subseteq M_{d \times d}(\mathbb{R})$ contains a matrix with a real
   eigenvalue, unconditional identifiability fails on $\Omega$
   (`not_isUnconditionallyIdentifiableOn_of_isOpen_of_exists_real_eigenvalue`); in
   particular, no nonempty open $\Omega \subseteq M_{d \times d}(\mathbb{R})$ is unconditionally
   identifiable for odd $d \ge 3$ (`not_isUnconditionallyIdentifiableOn_of_odd_of_isOpen`).
3. **Full-Lebesgue-measure and structural unattainability for $d \ge 2$**: via a local block
   similarity diffeomorphism preserving all trajectories from a fixed nonzero initial state, no
   subset $\Omega \subseteq M_{d \times d}(\mathbb{R})$ of Lebesgue-null complement is
   unconditionally identifiable when $d \ge 2$
   (`not_isUnconditionallyIdentifiableOn_of_volume_compl_eq_zero`, specialized to even
   $d \ge 2$ in `not_isUnconditionallyIdentifiableOn_of_even_of_volume_compl_eq_zero`), and
   structural identifiability is unattainable for all $d \ge 2$
   (`not_isStructurallyIdentifiable_of_two_le`,
   `isStructurallyIdentifiable_iff_le_one`).
4. **Open dense sets of arbitrarily small measure**: for every $d \ge 1$ and $\varepsilon > 0$,
   there exists an open dense subset $\Omega \subseteq M_{d \times d}(\mathbb{R})$ whose product
   Lebesgue measure and standard real Gaussian (`stdGaussianMatrix d d`) measure are both strictly
   less than $\varepsilon$ (`exists_isOpen_dense_volume_and_stdGaussianMatrix_lt`).

## Main declarations

- `isUnconditionallyIdentifiableOn_empty`,
  `isUnconditionallyIdentifiableOn_univ_fin_zero`,
  `isUnconditionallyIdentifiableOn_univ_fin_one`,
  `exists_open_dense_full_measure_isUnconditionallyIdentifiableOn_fin_one`.
- `isStructurallyIdentifiable_zero`,
  `isStructurallyIdentifiable_of_isUnconditionallyIdentifiableOn`,
  `isStructurallyIdentifiable_one`,
  `not_isStructurallyIdentifiable_of_two_le`,
  `isStructurallyIdentifiable_iff_le_one`.
- `not_isUnconditionallyIdentifiableOn_of_isOpen_of_exists_real_eigenvalue`,
  `not_isUnconditionallyIdentifiableOn_of_odd_of_isOpen`.
- `not_isUnconditionallyIdentifiableOn_of_volume_compl_eq_zero`,
  `not_isUnconditionallyIdentifiableOn_of_even_of_volume_compl_eq_zero`.
- `exists_isOpen_dense_volume_and_stdGaussianMatrix_lt`.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
- Section 1 (Defs. 1.3, 1.5) and Supplementary Section S1 (Proposition S1):
  `isUnconditionallyIdentifiableOn_empty` through
  `isStructurallyIdentifiable_iff_le_one`.
- Supplementary Section S8 (Example S9):
  `exists_isOpen_dense_volume_and_stdGaussianMatrix_lt`.

## Formalization Notes

In `arXiv:2103.05660v1`, Supplementary Section S1, Proposition S1 states without a lower bound on
$d$ that when $d$ is odd there is no open subset $\Omega \subseteq M_{d \times d}(\mathbb{R})$ on
which the linear ODE system is unconditionally identifiable (and Section S1 concludes structural
unattainability without excluding $d = 1$). Aside from the routine nonemptiness condition
$\Omega \neq \emptyset$, at the odd dimension $d = 1$ every nonzero $x_0 \in \mathbb{R}^1$ spans
$\mathbb{R}^1$ and admits no nonzero vector orthogonal to a nonzero left eigenvector, so
$\Omega = M_{1 \times 1}(\mathbb{R})$ is simultaneously open, nonempty, dense, and of full Lebesgue
measure while satisfying unconditional identifiability
(`isUnconditionallyIdentifiableOn_univ_fin_one`,
`exists_open_dense_full_measure_isUnconditionallyIdentifiableOn_fin_one`), and structural
identifiability likewise holds at $d = 1$ (`isStructurallyIdentifiable_one`). Imposing
$d \ge 3$ for the odd open-set claim (`not_isUnconditionallyIdentifiableOn_of_odd_of_isOpen`)
and $d \ge 2$ for the full-measure and structural unattainability claims yields the sharp theorems.
-/

@[expose] public section

namespace Papers.arxiv_2103_05660

open Matrix

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

/-! ### 1. Boundary cases ($d \le 1$, $\Omega = \emptyset$) and structural identifiability -/

section BoundaryCases

/-- Unconditional identifiability holds vacuously on the empty subset of
$M_{d \times d}(\mathbb{R})$ for every dimension $d$ and horizon $T \in \mathbb{R}$. -/
theorem isUnconditionallyIdentifiableOn_empty {d : ℕ} (T : ℝ) :
    IsUnconditionallyIdentifiableOn (∅ : Set (Matrix (Fin d) (Fin d) ℝ)) T := by
  rw [isUnconditionallyIdentifiableOn_iff]; intro _ hA; exact False.elim hA

/-- In dimension $d = 0$, unconditional identifiability holds vacuously on all of
$M_{0 \times 0}(\mathbb{R})$ for every horizon $T \in \mathbb{R}$. -/
theorem isUnconditionallyIdentifiableOn_univ_fin_zero (T : ℝ) :
    IsUnconditionallyIdentifiableOn (Set.univ : Set (Matrix (Fin 0) (Fin 0) ℝ)) T := by
  rw [isUnconditionallyIdentifiableOn_iff]; intro A _ B _ hAB
  exact False.elim (hAB (Subsingleton.elim A B))

private lemma odeTrajectory_fin_one_apply (A : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Fin 1 → ℝ)
    (t : ℝ) :
    odeTrajectory A x₀ t 0 = Real.exp (t * A 0 0) * x₀ 0 := by
  let x : ℝ → Fin 1 → ℝ := fun s _ ↦ Real.exp (s * A 0 0) * x₀ 0
  have hx0 : x 0 = x₀ := by ext i; fin_cases i; simp [x]
  have hderiv : ∀ s : ℝ, HasDerivAt x (A *ᵥ x s) s := fun s ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (r * A 0 0) * x₀ 0)
        (Real.exp (s * A 0 0) * A 0 0 * x₀ 0) s :=
      (((hasDerivAt_id' s).mul_const (A 0 0)).exp.congr_deriv (by ring)).mul_const (x₀ 0)
    refine hd.congr_deriv ?_
    simp only [x, mulVec, dotProduct, Fin.sum_univ_one, Fin.zero_eta]; ring
  exact (congrFun (congrFun (eq_odeTrajectory_of_hasDerivAt hx0 hderiv) t) 0).symm

/-- In dimension $d = 1$, unconditional identifiability holds on the entire matrix space
$M_{1 \times 1}(\mathbb{R})$ over every positive horizon $T > 0$. -/
theorem isUnconditionallyIdentifiableOn_univ_fin_one {T : ℝ} (hT : 0 < T) :
    IsUnconditionallyIdentifiableOn (Set.univ : Set (Matrix (Fin 1) (Fin 1) ℝ)) T := by
  rw [isUnconditionallyIdentifiableOn_iff]
  intro A _ B _ hAB x₀ hx₀
  have hAB0 : A 0 0 ≠ B 0 0 := fun h ↦ hAB (by ext i j; fin_cases i; fin_cases j; exact h)
  have hx₀0 : x₀ 0 ≠ 0 := fun h ↦ hx₀ (by ext i; fin_cases i; exact h)
  refine ⟨T / 2, ⟨half_pos hT, half_lt_self hT⟩, fun hEq ↦ hAB0 ?_⟩
  have hval := congrFun hEq 0
  rw [odeTrajectory_fin_one_apply, odeTrajectory_fin_one_apply] at hval
  exact mul_left_cancel₀ (half_pos hT).ne' (Real.exp_injective (mul_right_cancel₀ hx₀0 hval))

/-- In odd dimension $d = 1$, for every positive horizon $T > 0$ there exists a subset
$\Omega \subseteq M_{1 \times 1}(\mathbb{R})$ that is open, nonempty, dense, and of full Lebesgue
measure on which unconditional identifiability holds over $(0, T)$. -/
theorem exists_open_dense_full_measure_isUnconditionallyIdentifiableOn_fin_one
    {T : ℝ} (hT : 0 < T) :
    ∃ Ω : Set (Matrix (Fin 1) (Fin 1) ℝ),
      IsOpen Ω ∧ Ω.Nonempty ∧ Dense Ω ∧ MeasureTheory.volume Ωᶜ = 0 ∧
        IsUnconditionallyIdentifiableOn Ω T :=
  ⟨Set.univ, isOpen_univ, ⟨0, Set.mem_univ 0⟩, dense_univ, by simp,
    isUnconditionallyIdentifiableOn_univ_fin_one hT⟩

/-- Structural identifiability holds vacuously in dimension $d = 0$ for every horizon
$T \in \mathbb{R}$. -/
theorem isStructurallyIdentifiable_zero (T : ℝ) : IsStructurallyIdentifiable 0 T := by
  rw [isStructurallyIdentifiable_iff]
  exact ⟨Set.univ, isOpen_univ, dense_univ, Set.univ, isOpen_univ, dense_univ,
    fun A _ B _ hAB ↦ False.elim (hAB (Subsingleton.elim A B))⟩

/-- In any positive dimension $d \ge 1$ and over any positive horizon $T > 0$, unconditional
identifiability on an open dense matrix set $\Omega \subseteq M_{d \times d}(\mathbb{R})$ implies
structural identifiability in dimension $d$. -/
theorem isStructurallyIdentifiable_of_isUnconditionallyIdentifiableOn {d : ℕ} [NeZero d]
    {Ω : Set (Matrix (Fin d) (Fin d) ℝ)} (hΩ_open : IsOpen Ω) (hΩ_dense : Dense Ω)
    {T : ℝ} (hT : 0 < T) (h_uncond : IsUnconditionallyIdentifiableOn Ω T) :
    IsStructurallyIdentifiable d T := by
  rw [isStructurallyIdentifiable_iff]
  have hd_dense : Dense ({0}ᶜ : Set (Fin d → ℝ)) := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨x, hxU⟩
    by_cases hx0 : x = 0
    · subst hx0
      let i₀ : Fin d := ⟨0, NeZero.pos d⟩
      have hcont : Continuous (fun s : ℝ ↦ (Pi.single i₀ s : Fin d → ℝ)) :=
        continuous_pi fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; simp only [Pi.single_eq_same]; exact continuous_id'
          · simp only [Pi.single_eq_of_ne hj]; exact continuous_const
      have hmem : (fun s : ℝ ↦ Pi.single i₀ s) ⁻¹' U ∈ nhds (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
      refine ⟨Pi.single i₀ (δ / 2), hsub ?_, fun h0 ↦ ?_⟩
      · rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      · exact (half_pos hδ).ne' (by simpa using congrFun h0 i₀)
    · exact ⟨x, hxU, hx0⟩
  refine ⟨Ω, hΩ_open, hΩ_dense, {0}ᶜ, isOpen_compl_singleton, hd_dense, ?_⟩
  intro A hA B hB hAB x₀ hx₀
  refine ⟨T / 2, ⟨half_pos hT, half_lt_self hT⟩, fun hEqOn ↦ ?_⟩
  have hmem : B ∈ unidentifiableClass A x₀ (T / 2) :=
    (mem_unidentifiableClass_iff_Ioo (half_pos hT)).mpr fun t ht ↦ hEqOn ht
  have hall := (mem_unidentifiableClass_iff_forall_real (half_pos hT)).mp hmem
  obtain ⟨t, _, hne⟩ := isUnconditionallyIdentifiableOn_iff.mp h_uncond hA hB hAB x₀ hx₀
  exact hne (hall t)

/-- Structural identifiability holds in dimension $d = 1$ over every positive horizon $T > 0$. -/
theorem isStructurallyIdentifiable_one {T : ℝ} (hT : 0 < T) : IsStructurallyIdentifiable 1 T :=
  isStructurallyIdentifiable_of_isUnconditionallyIdentifiableOn (d := 1) isOpen_univ dense_univ hT
    (isUnconditionallyIdentifiableOn_univ_fin_one hT)

end BoundaryCases

/-! ### 2. Real-eigenvalue open-set obstruction and odd dimensions $d \ge 3$ -/

section RealEigenvalueObstruction

private lemma exists_ne_zero_dotProduct_eq_zero {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℝ) :
    ∃ x₀ : Fin d → ℝ, x₀ ≠ 0 ∧ v ⬝ᵥ x₀ = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hv : v i₀ = 0 ∧ v i₁ = 0
  · refine ⟨Pi.single i₀ (1 : ℝ), fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa using congrFun h0 i₀), ?_⟩
    simp [hv.1]
  · refine ⟨Pi.single i₀ (v i₁) - Pi.single i₁ (v i₀), fun h0 ↦ hv ⟨?_, ?_⟩, ?_⟩
    · simpa [Pi.single_eq_of_ne h01.symm] using congrFun h0 i₁
    · simpa [Pi.single_eq_of_ne h01] using congrFun h0 i₀
    · simp [dotProduct_sub, mul_comm]

/-- If $d \ge 2$ and an open subset $\Omega \subseteq M_{d \times d}(\mathbb{R})$ contains a matrix
$A$ whose characteristic polynomial has at least one real root $\mu$, then unconditional
identifiability fails on $\Omega$ over every positive horizon $T > 0$. -/
theorem not_isUnconditionallyIdentifiableOn_of_isOpen_of_exists_real_eigenvalue
    {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Matrix (Fin d) (Fin d) ℝ)} (hΩ_open : IsOpen Ω)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA_mem : A ∈ Ω) {μ : ℝ} (hμ : A.charpoly.IsRoot μ)
    {T : ℝ} (hT : 0 < T) :
    ¬ IsUnconditionallyIdentifiableOn Ω T := by
  intro h_uncond
  classical
  have hdet : (Matrix.scalar (Fin d) μ - Aᵀ).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_transpose]; exact hμ
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_eig : Aᵀ *ᵥ v = μ • v :=
    (sub_eq_zero.mp (by simpa [sub_mulVec] using hv_ker : μ • v - Aᵀ *ᵥ v = 0)).symm
  obtain ⟨x₀, hx₀_ne, hvx₀⟩ := exists_ne_zero_dotProduct_eq_zero hd v
  have hv_pow (k : ℕ) : v ⬝ᵥ (A ^ k *ᵥ x₀) = 0 := by
    induction k with
    | zero => simpa using hvx₀
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hv_eig,
        smul_dotProduct, ih, smul_zero]
  let E : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec (fun _ : Fin d ↦ (1 : ℝ)) v
  have hE_ne : E ≠ 0 := fun h0 ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact hj (by simpa [E, vecMulVec_apply] using congrFun (congrFun h0 ⟨0, by omega⟩) j)
  have hcont : Continuous (fun ε : ℝ ↦ A + ε • E) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.add (continuous_id.mul continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds (by simpa using hΩ_open.mem_nhds hA_mem))
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ
  let B : Matrix (Fin d) (Fin d) ℝ := A + ε • E
  have hB_mem : B ∈ Ω := hball <| by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hε_pos]; exact half_lt_self hδ
  have hAB : A ≠ B := fun hEq ↦ hE_ne <|
    (smul_eq_zero.mp (add_eq_left.mp hEq.symm)).resolve_left hε_pos.ne'
  have hB_class : B ∈ unidentifiableClass A x₀ T := by
    rw [mem_unidentifiableClass_iff_forall_pow hT]; intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hEy : E *ᵥ (A ^ k *ᵥ x₀) = 0 := by
        ext i; simpa [E, mulVec, dotProduct, vecMulVec_apply] using hv_pow k
      rw [pow_succ', ← mulVec_mulVec, ih, add_mulVec, smul_mulVec, hEy, smul_zero, add_zero,
        mulVec_mulVec, ← pow_succ']
  obtain ⟨t, ht, hne⟩ :=
    isUnconditionallyIdentifiableOn_iff.mp h_uncond hA_mem hB_mem hAB x₀ hx₀_ne
  exact hne ((mem_unidentifiableClass_iff_Ioo hT).mp hB_class t ht)

/-- For every odd dimension $d \ge 3$, every nonempty open subset
$\Omega \subseteq M_{d \times d}(\mathbb{R})$, and every positive horizon $T > 0$, unconditional
identifiability fails on $\Omega$. -/
theorem not_isUnconditionallyIdentifiableOn_of_odd_of_isOpen
    {d : ℕ} (hd : Odd d) (hd3 : 3 ≤ d) {Ω : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) {T : ℝ} (hT : 0 < T) :
    ¬ IsUnconditionallyIdentifiableOn Ω T := by
  obtain ⟨A, hA⟩ := hΩ_ne
  obtain ⟨μ, hμ⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
    (by simpa [Matrix.charpoly_natDegree_eq_dim] using hd : Odd A.charpoly.natDegree)
  exact not_isUnconditionallyIdentifiableOn_of_isOpen_of_exists_real_eigenvalue
    (Nat.le_of_succ_le hd3) hΩ_open hA hμ hT

end RealEigenvalueObstruction

/-! ### 3. Block-triangular similarity diffeomorphism and full-measure unattainability -/

section FullMeasureObstruction

private abbrev LeftParam (m : ℕ) := (Fin m → ℝ) × (Fin m × Fin m → ℝ)
private abbrev RightParam (m : ℕ) := (Fin m → ℝ) × ℝ
private abbrev SimParam (m : ℕ) := LeftParam m × RightParam m

private def lowerShear {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases 1 (fun j₀ ↦ -w j₀) j)
      (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ if i₀ = j₀ then 1 else 0) j)
      i

private lemma lowerShear_zero (m : ℕ) : lowerShear (0 : Fin m → ℝ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
    simp [lowerShear, Matrix.one_apply, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _)]

private lemma lowerShear_mul {m : ℕ} (w₁ w₂ : Fin m → ℝ) :
    lowerShear w₁ * lowerShear w₂ = lowerShear (w₁ + w₂) := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
    simp [lowerShear, Matrix.mul_apply, Fin.sum_univ_castSucc, add_comm]

private lemma lowerShear_neg_mul_self {m : ℕ} (w : Fin m → ℝ) :
    lowerShear (-w) * lowerShear w = 1 := by
  rw [lowerShear_mul, neg_add_cancel, lowerShear_zero]

private def upperBlock {m : ℕ} (r : Fin m × Fin m → ℝ) (c : Fin m → ℝ) (μ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases μ (fun _ ↦ 0) j)
      (fun i₀ ↦ Fin.lastCases (c i₀) (fun j₀ ↦ r (i₀, j₀)) j)
      i

private lemma upperBlock_mulVec_snoc_zero {m : ℕ} (r : Fin m × Fin m → ℝ) (c : Fin m → ℝ)
    (μ : ℝ) (y : Fin m → ℝ) :
    upperBlock r c μ *ᵥ Fin.snoc y 0 = Fin.snoc ((Matrix.of fun i j ↦ r (i, j)) *ᵥ y) 0 := by
  ext k
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) k <;>
    simp [upperBlock, mulVec, dotProduct, Fin.sum_univ_castSucc]

private def simMatrix {m : ℕ} (z : SimParam m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  lowerShear z.1.1 * upperBlock z.1.2 z.2.1 z.2.2 * lowerShear (-z.1.1)

private lemma simMatrix_pow_mulVec_lowerShear_snoc {m : ℕ} (z : SimParam m) (y : Fin m → ℝ)
    (k : ℕ) :
    simMatrix z ^ k *ᵥ (lowerShear z.1.1 *ᵥ Fin.snoc y 0) =
      lowerShear z.1.1 *ᵥ Fin.snoc ((Matrix.of fun i j ↦ z.1.2 (i, j)) ^ k *ᵥ y) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    dsimp only [simMatrix]
    rw [mulVec_mulVec, mul_assoc, lowerShear_neg_mul_self, mul_one, ← mulVec_mulVec,
      upperBlock_mulVec_snoc_zero, mulVec_mulVec, ← pow_succ']

private lemma odeTrajectory_simMatrix_eq {m : ℕ} (p : LeftParam m) (q₁ q₂ : RightParam m)
    (y : Fin m → ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    odeTrajectory (simMatrix (p, q₁)) (lowerShear p.1 *ᵥ Fin.snoc y 0) t =
      odeTrajectory (simMatrix (p, q₂)) (lowerShear p.1 *ᵥ Fin.snoc y 0) t := by
  have hmem : simMatrix (p, q₂) ∈
      unidentifiableClass (simMatrix (p, q₁)) (lowerShear p.1 *ᵥ Fin.snoc y 0) T := by
    rw [mem_unidentifiableClass_iff_forall_pow hT]
    intro k
    rw [simMatrix_pow_mulVec_lowerShear_snoc, simMatrix_pow_mulVec_lowerShear_snoc]
  exact (mem_unidentifiableClass_iff_forall_real hT).mp hmem t

private def unsplitMat {m : ℕ} (z : SimParam m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases z.2.2 (fun j₀ ↦ z.1.1 j₀) j)
      (fun i₀ ↦ Fin.lastCases (z.2.1 i₀) (fun j₀ ↦ z.1.2 (i₀, j₀)) j)
      i

private lemma unsplitMat_injective {m : ℕ} : Function.Injective (@unsplitMat m) := by
  rintro ⟨⟨w₁, r₁⟩, ⟨c₁, μ₁⟩⟩ ⟨⟨w₂, r₂⟩, ⟨c₂, μ₂⟩⟩ h
  have hw : w₁ = w₂ := funext fun j ↦ by
    simpa [unsplitMat] using congrFun (congrFun h (Fin.last m)) j.castSucc
  have hr : r₁ = r₂ := funext fun ⟨i, j⟩ ↦ by
    simpa [unsplitMat] using congrFun (congrFun h i.castSucc) j.castSucc
  have hc : c₁ = c₂ := funext fun i ↦ by
    simpa [unsplitMat] using congrFun (congrFun h i.castSucc) (Fin.last m)
  have hμ : μ₁ = μ₂ := by
    simpa [unsplitMat] using congrFun (congrFun h (Fin.last m)) (Fin.last m)
  subst hw; subst hr; subst hc; subst hμ; rfl

private lemma continuous_unsplitMat {m : ℕ} : Continuous (@unsplitMat m) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
    simp only [unsplitMat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc] <;>
    fun_prop

private def simCoord {m : ℕ} (z : SimParam m) : SimParam m :=
  (((fun j ↦ (-∑ l : Fin m, z.1.1 l * z.1.2 (l, j)) +
        (z.2.2 - ∑ k : Fin m, z.1.1 k * z.2.1 k) * z.1.1 j),
    (fun p ↦ z.1.2 p + z.2.1 p.1 * z.1.1 p.2)),
   (z.2.1, z.2.2 - ∑ k : Fin m, z.1.1 k * z.2.1 k))

private lemma unsplitMat_simCoord {m : ℕ} (z : SimParam m) :
    unsplitMat (simCoord z) = simMatrix z := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
    simp [unsplitMat, simCoord, simMatrix, lowerShear, upperBlock, Matrix.mul_apply,
      Fin.sum_univ_castSucc, sub_eq_add_neg, add_comm]

private lemma contDiff_simCoord (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (@simCoord m) := by
  unfold simCoord; fun_prop

private def baseSimParam (m : ℕ) : SimParam m :=
  (((0 : Fin m → ℝ), (fun p : Fin m × Fin m ↦ if p.1 = p.2 then (p.1 : ℝ) + 2 else 0)),
   ((0 : Fin m → ℝ), (1 : ℝ)))

private noncomputable def simDerivEquiv (m : ℕ) : SimParam m ≃L[ℝ] SimParam m where
  toFun δ := (((fun j ↦ -((j : ℝ) + 1) * δ.1.1 j), δ.1.2), (δ.2.1, δ.2.2))
  map_add' δ₁ δ₂ := by ext j <;> simp [mul_add]
  map_smul' a δ := by ext j <;> simp [mul_left_comm]
  invFun δ := (((fun j ↦ (-((j : ℝ) + 1))⁻¹ * δ.1.1 j), δ.1.2), (δ.2.1, δ.2.2))
  left_inv := fun ⟨⟨δw, δr⟩, ⟨δc, δμ⟩⟩ ↦ by
    have hj (j : Fin m) : -((j : ℝ) + 1) ≠ 0 := by
      linarith [(by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    ext j; · dsimp; rw [← mul_assoc, inv_mul_cancel₀ (hj j), one_mul]
    all_goals rfl
  right_inv := fun ⟨⟨δw, δr⟩, ⟨δc, δμ⟩⟩ ↦ by
    have hj (j : Fin m) : -((j : ℝ) + 1) ≠ 0 := by
      linarith [(by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    ext j; · dsimp; rw [← mul_assoc, mul_inv_cancel₀ (hj j), one_mul]
    all_goals rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma hasStrictFDerivAt_simCoord_base (m : ℕ) :
    HasStrictFDerivAt (@simCoord m) (simDerivEquiv m : SimParam m →L[ℝ] SimParam m)
      (baseSimParam m) := by
  refine (contDiff_simCoord m).contDiffAt.hasStrictFDerivAt ?_ (by simp)
  let z₀ := baseSimParam m
  let projW : SimParam m →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let projR : SimParam m →L[ℝ] (Fin m × Fin m → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let projC : SimParam m →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let projMu : SimParam m →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hw : ∀ j : Fin m, HasFDerivAt (fun z : SimParam m ↦ z.1.1 j)
      ((ContinuousLinearMap.proj j).comp projW) z₀ :=
    fun j ↦ ((ContinuousLinearMap.proj j).comp projW).hasFDerivAt
  have hr : ∀ p : Fin m × Fin m, HasFDerivAt (fun z : SimParam m ↦ z.1.2 p)
      ((ContinuousLinearMap.proj p).comp projR) z₀ :=
    fun p ↦ ((ContinuousLinearMap.proj p).comp projR).hasFDerivAt
  have hc : ∀ i : Fin m, HasFDerivAt (fun z : SimParam m ↦ z.2.1 i)
      ((ContinuousLinearMap.proj i).comp projC) z₀ :=
    fun i ↦ ((ContinuousLinearMap.proj i).comp projC).hasFDerivAt
  have hmu : HasFDerivAt (fun z : SimParam m ↦ z.2.2) projMu z₀ := projMu.hasFDerivAt
  have hdot : HasFDerivAt (fun z : SimParam m ↦ ∑ k : Fin m, z.1.1 k * z.2.1 k)
      (0 : SimParam m →L[ℝ] ℝ) z₀ := by
    have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (hw k).mul (hc k)
    exact hsum.congr_fderiv <| ContinuousLinearMap.ext fun ⟨⟨δw, δr⟩, ⟨δc, δμ⟩⟩ ↦ by
      simp [z₀, baseSimParam, projW, projC]
  have hmu_sub : HasFDerivAt (fun z : SimParam m ↦ z.2.2 - ∑ k : Fin m, z.1.1 k * z.2.1 k)
      projMu z₀ :=
    (hmu.sub hdot).congr_fderiv (by simp)
  have hw_out : HasFDerivAt
      (fun z : SimParam m ↦ fun j : Fin m ↦
        (-∑ l : Fin m, z.1.1 l * z.1.2 (l, j)) +
          (z.2.2 - ∑ k : Fin m, z.1.1 k * z.2.1 k) * z.1.1 j)
      (ContinuousLinearMap.pi fun j : Fin m ↦
        (-((j : ℝ) + 1)) • ((ContinuousLinearMap.proj j).comp projW)) z₀ := by
    rw [hasFDerivAt_pi]
    intro j
    have h1 := (HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ (hw l).mul (hr (l, j))).neg
    have h2 := hmu_sub.mul (hw j)
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨⟨δw, δr⟩, ⟨δc, δμ⟩⟩ ↦ ?_)
    simp only [add_apply, neg_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      z₀, baseSimParam, projW, projR, projMu, Pi.zero_apply, smul_eq_mul, zero_mul, zero_add,
      add_zero, Finset.sum_const_zero, sub_zero, one_mul]
    rw [Finset.sum_eq_single j
      (fun l _ hlj ↦ by simp [hlj])
      (fun hj_not ↦ False.elim (hj_not (Finset.mem_univ j)))]
    simp only [↓reduceIte]
    ring
  have hr_out : HasFDerivAt
      (fun z : SimParam m ↦ fun p : Fin m × Fin m ↦ z.1.2 p + z.2.1 p.1 * z.1.1 p.2)
      projR z₀ := by
    have hpi : HasFDerivAt
        (fun z : SimParam m ↦ fun p : Fin m × Fin m ↦ z.1.2 p + z.2.1 p.1 * z.1.1 p.2)
        (ContinuousLinearMap.pi fun p : Fin m × Fin m ↦
          (ContinuousLinearMap.proj p).comp projR) z₀ := by
      rw [hasFDerivAt_pi]
      intro p
      exact ((hr p).add ((hc p.1).mul (hw p.2))).congr_fderiv <|
        ContinuousLinearMap.ext fun ⟨⟨δw, δr⟩, ⟨δc, δμ⟩⟩ ↦ by
          simp [z₀, baseSimParam, projW, projR, projC]
    exact hpi.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl)
  exact ((hw_out.prodMk hr_out).prodMk (projC.hasFDerivAt.prodMk hmu_sub)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨⟨δw, δr⟩, ⟨δc, δμ⟩⟩ ↦ rfl)

private def blockIndexEquiv (m : ℕ) :
    ((Fin m ⊕ (Fin m × Fin m)) ⊕ (Fin m ⊕ Unit)) ≃ (Σ _ : Fin (m + 1), Fin (m + 1)) where
  toFun
    | Sum.inl (Sum.inl j) => ⟨Fin.last m, j.castSucc⟩
    | Sum.inl (Sum.inr p) => ⟨p.1.castSucc, p.2.castSucc⟩
    | Sum.inr (Sum.inl i) => ⟨i.castSucc, Fin.last m⟩
    | Sum.inr (Sum.inr ()) => ⟨Fin.last m, Fin.last m⟩
  invFun s :=
    Fin.lastCases
      (Fin.lastCases (Sum.inr (Sum.inr ())) (fun j₀ ↦ Sum.inl (Sum.inl j₀)) s.2)
      (fun i₀ ↦ Fin.lastCases (Sum.inr (Sum.inl i₀)) (fun j₀ ↦ Sum.inl (Sum.inr (i₀, j₀))) s.2)
      s.1
  left_inv x := by
    rcases x with (j | ⟨i, j⟩) | (i | ⟨⟩) <;> simp
  right_inv := fun ⟨i, j⟩ ↦ by
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp

private lemma measurableEquiv_prodCongr_fst {α β γ δ : Type} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (ab : α ≃ᵐ β) (cd : γ ≃ᵐ δ) (p : α × γ) :
    ((ab.prodCongr cd) p).1 = ab p.1 := rfl

private lemma measurableEquiv_prodCongr_snd {α β γ δ : Type} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (ab : α ≃ᵐ β) (cd : γ ≃ᵐ δ) (p : α × γ) :
    ((ab.prodCongr cd) p).2 = cd p.2 := rfl

private lemma measurePreserving_unsplitMat (m : ℕ) :
    MeasurePreserving (@unsplitMat m) volume volume := by
  let eR : RightParam m ≃ᵐ ((Fin m ⊕ Unit) → ℝ) :=
    ((MeasurableEquiv.refl (Fin m → ℝ)).prodCongr (MeasurableEquiv.funUnique Unit ℝ).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ)).symm
  have hR : MeasurePreserving eR volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Unit ↦ ℝ)).comp
      ((MeasurePreserving.id volume).prod
        ((volume_preserving_funUnique Unit ℝ).symm (MeasurableEquiv.funUnique Unit ℝ)))
  let eL : LeftParam m ≃ᵐ ((Fin m ⊕ (Fin m × Fin m)) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ (Fin m × Fin m) ↦ ℝ)).symm
  have hL : MeasurePreserving eL volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ (Fin m × Fin m) ↦ ℝ)
  let eS : SimParam m ≃ᵐ (((Fin m ⊕ (Fin m × Fin m)) ⊕ (Fin m ⊕ Unit)) → ℝ) :=
    (eL.prodCongr eR).trans
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (Fin m ⊕ (Fin m × Fin m)) ⊕ (Fin m ⊕ Unit) ↦ ℝ)).symm
  have hS : MeasurePreserving eS volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : (Fin m ⊕ (Fin m × Fin m)) ⊕ (Fin m ⊕ Unit) ↦ ℝ)).comp (hL.prod hR)
  let eIdx : (((Fin m ⊕ (Fin m × Fin m)) ⊕ (Fin m ⊕ Unit)) → ℝ) ≃ᵐ
      ((Σ _ : Fin (m + 1), Fin (m + 1)) → ℝ) :=
    MeasurableEquiv.arrowCongr' (blockIndexEquiv m) (MeasurableEquiv.refl ℝ)
  have hIdx : MeasurePreserving eIdx volume volume :=
    volume_preserving_arrowCongr' (blockIndexEquiv m) (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)
  let eM : ((Σ _ : Fin (m + 1), Fin (m + 1)) → ℝ) ≃ᵐ Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (MeasurableEquiv.piCurry (fun _ : Fin (m + 1) ↦ fun _ : Fin (m + 1) ↦ ℝ)).trans
      (Matrix.ofMeasurableEquiv (Fin (m + 1)) (Fin (m + 1)) ℝ)
  have hM : MeasurePreserving eM volume volume := by
    have hc := TauCeti.measurePreserving_piCurry
      (fun _ : Fin (m + 1) ↦ fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))
    have ho := Matrix.volume_preserving_ofMeasurableEquiv (Fin (m + 1)) (Fin (m + 1)) ℝ
    simp only [MeasureTheory.volume_pi] at ho ⊢
    exact ho.comp hc
  refine ((hM.comp hIdx).comp hS).congr continuous_unsplitMat.measurable (ae_of_all _ fun z ↦ ?_)
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
    simp [eM, eIdx, eS, eL, eR, unsplitMat, blockIndexEquiv, Sigma.curry,
      measurableEquiv_prodCongr_fst, measurableEquiv_prodCongr_snd,
      MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]

/-- For every dimension $d \ge 2$, every subset $\Omega \subseteq M_{d \times d}(\mathbb{R})$
whose complement has Lebesgue measure zero, and every positive horizon $T > 0$, unconditional
identifiability fails on $\Omega$. -/
theorem not_isUnconditionallyIdentifiableOn_of_volume_compl_eq_zero
    {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΩ : MeasureTheory.volume Ωᶜ = 0) {T : ℝ} (hT : 0 < T) :
    ¬ IsUnconditionallyIdentifiableOn Ω T := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  intro h_uncond
  let Ψ : SimParam m → SimParam m := simCoord
  let z₀ : SimParam m := baseSimParam m
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := contDiff_simCoord m
  have hΨ_diff : Differentiable ℝ Ψ := hΨ_smooth.differentiable (by simp)
  have hΨ_strict : HasStrictFDerivAt Ψ (simDerivEquiv m : SimParam m →L[ℝ] SimParam m) z₀ :=
    hasStrictFDerivAt_simCoord_base m
  let e := hΨ_strict.toOpenPartialHomeomorph Ψ
  have hz₀_src : z₀ ∈ e.source := hΨ_strict.mem_toOpenPartialHomeomorph_source
  have hdet_z₀ : (fderiv ℝ Ψ z₀).det ≠ 0 := by
    rw [hΨ_strict.hasFDerivAt.fderiv]
    let L : SimParam m →L[ℝ] SimParam m := simDerivEquiv m
    let L_inv : SimParam m →L[ℝ] SimParam m := (simDerivEquiv m).symm
    have hcomp : L.comp L_inv = ContinuousLinearMap.id ℝ (SimParam m) :=
      ContinuousLinearMap.ext fun x ↦ (simDerivEquiv m).apply_symm_apply x
    have hmul : L.det * L_inv.det = 1 := by
      calc
        L.det * L_inv.det = (L.comp L_inv).det := (LinearMap.det_comp _ _).symm
        _ = 1 := by rw [hcomp]; exact LinearMap.det_id
    exact left_ne_zero_of_mul_eq_one hmul
  have hdet_cont : Continuous (fun z : SimParam m ↦ (fderiv ℝ Ψ z).det) :=
    ContinuousLinearMap.continuous_det.comp (hΨ_smooth.continuous_fderiv (by simp))
  let U : Set (SimParam m) := e.source ∩ {z : SimParam m | (fderiv ℝ Ψ z).det ≠ 0}
  have hU_open : IsOpen U := e.open_source.inter (isOpen_compl_singleton.preimage hdet_cont)
  have hz₀_U : z₀ ∈ U := ⟨hz₀_src, hdet_z₀⟩
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hp₀_V₁, hq₀_V₂, hV_sub⟩ :=
    isOpen_prod_iff.mp hU_open z₀.1 z₀.2 hz₀_U
  have hmp := measurePreserving_unsplitMat m
  have hW₀ : volume (unsplitMat ⁻¹' Ωᶜ : Set (SimParam m)) = 0 := by
    rw [hmp.measure_preimage (NullMeasurableSet.of_null hΩ)]; exact hΩ
  obtain ⟨W', hW_sub, hW'_meas, hW'_zero⟩ := exists_measurable_superset_of_null hW₀
  let N : Set (SimParam m) := (V₁ ×ˢ V₂) ∩ Ψ ⁻¹' W'
  have hN_meas : MeasurableSet N :=
    (hV₁_open.prod hV₂_open).measurableSet.inter (hW'_meas.preimage hΨ_diff.continuous.measurable)
  have hN_inj : Set.InjOn Ψ N := e.injOn.mono fun z hz ↦ (hV_sub hz.1).1
  have hΨ_img_zero : volume (Ψ '' N) = 0 :=
    measure_mono_null (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) hW'_zero
  have hhaar_L : Measure.IsAddHaarMeasure (volume : Measure (LeftParam m)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hhaar_R : Measure.IsAddHaarMeasure (volume : Measure (RightParam m)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hhaar_S : Measure.IsAddHaarMeasure (volume : Measure (SimParam m)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hlint : ∫⁻ z in N, ENNReal.ofReal |(fderiv ℝ Ψ z).det| ∂volume = 0 := by
    rw [lintegral_abs_det_fderiv_eq_addHaar_image volume hN_meas
      (fun z _ ↦ (hΨ_diff z).hasFDerivAt.hasFDerivWithinAt) hN_inj]; exact hΨ_img_zero
  have hN_zero : volume N = 0 := by
    have hae := (lintegral_eq_zero_iff
      (ENNReal.measurable_ofReal.comp (continuous_abs.comp hdet_cont).measurable)).mp hlint
    have hfalse : ∀ᵐ z ∂volume.restrict N, False := by
      filter_upwards [hae, ae_restrict_mem hN_meas] with z hz₀ hzN
      exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hV_sub hzN.1).2)).ne' hz₀
    rw [← Measure.restrict_apply_univ]; simpa using ae_iff.mp hfalse
  have hp_ae : ∀ᵐ p : LeftParam m ∂volume, volume (Prod.mk p ⁻¹' N) = 0 := by
    rwa [Measure.volume_eq_prod, Measure.measure_prod_null hN_meas] at hN_zero
  have hV₁_pos : volume V₁ ≠ 0 := hV₁_open.measure_ne_zero volume ⟨z₀.1, hp₀_V₁⟩
  have hex_p : ∃ p ∈ V₁, volume (Prod.mk p ⁻¹' N) = 0 := by
    by_contra! hall; exact hV₁_pos (measure_mono_null (fun p hp ↦ hall p hp) (ae_iff.mp hp_ae))
  obtain ⟨p, hp_V₁, hp_null⟩ := hex_p
  have hV₂_pos : volume V₂ ≠ 0 := hV₂_open.measure_ne_zero volume ⟨z₀.2, hq₀_V₂⟩
  let S : Set (RightParam m) := V₂ \ Prod.mk p ⁻¹' N
  have hS_pos : volume S ≠ 0 := fun hS0 ↦ hV₂_pos <|
    measure_mono_null (Set.subset_sdiff_union V₂ _) (measure_union_null hS0 hp_null)
  obtain ⟨q₁, hq₁⟩ : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hS_pos (by simp [hemp])
  have hsing_zero : volume ({q₁} : Set (RightParam m)) = 0 := by
    have hprod_sing : ({q₁} : Set (RightParam m)) = {q₁.1} ×ˢ {q₁.2} := by
      ext ⟨c, μ⟩; simp [Prod.ext_iff]
    rw [hprod_sing, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hS_diff_pos : volume (S \ {q₁}) ≠ 0 := fun h0 ↦ hS_pos <|
    measure_mono_null (Set.subset_sdiff_union S {q₁}) (measure_union_null h0 hsing_zero)
  obtain ⟨q₂, hq₂_mem, hq₂_ne⟩ : (S \ {q₁}).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hS_diff_pos (by simp [hemp])
  have hmem_Ω (q : RightParam m) (hq : q ∈ S) : simMatrix (p, q) ∈ Ω := by
    by_contra hnotΩ
    exact hq.2 ⟨⟨hp_V₁, hq.1⟩, hW_sub (by change unsplitMat _ ∈ Ωᶜ; rwa [unsplitMat_simCoord])⟩
  have hA_Ω : simMatrix (p, q₁) ∈ Ω := hmem_Ω q₁ hq₁
  have hB_Ω : simMatrix (p, q₂) ∈ Ω := hmem_Ω q₂ hq₂_mem
  have hAB_ne : simMatrix (p, q₁) ≠ simMatrix (p, q₂) := fun hEq ↦ by
    rw [← unsplitMat_simCoord, ← unsplitMat_simCoord] at hEq
    have hΨ_eq : Ψ (p, q₁) = Ψ (p, q₂) := unsplitMat_injective hEq
    have hpq_eq : (p, q₁) = (p, q₂) :=
      e.injOn (hV_sub ⟨hp_V₁, hq₁.1⟩).1 (hV_sub ⟨hp_V₁, hq₂_mem.1⟩).1 hΨ_eq
    exact hq₂_ne (Set.mem_singleton_iff.mpr (Prod.mk.inj hpq_eq).2.symm)
  let e₀ : Fin m := ⟨0, hm⟩
  let x₀ : Fin (m + 1) → ℝ := lowerShear p.1 *ᵥ Fin.snoc (Pi.single e₀ 1) 0
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 e₀.castSucc
    simp [x₀, lowerShear, mulVec, dotProduct, Fin.sum_univ_castSucc] at hval
  obtain ⟨t, _, hne⟩ :=
    isUnconditionallyIdentifiableOn_iff.mp h_uncond hA_Ω hB_Ω hAB_ne x₀ hx₀_ne
  exact hne (odeTrajectory_simMatrix_eq p q₁ q₂ (Pi.single e₀ 1) hT t)

/-- For every even dimension $d \ge 2$, every subset $\Omega \subseteq M_{d \times d}(\mathbb{R})$
whose complement has Lebesgue measure zero, and every positive horizon $T > 0$, unconditional
identifiability fails on $\Omega$. -/
theorem not_isUnconditionallyIdentifiableOn_of_even_of_volume_compl_eq_zero
    {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d) {Ω : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΩ : MeasureTheory.volume Ωᶜ = 0) {T : ℝ} (hT : 0 < T) :
    ¬ IsUnconditionallyIdentifiableOn Ω T := by
  rcases hd with ⟨k, rfl⟩
  exact not_isUnconditionallyIdentifiableOn_of_volume_compl_eq_zero hd2 hΩ hT

private lemma exists_mem_dense_eq_lowerShear_mulVec {m : ℕ} (hm : 1 ≤ m)
    {M₀ : Set (Fin (m + 1) → ℝ)} (hM₀_dense : Dense M₀) {W' : Set (Fin m → ℝ)}
    (hW'_open : IsOpen W') {w₁ : Fin m → ℝ} (hw₁_W' : w₁ ∈ W') :
    ∃ (x₀ : Fin (m + 1) → ℝ) (w₀ : Fin m → ℝ) (y₀ : Fin m → ℝ),
      x₀ ∈ M₀ ∧ w₀ ∈ W' ∧ lowerShear w₀ *ᵥ Fin.snoc y₀ 0 = x₀ := by
  let e₀ : Fin m := ⟨0, hm⟩
  let x₁ : Fin (m + 1) → ℝ := lowerShear w₁ *ᵥ Fin.snoc (Pi.single e₀ 1) 0
  have hx₁_e₀ : x₁ e₀.castSucc = 1 := by
    simp [x₁, lowerShear, mulVec, dotProduct, Fin.sum_univ_castSucc]
  have hx₁_last : x₁ (Fin.last m) = -w₁ e₀ := by
    simp [x₁, lowerShear, mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.single_apply]
  let wRecover : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun z ↦
    Function.update w₁ e₀
      ((-z (Fin.last m) - ∑ j ∈ Finset.univ.erase e₀, w₁ j * z j.castSucc) / z e₀.castSucc)
  have hwRecover_x₁ : wRecover x₁ = w₁ := by
    have hsum0 : ∑ j ∈ Finset.univ.erase e₀, w₁ j * x₁ j.castSucc = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hx₁_j : x₁ j.castSucc = 0 := by
          simp [x₁, lowerShear, mulVec, dotProduct, Fin.sum_univ_castSucc,
            Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hx₁_j, mul_zero]
    ext j
    rcases eq_or_ne j e₀ with rfl | hj
    · dsimp [wRecover]; rw [Function.update_self, hx₁_e₀, hx₁_last, hsum0]; ring
    · exact Function.update_of_ne hj _ _
  have hcont_at : ContinuousAt wRecover x₁ := by
    rw [continuousAt_pi]
    intro j
    rcases eq_or_ne j e₀ with rfl | hj
    · have hnum : Continuous (fun z : Fin (m + 1) → ℝ ↦
          -z (Fin.last m) - ∑ k ∈ Finset.univ.erase e₀, w₁ k * z k.castSucc) := by fun_prop
      exact (hnum.continuousAt.div (continuous_apply e₀.castSucc).continuousAt
        (by rw [hx₁_e₀]; exact one_ne_zero)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by dsimp [wRecover]; rw [Function.update_self])
    · exact (continuousAt_const : ContinuousAt (fun _ : Fin (m + 1) → ℝ ↦ w₁ j) x₁)
        |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by dsimp [wRecover]; rw [Function.update_of_ne hj])
  have hZ_open : IsOpen {z : Fin (m + 1) → ℝ | z e₀.castSucc ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_apply e₀.castSucc)
  have hnhds : {z : Fin (m + 1) → ℝ | z e₀.castSucc ≠ 0} ∩ wRecover ⁻¹' W' ∈ nhds x₁ :=
    Filter.inter_mem (hZ_open.mem_nhds (show x₁ e₀.castSucc ≠ 0 by rw [hx₁_e₀]; exact one_ne_zero))
      (hcont_at.preimage_mem_nhds (by rw [hwRecover_x₁]; exact hW'_open.mem_nhds hw₁_W'))
  obtain ⟨U_x, hU_x_sub, hU_x_open, hx₁_U⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨x₀, hx₀_U, hx₀_M₀⟩ := hM₀_dense.inter_open_nonempty U_x hU_x_open ⟨x₁, hx₁_U⟩
  obtain ⟨hx₀_ne0, hw₀_W'⟩ := hU_x_sub hx₀_U
  let y₀ : Fin m → ℝ := fun i ↦ x₀ i.castSucc
  refine ⟨x₀, wRecover x₀, y₀, hx₀_M₀, hw₀_W', ?_⟩
  ext k
  refine Fin.lastCases ?_
    (fun _ ↦ by simp [lowerShear, mulVec, dotProduct, Fin.sum_univ_castSucc, y₀]) k
  simp only [lowerShear, mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.of_apply,
    Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_last, Fin.snoc_castSucc, mul_zero,
    add_zero, neg_mul, Finset.sum_neg_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
  have hupd : wRecover x₀ e₀ * y₀ e₀ =
      -x₀ (Fin.last m) - ∑ j ∈ Finset.univ.erase e₀, w₁ j * y₀ j := by
    dsimp [wRecover, y₀]; rw [Function.update_self, div_mul_cancel₀ _ hx₀_ne0]
  have herase : ∑ j ∈ Finset.univ.erase e₀, wRecover x₀ j * y₀ j =
      ∑ j ∈ Finset.univ.erase e₀, w₁ j * y₀ j :=
    Finset.sum_congr rfl fun j hj ↦ by
      dsimp [wRecover]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hupd, herase]; ring

/-- For every dimension $d \ge 2$ and every positive horizon $T > 0$, the homogeneous linear ODE
system is not structurally identifiable. -/
theorem not_isStructurallyIdentifiable_of_two_le {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) :
    ¬ IsStructurallyIdentifiable d T := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [isStructurallyIdentifiable_iff]
  rintro ⟨Ω, hΩ_open, hΩ_dense, M₀, _, hM₀_dense, hident⟩
  let Ψ : SimParam m → SimParam m := simCoord
  have hΨ_strict : HasStrictFDerivAt Ψ (simDerivEquiv m : SimParam m →L[ℝ] SimParam m)
      (baseSimParam m) := hasStrictFDerivAt_simCoord_base m
  let e := hΨ_strict.toOpenPartialHomeomorph Ψ
  have he_tgt_ne : (unsplitMat '' e.target).Nonempty :=
    ⟨unsplitMat (Ψ (baseSimParam m)), Ψ (baseSimParam m),
      hΨ_strict.image_mem_toOpenPartialHomeomorph_target, rfl⟩
  have himg_open : IsOpen (unsplitMat '' e.target) := by
    let splitFun : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → SimParam m := fun M ↦
      (((fun j ↦ M (Fin.last m) j.castSucc), (fun p ↦ M p.1.castSucc p.2.castSucc)),
       ((fun i ↦ M i.castSucc (Fin.last m)), M (Fin.last m) (Fin.last m)))
    have hsplit_cont : Continuous splitFun := by fun_prop
    have heq : unsplitMat '' e.target = splitFun ⁻¹' e.target := by
      ext M
      refine ⟨?_, fun hM ↦ ⟨splitFun M, hM, ?_⟩⟩
      · rintro ⟨z, hz, rfl⟩
        have hleft : splitFun (unsplitMat z) = z := by
          rcases z with ⟨⟨w, r⟩, ⟨c, μ⟩⟩; ext j <;> simp [splitFun, unsplitMat]
        change splitFun (unsplitMat z) ∈ e.target
        rwa [hleft]
      · ext i j
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
          simp [splitFun, unsplitMat]
    rw [heq]
    exact e.open_target.preimage hsplit_cont
  obtain ⟨M₁, ⟨z_tgt, hz_tgt, rfl⟩, hM₁_Ω⟩ := hΩ_dense.inter_open_nonempty _ himg_open he_tgt_ne
  let z₁ : SimParam m := e.symm z_tgt
  have hΨ_z₁ : Ψ z₁ = z_tgt := e.right_inv hz_tgt
  have hsim_eq (z : SimParam m) : simMatrix z = unsplitMat (Ψ z) := (unsplitMat_simCoord z).symm
  have hz₁_Ω : simMatrix z₁ ∈ Ω := by rw [hsim_eq, hΨ_z₁]; exact hM₁_Ω
  have hsrc_Ω_open : IsOpen (e.source ∩ simMatrix ⁻¹' Ω) := by
    have hcont_sim : Continuous (@simMatrix m) := by
      rw [funext hsim_eq]; exact continuous_unsplitMat.comp (contDiff_simCoord m).continuous
    exact e.open_source.inter (hΩ_open.preimage hcont_sim)
  obtain ⟨V₁, Q', hV₁_open, hQ'_open, hp₁_V₁, hq₁_Q', hVQ_sub⟩ :=
    isOpen_prod_iff.mp hsrc_Ω_open z₁.1 z₁.2 ⟨e.map_target hz_tgt, hz₁_Ω⟩
  obtain ⟨W', R', hW'_open, _, hw₁_W', hr₁_R', hWR_sub⟩ :=
    isOpen_prod_iff.mp hV₁_open z₁.1.1 z₁.1.2 hp₁_V₁
  obtain ⟨δ, hδ_pos, hball_Q'⟩ := Metric.isOpen_iff.mp hQ'_open z₁.2 hq₁_Q'
  let q₁ : RightParam m := z₁.2
  let q₂ : RightParam m := (q₁.1, q₁.2 + δ / 2)
  have hq₂_Q' : q₂ ∈ Q' := hball_Q' <| by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (by dsimp [q₂, q₁]; simpa using hδ_pos) ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hq₁₂_ne : q₁ ≠ q₂ := fun hEq ↦ (half_pos hδ_pos).ne' <| by
    have := congrArg Prod.snd hEq; dsimp [q₂] at this; linarith
  obtain ⟨x₀, w₀, y₀, hx₀_M₀, hw₀_W', hx₀_eq⟩ :=
    exists_mem_dense_eq_lowerShear_mulVec hm hM₀_dense hW'_open hw₁_W'
  let p₀ : LeftParam m := (w₀, z₁.1.2)
  have hp₀_V₁' : p₀ ∈ V₁ := hWR_sub (Set.mk_mem_prod hw₀_W' hr₁_R')
  have hA_mem : simMatrix (p₀, q₁) ∈ Ω := (hVQ_sub (Set.mk_mem_prod hp₀_V₁' hq₁_Q')).2
  have hB_mem : simMatrix (p₀, q₂) ∈ Ω := (hVQ_sub (Set.mk_mem_prod hp₀_V₁' hq₂_Q')).2
  have hAB_ne : simMatrix (p₀, q₁) ≠ simMatrix (p₀, q₂) := fun hEq ↦ hq₁₂_ne <| by
    rw [hsim_eq, hsim_eq] at hEq
    have hpq := e.injOn (hVQ_sub (Set.mk_mem_prod hp₀_V₁' hq₁_Q')).1
      (hVQ_sub (Set.mk_mem_prod hp₀_V₁' hq₂_Q')).1 (unsplitMat_injective hEq)
    exact Prod.mk.inj hpq |>.2
  obtain ⟨δt, _, hnotEq⟩ := hident hA_mem hB_mem hAB_ne hx₀_M₀
  refine hnotEq fun t _ ↦ ?_
  rw [← hx₀_eq]
  exact odeTrajectory_simMatrix_eq p₀ q₁ q₂ y₀ hT t

/-- Over any positive horizon $T > 0$, a $d$-dimensional homogeneous linear ODE system is
structurally identifiable if and only if $d \le 1$. -/
theorem isStructurallyIdentifiable_iff_le_one {d : ℕ} {T : ℝ} (hT : 0 < T) :
    IsStructurallyIdentifiable d T ↔ d ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hd ↦ ?_⟩
  · by_contra! hd2
    exact not_isStructurallyIdentifiable_of_two_le hd2 hT h
  · interval_cases d
    · exact isStructurallyIdentifiable_zero T
    · exact isStructurallyIdentifiable_one hT

end FullMeasureObstruction

/-! ### 4. Open dense matrix sets of arbitrarily small Lebesgue and Ginibre measure -/

section SmallOpenDenseSet

private lemma gaussianReal_zero_one_le_volume (s : Set ℝ) :
    gaussianReal 0 1 s ≤ volume s := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hpdf_le : gaussianPDF 0 1 ≤ 1 := fun x ↦ by
    rw [gaussianPDF_def, Pi.one_apply]
    refine ENNReal.ofReal_le_one.mpr ?_
    rw [gaussianPDFReal_def]
    have hsqrt : 1 ≤ √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      refine Real.one_le_sqrt.mpr ?_
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      norm_num
      linarith
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hsq : 0 ≤ (x - 0) ^ 2 := sq_nonneg _
      norm_num
      linarith
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hsqrt)).trans hexp
  calc
    volume.withDensity (gaussianPDF 0 1) s ≤ volume.withDensity 1 s :=
      withDensity_mono (ae_of_all volume hpdf_le) s
    _ = volume s := by rw [withDensity_one]

private lemma dense_iUnion_frobeniusBall_rat {d : ℕ} {Q_fn : ℕ → Fin d × Fin d → ℚ}
    (hQ_surj : Function.Surjective Q_fn) {r : ℕ → ℝ} (hr_pos : ∀ n : ℕ, 0 < r n) :
    Dense (⋃ n : ℕ, {M : Matrix (Fin d) (Fin d) ℝ |
      ∑ i : Fin d, ∑ j : Fin d, (M i j - (Q_fn n (i, j) : ℝ)) ^ 2 < (r n) ^ 2}) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨M₀, hM₀⟩
  let f : (Fin d × Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x ↦ Matrix.of fun i j ↦ x (i, j)
  have hU_pre : IsOpen (f ⁻¹' U) :=
    hU.preimage (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))
  have hm₀ : (fun p : Fin d × Fin d ↦ M₀ p.1 p.2) ∈ f ⁻¹' U := by
    have hfM₀ : f (fun p : Fin d × Fin d ↦ M₀ p.1 p.2) = M₀ := by ext i j; rfl
    change f (fun p : Fin d × Fin d ↦ M₀ p.1 p.2) ∈ U; rwa [hfM₀]
  obtain ⟨I, V, hV_open, hV_sub⟩ := isOpen_pi_iff.mp hU_pre _ hm₀
  have hrat : ∀ p : Fin d × Fin d, ∃ q : ℚ, p ∈ I → (q : ℝ) ∈ V p := fun p ↦ by
    by_cases hp : p ∈ I
    · obtain ⟨_, hqV, q, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty (V p) (hV_open p hp).1
        ⟨M₀ p.1 p.2, (hV_open p hp).2⟩
      exact ⟨q, fun _ ↦ hqV⟩
    · exact ⟨0, fun h ↦ False.elim (hp h)⟩
  choose q hq using hrat
  obtain ⟨n₀, hn₀⟩ := hQ_surj q
  let M_rat : Matrix (Fin d) (Fin d) ℝ := f fun p ↦ (Q_fn n₀ p : ℝ)
  have hM_U : M_rat ∈ U :=
    hV_sub (show (fun p : Fin d × Fin d ↦ (Q_fn n₀ p : ℝ)) ∈ (I : Set _).pi V from
      fun p hp ↦ by rw [hn₀]; exact hq p hp)
  refine ⟨M_rat, hM_U, Set.mem_iUnion.mpr ⟨n₀, ?_⟩⟩
  change ∑ i : Fin d, ∑ j : Fin d, ((Q_fn n₀ (i, j) : ℝ) - (Q_fn n₀ (i, j) : ℝ)) ^ 2 < (r n₀) ^ 2
  simpa using sq_pos_of_pos (hr_pos n₀)

private lemma coordBox_volume_and_stdGaussianMatrix_le {d : ℕ} (c_mat : Matrix (Fin d) (Fin d) ℝ)
    (rad : ℝ) :
    let B : Set (Matrix (Fin d) (Fin d) ℝ) :=
      {M | ∀ i j : Fin d, M i j ∈ Metric.ball (c_mat i j) rad}
    volume B = (ENNReal.ofReal (2 * rad)) ^ (d * d) ∧
      (TauCeti.Probability.stdGaussianMatrix d d) B ≤ (ENNReal.ofReal (2 * rad)) ^ (d * d) := by
  intro B
  refine ⟨?_, ?_⟩
  · have hB_meas : MeasurableSet B := by
      have hB_eq : B = ⋂ i : Fin d, ⋂ j : Fin d,
          (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) ⁻¹' Metric.ball (c_mat i j) rad := by
        ext M; simp [B]
      rw [hB_eq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        Metric.isOpen_ball.measurableSet.preimage Matrix.measurable_apply
    have hpre : (Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ) ⁻¹' B =
        Set.univ.pi fun i : Fin d ↦ Set.univ.pi fun j : Fin d ↦ Metric.ball (c_mat i j) rad := by
      ext M; simp [B]
    rw [← (Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ).measure_preimage
      hB_meas.nullMeasurableSet, hpre, MeasureTheory.volume_pi, Measure.pi_pi]
    have hinner (i : Fin d) :
        (volume : Measure (Fin d → ℝ))
          (Set.univ.pi fun j : Fin d ↦ Metric.ball (c_mat i j) rad) =
        (ENNReal.ofReal (2 * rad)) ^ d := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi]; simp [Real.volume_ball]
    simp [hinner, ← pow_mul]
  · have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix d d
    have hmeas_box : MeasurableSet
        (Set.univ.pi fun p : Fin d × Fin d ↦ Metric.ball (c_mat p.1 p.2) rad) :=
      MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
    have hpre : B = (fun G : Matrix (Fin d) (Fin d) ℝ ↦ fun p : Fin d × Fin d ↦ G p.1 p.2) ⁻¹'
        (Set.univ.pi fun p : Fin d × Fin d ↦ Metric.ball (c_mat p.1 p.2) rad) := by
      ext G; simp [B, Prod.forall]
    rw [hpre, hmp.measure_preimage hmeas_box.nullMeasurableSet, Measure.pi_pi]
    calc
      (∏ p : Fin d × Fin d, gaussianReal 0 1 (Metric.ball (c_mat p.1 p.2) rad)) ≤
          ∏ _ : Fin d × Fin d, ENNReal.ofReal (2 * rad) :=
        Finset.prod_le_prod fun p _ ↦
          (gaussianReal_zero_one_le_volume _).trans_eq (Real.volume_ball _ _)
      _ = (ENNReal.ofReal (2 * rad)) ^ (d * d) := by simp

/-- For every positive dimension $d \ge 1$ and every $\varepsilon > 0$, there exists an open dense
subset $\Omega \subseteq M_{d \times d}(\mathbb{R})$ whose product Lebesgue measure and standard
real Gaussian (`TauCeti.Probability.stdGaussianMatrix d d`) measure are both strictly smaller than
$\varepsilon$. -/
theorem exists_isOpen_dense_volume_and_stdGaussianMatrix_lt (d : ℕ) [NeZero d] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Ω : Set (Matrix (Fin d) (Fin d) ℝ),
      IsOpen Ω ∧ Dense Ω ∧
        MeasureTheory.volume Ω < ENNReal.ofReal ε ∧
        (TauCeti.Probability.stdGaussianMatrix d d) Ω < ENNReal.ofReal ε := by
  obtain ⟨Q_fn, hQ_surj⟩ := exists_surjective_nat (Fin d × Fin d → ℚ)
  let c : ℝ := min (1 / 2) (ε / 4)
  have hc_pos : 0 < c := lt_min (by norm_num) (by linarith)
  let r : ℕ → ℝ := fun n ↦ c * (1 / 2 : ℝ) ^ (n + 1)
  have hr_pos (n : ℕ) : 0 < r n := mul_pos hc_pos (by positivity)
  let F : ℕ → Set (Matrix (Fin d) (Fin d) ℝ) := fun n ↦
    {M | ∑ i : Fin d, ∑ j : Fin d, (M i j - (Q_fn n (i, j) : ℝ)) ^ 2 < (r n) ^ 2}
  let B : ℕ → Set (Matrix (Fin d) (Fin d) ℝ) := fun n ↦
    {M | ∀ i j : Fin d, M i j ∈ Metric.ball (Q_fn n (i, j) : ℝ) (r n)}
  let Ω : Set (Matrix (Fin d) (Fin d) ℝ) := ⋃ n : ℕ, F n
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun n ↦ by
    refine isOpen_lt ?_ continuous_const; fun_prop
  have hFB (n : ℕ) : F n ⊆ B n := fun M hM i j ↦ by
    have hle_j : (M i j - (Q_fn n (i, j) : ℝ)) ^ 2 ≤
        ∑ j' : Fin d, (M i j' - (Q_fn n (i, j') : ℝ)) ^ 2 :=
      Finset.single_le_sum (f := fun j' : Fin d ↦ (M i j' - (Q_fn n (i, j') : ℝ)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hle_i : ∑ j' : Fin d, (M i j' - (Q_fn n (i, j') : ℝ)) ^ 2 ≤
        ∑ i' : Fin d, ∑ j' : Fin d, (M i' j' - (Q_fn n (i', j') : ℝ)) ^ 2 :=
      Finset.single_le_sum
        (f := fun i' : Fin d ↦ ∑ j' : Fin d, (M i' j' - (Q_fn n (i', j') : ℝ)) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' ((hle_j.trans hle_i).trans_lt hM) (hr_pos n).le)
  have hd_pos : 1 ≤ d * d := Nat.mul_pos (NeZero.pos d) (NeZero.pos d)
  have hpow_le (n : ℕ) : (ENNReal.ofReal (2 * r n)) ^ (d * d) ≤
      ENNReal.ofReal (ε / 2) * ((1 / 2 : ℝ≥0∞) ^ (n + 1)) := by
    have h2r_one : ENNReal.ofReal (2 * r n) ≤ 1 := by
      refine ENNReal.ofReal_le_one.mpr ?_
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hc_le : c ≤ 1 / 2 := min_le_left _ _
      nlinarith
    have hle : 2 * r n ≤ (ε / 2) * (1 / 2 : ℝ) ^ (n + 1) := by
      have hc_le : 2 * c ≤ ε / 2 := by linarith [min_le_right (1 / 2) (ε / 4)]
      dsimp [r]
      calc
        2 * (c * (1 / 2 : ℝ) ^ (n + 1)) = (2 * c) * (1 / 2 : ℝ) ^ (n + 1) := by ring
        _ ≤ (ε / 2) * (1 / 2 : ℝ) ^ (n + 1) := by gcongr
    have hhalf : ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat, one_div]
    refine (pow_le_of_le_one (zero_le (a := _)) h2r_one (by omega)).trans ?_
    calc
      ENNReal.ofReal (2 * r n) ≤ ENNReal.ofReal ((ε / 2) * (1 / 2 : ℝ) ^ (n + 1)) :=
        ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (ε / 2) * ((1 / 2 : ℝ≥0∞) ^ (n + 1)) := by
        rw [ENNReal.ofReal_mul (by linarith), hhalf]
  have hB_bounds (n : ℕ) :=
    coordBox_volume_and_stdGaussianMatrix_le (Matrix.of fun i j ↦ (Q_fn n (i, j) : ℝ)) (r n)
  have htsum_geom : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [ENNReal.sub_half ENNReal.one_ne_top, one_div, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have htsum_lt (μ : Measure (Matrix (Fin d) (Fin d) ℝ))
      (hμB : ∀ n : ℕ, μ (B n) ≤ ENNReal.ofReal (ε / 2) * ((1 / 2 : ℝ≥0∞) ^ (n + 1))) :
      μ Ω < ENNReal.ofReal ε :=
    calc
      μ Ω ≤ ∑' n : ℕ, μ (F n) := measure_iUnion_le F
      _ ≤ ∑' n : ℕ, μ (B n) := tsum_le_tsum fun n ↦ measure_mono (hFB n)
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (ε / 2) * ((1 / 2 : ℝ≥0∞) ^ (n + 1)) := tsum_le_tsum hμB
      _ = ENNReal.ofReal (ε / 2) := by rw [ENNReal.tsum_mul_left, htsum_geom, mul_one]
      _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε)
  exact ⟨Ω, hΩ_open, dense_iUnion_frobeniusBall_rat hQ_surj hr_pos,
    htsum_lt volume fun n ↦ (hB_bounds n).1.trans_le (hpow_le n),
    htsum_lt (TauCeti.Probability.stdGaussianMatrix d d)
      fun n ↦ (hB_bounds n).2.trans (hpow_le n)⟩

end SmallOpenDenseSet

end Papers.arxiv_2103_05660
