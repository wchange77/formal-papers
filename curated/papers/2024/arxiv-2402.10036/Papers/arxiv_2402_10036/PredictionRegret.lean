module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Aren Karapetyan,
   Yueshan Li, Efe C. Balta, John Lygeros, "Predictive Linear Online Tracking for Unknown
   Targets", arXiv:2402.10036 (v1), https://arxiv.org/abs/2402.10036. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10036.Algorithms

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# RLS Prediction Regret Guarantees (`arXiv:2402.10036v1`, Section 4 & Appendix D)

Recursive Least Squares (RLS) dynamic regret guarantees for one-step (Algorithm 3, Appendix D.1)
and $k$-step ahead (Algorithm 1, Section 4 & Appendix D.2–D.3) autoregressive prediction:
weighted Frobenius norm and metric projection API, Lemmas D.2–D.5, Theorem D.1
(`rls_oneStep_regret_le`), multi-learner decomposition, and Theorem 4.5
(`ar_prediction_regret_le_const`, `ar_prediction_regret_le`, `ar_prediction_regret_le_of_two_le_k`).

## Source correspondence

- `arXiv:2402.10036v1`, Section 4 (`sections/regret_analysis.tex`) and Appendix D
  (`sections/appendices/proofs.tex`): `\label{alg:Matrix_RLS}`,
  `\eqref{app_eq:one_learner_bound_k_steps_ahead}`, `\label{thm:ar_prediction_regret}`.

## Formalization Notes

See `README.md#formalization-notes` for `rlsBeta1Const` vs. `rlsBeta1`, `rlsBeta4` vs.
`rlsBeta4Repaired`, and the $\sqrt{n}$ rank factor in Lemma D.2 (`proofs.tex:226, 243`).
-/

public section
noncomputable section
namespace Papers.arxiv_2402_10036
open Matrix

/-! ### 1. Weighted Frobenius Norm & Metric Projection API -/

section WeightedFrobBasic
variable {α β : Type*} [Fintype α] [Fintype β]

private lemma posSemidefRpow_half_mul_self [DecidableEq β] {P : Matrix β β ℝ} (hP : P.PosSemidef) :
    posSemidefRpow (1 / 2 : ℝ) P * posSemidefRpow (1 / 2 : ℝ) P = P := by
  rw [posSemidefRpow_mul_posSemidefRpow hP, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    posSemidefRpow_one hP.isHermitian]

private lemma posSemidefRpow_half_mul_neg_half [DecidableEq β] {P : Matrix β β ℝ} (hP : P.PosDef) :
    posSemidefRpow (1 / 2 : ℝ) P * posSemidefRpow (-(1 / 2 : ℝ)) P = 1 := by
  rw [posSemidefRpow_mul_posSemidefRpow hP.posSemidef, add_neg_cancel,
    posSemidefRpow_zero_of_posDef hP]

private lemma posSemidefRpow_neg_half_mul_half [DecidableEq β] {P : Matrix β β ℝ} (hP : P.PosDef) :
    posSemidefRpow (-(1 / 2 : ℝ)) P * posSemidefRpow (1 / 2 : ℝ) P = 1 := by
  rw [posSemidefRpow_mul_posSemidefRpow hP.posSemidef, neg_add_cancel,
    posSemidefRpow_zero_of_posDef hP]

/-- Nonnegativity of $\|M\|_{F, P}^2 = \mathrm{tr}(M P M^\top)$ for positive semidefinite $P$. -/
theorem weightedFrobNormSq_nonneg {P : Matrix β β ℝ} (hP : P.PosSemidef) (M : Matrix α β ℝ) :
    0 ≤ weightedFrobNormSq P M := by
  rw [weightedFrobNormSq_def]
  exact (show (M * P * Mᵀ).PosSemidef by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hP.mul_mul_conjTranspose_same M).trace_nonneg

/-- Isometric representation $\|M\|_{F, P}^2 = \|M P^{1/2}\|_F^2$ for positive semidefinite $P$. -/
theorem weightedFrobNormSq_eq_frobNorm_sq [DecidableEq β] {P : Matrix β β ℝ} (hP : P.PosSemidef)
    (M : Matrix α β ℝ) :
    weightedFrobNormSq P M = frobNorm (M * posSemidefRpow (1 / 2 : ℝ) P) ^ 2 := by
  set Psqrt := posSemidefRpow (1 / 2 : ℝ) P
  rw [frobNorm_sq, transpose_mul, (isSymm_posSemidefRpow (1 / 2 : ℝ) P).eq,
    Matrix.mul_assoc M Psqrt, ← Matrix.mul_assoc Psqrt Psqrt, posSemidefRpow_half_mul_self hP,
    ← Matrix.mul_assoc, weightedFrobNormSq_def]

/-- Isometric representation $\|M\|_{F, P} = \|M P^{1/2}\|_F$ for positive semidefinite $P$. -/
theorem weightedFrobNorm_eq_frobNorm [DecidableEq β] {P : Matrix β β ℝ} (hP : P.PosSemidef)
    (M : Matrix α β ℝ) : weightedFrobNorm P M = frobNorm (M * posSemidefRpow (1 / 2 : ℝ) P) := by
  rw [weightedFrobNorm_def, ← weightedFrobNormSq_def, weightedFrobNormSq_eq_frobNorm_sq hP,
    Real.sqrt_sq (frobNorm_nonneg _)]

/-- Weighted Frobenius Cauchy–Schwarz inequality (`proofs.tex:240-241`). -/
theorem trace_mul_posDef_mul_transpose_le {P : Matrix β β ℝ} (hP : P.PosSemidef)
    (A B : Matrix α β ℝ) : |(A * P * Bᵀ).trace| ≤ weightedFrobNorm P A * weightedFrobNorm P B := by
  classical
  set Psqrt := posSemidefRpow (1 / 2 : ℝ) P
  let := frobeniusSeminormedAddCommGroup (m := α) (n := β) (α := ℝ)
  let := frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := α) (n := β)
  have heq : (A * P * Bᵀ).trace = @inner ℝ (Matrix α β ℝ) _ (A * Psqrt) (B * Psqrt) := by
    rw [frobenius_real_inner_eq_sum_mul, show A * P * Bᵀ = (A * Psqrt) * (B * Psqrt)ᵀ by
      rw [transpose_mul, (isSymm_posSemidefRpow (1 / 2 : ℝ) P).eq, Matrix.mul_assoc A Psqrt,
        ← Matrix.mul_assoc Psqrt Psqrt, posSemidefRpow_half_mul_self hP, ← Matrix.mul_assoc],
      Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [heq, weightedFrobNorm_eq_frobNorm hP A, weightedFrobNorm_eq_frobNorm hP B, frobNorm_def,
    frobNorm_def]
  exact abs_real_inner_le_norm (A * Psqrt) (B * Psqrt)
end WeightedFrobBasic

section WeightedFrobOpBounds
open scoped Matrix.Norms.L2Operator
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
private lemma abs_dotProduct_le (u : β → ℝ) (x : EuclideanSpace ℝ β) :
    |u ⬝ᵥ x.ofLp| ≤ euclidNorm u * ‖x‖ := by
  have hin : u ⬝ᵥ x.ofLp = @inner ℝ (EuclideanSpace ℝ β) _ (WithLp.toLp 2 u) x := by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  rw [hin, euclidNorm_def]; exact abs_real_inner_le_norm _ _

/-- Operator–Frobenius bound $\|A\|_{F, P}^2 \le \|P\| \|A\|_F^2$. -/
theorem weightedFrobNormSq_le_opNorm_mul_frobNorm_sq (P : Matrix β β ℝ) (A : Matrix α β ℝ) :
    weightedFrobNormSq P A ≤ ‖P‖ * frobNorm A ^ 2 := by
  have htr : weightedFrobNormSq P A = ∑ i : α, (A i) ⬝ᵥ (P *ᵥ A i) := by
    rw [weightedFrobNormSq_def, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hf : frobNorm A ^ 2 = ∑ i : α, euclidNorm (A i) ^ 2 := by
    rw [frobNorm_sq, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [euclidNorm_sq]; simp [Matrix.mul_apply, dotProduct]
  rw [htr, hf, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  let vE : EuclideanSpace ℝ β := WithLp.toLp 2 (A i)
  rw [← inner_toEuclideanCLM P vE vE, euclidNorm_def]
  exact (real_inner_le_norm vE _).trans ((mul_le_mul_of_nonneg_left
    ((toEuclideanCLM (𝕜 := ℝ) P).le_opNorm vE) (norm_nonneg vE)).trans_eq
    (by rw [l2_opNorm_toEuclideanCLM]; ring))

/-- Operator–Frobenius bound $\|A\|_{F, P} \le \sqrt{\|P\|} \|A\|_F$. -/
theorem weightedFrobNorm_le_sqrt_opNorm_mul_frobNorm (P : Matrix β β ℝ) (A : Matrix α β ℝ) :
    weightedFrobNorm P A ≤ Real.sqrt ‖P‖ * frobNorm A := by
  rw [weightedFrobNorm_def, ← weightedFrobNormSq_def, ← Real.sqrt_sq (frobNorm_nonneg A),
    ← Real.sqrt_mul (norm_nonneg P)]
  exact Real.sqrt_le_sqrt (weightedFrobNormSq_le_opNorm_mul_frobNorm_sq P A)

private abbrev opNormFn (A : Matrix α β ℝ) : ℝ := ‖A‖

private lemma abs_opNormFn_sub_le_frobNorm (A B : Matrix α β ℝ) :
    |opNormFn A - opNormFn B| ≤ frobNorm (A - B) := by
  refine (abs_norm_sub_norm_le A B).trans ?_; set C := A - B; rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg C) fun x ↦ ?_
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (frobNorm_nonneg C) (norm_nonneg x)) ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, frobNorm_sq, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiag : (C * Cᵀ).diag i = euclidNorm (C i) ^ 2 := by
    rw [euclidNorm_sq]; simp [Matrix.mul_apply, dotProduct]
  have hsq : |C i ⬝ᵥ x.ofLp| ^ 2 ≤ (C * Cᵀ).diag i * ‖x‖ ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le (C i) x) 2).trans_eq
      (by rw [mul_pow, hdiag])
  have hx : (((toEuclideanLin (𝕜 := ℝ) (m := α) (n := β)).trans
      LinearMap.toContinuousLinearMap C) x).ofLp i = C i ⬝ᵥ x.ofLp := rfl
  simpa only [hx, Real.norm_eq_abs] using hsq

omit [DecidableEq β] in
private lemma exists_frobNorm_mul_le (Q : Matrix β β ℝ) :
    ∃ K > 0, ∀ C : Matrix α β ℝ, frobNorm (C * Q) ≤ K * frobNorm C := by
  classical
  refine ⟨Real.sqrt ‖Q * Qᵀ‖ + 1, by positivity, fun C ↦ ?_⟩
  have hsq : frobNorm (C * Q) ^ 2 = weightedFrobNormSq (Q * Qᵀ) C := by
    rw [frobNorm_sq, weightedFrobNormSq_def, transpose_mul, ← Matrix.mul_assoc (C * Q),
      Matrix.mul_assoc C Q]
  rw [← Real.sqrt_sq (frobNorm_nonneg _), hsq, weightedFrobNormSq_def, ← weightedFrobNorm_def]
  exact (weightedFrobNorm_le_sqrt_opNorm_mul_frobNorm (Q * Qᵀ) C).trans
    (mul_le_mul_of_nonneg_right (by linarith) (frobNorm_nonneg C))

private lemma comb_mem_boundedOpBall {M : ℝ} {A B : Matrix α β ℝ} (hA : A ∈ boundedOpBall M)
    (hB : B ∈ boundedOpBall M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • A + b • B ∈ boundedOpBall M := by
  rw [mem_boundedOpBall_iff] at hA hB ⊢; refine (norm_add_le (a • A) (b • B)).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)).trans_eq
    (by rw [← add_mul, hab, one_mul])

private lemma zero_mem_boundedOpBall {M : ℝ} (hM : 0 ≤ M) :
    (0 : Matrix α β ℝ) ∈ boundedOpBall M := by rw [mem_boundedOpBall_iff, norm_zero]; exact hM

private lemma nonneg_of_mem_boundedOpBall {M : ℝ} {S : Matrix α β ℝ} (hS : S ∈ boundedOpBall M) :
    0 ≤ M := (norm_nonneg S).trans (mem_boundedOpBall_iff.mp hS)
end WeightedFrobOpBounds

section WeightedProjProps
open scoped Matrix.Norms.Frobenius InnerProductSpace
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

private lemma continuous_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {K : ℝ} (hK : 0 < K) (hf : ∀ x y, dist (f x) (f y) ≤ K * dist x y) :
    Continuous f :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / K, div_pos hε hK, fun y hy ↦
    (hf y x).trans_lt ((mul_lt_mul_of_pos_left hy hK).trans_eq (mul_div_cancel₀ ε hK.ne'))⟩

private lemma convex_of_frob_comb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Set H} (h : ∀ X ∈ Ω, ∀ Y ∈ Ω, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ Z ∈ Ω, ∀ V : H, ⟪Z, V⟫_ℝ = a * ⟪X, V⟫_ℝ + b * ⟪Y, V⟫_ℝ) : Convex ℝ Ω := by
  intro X hX Y hY a b ha hb hab; obtain ⟨Z, hZΩ, hZV⟩ := h X hX Y hY a b ha hb hab
  rwa [show a • X + b • Y = Z from ext_inner_right ℝ fun V ↦ by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      hZV V]]

private lemma image_boundedOpBall_props {P : Matrix β β ℝ} (hP : P.PosDef) {M : ℝ} (hM : 0 ≤ M) :
    let Psqrt := posSemidefRpow (1 / 2 : ℝ) P
    let Ω : Set (Matrix α β ℝ) := (fun S ↦ S * Psqrt) '' boundedOpBall M
    Ω.Nonempty ∧ IsClosed Ω ∧
      @Convex ℝ (Matrix α β ℝ) _ _ frobeniusNormedAddCommGroup.toAddCommMonoid
        frobeniusInnerProductSpace.toModule.toDistribMulAction.toDistribSMul.toSMul Ω := by
  intro Psqrt Ω; let Pinv := posSemidefRpow (-(1 / 2 : ℝ)) P
  have hconv := convex_of_frob_comb (Ω := Ω) (by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ a b ha hb hab
    refine ⟨(a • A + b • B) * Psqrt, ⟨a • A + b • B, comb_mem_boundedOpBall hA hB ha hb hab, rfl⟩,
      fun V ↦ ?_⟩
    simp only [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.add_mul, Matrix.smul_mul,
      conjTranspose_add, conjTranspose_smul, trace_add, trace_smul, smul_eq_mul, star_trivial])
  have hball_closed : IsClosed (boundedOpBall (α := α) (β := β) M) := by
    rw [show boundedOpBall M = {S | opNormFn S ≤ M} by ext S; exact mem_boundedOpBall_iff]
    refine isClosed_le (continuous_of_dist_le one_pos fun A B ↦ ?_) continuous_const
    rw [Real.dist_eq, one_mul, dist_eq_norm, ← frobNorm_def]
    exact abs_opNormFn_sub_le_frobNorm A B
  obtain ⟨K, hK, hmul_le⟩ := exists_frobNorm_mul_le (α := α) Pinv
  have hmul_cont : Continuous (fun X : Matrix α β ℝ ↦ X * Pinv) :=
    continuous_of_dist_le hK fun A B ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← Matrix.sub_mul, ← frobNorm_def, ← frobNorm_def]
      exact hmul_le (A - B)
  have hpre : Ω = (fun X : Matrix α β ℝ ↦ X * Pinv) ⁻¹' boundedOpBall M := by
    ext X; simp only [Ω, Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨S, hS, hSX⟩ ↦ ?_, fun hX ↦ ⟨X * Pinv, hX, ?_⟩⟩
    · rwa [← hSX, Matrix.mul_assoc, posSemidefRpow_half_mul_neg_half hP, Matrix.mul_one]
    · rw [Matrix.mul_assoc, posSemidefRpow_neg_half_mul_half hP, Matrix.mul_one]
  exact ⟨⟨0 * Psqrt, 0, zero_mem_boundedOpBall hM, rfl⟩, hpre ▸ hball_closed.preimage hmul_cont,
    hconv⟩

/-- For positive definite $P$ and $0 \le M$, $\Pi_{\mathcal{S}}^P(Y) \in \mathcal{S}$. -/
theorem weightedFrobProj_mem {P : Matrix β β ℝ} (hP : P.PosDef) {M : ℝ} (hM : 0 ≤ M)
    (Y : Matrix α β ℝ) : weightedFrobProj P (boundedOpBall M) Y ∈ boundedOpBall M := by
  obtain ⟨hne, hclosed, hconv⟩ := image_boundedOpBall_props (α := α) hP hM
  rcases Optimization.metricProj_mem hne hclosed hconv (Y * posSemidefRpow (1 / 2 : ℝ) P) with
    ⟨S, hS, hSp⟩
  rwa [weightedFrobProj_def, ← hSp, Matrix.mul_assoc, posSemidefRpow_half_mul_neg_half hP,
    Matrix.mul_one]

/-- Optimality of `weightedFrobProj` (`\eqref{alg:Matrix_RLS}`, `proofs.tex:184`). -/
theorem weightedFrobNorm_weightedFrobProj_sub_le {P : Matrix β β ℝ} (hP : P.PosDef) {M : ℝ}
    {S : Matrix α β ℝ} (hS : S ∈ boundedOpBall M) (Y : Matrix α β ℝ) :
    weightedFrobNorm P (weightedFrobProj P (boundedOpBall M) Y - Y) ≤
      weightedFrobNorm P (S - Y) := by
  obtain ⟨hne, hclosed, hconv⟩ :=
    image_boundedOpBall_props (α := α) hP (nonneg_of_mem_boundedOpBall hS)
  set Psqrt := posSemidefRpow (1 / 2 : ℝ) P
  set Z := Optimization.metricProj ((fun X ↦ X * Psqrt) '' boundedOpBall M) (Y * Psqrt)
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv (Y * Psqrt) ⟨S, hS, rfl⟩
  rw [weightedFrobNorm_eq_frobNorm hP.posSemidef, weightedFrobNorm_eq_frobNorm hP.posSemidef,
    Matrix.sub_mul, weightedFrobProj_def, Matrix.mul_assoc _ _ Psqrt,
    posSemidefRpow_neg_half_mul_half hP, Matrix.mul_one, Matrix.sub_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (frobNorm_nonneg _) ?_
  rw [frobNorm_def, frobNorm_def, norm_sub_rev Z (Y * Psqrt),
    show S * Psqrt - Y * Psqrt = (S * Psqrt - Z) - (Y * Psqrt - Z) by abel]
  have hexp := norm_sub_sq_real (S * Psqrt - Z) (Y * Psqrt - Z)
  rw [real_inner_comm] at hexp; nlinarith [sq_nonneg ‖S * Psqrt - Z‖, hvi, hexp]

/-- Non-expansiveness of `weightedFrobProj` (`proofs.tex:231-232`). -/
theorem weightedFrobNormSq_weightedFrobProj_sub_le_of_mem {P : Matrix β β ℝ} (hP : P.PosDef)
    {M : ℝ} {S : Matrix α β ℝ} (hS : S ∈ boundedOpBall M) (Y : Matrix α β ℝ) :
    weightedFrobNormSq P (weightedFrobProj P (boundedOpBall M) Y - S) ≤
      weightedFrobNormSq P (Y - S) := by
  set Psqrt := posSemidefRpow (1 / 2 : ℝ) P
  set Ω : Set (Matrix α β ℝ) := (fun X ↦ X * Psqrt) '' boundedOpBall M
  have hmem : S * Psqrt ∈ Ω := ⟨S, hS, rfl⟩
  rw [weightedFrobNormSq_eq_frobNorm_sq hP.posSemidef,
    weightedFrobNormSq_eq_frobNorm_sq hP.posSemidef, Matrix.sub_mul, weightedFrobProj_def,
    Matrix.mul_assoc _ _ Psqrt, posSemidefRpow_neg_half_mul_half hP, Matrix.mul_one, Matrix.sub_mul]
  have hlip := (Optimization.lipschitzWith_one_metricProj Ω).dist_le_mul (Y * Psqrt) (S * Psqrt)
  rw [Optimization.metricProj_eq_self hmem, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← frobNorm_def, ← frobNorm_def] at hlip
  exact pow_le_pow_left₀ (frobNorm_nonneg _) hlip 2
end WeightedProjProps

/-! ### 2. Abstract Sequence RLS Engine & Core Algebraic Identities -/

section SeqCov
open scoped Matrix.Norms.L2Operator

private lemma det_step_bound {β : Type*} [Fintype β] [DecidableEq β] {γ : ℝ} (hγ0 : 0 < γ)
    {P₀ : Matrix β β ℝ} (hP₀ : P₀.PosDef) (z : β → ℝ) :
    let P₁ := γ • P₀ + vecMulVec z z
    quadForm P₁⁻¹ z ≤
      Real.log P₁.det - Real.log P₀.det + (Fintype.card β : ℝ) * Real.log (1 / γ) := by
  intro P₁; set d := Fintype.card β
  have hP₁ : P₁.PosDef := (hP₀.smul hγ0).add_posSemidef
    (by simpa using posSemidef_vecMulVec_self_star z)
  have hdet₀ := hP₀.det_pos; have hdet₁ := hP₁.det_pos
  have hfac : P₁ * (1 + replicateCol Unit (-(P₁⁻¹ *ᵥ z)) * replicateRow Unit z) = γ • P₀ := by
    have hv : P₁ *ᵥ (-(P₁⁻¹ *ᵥ z)) = -z := by
      rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv P₁ (isUnit_iff_ne_zero.mpr hdet₁.ne'),
        one_mulVec]
    have hc : P₁ * replicateCol Unit (-(P₁⁻¹ *ᵥ z)) = replicateCol Unit (-z) := by
      ext i _; simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun hv i
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hc,
      show replicateCol Unit (-z) * replicateRow Unit z = -vecMulVec z z by
        ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]]
    dsimp only [P₁]; abel
  have hdet_fac := congrArg Matrix.det hfac
  rw [det_mul, det_one_add_replicateCol_mul_replicateRow, dotProduct_neg, ← quadForm_def,
    ← sub_eq_add_neg, det_smul] at hdet_fac
  have hrat : 1 - quadForm P₁⁻¹ z = γ ^ d * P₀.det / P₁.det :=
    (eq_div_iff hdet₁.ne').mpr (by dsimp [d]; linarith)
  have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos (pow_pos hγ0 d) hdet₀) hdet₁)
  rw [Real.log_div (mul_pos (pow_pos hγ0 d) hdet₀).ne' hdet₁.ne',
    Real.log_mul (pow_pos hγ0 d).ne' hdet₀.ne', Real.log_pow, ← hrat] at hlog
  rw [one_div, Real.log_inv]; linarith

private def rlsSeqCovAux {β : Type*} [DecidableEq β] (γ ε : ℝ) (z_seq : ℕ → β → ℝ) :
    ℕ → Matrix β β ℝ
  | 0 => ε • 1
  | t + 1 => γ • rlsSeqCovAux γ ε z_seq t + vecMulVec (z_seq t) (z_seq t)

private def rlsSeqCov {β : Type*} [DecidableEq β] (γ ε : ℝ) (z_seq : ℕ → β → ℝ) (t : ℕ) :
    Matrix β β ℝ := rlsSeqCovAux γ ε z_seq (t + 1)

private lemma rlsSeqCovAux_posDef {β : Type*} [Finite β] [DecidableEq β] {γ ε : ℝ} (hγ : 0 < γ)
    (hε : 0 < ε) (z_seq : ℕ → β → ℝ) : ∀ m : ℕ, (rlsSeqCovAux γ ε z_seq m).PosDef
  | 0 => PosDef.one.smul hε
  | m + 1 =>
    let := Fintype.ofFinite β
    ((rlsSeqCovAux_posDef hγ hε z_seq m).smul hγ).add_posSemidef
      (by simpa using posSemidef_vecMulVec_self_star (z_seq m))

private lemma rlsSeqCov_posDef {β : Type*} [Finite β] [DecidableEq β] {γ ε : ℝ} (hγ : 0 < γ)
    (hε : 0 < ε) (z_seq : ℕ → β → ℝ) (t : ℕ) : (rlsSeqCov γ ε z_seq t).PosDef :=
  rlsSeqCovAux_posDef hγ hε z_seq (t + 1)

/-- Rank-one self-outer-product operator norm bound $\|z z^\top\| \le \|z\|^2$. -/
theorem opNorm_vecMulVec_self_le {β : Type*} [Fintype β] [DecidableEq β] (z : β → ℝ) :
    ‖vecMulVec z z‖ ≤ euclidNorm z ^ 2 := by
  rw [l2_opNorm_def]
  set L := (toEuclideanLin (𝕜 := ℝ) (m := β) (n := β)).trans LinearMap.toContinuousLinearMap
    (vecMulVec z z)
  refine L.opNorm_le_bound (sq_nonneg _) fun x ↦ ?_
  have hLx : L x = (z ⬝ᵥ x.ofLp) • WithLp.toLp 2 z := by
    ext i; simp only [L, toEuclideanLin, toLpLin_apply, LinearEquiv.trans_apply,
      LinearMap.coe_toContinuousLinearMap', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp, mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLx, norm_smul, Real.norm_eq_abs, ← euclidNorm_def]
  exact (mul_le_mul_of_nonneg_right (abs_dotProduct_le z x) (euclidNorm_nonneg z)).trans_eq
    (by ring)

private lemma rlsSeqCovAux_opNorm_le {β : Type*} [Fintype β] [DecidableEq β] {γ ε D_z : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) {z_seq : ℕ → β → ℝ} {N : ℕ}
    (hz : ∀ s ≤ N, euclidNorm (z_seq s) ≤ D_z) :
    ∀ m ≤ N + 1, ‖rlsSeqCovAux γ ε z_seq m‖ ≤ ε + D_z ^ 2 / (1 - γ)
  | 0, _ => by
    have h1 : ‖ε • (1 : Matrix β β ℝ)‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_right hε.le l2_opNorm_one_le
    exact h1.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg D_z) (sub_pos.mpr hγ1).le))
  | m + 1, hm => by
    have ih := rlsSeqCovAux_opNorm_le hγ0 hγ1 hε hz m (Nat.le_of_succ_le hm)
    have hzm := (opNorm_vecMulVec_self_le _).trans
      (pow_le_pow_left₀ (euclidNorm_nonneg _) (hz m (Nat.succ_le_succ_iff.mp hm)) 2)
    have h1 : ‖γ • rlsSeqCovAux γ ε z_seq m‖ ≤ γ * (ε + D_z ^ 2 / (1 - γ)) := by
      rw [norm_smul, Real.norm_of_nonneg hγ0.le]; exact mul_le_mul_of_nonneg_left ih hγ0.le
    have hid : γ * (ε + D_z ^ 2 / (1 - γ)) + D_z ^ 2 = γ * ε + D_z ^ 2 / (1 - γ) := by
      have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'; field_simp [h1γ]; ring
    exact (norm_add_le _ _).trans
      (by linarith [add_le_add h1 hzm, hid, mul_le_of_le_one_left hε.le hγ1.le])

private lemma rlsSeqCov_elliptical_potential {β : Type*} [Fintype β] [DecidableEq β] {γ ε D_z : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) {z_seq : ℕ → β → ℝ} {N : ℕ}
    (hz : ∀ s ≤ N, euclidNorm (z_seq s) ≤ D_z) :
    ∑ t ∈ Finset.range (N + 1), quadForm (rlsSeqCov γ ε z_seq t)⁻¹ (z_seq t) ≤
      (Fintype.card β : ℝ) * Real.log ((ε + D_z ^ 2) / (ε * (1 - γ))) +
        (Fintype.card β : ℝ) * ((N : ℝ) + 1) * Real.log (1 / γ) := by
  set PAux := rlsSeqCovAux γ ε z_seq; set d := Fintype.card β
  have hsum : ∑ t ∈ Finset.range (N + 1), quadForm (rlsSeqCov γ ε z_seq t)⁻¹ (z_seq t) ≤
      Real.log (PAux (N + 1)).det - Real.log (PAux 0).det +
        (d : ℝ) * ((N : ℝ) + 1) * Real.log (1 / γ) :=
    (Finset.sum_le_sum fun t _ ↦ det_step_bound hγ0 (rlsSeqCovAux_posDef hγ0 hε z_seq t)
      (z_seq t)).trans_eq (by
      rw [Finset.sum_add_distrib]
      have htel : ∑ x ∈ Finset.range (N + 1),
          (Real.log (γ • rlsSeqCovAux γ ε z_seq x + vecMulVec (z_seq x) (z_seq x)).det -
            Real.log (rlsSeqCovAux γ ε z_seq x).det) =
          Real.log (PAux (N + 1)).det - Real.log (PAux 0).det :=
        Finset.sum_range_sub (fun m ↦ Real.log (PAux m).det) (N + 1)
      rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hB_pos : 0 < (ε + D_z ^ 2) / (1 - γ) := div_pos (by nlinarith [sq_nonneg D_z]) h1γ
  have hPN : (PAux (N + 1)).PosDef := rlsSeqCovAux_posDef hγ0 hε z_seq (N + 1)
  have hop_le : ‖PAux (N + 1)‖ ≤ (ε + D_z ^ 2) / (1 - γ) :=
    (rlsSeqCovAux_opNorm_le hγ0 hγ1 hε hz (N + 1) le_rfl).trans
      (by rw [add_div' _ _ _ h1γ.ne']; exact div_le_div_of_nonneg_right (by nlinarith) h1γ.le)
  have hdet_le : (PAux (N + 1)).det ≤ ((ε + D_z ^ 2) / (1 - γ)) ^ d := by
    rw [show (PAux (N + 1)).det = ∏ i : β, hPN.isHermitian.eigenvalues i by
      simpa using hPN.isHermitian.det_eq_prod_eigenvalues]
    refine (Finset.prod_le_prod₀ (fun i _ ↦ (hPN.eigenvalues_pos i).le) fun i _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ])
    set e := hPN.isHermitian.eigenvectorBasis i
    have hPe : (EuclideanSpace.equiv β ℝ).symm (PAux (N + 1) *ᵥ e.ofLp) =
        (hPN.isHermitian.eigenvalues i) • e := by
      ext j; simpa using congrFun (hPN.isHermitian.mulVec_eigenvectorBasis i) j
    have hm := (PAux (N + 1)).l2_opNorm_mulVec e
    rw [hPe, norm_smul, hPN.isHermitian.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one,
      Real.norm_of_nonneg (hPN.eigenvalues_pos i).le] at hm
    exact hm.trans hop_le
  have hlog_PN := (Real.log_le_log hPN.det_pos hdet_le).trans_eq (Real.log_pow _ d)
  have hlog_P0 : Real.log (PAux 0).det = (d : ℝ) * Real.log ε := by
    change Real.log (ε • (1 : Matrix β β ℝ)).det = _; rw [det_smul, det_one, mul_one, Real.log_pow]
  have hlog_diff : Real.log ((ε + D_z ^ 2) / (1 - γ)) - Real.log ε =
      Real.log ((ε + D_z ^ 2) / (ε * (1 - γ))) := by
    rw [← Real.log_div hB_pos.ne' hε.ne', div_div, mul_comm (1 - γ) ε]
  linarith [show (d : ℝ) * Real.log ((ε + D_z ^ 2) / (1 - γ)) - (d : ℝ) * Real.log ε =
    (d : ℝ) * Real.log ((ε + D_z ^ 2) / (ε * (1 - γ))) by rw [← mul_sub, hlog_diff]]
end SeqCov

section SeqMat
open scoped Matrix.Norms.L2Operator
variable {n β : Type*} [Fintype n] [Fintype β] [DecidableEq β]

private def rlsSeqEst (γ ε M : ℝ) (S_init : Matrix n β ℝ) (z_seq : ℕ → β → ℝ)
    (y_seq : ℕ → n → ℝ) : ℕ → Matrix n β ℝ
  | 0 => S_init
  | t + 1 =>
    let S_hat := rlsSeqEst γ ε M S_init z_seq y_seq t; let P := rlsSeqCov γ ε z_seq t
    weightedFrobProj P (boundedOpBall M)
      (S_hat + vecMulVec (y_seq t - S_hat *ᵥ z_seq t) (z_seq t) * P⁻¹)

private lemma rlsSeqEst_mem_boundedOpBall {γ ε M : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hM : 0 ≤ M)
    {S_init : Matrix n β ℝ} (hinit : S_init ∈ boundedOpBall M) (z_seq : ℕ → β → ℝ)
    (y_seq : ℕ → n → ℝ) : ∀ t : ℕ, rlsSeqEst γ ε M S_init z_seq y_seq t ∈ boundedOpBall M
  | 0 => hinit
  | t + 1 => weightedFrobProj_mem (rlsSeqCov_posDef hγ hε z_seq t) hM _

omit [DecidableEq β] in
private lemma trace_mul_vecMulVec_self_mul_transpose (Δ : Matrix n β ℝ) (z : β → ℝ) :
    (Δ * vecMulVec z z * Δᵀ).trace = euclidNorm (Δ *ᵥ z) ^ 2 := by
  rw [euclidNorm_sq, Matrix.trace, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq β] in
private lemma weightedFrobNormSq_step {γ : ℝ} (Q : Matrix β β ℝ) (Δ : Matrix n β ℝ) (z : β → ℝ) :
    weightedFrobNormSq (γ • Q + vecMulVec z z) Δ =
      γ * weightedFrobNormSq Q Δ + euclidNorm (Δ *ᵥ z) ^ 2 := by
  rw [weightedFrobNormSq_def, Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_vecMulVec_self_mul_transpose,
    weightedFrobNormSq_def]

private lemma rlsSeq_weightedFrob_telescope {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε)
    (z_seq : ℕ → β → ℝ) (S_hat S : ℕ → Matrix n β ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), (weightedFrobNormSq (rlsSeqCov γ ε z_seq t) (S_hat t - S t) -
        weightedFrobNormSq (rlsSeqCov γ ε z_seq t) (S_hat (t + 1) - S (t + 1))) ≤
      (∑ t ∈ Finset.range (N + 1), euclidNorm ((S_hat t - S t) *ᵥ z_seq t) ^ 2) +
        γ * ε * frobNorm (S_hat 0 - S 0) ^ 2 := by
  let g : ℕ → ℝ
    | 0 => γ * ε * frobNorm (S_hat 0 - S 0) ^ 2
    | t + 1 => weightedFrobNormSq (rlsSeqCov γ ε z_seq t) (S_hat (t + 1) - S (t + 1))
  have hstep : ∀ t : ℕ, weightedFrobNormSq (rlsSeqCov γ ε z_seq t) (S_hat t - S t) - g (t + 1) ≤
      euclidNorm ((S_hat t - S t) *ᵥ z_seq t) ^ 2 - (g (t + 1) - g t) := fun t ↦ by
    cases t with
    | zero =>
      have h0 := weightedFrobNormSq_step (γ := γ) (ε • (1 : Matrix β β ℝ)) (S_hat 0 - S 0) (z_seq 0)
      have h0r : weightedFrobNormSq (ε • (1 : Matrix β β ℝ)) (S_hat 0 - S 0) =
          ε * frobNorm (S_hat 0 - S 0) ^ 2 := by
        rw [weightedFrobNormSq_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul,
          smul_eq_mul, ← frobNorm_sq]
      dsimp only [rlsSeqCov, rlsSeqCovAux, g] at h0 ⊢; rw [h0, h0r]; linarith
    | succ m =>
      have hm := weightedFrobNormSq_step (γ := γ) (rlsSeqCov γ ε z_seq m)
        (S_hat (m + 1) - S (m + 1)) (z_seq (m + 1))
      have hnn := weightedFrobNormSq_nonneg (rlsSeqCov_posDef hγ0 hε z_seq m).posSemidef
        (S_hat (m + 1) - S (m + 1))
      dsimp only [rlsSeqCov, rlsSeqCovAux, g] at hm hnn ⊢
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hγ1) hnn]
  have hsum := (Finset.sum_le_sum (s := Finset.range (N + 1)) fun t _ ↦ hstep t).trans_eq
    (by rw [Finset.sum_sub_distrib, Finset.sum_range_sub g (N + 1)])
  have hlast := weightedFrobNormSq_nonneg (rlsSeqCov_posDef hγ0 hε z_seq N).posSemidef
    (S_hat (N + 1) - S (N + 1))
  dsimp only [g] at hsum ⊢; linarith

private lemma frobNorm_le_sqrt_card_row_mul_opNorm (C : Matrix n β ℝ) :
    frobNorm C ≤ Real.sqrt (Fintype.card n : ℝ) * ‖C‖ := by
  classical
  have htr : frobNorm C = frobNorm Cᵀ := (sq_eq_sq₀ (frobNorm_nonneg C) (frobNorm_nonneg Cᵀ)).mp
    (by rw [frobNorm_sq, frobNorm_sq, transpose_transpose, trace_mul_comm])
  have hop : ‖Cᵀ‖ = ‖C‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose C
  rw [htr, ← hop, frobNorm_def]; exact frobenius_norm_le_sqrt_card_mul_l2_opNorm Cᵀ

omit [DecidableEq β] in
private lemma weightedFrobNormSq_add {P : Matrix β β ℝ} (hPs : Pᵀ = P) (X Y : Matrix n β ℝ) :
    weightedFrobNormSq P (X + Y) =
      weightedFrobNormSq P X + weightedFrobNormSq P Y + 2 * (X * P * Yᵀ).trace := by
  have hsym : (Y * P * Xᵀ).trace = (X * P * Yᵀ).trace := by
    rw [← trace_transpose (Y * P * Xᵀ), transpose_mul, transpose_mul, transpose_transpose, hPs,
      Matrix.mul_assoc]
  simp only [weightedFrobNormSq_def, Matrix.add_mul, transpose_add, Matrix.mul_add, trace_add,
    hsym]; ring

private lemma rlsSeq_gradient_inner_product_le {γ ε M D_z : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε : 0 < ε) (hM : 0 ≤ M) {S_init : Matrix n β ℝ} (hinit : S_init ∈ boundedOpBall M)
    {z_seq : ℕ → β → ℝ} (y_seq : ℕ → n → ℝ) {N t : ℕ} (hz : ∀ s ≤ N, euclidNorm (z_seq s) ≤ D_z)
    (ht : t ≤ N) {S_t S_next : Matrix n β ℝ} (hSt : S_t ∈ boundedOpBall M)
    (hSnext : S_next ∈ boundedOpBall M) :
    let S_hat := rlsSeqEst γ ε M S_init z_seq y_seq; let P := rlsSeqCov γ ε z_seq t
    let z := z_seq t; let e := y_seq t - S_hat t *ᵥ z
    (-2) * (e ⬝ᵥ ((S_hat t - S_t) *ᵥ z)) ≤
      weightedFrobNormSq P (S_hat t - S_t) - weightedFrobNormSq P (S_hat (t + 1) - S_next) +
        euclidNorm e ^ 2 * quadForm P⁻¹ z +
        4 * Real.sqrt (Fintype.card n : ℝ) * M * (ε + D_z ^ 2 / (1 - γ)) *
          frobNorm (S_next - S_t) := by
  intro S_hat P z e
  have hP : P.PosDef := rlsSeqCov_posDef hγ0 hε z_seq t
  have hdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hP_symm : Pᵀ = P := hP.isHermitian.isSymm.eq
  have hPinv_symm : (P⁻¹)ᵀ = P⁻¹ := hP.posSemidef.inv.isHermitian.isSymm.eq
  have hproj : weightedFrobNormSq P (S_hat (t + 1) - S_t) ≤
      weightedFrobNormSq P ((S_hat t - S_t) + vecMulVec e z * P⁻¹) :=
    (weightedFrobNormSq_weightedFrobProj_sub_le_of_mem hP hSt _).trans_eq (by congr 1; abel)
  set A := S_hat t - S_t; set B := vecMulVec e z * P⁻¹
  have hBPBt : weightedFrobNormSq P B = euclidNorm e ^ 2 * quadForm P⁻¹ z := by
    rw [weightedFrobNormSq_def, show B * P = vecMulVec e z by
      dsimp only [B]; rw [Matrix.mul_assoc, nonsing_inv_mul P hdet, Matrix.mul_one]]
    dsimp only [B]; rw [transpose_mul, hPinv_symm, euclidNorm_sq, quadForm_def, Matrix.trace,
      dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
      dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hAPBt : (A * P * Bᵀ).trace = e ⬝ᵥ (A *ᵥ z) := by
    dsimp only [B]; rw [transpose_mul, hPinv_symm, Matrix.mul_assoc A P, ← Matrix.mul_assoc P P⁻¹,
      mul_nonsing_inv P hdet, Matrix.one_mul, Matrix.trace, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  set C := S_hat (t + 1) - S_next; set D := S_next - S_t
  have hcs := neg_le_of_abs_le (trace_mul_posDef_mul_transpose_le hP.posSemidef C D)
  have hD_nn := weightedFrobNormSq_nonneg hP.posSemidef D
  have hC_op : ‖C‖ ≤ 2 * M := (norm_sub_le _ _).trans ((add_le_add (mem_boundedOpBall_iff.mp
    (rlsSeqEst_mem_boundedOpBall hγ0 hε hM hinit z_seq y_seq (t + 1)))
    (mem_boundedOpBall_iff.mp hSnext)).trans_eq (by ring))
  have hC_frob : frobNorm C ≤ 2 * Real.sqrt (Fintype.card n : ℝ) * M :=
    (frobNorm_le_sqrt_card_row_mul_opNorm C).trans
      ((mul_le_mul_of_nonneg_left hC_op (Real.sqrt_nonneg _)).trans_eq (by ring))
  have h1 := (mul_le_mul (weightedFrobNorm_le_sqrt_opNorm_mul_frobNorm P C)
    (weightedFrobNorm_le_sqrt_opNorm_mul_frobNorm P D) (by rw [weightedFrobNorm_def]; positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg C))).trans_eq
    (by rw [show (Real.sqrt ‖P‖ * frobNorm C) * (Real.sqrt ‖P‖ * frobNorm D) =
      (Real.sqrt ‖P‖ * Real.sqrt ‖P‖) * frobNorm C * frobNorm D by ring,
      Real.mul_self_sqrt (norm_nonneg P)])
  have h3 := mul_le_mul (rlsSeqCovAux_opNorm_le hγ0 hγ1 hε hz (t + 1) (Nat.succ_le_succ ht))
    hC_frob (frobNorm_nonneg C) (add_nonneg hε.le (div_nonneg (sq_nonneg D_z) (sub_pos.mpr hγ1).le))
  have hprod_le : weightedFrobNorm P C * weightedFrobNorm P D ≤
      2 * Real.sqrt (Fintype.card n : ℝ) * M * (ε + D_z ^ 2 / (1 - γ)) * frobNorm D :=
    h1.trans ((mul_le_mul_of_nonneg_right h3 (frobNorm_nonneg D)).trans_eq (by ring))
  rw [show S_hat (t + 1) - S_t = C + D by dsimp only [C, D]; abel,
    weightedFrobNormSq_add hP_symm C D, weightedFrobNormSq_add hP_symm A B, hBPBt, hAPBt] at hproj
  linarith
end SeqMat

section SeqRegret
open scoped Matrix.Norms.L2Operator

private abbrev rlsSharpBound (d p : ℕ) (M ε D_r γ V m k_cnt : ℝ) : ℝ :=
  (rlsBeta1Const d p M ε D_r / (1 - γ)) * V +
    (1 / 2 : ℝ) * rlsBeta2 d p M D_r * m * Real.log (1 / γ) +
    (1 / 2 : ℝ) * k_cnt * rlsBeta3 d p M D_r * Real.log (1 / (1 - γ)) +
    k_cnt * (2 * γ * ε * (d : ℝ) * M ^ 2 +
      (1 / 2 : ℝ) * rlsBeta2 d p M D_r * Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε))

private lemma rlsSeq_regret_sharp {n : Type*} [Fintype n] [DecidableEq n] {γ ε M D_r : ℝ}
    {p N : ℕ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hM : 0 ≤ M)
    {S_init : Matrix n (Fin p × n) ℝ} (hinit : S_init ∈ boundedOpBall M)
    {z_seq : ℕ → Fin p × n → ℝ} {y_seq : ℕ → n → ℝ}
    (hz : ∀ s ≤ N, euclidNorm (z_seq s) ≤ Real.sqrt (p : ℝ) * D_r)
    (hy : ∀ s ≤ N, euclidNorm (y_seq s) ≤ D_r)
    {S : ℕ → Matrix n (Fin p × n) ℝ} (hS : ∀ s ≤ N, S s ∈ boundedOpBall M) :
    (1 / 2 : ℝ) * ∑ t ∈ Finset.range (N + 1),
        (euclidNorm (rlsSeqEst γ ε M S_init z_seq y_seq t *ᵥ z_seq t - y_seq t) ^ 2 -
          euclidNorm (S t *ᵥ z_seq t - y_seq t) ^ 2) ≤
      rlsSharpBound (Fintype.card n) p M ε D_r γ (dynamicsPathLength N S) ((N : ℝ) + 1) 1 := by
  set d := Fintype.card n; set S_hat := rlsSeqEst γ ε M S_init z_seq y_seq
  set P := rlsSeqCov γ ε z_seq
  set S' : ℕ → Matrix n (Fin p × n) ℝ := fun t ↦ if t ≤ N then S t else S N
  have hS'_eq : ∀ t ≤ N, S' t = S t := fun t ht ↦ by dsimp only [S']; split_ifs; rfl
  have hS'_mem : ∀ t : ℕ, S' t ∈ boundedOpBall M := fun t ↦ by
    dsimp only [S']; split_ifs with ht <;> [exact hS t ht; exact hS N le_rfl]
  have hcos : (1 / 2 : ℝ) * ∑ t ∈ Finset.range (N + 1),
        (euclidNorm (S_hat t *ᵥ z_seq t - y_seq t) ^ 2 -
          euclidNorm (S t *ᵥ z_seq t - y_seq t) ^ 2) =
      -(1 / 2 : ℝ) * (∑ t ∈ Finset.range (N + 1), euclidNorm ((S_hat t - S' t) *ᵥ z_seq t) ^ 2) +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range (N + 1),
          ((-2) * ((y_seq t - S_hat t *ᵥ z_seq t) ⬝ᵥ ((S_hat t - S' t) *ᵥ z_seq t))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hS'_eq t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)), sub_mulVec, euclidNorm_sq,
      euclidNorm_sq, euclidNorm_sq, ← mul_assoc]
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgrad_sum := (Finset.sum_le_sum (s := Finset.range (N + 1)) fun t ht ↦
    rlsSeq_gradient_inner_product_le hγ0 hγ1 hε hM hinit y_seq hz
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) (hS'_mem t) (hS'_mem (t + 1))).trans_eq
    (by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum])
  have hpath : ∑ t ∈ Finset.range (N + 1), frobNorm (S' (t + 1) - S' t) =
      dynamicsPathLength N S := by
    rw [Finset.sum_range_succ, show S' (N + 1) - S' N = 0 by dsimp only [S']; simp, frobNorm_zero,
      add_zero, dynamicsPathLength_def]
    exact Finset.sum_congr rfl fun t ht ↦ by
      have htN : t < N := Finset.mem_range.mp ht; rw [hS'_eq (t + 1) htN, hS'_eq t htN.le]
  have htele := rlsSeq_weightedFrob_telescope hγ0 hγ1.le hε z_seq S_hat S' N
  have hinit_frob : frobNorm (S_hat 0 - S' 0) ^ 2 ≤ 4 * (d : ℝ) * M ^ 2 := by
    have hop0 : ‖S_hat 0 - S' 0‖ ≤ 2 * M := (norm_sub_le _ _).trans ((add_le_add
      (mem_boundedOpBall_iff.mp hinit) (mem_boundedOpBall_iff.mp (hS'_mem 0))).trans_eq (by ring))
    exact (pow_le_pow_left₀ (frobNorm_nonneg _) ((frobNorm_le_sqrt_card_row_mul_opNorm _).trans
      (mul_le_mul_of_nonneg_left hop0 (Real.sqrt_nonneg _))) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; dsimp [d]; ring)
  have herr : ∀ t ≤ N, euclidNorm (y_seq t - S_hat t *ᵥ z_seq t) ^ 2 ≤
      (1 + Real.sqrt (p : ℝ) * M) ^ 2 * D_r ^ 2 := fun t ht ↦ by
    have hShat_t := mem_boundedOpBall_iff.mp
      (rlsSeqEst_mem_boundedOpBall hγ0 hε hM hinit z_seq y_seq t)
    have hm : euclidNorm (S_hat t *ᵥ z_seq t) ≤ ‖S_hat t‖ * euclidNorm (z_seq t) := by
      simpa [euclidNorm_def] using (S_hat t).l2_opNorm_mulVec (WithLp.toLp 2 (z_seq t))
    have hsub : euclidNorm (y_seq t - S_hat t *ᵥ z_seq t) ≤
        euclidNorm (y_seq t) + euclidNorm (S_hat t *ᵥ z_seq t) := by
      rw [euclidNorm_def, WithLp.toLp_sub, euclidNorm_def, euclidNorm_def]; exact norm_sub_le _ _
    have htri : euclidNorm (y_seq t - S_hat t *ᵥ z_seq t) ≤ (1 + Real.sqrt (p : ℝ) * M) * D_r :=
      hsub.trans ((add_le_add (hy t ht)
        (hm.trans (mul_le_mul hShat_t (hz t ht) (euclidNorm_nonneg _) hM))).trans_eq (by ring))
    exact (pow_le_pow_left₀ (euclidNorm_nonneg _) htri 2).trans_eq (mul_pow _ _ 2)
  have hpot_sum := (Finset.sum_le_sum (s := Finset.range (N + 1)) fun t ht ↦
    mul_le_mul_of_nonneg_right (herr t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
      (by simpa [quadForm_def] using
        (rlsSeqCov_posDef hγ0 hε z_seq t).posSemidef.inv.dotProduct_mulVec_nonneg (z_seq t) :
        0 ≤ quadForm (P t)⁻¹ (z_seq t))).trans_eq (Finset.mul_sum _ _ _).symm
  have hell := rlsSeqCov_elliptical_potential hγ0 hγ1 hε hz
  have hsq_Dz : (Real.sqrt (p : ℝ) * D_r) ^ 2 = (p : ℝ) * D_r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [hsq_Dz, hpath] at hgrad_sum
  rw [hsq_Dz, show (Fintype.card (Fin p × n) : ℝ) = (d : ℝ) * (p : ℝ) by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm]] at hell
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlog_split : Real.log ((ε + (p : ℝ) * D_r ^ 2) / (ε * (1 - γ))) =
      Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε) + Real.log (1 / (1 - γ)) := by
    rw [← Real.log_mul (div_pos (by positivity) hε).ne' (div_pos one_pos h1γ).ne']
    congr 1; field_simp [hε.ne', h1γ.ne']
  have hbeta1_le : 2 * Real.sqrt (d : ℝ) * M * (ε + (p : ℝ) * D_r ^ 2 / (1 - γ)) ≤
      rlsBeta1Const d p M ε D_r / (1 - γ) := by
    rw [rlsBeta1Const_def, le_div_iff₀ h1γ, mul_assoc (2 * Real.sqrt (d : ℝ) * M),
      show (ε + (p : ℝ) * D_r ^ 2 / (1 - γ)) * (1 - γ) = ε * (1 - γ) + (p : ℝ) * D_r ^ 2 by
        field_simp [h1γ.ne']]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hV_nn : 0 ≤ dynamicsPathLength N S := by
    rw [dynamicsPathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  have hstep2 := hpot_sum.trans (mul_le_mul_of_nonneg_left hell (by positivity))
  rw [hlog_split] at hstep2; dsimp only [rlsSharpBound]; rw [rlsBeta3_def, rlsBeta2_def, hcos]
  nlinarith [mul_le_mul_of_nonneg_right hbeta1_le hV_nn,
    mul_le_mul_of_nonneg_left hinit_frob (mul_nonneg hγ0.le hε.le)]
end SeqRegret

/-! ### 3. Design Matrix, Elliptical Potential, Telescoping, and Theorem D.1 ($k = 1$) -/

section OneStepRLS
open scoped Matrix.Norms.L2Operator

private lemma rlsBeta1Const_le_div (d p : ℕ) (M ε D_r γ : ℝ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hM : 0 ≤ M) (hγ0 : 0 < γ) :
    rlsBeta1Const d p M ε D_r / (1 - γ) ≤ rlsBeta1 d p M ε D_r γ / (1 - γ) := by
  rw [show rlsBeta1Const d p M ε D_r / (1 - γ) = rlsBeta1 d p M ε D_r γ by
    rw [rlsBeta1Const_def, rlsBeta1_def, mul_div_assoc]]
  exact le_div_self (by rw [rlsBeta1_def]; have := sub_pos.mpr hγ1; positivity)
    (sub_pos.mpr hγ1) (by linarith)

private lemma rlsSharpBound_le_full (d p : ℕ) (M ε D_r γ V m m_hi k_cnt : ℝ) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hε : 0 < ε) (hM : 0 ≤ M) (hV : 0 ≤ V) (hk_nn : 0 ≤ k_cnt)
    (hm : (1 / 2 : ℝ) * m ≤ m_hi) : rlsSharpBound d p M ε D_r γ V m k_cnt ≤
      (rlsBeta1 d p M ε D_r γ / (1 - γ)) * V + rlsBeta2 d p M D_r * m_hi * Real.log (1 / γ) +
        k_cnt * rlsBeta3 d p M D_r * Real.log (1 / (1 - γ)) + k_cnt * rlsBeta4 d p M ε D_r γ := by
  have hb2 : 0 ≤ rlsBeta2 d p M D_r := by rw [rlsBeta2_def]; positivity
  have hlogγ := Real.log_pos (one_lt_one_div hγ0 hγ1)
  have hlog1γ := Real.log_pos (one_lt_one_div (sub_pos.mpr hγ1) (by linarith))
  have hlogε : 0 ≤ Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr (by nlinarith [sq_nonneg D_r]))
  have hV_le := mul_le_mul_of_nonneg_right (rlsBeta1Const_le_div d p M ε D_r γ hγ1 hε hM hγ0) hV
  have hm_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hb2) hlogγ.le
  dsimp only [rlsSharpBound]; rw [rlsBeta3_def, rlsBeta4_def]
  nlinarith [mul_nonneg (mul_nonneg hk_nn hb2) hlog1γ.le, mul_nonneg (mul_nonneg hk_nn hb2) hlogε]

private lemma arReg_norm_le {n : Type*} [Fintype n] {D_r : ℝ} {p T : ℕ} {r : ℤ → n → ℝ}
    (hr : HasBoundedTarget D_r p T r) {t : ℤ} (ht_lo : -1 ≤ t) (ht_hi : t ≤ (T : ℤ)) :
    euclidNorm (arRegressor p r t) ≤ Real.sqrt (p : ℝ) * D_r := by
  obtain ⟨hDr, hr_bd⟩ := hasBoundedTarget_iff.mp hr
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hDr) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), euclidNorm_sq, dotProduct, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (g := fun _ : Fin p ↦ D_r ^ 2) fun j _ ↦ ?_).trans_eq (by simp)
  have hsq := pow_le_pow_left₀ (euclidNorm_nonneg _)
    (hr_bd (t - (j : ℤ)) (by have := j.isLt; omega) (by omega)) 2
  rw [euclidNorm_sq, dotProduct] at hsq; simpa only [arRegressor_apply] using hsq

private lemma arReg_seq_le {n : Type*} [Fintype n] {D_r : ℝ} {p T : ℕ} {r : ℤ → n → ℝ}
    (hr : HasBoundedTarget D_r p T r) :
    ∀ s ≤ T, euclidNorm (arRegressor p r ((s : ℤ) - 1)) ≤ Real.sqrt (p : ℝ) * D_r :=
  fun _ _ ↦ arReg_norm_le hr (by omega) (by omega)

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma rlsOneStepCov_eq_seq (γ ε : ℝ) (p : ℕ) (r : ℤ → n → ℝ) (t : ℕ) :
    rlsOneStepCov γ ε p r t = rlsSeqCov γ ε (fun s : ℕ ↦ arRegressor p r ((s : ℤ) - 1)) t := by
  induction t <;> simp [rlsOneStepCov_zero, rlsOneStepCov_succ, rlsSeqCov, rlsSeqCovAux, *]

private lemma rlsOneStepEst_eq_seq (γ ε M : ℝ) (p : ℕ) (S_init : Matrix n (Fin p × n) ℝ)
    (r : ℤ → n → ℝ) (t : ℕ) : rlsOneStepEst γ ε M p S_init r t = rlsSeqEst γ ε M S_init
      (fun s : ℕ ↦ arRegressor p r ((s : ℤ) - 1)) (fun s : ℕ ↦ r (s : ℤ)) t := by
  induction t <;> simp [rlsOneStepEst_zero, rlsOneStepEst_succ, rlsSeqEst, rlsOneStepCov_eq_seq, *]

/-- Every one-step RLS iterate $\hat{S}_t$ remains in `boundedOpBall M`. -/
theorem rlsOneStepEst_mem_boundedOpBall {γ ε M : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hM : 0 ≤ M)
    (p : ℕ) {S_init : Matrix n (Fin p × n) ℝ} (hinit : S_init ∈ boundedOpBall M)
    (r : ℤ → n → ℝ) (t : ℕ) : rlsOneStepEst γ ε M p S_init r t ∈ boundedOpBall M := by
  rw [rlsOneStepEst_eq_seq]; exact rlsSeqEst_mem_boundedOpBall hγ hε hM hinit _ _ t

/-- Positive definiteness of the one-step RLS design matrix $P_t \succ 0$. -/
theorem rlsOneStepCov_posDef {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (p : ℕ) (r : ℤ → n → ℝ) (t : ℕ) :
    (rlsOneStepCov γ ε p r t).PosDef := by
  rw [rlsOneStepCov_eq_seq]; exact rlsSeqCov_posDef hγ hε _ t

/-- **Lemma D.4** (`\label{app_lem:information_matrix_bound}`, `proofs.tex:268-276`). -/
theorem rlsOneStepCov_opNorm_le {γ ε D_r : ℝ} {p T t : ℕ} {r : ℤ → n → ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hε : 0 < ε) (hr : HasBoundedTarget D_r p T r) (ht : t ≤ T) :
    ‖rlsOneStepCov γ ε p r t‖ ≤ ε + (p : ℝ) * D_r ^ 2 / (1 - γ) := by
  rw [rlsOneStepCov_eq_seq, rlsSeqCov]
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] using
    rlsSeqCovAux_opNorm_le hγ0 hγ1 hε (arReg_seq_le hr) (t + 1) (Nat.succ_le_succ ht)

/-- **Lemma D.5** (`\label{app_lem:elliptical_potential}`, `proofs.tex:281-303`). -/
theorem forgetting_elliptical_potential {γ ε D_r : ℝ} {p T : ℕ} {r : ℤ → n → ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hε : 0 < ε) (hr : HasBoundedTarget D_r p T r) :
    ∑ t ∈ Finset.range (T + 1),
        quadForm (rlsOneStepCov γ ε p r t)⁻¹ (arRegressor p r ((t : ℤ) - 1)) ≤
      (Fintype.card n * p : ℝ) * Real.log ((ε + (p : ℝ) * D_r ^ 2) / (ε * (1 - γ))) +
        (Fintype.card n * p : ℝ) * ((T : ℝ) + 1) * Real.log (1 / γ) := by
  have h := rlsSeqCov_elliptical_potential hγ0 hγ1 hε (arReg_seq_le hr)
  simp only [← rlsOneStepCov_eq_seq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), Fintype.card_prod,
    Fintype.card_fin] at h
  rwa [show ((p * Fintype.card n : ℕ) : ℝ) = (Fintype.card n * p : ℝ) by push_cast; ring] at h

/-- **Lemma D.3** (`\label{app_lem:telescope}`, `proofs.tex:249-265`): Euclidean-norm form. -/
theorem rls_weightedFrob_telescope {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (p T : ℕ)
    (r : ℤ → n → ℝ) (S_hat S : ℕ → Matrix n (Fin p × n) ℝ) :
    ∑ t ∈ Finset.range (T + 1), (weightedFrobNormSq (rlsOneStepCov γ ε p r t) (S_hat t - S t) -
        weightedFrobNormSq (rlsOneStepCov γ ε p r t) (S_hat (t + 1) - S (t + 1))) ≤
      (∑ t ∈ Finset.range (T + 1),
          euclidNorm ((S_hat t - S t) *ᵥ arRegressor p r ((t : ℤ) - 1)) ^ 2) +
        γ * ε * frobNorm (S_hat 0 - S 0) ^ 2 := by
  simpa only [← rlsOneStepCov_eq_seq] using
    rlsSeq_weightedFrob_telescope hγ0 hγ1 hε (fun s : ℕ ↦ arRegressor p r ((s : ℤ) - 1)) S_hat S T

/-- **Lemma D.3** (`\label{app_lem:telescope}`, `proofs.tex:251`): trace-form restatement. -/
theorem rls_weightedFrob_telescope_trace {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε)
    (p T : ℕ) (r : ℤ → n → ℝ) (S_hat S : ℕ → Matrix n (Fin p × n) ℝ) :
    ∑ t ∈ Finset.range (T + 1), (weightedFrobNormSq (rlsOneStepCov γ ε p r t) (S_hat t - S t) -
        weightedFrobNormSq (rlsOneStepCov γ ε p r t) (S_hat (t + 1) - S (t + 1))) ≤
      (∑ t ∈ Finset.range (T + 1), ((S_hat t - S t) *
          vecMulVec (arRegressor p r ((t : ℤ) - 1)) (arRegressor p r ((t : ℤ) - 1)) *
          (S_hat t - S t)ᵀ).trace) + γ * ε * ((S_hat 0 - S 0) * (S_hat 0 - S 0)ᵀ).trace := by
  simpa only [trace_mul_vecMulVec_self_mul_transpose, ← frobNorm_sq] using
    rls_weightedFrob_telescope hγ0 hγ1 hε p T r S_hat S

/-- **Lemma D.2** (`\label{app_lem:gradient_upper_bound}`, `proofs.tex:222-247`). -/
theorem rls_gradient_inner_product_le {γ ε M D_r : ℝ} {p T t : ℕ}
    {S_init S_t S_next : Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε : 0 < ε) (hM : 0 ≤ M) (hinit : S_init ∈ boundedOpBall M) (hr : HasBoundedTarget D_r p T r)
    (ht : t ≤ T) (hSt : S_t ∈ boundedOpBall M) (hSnext : S_next ∈ boundedOpBall M) :
    let S_hat := rlsOneStepEst γ ε M p S_init r; let P_t := rlsOneStepCov γ ε p r t
    let z := arRegressor p r ((t : ℤ) - 1)
    (-2) * ((r (t : ℤ) - S_hat t *ᵥ z) ⬝ᵥ ((S_hat t - S_t) *ᵥ z)) ≤
      weightedFrobNormSq P_t (S_hat t - S_t) - weightedFrobNormSq P_t (S_hat (t + 1) - S_next) +
        euclidNorm (r (t : ℤ) - S_hat t *ᵥ z) ^ 2 * quadForm P_t⁻¹ z +
        4 * Real.sqrt (Fintype.card n : ℝ) * M * (ε + (p : ℝ) * D_r ^ 2 / (1 - γ)) *
          frobNorm (S_next - S_t) := by
  simpa only [← rlsOneStepEst_eq_seq, ← rlsOneStepCov_eq_seq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg p)] using rlsSeq_gradient_inner_product_le hγ0 hγ1 hε hM hinit
      (fun s : ℕ ↦ r (s : ℤ)) (arReg_seq_le hr) ht hSt hSnext

/-- Sharp pre-simplification one-step RLS regret bound (`proofs.tex:217-219`), valid for all $T$. -/
theorem rls_oneStep_regret_sharp {γ ε M D_r : ℝ} {p T : ℕ} {S_init : Matrix n (Fin p × n) ℝ}
    {r : ℤ → n → ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hM : 0 ≤ M) (hinit : S_init ∈ boundedOpBall M) (hr : HasBoundedTarget D_r p T r)
    (hS : ∀ t ≤ T, S t ∈ boundedOpBall M) : rlsOneStepRegret γ ε M p T S_init r S ≤
      (rlsBeta1Const (Fintype.card n) p M ε D_r / (1 - γ)) * dynamicsPathLength T S +
        (1 / 2 : ℝ) * rlsBeta2 (Fintype.card n) p M D_r * ((T : ℝ) + 1) * Real.log (1 / γ) +
        (1 / 2 : ℝ) * rlsBeta3 (Fintype.card n) p M D_r * Real.log (1 / (1 - γ)) +
        (2 * γ * ε * (Fintype.card n : ℝ) * M ^ 2 + (1 / 2 : ℝ) *
          rlsBeta2 (Fintype.card n) p M D_r * Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε)) := by
  obtain ⟨_, hr_bd⟩ := hasBoundedTarget_iff.mp hr
  have h := rlsSeq_regret_sharp hγ0 hγ1 hε hM hinit (arReg_seq_le hr)
    (fun s hs ↦ hr_bd (s : ℤ) (by omega) (by omega)) hS
  rw [rlsOneStepRegret_def, ← mul_sub, ← Finset.sum_sub_distrib]
  simpa only [← rlsOneStepEst_eq_seq, rlsSharpBound, mul_one, one_mul] using h

/-- **Theorem D.1** (`\label{app_thm:RLS_k_1}`, `proofs.tex:192-205`): one-step RLS regret bound. -/
theorem rls_oneStep_regret_le {γ ε M D_r : ℝ} {p T : ℕ} {S_init : Matrix n (Fin p × n) ℝ}
    {r : ℤ → n → ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ} (hT : 1 ≤ T) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε : 0 < ε) (hM : 0 ≤ M) (hinit : S_init ∈ boundedOpBall M) (hr : HasBoundedTarget D_r p T r)
    (hS : ∀ t ≤ T, S t ∈ boundedOpBall M) : rlsOneStepRegret γ ε M p T S_init r S ≤
      (rlsBeta1 (Fintype.card n) p M ε D_r γ / (1 - γ)) * dynamicsPathLength T S +
        rlsBeta2 (Fintype.card n) p M D_r * (T : ℝ) * Real.log (1 / γ) +
        rlsBeta3 (Fintype.card n) p M D_r * Real.log (1 / (1 - γ)) +
        rlsBeta4 (Fintype.card n) p M ε D_r γ := by
  have hV_nn : 0 ≤ dynamicsPathLength T S := by
    rw [dynamicsPathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  have hfull := rlsSharpBound_le_full (Fintype.card n) p M ε D_r γ (dynamicsPathLength T S)
    ((T : ℝ) + 1) (T : ℝ) 1 hγ0 hγ1 hε hM hV_nn zero_le_one
    (by linarith [Nat.one_le_cast (α := ℝ).mpr hT])
  dsimp only [rlsSharpBound] at hfull; simp only [mul_one, one_mul] at hfull
  linarith [rls_oneStep_regret_sharp hγ0 hγ1 hε hM hinit hr hS]
end OneStepRLS

/-! ### 4. Multi-Step Decomposition, Comparator Regret, and Theorem 4.5 ($k \ge 1$) -/

section MultiStepRLS
open scoped Matrix.Norms.L2Operator

/-- Number of active predictions made by learner `i : Fin k` over `L` multi-step invocations. -/
def learnerStepCount {k : ℕ} (L : ℕ) (i : Fin k) : ℕ := (L + k - 1 - (i : ℕ)) / k

/-- Definitional unfolding of `learnerStepCount`. -/
theorem learnerStepCount_def {k : ℕ} (L : ℕ) (i : Fin k) :
    learnerStepCount L i = (L + k - 1 - (i : ℕ)) / k := by rfl

private lemma lt_learnerStepCount_iff {k L τ : ℕ} (hk : 0 < k) (i : Fin k) :
    τ < learnerStepCount L i ↔ τ * k + (i : ℕ) < L := by
  rw [learnerStepCount_def, Nat.lt_div_iff_mul_lt hk]; have := i.isLt; omega

private lemma sum_range_eq_sum_learners {k : ℕ} (hk : 0 < k) (L : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range L, f s =
      ∑ i : Fin k, ∑ τ ∈ Finset.range (learnerStepCount L i), f (τ * k + (i : ℕ)) := by
  rw [Finset.sum_sigma' Finset.univ (fun i : Fin k ↦ Finset.range (learnerStepCount L i))
    (fun i τ ↦ f (τ * k + (i : ℕ)))]
  refine Finset.sum_bij (fun s _ ↦ ⟨⟨s % k, Nat.mod_lt s hk⟩, s / k⟩) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_sigma, Finset.mem_range]
    refine ⟨Finset.mem_univ _, (lt_learnerStepCount_iff hk ⟨s % k, Nat.mod_lt s hk⟩).mpr ?_⟩
    simpa only [show (s / k) * k + s % k = s by rw [Nat.mul_comm, Nat.div_add_mod]] using
      Finset.mem_range.mp hs
  · intro s₁ _ s₂ _ heq
    have hmod : s₁ % k = s₂ % k := congrArg (fun x : Σ _ : Fin k, ℕ ↦ (x.1 : ℕ)) heq
    have hdiv : s₁ / k = s₂ / k := congrArg Sigma.snd heq
    rw [← Nat.div_add_mod s₁ k, ← Nat.div_add_mod s₂ k, hmod, hdiv]
  · rintro ⟨i, τ⟩ hmem; rw [Finset.mem_sigma, Finset.mem_range] at hmem
    refine ⟨τ * k + (i : ℕ), Finset.mem_range.mpr ((lt_learnerStepCount_iff hk i).mp hmem.2), ?_⟩
    have hmod : (τ * k + (i : ℕ)) % k = (i : ℕ) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have hdiv : (τ * k + (i : ℕ)) / k = τ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i.isLt, zero_add]
    exact Sigma.ext (Fin.ext hmod) (heq_of_eq hdiv)
  · intro s _; exact congrArg f (by rw [Nat.mul_comm, Nat.div_add_mod])

private lemma learnerStepCount_sub_eq {k : ℕ} (hk : 0 < k) (L : ℕ) (i : Fin k) :
    learnerStepCount (L - k) i = learnerStepCount L i - 1 := by
  have hiff : ∀ τ, τ < learnerStepCount (L - k) i ↔ τ < learnerStepCount L i - 1 := fun τ ↦ by
    rw [lt_learnerStepCount_iff hk, show τ < learnerStepCount L i - 1 ↔
      τ + 1 < learnerStepCount L i by omega, lt_learnerStepCount_iff hk, Nat.add_mul, Nat.one_mul]
    omega
  exact le_antisymm (not_lt.mp fun h ↦ lt_irrefl _ ((hiff _).mp h))
    (not_lt.mp fun h ↦ lt_irrefl _ ((hiff _).mpr h))

private lemma learnerStepCount_le_div {k : ℕ} (hk : 0 < k) (T : ℕ) (i : Fin k) :
    (learnerStepCount (T + 2 - k) i : ℝ) ≤ ((T : ℝ) + 1) / (k : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]; exact_mod_cast (by
    rw [learnerStepCount_def]
    by_cases hle : k ≤ T + 2
    · exact (Nat.div_mul_le_self _ k).trans (by omega)
    · rw [Nat.div_eq_of_lt (by have := i.isLt; omega), zero_mul]; omega :
      learnerStepCount (T + 2 - k) i * k ≤ T + 1)

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma rlsLearnerCov_eq_seq (γ ε : ℝ) (p : ℕ) {k : ℕ} (i : Fin k) (r : ℤ → n → ℝ) (τ : ℕ) :
    rlsLearnerCov γ ε p i r τ = rlsSeqCov γ ε (learnerRegressor p i r) τ := by
  induction τ <;> simp [rlsLearnerCov_zero, rlsLearnerCov_succ, rlsSeqCov, rlsSeqCovAux, *]

private lemma rlsLearnerEst_eq_seq (γ ε M : ℝ) (p : ℕ) {k : ℕ} (i : Fin k)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) (τ : ℕ) :
    rlsLearnerEst γ ε M p i S_init r τ =
      rlsSeqEst γ ε M (S_init i) (learnerRegressor p i r) (learnerTarget i r) τ := by
  induction τ <;> simp [rlsLearnerEst_zero, rlsLearnerEst_succ, rlsSeqEst, rlsLearnerCov_eq_seq, *]

/-- Equivalence of `rlsMultiEst` at $k = 1$ with `rlsOneStepEst` (`proofs.tex:157`). -/
theorem rlsMultiEst_one_eq_rlsOneStepEst (γ ε M : ℝ) (p : ℕ) (hk : 0 < 1)
    (S_init : Fin 1 → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) (s : ℕ) :
    rlsMultiEst γ ε M p 1 hk S_init r s = rlsOneStepEst γ ε M p (S_init ⟨0, hk⟩) r s := by
  have hreg : learnerRegressor p (⟨0, hk⟩ : Fin 1) r =
      fun τ : ℕ ↦ arRegressor p r ((τ : ℤ) - 1) := by ext τ ⟨j, m⟩; simp [learnerRegressor_def]
  have htgt : learnerTarget (⟨0, hk⟩ : Fin 1) r = fun τ : ℕ ↦ r (τ : ℤ) := by
    ext τ m; simp [learnerTarget_def]
  rw [rlsMultiEst_def, Subsingleton.elim (⟨s % 1, Nat.mod_lt s hk⟩ : Fin 1) ⟨0, hk⟩, Nat.div_one,
    rlsLearnerEst_eq_seq, rlsOneStepEst_eq_seq, hreg, htgt]

/-- Every multi-step RLS iterate $\hat{S}_{t|t-k}$ remains in `boundedOpBall M`. -/
theorem rlsMultiEst_mem_boundedOpBall {γ ε M : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hM : 0 ≤ M)
    (p k : ℕ) (hk : 0 < k) {S_init : Fin k → Matrix n (Fin p × n) ℝ}
    (hinit : ∀ i, S_init i ∈ boundedOpBall M) (r : ℤ → n → ℝ) (s : ℕ) :
    rlsMultiEst γ ε M p k hk S_init r s ∈ boundedOpBall M := by
  rw [rlsMultiEst_def, rlsLearnerEst_eq_seq]
  exact rlsSeqEst_mem_boundedOpBall hγ hε hM (hinit _) _ _ _

private abbrev learnerLossDiff (γ ε M : ℝ) (p : ℕ) {k : ℕ} (T : ℕ) (i : Fin k)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ)
    (S_comp : ℕ → Matrix n (Fin p × n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ τ ∈ Finset.range (learnerStepCount (T + 2 - k) i),
    (euclidNorm (rlsLearnerEst γ ε M p i S_init r τ *ᵥ learnerRegressor p i r τ -
        learnerTarget i r τ) ^ 2 -
      euclidNorm (S_comp (τ * k + (i : ℕ)) *ᵥ learnerRegressor p i r τ - learnerTarget i r τ) ^ 2)

/-- Multi-learner decomposition of $k$-step comparator regret (`proofs.tex:350`). -/
theorem rlsMultiComparatorRegret_eq_sum_learners (γ ε M : ℝ) (p k : ℕ) (hk : 0 < k) (T : ℕ)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ)
    (S_comp : ℕ → Matrix n (Fin p × n) ℝ) :
    rlsMultiComparatorRegret γ ε M p k hk T S_init r S_comp =
      ∑ i : Fin k, (1 / 2 : ℝ) * ∑ τ ∈ Finset.range (learnerStepCount (T + 2 - k) i),
        (euclidNorm (rlsLearnerEst γ ε M p i S_init r τ *ᵥ learnerRegressor p i r τ -
            learnerTarget i r τ) ^ 2 -
          euclidNorm (S_comp (τ * k + (i : ℕ)) *ᵥ learnerRegressor p i r τ -
            learnerTarget i r τ) ^ 2) := by
  rw [rlsMultiComparatorRegret_def, sum_range_eq_sum_learners hk (T + 2 - k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦
    congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun τ _ ↦ ?_)
  set s := τ * k + (i : ℕ)
  have hmod : s % k = (i : ℕ) := by
    dsimp only [s]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hdiv : s / k = τ := by
    dsimp only [s]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i.isLt,
      zero_add]
  have hest : rlsMultiEst γ ε M p k hk S_init r s = rlsLearnerEst γ ε M p i S_init r τ := by
    rw [rlsMultiEst_def, show (⟨s % k, Nat.mod_lt s hk⟩ : Fin k) = i from Fin.ext hmod, hdiv]
  have hreg : arRegressor p r (((k - 1 + s : ℕ) : ℤ) - (k : ℤ)) = learnerRegressor p i r τ := by
    ext ⟨j, m⟩; simp only [learnerRegressor_def, arRegressor_apply]
    exact congrArg (fun u ↦ r u m) (by omega)
  have htgt : r ((k - 1 + s : ℕ) : ℤ) = learnerTarget i r τ := by
    rw [learnerTarget_def]; have hmul : (τ + 1) * k = τ * k + k := Nat.succ_mul τ k
    exact congrArg r (by dsimp only [s]; omega)
  dsimp only; rw [hest, hreg, htgt]

private lemma rlsLearner_regret_sharp {γ ε M D_r : ℝ} {p k T : ℕ} (hk : 0 < k) (i : Fin k)
    {S_init : Fin k → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    {S_comp : ℕ → Matrix n (Fin p × n) ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hM : 0 ≤ M)
    (hr : HasBoundedTarget D_r p T r) (hinit : S_init i ∈ boundedOpBall M)
    (hS : ∀ s < T + 2 - k, S_comp s ∈ boundedOpBall M) :
    learnerLossDiff γ ε M p T i S_init r S_comp ≤ rlsSharpBound (Fintype.card n) p M ε D_r γ
      (dynamicsPathLength (learnerStepCount (T + 2 - k) i - 1) (fun τ ↦ S_comp (τ * k + (i : ℕ))))
      (learnerStepCount (T + 2 - k) i : ℝ) 1 := by
  obtain ⟨_, hr_bd⟩ := hasBoundedTarget_iff.mp hr; set L := T + 2 - k; dsimp only [learnerLossDiff]
  rcases Nat.eq_zero_or_pos (learnerStepCount L i) with hm0 | hm_pos
  · rw [hm0]; dsimp only [rlsSharpBound]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.zero_sub, dynamicsPathLength_def,
      Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    have hb2 : 0 ≤ rlsBeta2 (Fintype.card n) p M D_r := by rw [rlsBeta2_def]; positivity
    have hlog1γ := Real.log_pos (one_lt_one_div (sub_pos.mpr hγ1) (by linarith))
    have hlogε : 0 ≤ Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε) :=
      Real.log_nonneg ((one_le_div hε).mpr (by nlinarith [sq_nonneg D_r]))
    have hc0 : 0 ≤ 2 * γ * ε * (Fintype.card n : ℝ) * M ^ 2 := by positivity
    rw [rlsBeta3_def]; nlinarith [mul_nonneg hb2 hlog1γ.le, mul_nonneg hb2 hlogε]
  · set N := learnerStepCount L i - 1
    have hm_eq : learnerStepCount L i = N + 1 := (Nat.sub_add_cancel hm_pos).symm
    have hz_i : ∀ τ ≤ N, euclidNorm (learnerRegressor p i r τ) ≤ Real.sqrt (p : ℝ) * D_r :=
      fun τ hτ ↦ by
        have := (lt_learnerStepCount_iff hk i).mp (show τ < learnerStepCount L i by omega)
        rw [learnerRegressor_def]; exact arReg_norm_le hr (by omega) (by omega)
    have hy_i : ∀ τ ≤ N, euclidNorm (learnerTarget i r τ) ≤ D_r := fun τ hτ ↦ by
      have := (lt_learnerStepCount_iff hk i).mp (show τ < learnerStepCount L i by omega)
      have hmul : (τ + 1) * k = τ * k + k := Nat.succ_mul τ k
      rw [learnerTarget_def]; exact hr_bd _ (by omega) (by omega)
    have hS_i : ∀ τ ≤ N, S_comp (τ * k + (i : ℕ)) ∈ boundedOpBall M := fun τ hτ ↦
      hS _ ((lt_learnerStepCount_iff hk i).mp (by omega))
    have hsharp := rlsSeq_regret_sharp hγ0 hγ1 hε hM hinit hz_i hy_i hS_i
    simp only [← rlsLearnerEst_eq_seq] at hsharp; rwa [hm_eq, Nat.cast_add, Nat.cast_one]

/-- Single-learner $k$-step ahead regret bound (`\eqref{app_eq:one_learner_bound_k_steps_ahead}`,
`proofs.tex:354`). -/
theorem rlsLearner_regret_le {γ ε M D_r : ℝ} {p k T : ℕ} (hk : 0 < k) (i : Fin k)
    {S_init : Fin k → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    {S_comp : ℕ → Matrix n (Fin p × n) ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hM : 0 ≤ M)
    (hr : HasBoundedTarget D_r p T r) (hinit : S_init i ∈ boundedOpBall M)
    (hS : ∀ s < T + 2 - k, S_comp s ∈ boundedOpBall M) :
    (1 / 2 : ℝ) * ∑ τ ∈ Finset.range (learnerStepCount (T + 2 - k) i),
        (euclidNorm (rlsLearnerEst γ ε M p i S_init r τ *ᵥ learnerRegressor p i r τ -
            learnerTarget i r τ) ^ 2 -
          euclidNorm (S_comp (τ * k + (i : ℕ)) *ᵥ learnerRegressor p i r τ -
            learnerTarget i r τ) ^ 2) ≤
      (rlsBeta1 (Fintype.card n) p M ε D_r γ / (1 - γ)) *
          dynamicsPathLength (learnerStepCount (T + 2 - k) i - 1)
            (fun τ ↦ S_comp (τ * k + (i : ℕ))) +
        rlsBeta2 (Fintype.card n) p M D_r * (((T : ℝ) + 1) / (k : ℝ)) * Real.log (1 / γ) +
        rlsBeta3 (Fintype.card n) p M D_r * Real.log (1 / (1 - γ)) +
        rlsBeta4 (Fintype.card n) p M ε D_r γ := by
  have hcnt := learnerStepCount_le_div hk T i
  have hnn : 0 ≤ (learnerStepCount (T + 2 - k) i : ℝ) := Nat.cast_nonneg _
  have hV_nn : 0 ≤ dynamicsPathLength (learnerStepCount (T + 2 - k) i - 1)
      (fun τ ↦ S_comp (τ * k + (i : ℕ))) := by
    rw [dynamicsPathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  have hfull := rlsSharpBound_le_full (Fintype.card n) p M ε D_r γ _
    (learnerStepCount (T + 2 - k) i : ℝ) (((T : ℝ) + 1) / (k : ℝ)) 1 hγ0 hγ1 hε hM hV_nn
    zero_le_one (by linarith)
  have hs := rlsLearner_regret_sharp hk i hγ0 hγ1 hε hM hr hinit hS
  dsimp only [learnerLossDiff] at hs; simp only [one_mul] at hfull; linarith

private lemma rlsMultiComparatorRegret_sharp {γ ε M D_r : ℝ} {p k T : ℕ} (hk : 0 < k)
    {S_init : Fin k → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    {S_comp : ℕ → Matrix n (Fin p × n) ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hM : 0 ≤ M)
    (hr : HasBoundedTarget D_r p T r) (hinit : ∀ i : Fin k, S_init i ∈ boundedOpBall M)
    (hS : ∀ s < T + 2 - k, S_comp s ∈ boundedOpBall M) :
    rlsMultiComparatorRegret γ ε M p k hk T S_init r S_comp ≤
      rlsSharpBound (Fintype.card n) p M ε D_r γ
        (∑ s ∈ Finset.range (T + 2 - 2 * k), frobNorm (S_comp (s + k) - S_comp s))
        ((T + 2 - k : ℕ) : ℝ) (k : ℝ) := by
  have hpath_sum : ∑ i : Fin k, dynamicsPathLength (learnerStepCount (T + 2 - k) i - 1)
        (fun τ ↦ S_comp (τ * k + (i : ℕ))) =
      ∑ s ∈ Finset.range (T + 2 - 2 * k), frobNorm (S_comp (s + k) - S_comp s) := by
    rw [← show (T + 2 - k) - k = T + 2 - 2 * k by omega,
      sum_range_eq_sum_learners hk ((T + 2 - k) - k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [learnerStepCount_sub_eq hk (T + 2 - k) i, dynamicsPathLength_def]
    exact Finset.sum_congr rfl fun τ _ ↦ congrArg frobNorm
      (by rw [show (τ + 1) * k + (i : ℕ) = τ * k + (i : ℕ) + k by ring])
  have hcnt := sum_range_eq_sum_learners hk (T + 2 - k) (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcnt
  rw [rlsMultiComparatorRegret_eq_sum_learners]
  refine (Finset.sum_le_sum fun i _ ↦
    rlsLearner_regret_sharp hk i hγ0 hγ1 hε hM hr (hinit i) hS).trans_eq ?_
  dsimp only [rlsSharpBound]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hpath_sum, ← hcnt]; ring

/-- General non-realizable $k$-step comparator dynamic regret bound (`proofs.tex:358`). -/
theorem rlsMultiComparatorRegret_le {γ ε M D_r : ℝ} {p k T : ℕ} (hk : 0 < k)
    {S_init : Fin k → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    {S_comp : ℕ → Matrix n (Fin p × n) ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hM : 0 ≤ M)
    (hr : HasBoundedTarget D_r p T r) (hinit : ∀ i : Fin k, S_init i ∈ boundedOpBall M)
    (hS : ∀ s < T + 2 - k, S_comp s ∈ boundedOpBall M) :
    rlsMultiComparatorRegret γ ε M p k hk T S_init r S_comp ≤
      (rlsBeta1 (Fintype.card n) p M ε D_r γ / (1 - γ)) *
          (∑ s ∈ Finset.range (T + 2 - 2 * k), frobNorm (S_comp (s + k) - S_comp s)) +
        rlsBeta2 (Fintype.card n) p M D_r * ((T : ℝ) + 1) * Real.log (1 / γ) +
        (k : ℝ) * rlsBeta3 (Fintype.card n) p M D_r * Real.log (1 / (1 - γ)) +
        (k : ℝ) * rlsBeta4 (Fintype.card n) p M ε D_r γ := by
  have hL_le : ((T + 2 - k : ℕ) : ℝ) ≤ (T : ℝ) + 1 := by
    exact_mod_cast (show T + 2 - k ≤ T + 1 by omega)
  have hnn : 0 ≤ ((T + 2 - k : ℕ) : ℝ) := Nat.cast_nonneg _
  exact (rlsMultiComparatorRegret_sharp hk hγ0 hγ1 hε hM hr hinit hS).trans
    (rlsSharpBound_le_full (Fintype.card n) p M ε D_r γ _ ((T + 2 - k : ℕ) : ℝ) ((T : ℝ) + 1)
      (k : ℝ) hγ0 hγ1 hε hM (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _) (Nat.cast_nonneg k)
      (by linarith))

private lemma arStateMatrix_mulVec_reg {p T : ℕ} {S : ℕ → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    (hreal : IsFullARTrajectory p T S r) {m : ℕ} (hm : m ≤ T) :
    arStateMatrix (S m) *ᵥ arRegressor p r ((m : ℤ) - 1) = arRegressor p r (m : ℤ) := by
  have hreal' := isFullARTrajectory_iff.mp hreal; ext ⟨j, a⟩; rw [mulVec, dotProduct]
  by_cases hj0 : (j : ℕ) = 0
  · have hrow : ∑ x : Fin p × n, arStateMatrix (S m) (j, a) x * arRegressor p r ((m : ℤ) - 1) x =
        (S m *ᵥ arRegressor p r ((m : ℤ) - 1)) a := by
      simp [arStateMatrix_apply, hj0, mulVec, dotProduct]
    rw [hrow, ← hreal' m hm, arRegressor_apply, hj0, Nat.cast_zero, sub_zero]
  · set j_prev : Fin p := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
    rw [Finset.sum_eq_single (j_prev, a)]
    · have hcond : (j_prev : ℕ) + 1 = (j : ℕ) := by dsimp [j_prev]; omega
      simp only [arStateMatrix_apply, hj0, ↓reduceIte, hcond, and_self, one_mul, arRegressor_apply]
      exact congrArg (fun u ↦ r u a) (by dsimp [j_prev]; omega)
    · rintro ⟨j', b⟩ _ hne
      simp only [arStateMatrix_apply, hj0, ↓reduceIte, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
      exact fun ⟨hj', hab⟩ ↦ absurd (Prod.ext (Fin.ext (by dsimp [j_prev]; omega)) hab.symm) hne
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma arTransition_mulVec_reg {p T : ℕ} {S : ℕ → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ}
    (hreal : IsFullARTrajectory p T S r) {t₀ : ℤ} (ht₀ : -1 ≤ t₀) :
    ∀ d : ℕ, t₀ + (d : ℤ) ≤ (T : ℤ) →
      arTransition p S t₀ d *ᵥ arRegressor p r t₀ = arRegressor p r (t₀ + (d : ℤ))
  | 0, _ => by simp
  | d + 1, hd => by
    rw [arTransition_succ, ← mulVec_mulVec, arTransition_mulVec_reg hreal ht₀ d (by omega)]
    set m : ℕ := (t₀ + (d : ℤ) + 1).toNat
    have : (m : ℤ) = t₀ + (d : ℤ) + 1 := Int.toNat_of_nonneg (by omega)
    rw [show t₀ + (d : ℤ) = (m : ℤ) - 1 by omega, arStateMatrix_mulVec_reg hreal (by omega),
      show t₀ + ((d + 1 : ℕ) : ℤ) = (m : ℤ) by omega]

private lemma multiStepMatrix_realizes {p k T : ℕ} (hk : 0 < k) {S : ℕ → Matrix n (Fin p × n) ℝ}
    {r : ℤ → n → ℝ} (hreal : IsFullARTrajectory p T S r) {s : ℕ} (hs : s < T + 2 - k) :
    let t : ℤ := ((k - 1 + s : ℕ) : ℤ)
    multiStepMatrix p S (t - (k : ℤ)) k *ᵥ arRegressor p r (t - (k : ℤ)) = r t := by
  intro t; have ht_le : k - 1 + s ≤ T := by omega
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : IsEmpty (Fin 0 × n) := ⟨fun x ↦ Fin.elim0 x.1⟩
    have hmul0 : ∀ M : Matrix n (Fin 0 × n) ℝ, ∀ v, M *ᵥ v = 0 := fun _ _ ↦ by
      ext; simp [mulVec, dotProduct]
    rw [hmul0, show t = ((k - 1 + s : ℕ) : ℤ) from rfl,
      (isFullARTrajectory_iff.mp hreal) (k - 1 + s) ht_le, hmul0]
  · have hsum : (t - (k : ℤ)) + (k : ℤ) = t := sub_add_cancel t (k : ℤ)
    have ht_int : t ≤ (T : ℤ) := by dsimp only [t]; exact_mod_cast ht_le
    rw [multiStepMatrix_def, ← mulVec_mulVec,
      arTransition_mulVec_reg hreal (by dsimp only [t]; omega) k (by rwa [hsum]), hsum]
    ext a; rw [mulVec, dotProduct, Finset.sum_eq_single (⟨0, hp⟩, a)]
    · simp [arOutputMatrix_apply]
    · rintro ⟨j, b⟩ _ hne
      simp only [Matrix.transpose_apply, arOutputMatrix_apply, ite_mul, one_mul, zero_mul,
        ite_eq_right_iff]
      exact fun ⟨hj0, hba⟩ ↦ absurd (Prod.ext (Fin.ext hj0) hba) hne
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma multiStepPathLengthFrob_eq_sum_comp (p k T : ℕ) (hk : 0 < k)
    (S : ℕ → Matrix n (Fin p × n) ℝ) :
    let S_comp := fun s : ℕ ↦ multiStepMatrix p S (((k - 1 + s : ℕ) : ℤ) - (k : ℤ)) k
    ∑ s ∈ Finset.range (T + 2 - 2 * k), frobNorm (S_comp (s + k) - S_comp s) =
      multiStepPathLengthFrob p k T S := by
  intro S_comp; rw [multiStepPathLengthFrob_def]; split_ifs with hcond
  · rcases hcond with rfl | hlt
    · exact absurd rfl hk.ne'
    · simp [show T + 2 - 2 * k = 0 by omega]
  · exact Finset.sum_congr rfl fun s _ ↦ congrArg frobNorm
      (by dsimp only [S_comp]; rw [show ((k - 1 + (s + k) : ℕ) : ℤ) - (k : ℤ) =
        ((k - 1 + s : ℕ) : ℤ) by omega])

private lemma ar_pred_const_of_le {γ ε M D_r m_hi : ℝ} {p k T : ℕ} (hk : 0 < k)
    {S_init : Fin k → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hr : HasBoundedTarget D_r p T r)
    (hS : HasBoundedMultiStep p M T S) (hreal : IsFullARTrajectory p T S r)
    (hinit : ∀ i : Fin k, S_init i ∈ boundedOpBall M) (hm : ((T + 2 - k : ℕ) : ℝ) ≤ m_hi) :
    rlsMultiPredError γ ε M p k hk T S_init r ≤
      (2 * rlsBeta1Const (Fintype.card n) p M ε D_r / (1 - γ)) * multiStepPathLengthFrob p k T S +
        rlsBeta2 (Fintype.card n) p M D_r * m_hi * Real.log (1 / γ) +
        (k : ℝ) * rlsBeta3 (Fintype.card n) p M D_r * Real.log (1 / (1 - γ)) +
        (k : ℝ) * rlsBeta4Repaired (Fintype.card n) p M ε D_r γ := by
  obtain ⟨hM, hS_bd⟩ := hasBoundedMultiStep_iff.mp hS
  set S_comp := fun s : ℕ ↦ multiStepMatrix p S (((k - 1 + s : ℕ) : ℤ) - (k : ℤ)) k
  have herr_eq : rlsMultiPredError γ ε M p k hk T S_init r =
      2 * rlsMultiComparatorRegret γ ε M p k hk T S_init r S_comp := by
    rw [rlsMultiPredError_def, rlsMultiComparatorRegret_def, ← mul_assoc,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hzero := multiStepMatrix_realizes hk hreal (Finset.mem_range.mp hs)
    dsimp only [S_comp]; rw [hzero, sub_self, euclidNorm_zero, zero_pow two_ne_zero, sub_zero]
  have hsharp := rlsMultiComparatorRegret_sharp hk hγ0 hγ1 hε hM hr hinit (fun s hs ↦
    hS_bd (((k - 1 + s : ℕ) : ℤ) - (k : ℤ)) (by omega) (by omega) k hk (by omega))
  rw [multiStepPathLengthFrob_eq_sum_comp p k T hk S] at hsharp
  have hb2 : 0 ≤ rlsBeta2 (Fintype.card n) p M D_r := by rw [rlsBeta2_def]; positivity
  dsimp only [rlsSharpBound] at hsharp; rw [herr_eq, rlsBeta4Repaired_def, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hb2)
    (Real.log_pos (one_lt_one_div hγ0 hγ1)).le]

private lemma ar_beta1_mul_le (γ ε M D_r : ℝ) (p k T : ℕ) (hk : 0 < k)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hM : 0 ≤ M) :
    (2 * rlsBeta1Const (Fintype.card n) p M ε D_r / (1 - γ)) * multiStepPathLengthFrob p k T S ≤
      (2 * rlsBeta1 (Fintype.card n) p M ε D_r γ / (1 - γ)) * multiStepPathLengthFrob p k T S := by
  have hV_nn : 0 ≤ multiStepPathLengthFrob p k T S := by
    rw [← multiStepPathLengthFrob_eq_sum_comp p k T hk S]
    exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rlsBeta1Const_le_div (Fintype.card n) p M ε D_r γ hγ1 hε hM hγ0) (by norm_num)) hV_nn

/-- Sharp $\gamma$-independent-numerator bound for realizable $k$-step AR prediction error
(`regret_analysis.tex:53-62`, `proofs.tex:217, 358, 517`) needed for Corollary 4.2. -/
theorem ar_prediction_regret_le_const {γ ε M D_r : ℝ} {p k T : ℕ} (hk : 0 < k)
    {S_init : Fin k → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hr : HasBoundedTarget D_r p T r)
    (hS : HasBoundedMultiStep p M T S) (hreal : IsFullARTrajectory p T S r)
    (hinit : ∀ i : Fin k, S_init i ∈ boundedOpBall M) :
    rlsMultiPredError γ ε M p k hk T S_init r ≤
      (2 * rlsBeta1Const (Fintype.card n) p M ε D_r / (1 - γ)) * multiStepPathLengthFrob p k T S +
        rlsBeta2 (Fintype.card n) p M D_r * ((T : ℝ) + 1) * Real.log (1 / γ) +
        (k : ℝ) * rlsBeta3 (Fintype.card n) p M D_r * Real.log (1 / (1 - γ)) +
        (k : ℝ) * rlsBeta4Repaired (Fintype.card n) p M ε D_r γ :=
  ar_pred_const_of_le hk hγ0 hγ1 hε hr hS hreal hinit
    (by exact_mod_cast (show T + 2 - k ≤ T + 1 by omega))

/-- **Theorem 4.5** (`\label{thm:ar_prediction_regret}`, `regret_analysis.tex:53-62`,
`proofs.tex:358`): cumulative $k$-step ahead squared prediction error bound for realizable AR
targets in terms of `rlsBeta1`–`rlsBeta3` and `rlsBeta4Repaired`. -/
theorem ar_prediction_regret_le {γ ε M D_r : ℝ} {p k T : ℕ} (hk : 0 < k)
    {S_init : Fin k → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hr : HasBoundedTarget D_r p T r)
    (hS : HasBoundedMultiStep p M T S) (hreal : IsFullARTrajectory p T S r)
    (hinit : ∀ i : Fin k, S_init i ∈ boundedOpBall M) :
    rlsMultiPredError γ ε M p k hk T S_init r ≤
      (2 * rlsBeta1 (Fintype.card n) p M ε D_r γ / (1 - γ)) * multiStepPathLengthFrob p k T S +
        rlsBeta2 (Fintype.card n) p M D_r * ((T : ℝ) + 1) * Real.log (1 / γ) +
        (k : ℝ) * rlsBeta3 (Fintype.card n) p M D_r * Real.log (1 / (1 - γ)) +
        (k : ℝ) * rlsBeta4Repaired (Fintype.card n) p M ε D_r γ := by
  linarith [ar_prediction_regret_le_const hk hγ0 hγ1 hε hr hS hreal hinit,
    ar_beta1_mul_le γ ε M D_r p k T hk S hγ0 hγ1 hε (hasBoundedMultiStep_iff.mp hS).1]

/-- **Theorem 4.5 ($k \ge 2$)** (`regret_analysis.tex:58`): when $k \ge 2$, $T + 2 - k \le T$,
yielding $\beta_2 T \log(1/\gamma)$ without $+ 1$. -/
theorem ar_prediction_regret_le_of_two_le_k {γ ε M D_r : ℝ} {p k T : ℕ} (hk : 0 < k) (hk2 : 2 ≤ k)
    {S_init : Fin k → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ} {S : ℕ → Matrix n (Fin p × n) ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hr : HasBoundedTarget D_r p T r)
    (hS : HasBoundedMultiStep p M T S) (hreal : IsFullARTrajectory p T S r)
    (hinit : ∀ i : Fin k, S_init i ∈ boundedOpBall M) :
    rlsMultiPredError γ ε M p k hk T S_init r ≤
      (2 * rlsBeta1 (Fintype.card n) p M ε D_r γ / (1 - γ)) * multiStepPathLengthFrob p k T S +
        rlsBeta2 (Fintype.card n) p M D_r * (T : ℝ) * Real.log (1 / γ) +
        (k : ℝ) * rlsBeta3 (Fintype.card n) p M D_r * Real.log (1 / (1 - γ)) +
        (k : ℝ) * rlsBeta4Repaired (Fintype.card n) p M ε D_r γ := by
  linarith [ar_pred_const_of_le hk hγ0 hγ1 hε hr hS hreal hinit
      (show ((T + 2 - k : ℕ) : ℝ) ≤ (T : ℝ) by exact_mod_cast (show T + 2 - k ≤ T by omega)),
    ar_beta1_mul_le γ ε M D_r p k T hk S hγ0 hγ1 hε (hasBoundedMultiStep_iff.mp hS).1]
end MultiStepRLS

end Papers.arxiv_2402_10036
end
