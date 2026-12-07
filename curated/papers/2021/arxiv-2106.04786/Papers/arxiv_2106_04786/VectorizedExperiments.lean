module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmVec
public import Papers.arxiv_2106_04786.FullConvergence
public import Papers.arxiv_2106_04786.NumericalExperiments

import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Symmetric Vectorization Pullback and Concrete Algorithm Trajectory

Formalization of the symmetric matrix vectorization into $\mathbb{R}^{(n^2 + n)/2}$ for the
numerical test problems in Section 6 (`Sec:NumExp`, lines 898–930) of O. P. Ferreira,
M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection method"*
(`arXiv:2106.04786v1`), together with an explicit trajectory on $\mathbb{R}^2$ instantiating the
convergence hypotheses of Sections 3–5, proved under standard Lean axioms:

- **Isometric symmetric vectorization (`svecEuclideanEquiv`)**: linear isometric equivalence from
  `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` to
  `EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`, preserving norms, inner products, and the
  safeguarded Barzilai–Borwein spectral stepsize (`spectralBBAlpha_svecEuclideanEquiv`).
- **Vectorized test problem formulations (`expObjFunVec`, `problemISetVec`,
  `unitTraceSpectrahedronVec`)**: smoothness of `expObjFunVec`, closedness, convexity, and
  compactness of both feasible sets, nonemptiness of `unitTraceSpectrahedronVec`, and an $n = 2$
  instance (`exists_problemII_fin2_witness`).
- **Concrete trajectory instantiation (`exists_nondegenerate_algRun_witness`)**: infinite run on
  $C = [0, 1]^2 \subsetneq \mathbb{R}^2$ with strict interior bounds $\zeta_{\min} < \zeta_k < 1$,
  non-diagonal Loewner-antitone scaling matrices $D_k \in \mathcal{D}_4$, strictly inexact
  $\mathcal{R}$-projections, summable $\nu_k > 0$, and full convergence $x^k \to x^*$.

## Main declarations

- `Papers.arxiv_2106_04786.svecEuclideanEquiv`,
  `Papers.arxiv_2106_04786.svecEuclideanEquiv_norm_map`,
  `Papers.arxiv_2106_04786.svecEuclideanEquiv_inner_map`,
  `Papers.arxiv_2106_04786.spectralBBAlpha_svecEuclideanEquiv`,
  `Papers.arxiv_2106_04786.expObjFunVec`, `Papers.arxiv_2106_04786.expObjFunVec_def`,
  `Papers.arxiv_2106_04786.differentiable_expObjFunVec`,
  `Papers.arxiv_2106_04786.problemISetVec`, `Papers.arxiv_2106_04786.isClosed_problemISetVec`,
  `Papers.arxiv_2106_04786.convex_problemISetVec`,
  `Papers.arxiv_2106_04786.isCompact_problemISetVec`,
  `Papers.arxiv_2106_04786.unitTraceSpectrahedronVec`,
  `Papers.arxiv_2106_04786.isCompact_unitTraceSpectrahedronVec`,
  `Papers.arxiv_2106_04786.convex_unitTraceSpectrahedronVec`,
  `Papers.arxiv_2106_04786.unitTraceSpectrahedronVec_nonempty`,
  `Papers.arxiv_2106_04786.exists_problemII_fin2_witness`,
  `Papers.arxiv_2106_04786.exists_nondegenerate_algRun_witness`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 6
  (`SGPMNonMon4Junho2021.tex:898–930`, spectral BB rule at lines 917–923) and Sections 3–5
  (Algorithm 2 at lines 406–480, Eq. (17) at line 412).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

/-! ### 1. Symmetric Vectorization Pullback to `EuclideanSpace ℝ (Fin (n * (n + 1) / 2))` -/

section SvecPullback

/-- Linear isometric equivalence identifying the symmetric matrix submodule
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` equipped with the Frobenius inner product
with `EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`. -/
@[nolint defsWithUnderscore]
noncomputable def svecEuclideanEquiv (n : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n * (n + 1) / 2)) :=
  Matrix.svecEquiv.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Fintype.equivFinOfCardEq (TauCeti.card_upperTriangle n)))

/-- `svecEuclideanEquiv n` preserves Euclidean and Frobenius norms. -/
theorem svecEuclideanEquiv_norm_map (n : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ‖svecEuclideanEquiv n A‖ = ‖A‖ := (svecEuclideanEquiv n).norm_map A

/-- `svecEuclideanEquiv n` preserves real inner products:
`⟪svecEuclideanEquiv n X, svecEuclideanEquiv n Y⟫_ℝ = ⟪X, Y⟫_ℝ`. -/
theorem svecEuclideanEquiv_inner_map (n : ℕ)
    (X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ⟪svecEuclideanEquiv n X, svecEuclideanEquiv n Y⟫_ℝ = ⟪X, Y⟫_ℝ :=
  (svecEuclideanEquiv n).inner_map_map X Y

/-- Isometric invariance of the safeguarded Barzilai–Borwein spectral stepsize under
`svecEuclideanEquiv`: the vectorized formulation on `EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`
yields the exact same spectral stepsize as the symmetric matrix formulation. -/
@[simp]
theorem spectralBBAlpha_svecEuclideanEquiv (n : ℕ) (p : InexProjSGPParameters)
    (S Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    spectralBBAlpha p (svecEuclideanEquiv n S) (svecEuclideanEquiv n Y) =
      spectralBBAlpha p S Y := by
  simp only [spectralBBAlpha_def p, svecEuclideanEquiv_inner_map]

/-- Pulled-back least-squares plus Rosenbrock matrix objective on
`EuclideanSpace ℝ (Fin (n * (n + 1) / 2))` via `(svecEuclideanEquiv n).symm`. -/
@[nolint defsWithUnderscore]
noncomputable def expObjFunVec {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin (n * (n + 1) / 2))) : ℝ :=
  expObjFun A B c ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ)

/-- Unapplied definitional formula for `expObjFunVec`. -/
theorem expObjFunVec_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    expObjFunVec A B c =
      fun v ↦ expObjFun A B c ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Pointwise evaluation formula for `expObjFunVec`. -/
@[simp, grind =]
theorem expObjFunVec_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin (n * (n + 1) / 2))) :
    expObjFunVec A B c v =
      expObjFun A B c ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Pulled-back box-constrained symmetric diagonally dominant feasible set in
`EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`. -/
@[nolint defsWithUnderscore]
def problemISetVec {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin (n * (n + 1) / 2))) :=
  {v | ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ) ∈ problemISet L U}

/-- Membership characterization for `problemISetVec`. -/
@[simp, grind =]
theorem mem_problemISetVec_iff {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin (n * (n + 1) / 2))} :
    v ∈ problemISetVec L U ↔
      ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ) ∈ problemISet L U := by rfl

/-- Pulled-back unit-trace spectrahedron feasible set in
`EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`. -/
@[nolint defsWithUnderscore]
def unitTraceSpectrahedronVec (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin (n * (n + 1) / 2))) :=
  {v | ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ) ∈ unitTraceSpectrahedron n}

/-- Membership characterization for `unitTraceSpectrahedronVec`. -/
@[simp, grind =]
theorem mem_unitTraceSpectrahedronVec_iff {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n * (n + 1) / 2))} :
    v ∈ unitTraceSpectrahedronVec n ↔
      ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ) ∈ unitTraceSpectrahedron n := by
  rfl

private lemma continuous_symmMatrix_coe (n : ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (n * (n + 1) / 2)) ↦
      ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ)) :=
  (continuous_subtype_val :
    Continuous fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      (X : Matrix (Fin n) (Fin n) ℝ)).comp (svecEuclideanEquiv n).symm.continuous

private lemma isCompact_svecSymm_preimage {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hS : IsCompact S) :
    IsCompact {v : EuclideanSpace ℝ (Fin (n * (n + 1) / 2)) |
      ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ) ∈ S} := by
  have heq : {v : EuclideanSpace ℝ (Fin (n * (n + 1) / 2)) |
      ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ) ∈ S} =
      svecEuclideanEquiv n ''
        {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
          (X : Matrix (Fin n) (Fin n) ℝ) ∈ S} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hv ↦
        ⟨(svecEuclideanEquiv n).symm v, hv, (svecEuclideanEquiv n).apply_symm_apply v⟩,
      by rintro ⟨X, hX, rfl⟩; simpa only [(svecEuclideanEquiv n).symm_apply_apply] using hX⟩
  rw [heq]
  have hclosed : IsClosed (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
      Set (Matrix (Fin n) (Fin n) ℝ)) := by
    rw [show (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
        Set (Matrix (Fin n) (Fin n) ℝ)) = {X | Xᴴ = X} by ext; rfl]
    exact isClosed_eq
      (continuous_id : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X)).matrix_conjTranspose
      continuous_id
  exact (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hS).image
    (svecEuclideanEquiv n).continuous

/-- The vectorized objective `expObjFunVec A B c` is differentiable everywhere on
`EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`. -/
theorem differentiable_expObjFunVec {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    Differentiable ℝ (expObjFunVec A B c) := by
  open scoped Matrix.Norms.Frobenius in
  let L : EuclideanSpace ℝ (Fin (n * (n + 1) / 2)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun v ↦ ((svecEuclideanEquiv n).symm v : Matrix (Fin n) (Fin n) ℝ)
      map_add' := fun u v ↦ by simp only [map_add, Submodule.coe_add]
      map_smul' := fun r v ↦ by simp only [LinearIsometryEquiv.map_smul, Submodule.coe_smul]; rfl
      cont := continuous_symmMatrix_coe n }
  exact (differentiable_expObjFun A B c).comp L.differentiable

/-- The vectorized box-constrained symmetric diagonally dominant set `problemISetVec L U` is
closed in `EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`. -/
theorem isClosed_problemISetVec {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    IsClosed (problemISetVec L U) :=
  (isClosed_problemISet L U).preimage (continuous_symmMatrix_coe n)

/-- The vectorized box-constrained symmetric diagonally dominant set `problemISetVec L U` is
convex over `ℝ`. -/
theorem convex_problemISetVec {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (problemISetVec L U) := by
  intro u hu v hv a b ha hb hab
  rw [mem_problemISetVec_iff, map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul]
  exact convex_problemISet L U hu hv ha hb hab

/-- The vectorized box-constrained symmetric diagonally dominant set `problemISetVec L U` is
compact in `EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`. -/
theorem isCompact_problemISetVec {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ) :
    IsCompact (problemISetVec L U) :=
  isCompact_svecSymm_preimage (isCompact_problemISet L U)

/-- The vectorized unit-trace spectrahedron `unitTraceSpectrahedronVec n` is compact in
`EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`. -/
theorem isCompact_unitTraceSpectrahedronVec (n : ℕ) :
    IsCompact (unitTraceSpectrahedronVec n) :=
  isCompact_svecSymm_preimage (isCompact_unitTraceSpectrahedron n)

/-- The vectorized unit-trace spectrahedron `unitTraceSpectrahedronVec n` is convex over `ℝ`. -/
theorem convex_unitTraceSpectrahedronVec (n : ℕ) :
    Convex ℝ (unitTraceSpectrahedronVec n) := by
  intro u hu v hv a b ha hb hab
  rw [mem_unitTraceSpectrahedronVec_iff, map_add, map_smul, map_smul, Submodule.coe_add,
    Submodule.coe_smul, Submodule.coe_smul]
  exact convex_unitTraceSpectrahedron n hu hv ha hb hab

/-- For every `n ≥ 1`, `unitTraceSpectrahedronVec n` is nonempty. -/
theorem unitTraceSpectrahedronVec_nonempty (n : ℕ) [NeZero n] :
    (unitTraceSpectrahedronVec n).Nonempty := by
  have hsymm : (((1 : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  let X0 : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    ⟨((1 : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ),
      Matrix.isHermitian_iff_isSelfAdjoint.mp hsymm⟩
  refine ⟨svecEuclideanEquiv n X0, ?_⟩
  rw [mem_unitTraceSpectrahedronVec_iff, (svecEuclideanEquiv n).symm_apply_apply,
    mem_unitTraceSpectrahedron_iff]
  refine ⟨Matrix.PosSemidef.one.smul (div_nonneg zero_le_one (Nat.cast_nonneg n)), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn]

/-- Concrete `2 × 2` test instance certifying simultaneous feasibility of `(1 / 2) • 1` in both
`unitTraceSpectrahedron 2` and `problemISet 0 1`, together with compactness, convexity, and
nonemptiness of `unitTraceSpectrahedronVec 2` in `EuclideanSpace ℝ (Fin 3)` and differentiability
of `expObjFunVec`. -/
theorem exists_problemII_fin2_witness :
    let X0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
    (X0 ∈ unitTraceSpectrahedron 2) ∧
    (X0 ∈ problemISet 0 1) ∧
    IsCompact (unitTraceSpectrahedronVec 2) ∧
    Convex ℝ (unitTraceSpectrahedronVec 2) ∧
    (unitTraceSpectrahedronVec 2).Nonempty ∧
    Differentiable ℝ (expObjFunVec (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 10) := by
  dsimp only
  let X0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
  have hX0_eq : X0 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X0]
  have hX0_spec : X0 ∈ unitTraceSpectrahedron 2 := by
    rw [hX0_eq, mem_unitTraceSpectrahedron_iff]
    refine ⟨Matrix.PosSemidef.one.smul (by norm_num), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hX0_probI : X0 ∈ problemISet (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    rw [mem_problemISet_iff, mem_sddPlusSet_iff]
    refine ⟨⟨by rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [X0],
      fun i ↦ by fin_cases i <;> simp [X0]⟩, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [X0] <;> norm_num
  exact ⟨hX0_spec, hX0_probI, isCompact_unitTraceSpectrahedronVec 2,
    convex_unitTraceSpectrahedronVec 2, unitTraceSpectrahedronVec_nonempty 2,
    differentiable_expObjFunVec (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 10⟩

end SvecPullback

/-! ### 2. Concrete Execution Trajectory with Non-Diagonal Scaling and Inexact Projections -/

section NonVacuityWitness

private noncomputable def witnessVec (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀, x₁]

private lemma witnessVec_eq_add_smul {x₀ x₁ w₀ w₁ : ℝ} :
    witnessVec w₀ w₁ = witnessVec x₀ x₁ + (1 : ℝ) • (witnessVec w₀ w₁ - witnessVec x₀ x₁) := by
  rw [one_smul]; abel

private def witnessBoxSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}

private noncomputable def witnessQuadObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

private noncomputable def witnessParams : InexProjSGPParameters :=
  { sigma := 1 / 4, zetaMin := 1 / 4, deltaMin := 1 / 4, omegaLo := 1 / 4,
    omegaHi := 1 / 2, alphaMin := 1, alphaMax := 2, mu := 4 }

private noncomputable def witnessScalingMat (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 2 : ℝ) + 1 / (8 * ((k : ℝ) + 1)), (1 / 4 : ℝ)],
    ![(1 / 4 : ℝ), (3 / 2 : ℝ) + 1 / (8 * ((k : ℝ) + 1))]]

private noncomputable def witnessTraj : InexProjSGPTrajectory 2 :=
  { x := fun k ↦ witnessVec ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ k)
    w := fun k ↦ witnessVec ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ (k + 1))
    alpha := fun _ ↦ 1, zeta := fun _ ↦ 1 / 2, D := witnessScalingMat
    tau := fun _ ↦ 1, delta := fun _ ↦ 1 / 4, nu := fun k ↦ (1 / 2 : ℝ) ^ (2 * k + 3)
    backtrackCount := fun _ ↦ 0, tauPrev := fun _ ↦ 1 }

private lemma witnessBoxSet_props :
    witnessBoxSet.Nonempty ∧ IsClosed witnessBoxSet ∧ Convex ℝ witnessBoxSet ∧
      Bornology.IsBounded witnessBoxSet ∧ witnessBoxSet ≠ Set.univ := by
  have hC_ne : witnessBoxSet.Nonempty := ⟨0, fun i ↦ by fin_cases i <;> simp⟩
  have hC_closed : IsClosed witnessBoxSet := by
    rw [show witnessBoxSet = ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x i ∧ x i ≤ 1} by
      ext x; simp [witnessBoxSet]]
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i := PiLp.continuous_apply 2 _ i
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hC_conv : Convex ℝ witnessBoxSet := by
    intro x hx y hy a b ha hb hab i
    simp only [witnessBoxSet, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mem_Icc] at hx hy ⊢
    exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩
  have hC_bdd : Bornology.IsBounded witnessBoxSet := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt 2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 := hx 0; have h1 := hx 1; rw [mem_Icc] at h0 h1
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith
  have hC_ne_univ : witnessBoxSet ≠ Set.univ := fun h ↦ by
    have h0 := ((h ▸ Set.mem_univ (witnessVec 2 0) : witnessVec 2 0 ∈ witnessBoxSet) 0).2
    norm_num [witnessVec] at h0
  exact ⟨hC_ne, hC_closed, hC_conv, hC_bdd, hC_ne_univ⟩

private lemma hasGradientAt_witnessQuadObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessQuadObj x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf2 : HasFDerivAt witnessQuadObj ((1 / 2 : ℝ) • (2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  convert hf2 using 1
  ext v
  simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply]
  ring

private lemma gradient_witnessQuadObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessQuadObj x = x := (hasGradientAt_witnessQuadObj x).gradient

private lemma witnessQuadObj_props :
    Differentiable ℝ witnessQuadObj ∧ Continuous (gradient witnessQuadObj) ∧
      ConvexOn ℝ witnessBoxSet witnessQuadObj ∧
      (∀ x ∈ witnessBoxSet, ∀ y ∈ witnessBoxSet,
        ‖gradient witnessQuadObj x - gradient witnessQuadObj y‖ ≤ 1 * ‖x - y‖) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ solutionSet witnessQuadObj witnessBoxSet := by
  have hf_diff : Differentiable ℝ witnessQuadObj :=
    fun x ↦ (hasGradientAt_witnessQuadObj x).differentiableAt
  have hf_grad_cont : Continuous (gradient witnessQuadObj) := by
    rw [show gradient witnessQuadObj = id from funext gradient_witnessQuadObj]
    exact continuous_id
  have hf_conv : ConvexOn ℝ witnessBoxSet witnessQuadObj := by
    rw [convexOn_iff_forall_le_sub_inner_gradient witnessBoxSet_props.2.2.1 fun z _ ↦ hf_diff z]
    intro x _ y _
    rw [gradient_witnessQuadObj x]
    have hid : (1 / 2 : ℝ) * ‖y‖ ^ 2 - ((1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y - x⟫_ℝ) =
        (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
      ring
    dsimp only [witnessQuadObj]; linarith [sq_nonneg ‖y - x‖]
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ solutionSet witnessQuadObj witnessBoxSet := by
    refine mem_solutionSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp, isMinOn_iff.mpr fun y _ ↦ ?_⟩
    simp only [witnessQuadObj, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  exact ⟨hf_diff, hf_grad_cont, hf_conv,
    fun x _ y _ ↦ by rw [gradient_witnessQuadObj, gradient_witnessQuadObj, one_mul], hx0⟩

private lemma witnessScalingMat_props :
    (∀ k, (witnessScalingMat k).IsSymm) ∧ (∀ k, witnessScalingMat k ∈ scaledMatrixSet 2 4) ∧
      (∀ k, witnessScalingMat (k + 1) ≤ witnessScalingMat k) ∧
      (∃ k, witnessScalingMat k ≠ Matrix.diagonal (fun i ↦ witnessScalingMat k i i)) ∧
      (∀ k (v : EuclideanSpace ℝ (Fin 2)),
        (witnessScalingMat k).toEuclideanLin ((witnessScalingMat k)⁻¹.toEuclideanLin v) = v) := by
  have hD_symm : ∀ k, (witnessScalingMat k).IsSymm := fun k ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hD_mem : ∀ k, witnessScalingMat k ∈ scaledMatrixSet 2 4 := fun k ↦ by
    rw [mem_scaledMatrixSet_iff]
    have hk_ge : (8 : ℝ) ≤ 8 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have heps_pos : 0 < 1 / (8 * ((k : ℝ) + 1)) := by positivity
    have heps_le : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 :=
      (one_div_le_one_div_of_le (by norm_num) hk_ge).trans_eq (by ring)
    refine ⟨?_, ?_⟩ <;> rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    · refine ⟨Matrix.isHermitian_iff_isSymm.mpr
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessScalingMat]), fun v ↦ ?_⟩
      simp only [star_trivial]
      have hid : v ⬝ᵥ (witnessScalingMat k - (4 : ℝ)⁻¹ • 1) *ᵥ v =
          ((5 / 4 : ℝ) + 1 / (8 * ((k : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2) +
            (1 / 2 : ℝ) * v 0 * v 1 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, witnessScalingMat]; norm_num; ring
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
    · refine ⟨Matrix.isHermitian_iff_isSymm.mpr
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessScalingMat]), fun v ↦ ?_⟩
      simp only [star_trivial]
      have hid : v ⬝ᵥ ((4 : ℝ) • 1 - witnessScalingMat k) *ᵥ v =
          ((5 / 2 : ℝ) - 1 / (8 * ((k : ℝ) + 1))) * (v 0 ^ 2 + v 1 ^ 2) -
            (1 / 2 : ℝ) * v 0 * v 1 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, witnessScalingMat]; norm_num; ring
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hD_anti : ∀ k, witnessScalingMat (k + 1) ≤ witnessScalingMat k := fun k ↦ by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessScalingMat]), fun v ↦ ?_⟩
    have hle : 1 / (8 * (((k + 1 : ℕ) : ℝ) + 1)) ≤ 1 / (8 * ((k : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    have hid : v ⬝ᵥ (witnessScalingMat k - witnessScalingMat (k + 1)) *ᵥ v =
        (1 / (8 * ((k : ℝ) + 1)) - 1 / (8 * (((k + 1 : ℕ) : ℝ) + 1))) *
          (v 0 ^ 2 + v 1 ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Fin.sum_univ_two,
        witnessScalingMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    simp only [star_trivial, hid]
    exact mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hD_nondiag : ∃ k,
      witnessScalingMat k ≠ Matrix.diagonal (fun i ↦ witnessScalingMat k i i) :=
    ⟨0, fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [witnessScalingMat] at h01⟩
  have hD_inv : ∀ k (v : EuclideanSpace ℝ (Fin 2)),
      (witnessScalingMat k).toEuclideanLin ((witnessScalingMat k)⁻¹.toEuclideanLin v) = v :=
    fun k v ↦ by
      have hpos := posDef_of_mem_scaledMatrixSet (by norm_num) (hD_mem k)
      have hmul : witnessScalingMat k * (witnessScalingMat k)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit)
      rw [← Matrix.mul_toEuclideanLin_apply, hmul]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  exact ⟨hD_symm, hD_mem, hD_anti, hD_nondiag, hD_inv⟩

private lemma witnessTraj_x_mem (k : ℕ) : witnessTraj.x k ∈ witnessBoxSet := fun i ↦ by
  fin_cases i <;> exact ⟨(pow_pos (by norm_num) k).le, pow_le_one₀ (by norm_num) (by norm_num)⟩

private lemma witnessTraj_mem_inexactProjR (k : ℕ) :
    witnessTraj.w k ∈ inexactProjR witnessBoxSet (witnessTraj.D k)
      ((1 - witnessTraj.zeta k) / 2) (witnessTraj.x k)
      (witnessTraj.x k - witnessTraj.alpha k •
        (witnessTraj.D k)⁻¹.toEuclideanLin (gradient witnessQuadObj (witnessTraj.x k))) := by
  obtain ⟨hD_symm, hD_mem, -, -, hD_inv⟩ := witnessScalingMat_props
  have hx0_val : ∀ m, witnessTraj.x m 0 = (1 / 2 : ℝ) ^ m := fun _ ↦ rfl
  have hx1_val : ∀ m, witnessTraj.x m 1 = (1 / 2 : ℝ) ^ m := fun _ ↦ rfl
  have hw_eq : witnessTraj.w k = witnessTraj.x (k + 1) := rfl
  refine mem_inexactProjR_iff.mpr ⟨hw_eq ▸ witnessTraj_x_mem (k + 1), fun y hy ↦ ?_⟩
  change ⟪(witnessScalingMat k).toEuclideanLin
      ((witnessTraj.x k - (1 : ℝ) • (witnessScalingMat k)⁻¹.toEuclideanLin
        (gradient witnessQuadObj (witnessTraj.x k))) - witnessTraj.w k),
      y - witnessTraj.w k⟫_ℝ ≤
    ((1 - (1 / 2 : ℝ)) / 2) *
      Matrix.weightedNorm (witnessScalingMat k) (witnessTraj.w k - witnessTraj.x k) ^ 2
  rw [one_smul, gradient_witnessQuadObj,
    show witnessTraj.x k - (witnessScalingMat k)⁻¹.toEuclideanLin (witnessTraj.x k) -
        witnessTraj.w k = (witnessTraj.x k - witnessTraj.w k) -
        (witnessScalingMat k)⁻¹.toEuclideanLin (witnessTraj.x k) by abel,
    map_sub, hD_inv]
  set t : ℝ := (1 / 2 : ℝ) ^ k
  have ht_pos : 0 < t := pow_pos (by norm_num) k
  have hk_ge : (8 : ℝ) ≤ 8 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have heps_pos : 0 < 1 / (8 * ((k : ℝ) + 1)) := by positivity
  have heps_le : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 :=
    (one_div_le_one_div_of_le (by norm_num) hk_ge).trans_eq (by ring)
  set r : ℝ := 7 / 4 + 1 / (8 * ((k : ℝ) + 1))
  set c : ℝ := 1 - r / 2
  have hc_pos : 0 < c := by dsimp only [c, r]; linarith
  have hc_le : c ≤ 1 / 8 := by dsimp only [c, r]; linarith
  have hlhs_val : ⟪(witnessScalingMat k).toEuclideanLin (witnessTraj.x k - witnessTraj.w k) -
      witnessTraj.x k, y - witnessTraj.w k⟫_ℝ = -c * t * ((y 0 - t / 2) + (y 1 - t / 2)) := by
    rw [inner_sub_left]
    have h1 : ⟪(witnessScalingMat k).toEuclideanLin (witnessTraj.x k - witnessTraj.w k),
        y - witnessTraj.w k⟫_ℝ = (r / 2) * t * ((y 0 - t / 2) + (y 1 - t / 2)) := by
      rw [real_inner_comm, Matrix.inner_toEuclideanLin_comm_of_isSymm (hD_symm k),
        Matrix.inner_toEuclideanLin_eq_inner_transpose, (hD_symm k).eq]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
        hw_eq, hx0_val, hx1_val, witnessScalingMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, pow_succ]
      dsimp only [t, r]; ring
    have h2 : ⟪witnessTraj.x k, y - witnessTraj.w k⟫_ℝ = t * ((y 0 - t / 2) + (y 1 - t / 2)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        PiLp.sub_apply, hw_eq, hx0_val, hx1_val, pow_succ]; dsimp only [t]; ring
    rw [h1, h2]; dsimp only [c]; ring
  have hlhs_le : ⟪(witnessScalingMat k).toEuclideanLin (witnessTraj.x k - witnessTraj.w k) -
      witnessTraj.x k, y - witnessTraj.w k⟫_ℝ ≤ (1 / 8 : ℝ) * t ^ 2 := by
    rw [hlhs_val]
    have hsum_ge : -t ≤ (y 0 - t / 2) + (y 1 - t / 2) := by linarith [(hy 0).1, (hy 1).1]
    have hct_nn : 0 ≤ c * t := mul_nonneg hc_pos.le ht_pos.le
    exact (by nlinarith : -c * t * ((y 0 - t / 2) + (y 1 - t / 2)) ≤ c * t ^ 2).trans
      (mul_le_mul_of_nonneg_right hc_le (sq_nonneg t))
  have hwn_val : Matrix.weightedNorm (witnessScalingMat k)
      (witnessTraj.w k - witnessTraj.x k) ^ 2 = (r / 2) * t ^ 2 := by
    have hpsd := (posDef_of_mem_scaledMatrixSet (by norm_num) (hD_mem k)).posSemidef
    rw [Matrix.weightedNorm_sq_of_posSemidef hpsd,
      Matrix.inner_toEuclideanLin_eq_inner_transpose, (hD_symm k).eq]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
      hw_eq, hx0_val, hx1_val, witnessScalingMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, pow_succ]
    dsimp only [t, r]; ring
  have hr_lo : (7 / 4 : ℝ) ≤ r := by dsimp only [r]; linarith
  rw [hwn_val]
  exact hlhs_le.trans (by nlinarith [sq_nonneg t])

private lemma witnessTraj_ne_exactProj :
    ∃ k, witnessTraj.w k ≠ exactProj witnessBoxSet (witnessTraj.D k)
      (witnessTraj.x k - witnessTraj.alpha k •
        (witnessTraj.D k)⁻¹.toEuclideanLin (gradient witnessQuadObj (witnessTraj.x k))) := by
  obtain ⟨hC_ne, hC_closed, hC_conv, -, -⟩ := witnessBoxSet_props
  obtain ⟨-, hD_mem, -, -, hD_inv⟩ := witnessScalingMat_props
  refine ⟨0, fun heq ↦ ?_⟩
  have hvi := (exactProj_eq_iff_vi (by norm_num) (hD_mem 0) hC_ne hC_closed hC_conv _
    (witnessTraj.w 0)).mp heq
  have h0 := hvi.2 0 (fun i ↦ by fin_cases i <;> simp)
  change ⟪(witnessScalingMat 0).toEuclideanLin
      ((witnessTraj.x 0 - (1 : ℝ) • (witnessScalingMat 0)⁻¹.toEuclideanLin
        (gradient witnessQuadObj (witnessTraj.x 0))) - witnessTraj.w 0),
      0 - witnessTraj.w 0⟫_ℝ ≤ 0 at h0
  rw [one_smul, gradient_witnessQuadObj,
    show witnessTraj.x 0 - (witnessScalingMat 0)⁻¹.toEuclideanLin (witnessTraj.x 0) -
        witnessTraj.w 0 = (witnessTraj.x 0 - witnessTraj.w 0) -
        (witnessScalingMat 0)⁻¹.toEuclideanLin (witnessTraj.x 0) by abel,
    map_sub, hD_inv, inner_sub_left] at h0
  have hcalc : ⟪(witnessScalingMat 0).toEuclideanLin (witnessTraj.x 0 - witnessTraj.w 0),
      0 - witnessTraj.w 0⟫_ℝ - ⟪witnessTraj.x 0, 0 - witnessTraj.w 0⟫_ℝ = 1 / 16 := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
      PiLp.zero_apply, witnessTraj, witnessVec, witnessScalingMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  linarith

private lemma witnessTraj_isAlgRun :
    witnessTraj.IsAlgRun witnessQuadObj witnessBoxSet witnessParams := by
  obtain ⟨hC_ne, hC_closed, hC_conv, -, -⟩ := witnessBoxSet_props
  have hD_mem := witnessScalingMat_props.2.1
  have hp : witnessParams.IsAdmissible := by
    rw [InexProjSGPParameters.isAdmissible_iff]; norm_num [witnessParams]
  have hx0_val : ∀ k, witnessTraj.x k 0 = (1 / 2 : ℝ) ^ k := fun _ ↦ rfl
  have hx1_val : ∀ k, witnessTraj.x k 1 = (1 / 2 : ℝ) ^ k := fun _ ↦ rfl
  have hw_eq : ∀ k, witnessTraj.w k = witnessTraj.x (k + 1) := fun _ ↦ rfl
  rw [InexProjSGPTrajectory.isAlgRun_iff]
  refine ⟨hp, witnessTraj_x_mem 0, by norm_num [witnessTraj], fun k ↦ ?_⟩
  have hgrad_inner : ⟪gradient witnessQuadObj (witnessTraj.x k),
      witnessTraj.w k - witnessTraj.x k⟫_ℝ = -(1 / 2 : ℝ) ^ (2 * k) := by
    rw [gradient_witnessQuadObj]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      PiLp.sub_apply, hw_eq, hx0_val, hx1_val, pow_succ]
    calc ((1 / 2 : ℝ) ^ k * (1 / 2) - (1 / 2) ^ k) * (1 / 2 : ℝ) ^ k +
          ((1 / 2 : ℝ) ^ k * (1 / 2) - (1 / 2) ^ k) * (1 / 2 : ℝ) ^ k
        = -((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by ring
      _ = -(1 / 2 : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
  have hfxk : ∀ m, witnessQuadObj (witnessTraj.x m) = (1 / 2 : ℝ) ^ (2 * m) := fun m ↦ by
    dsimp only [witnessQuadObj]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx0_val, hx1_val]
    simp only [Real.norm_eq_abs, sq_abs]; rw [mul_comm 2 m, pow_mul]; ring
  have hfxk1 : witnessQuadObj (witnessTraj.x (k + 1)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * k) := by
    rw [hfxk (k + 1), show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
  have hw_ne : witnessTraj.w k ≠ witnessTraj.x k := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hw_eq, hx0_val, hx0_val, pow_succ] at h0
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  rw [InexProjSGPTrajectory.isStep_iff, InexProjSGPTrajectory.isStep1_iff]
  refine ⟨⟨by norm_num [witnessParams, witnessTraj], by norm_num [witnessParams, witnessTraj],
    by norm_num [witnessParams, witnessTraj], by norm_num [witnessParams, witnessTraj],
    hD_mem k, ?_⟩, hw_ne, by norm_num [witnessTraj], by norm_num [witnessTraj],
    by norm_num [witnessTraj], fun _ ↦ rfl, fun hlt ↦ absurd hlt (by simp [witnessTraj]),
    ?_, ?_, by norm_num [witnessParams, witnessTraj], by norm_num [witnessParams, witnessTraj],
    by dsimp only [witnessTraj]; positivity, ?_⟩
  · exact inexactProjR_subset_inexactProjP (by norm_num [witnessParams]) (hD_mem k) hC_ne
      hC_closed hC_conv (witnessTraj_x_mem k) _ (by norm_num [witnessTraj])
      (by norm_num [witnessTraj]) (by norm_num [witnessTraj]) (witnessTraj_mem_inexactProjR k)
  · have hx_add : witnessTraj.x k + witnessTraj.tau k • (witnessTraj.w k - witnessTraj.x k) =
        witnessTraj.x (k + 1) := by
      simp only [witnessTraj]; exact witnessVec_eq_add_smul.symm
    rw [hx_add, hfxk k, hfxk1, hgrad_inner]; dsimp only [witnessParams, witnessTraj]
    rw [show (1 / 2 : ℝ) ^ (2 * k + 3) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (2 * k) by
      rw [pow_add]; ring]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (2 * k)]
  · simp only [witnessTraj]; exact witnessVec_eq_add_smul
  · rw [hfxk k, hfxk1]; dsimp only [witnessTraj]
    rw [show (1 / 2 : ℝ) ^ (2 * (k + 1) + 3) = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (2 * k) by
        rw [show 2 * (k + 1) + 3 = 2 * k + 5 by omega, pow_add]; ring,
      show (1 / 2 : ℝ) ^ (2 * k + 3) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (2 * k) by
        rw [pow_add]; ring]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (2 * k)]

/-- Concrete execution trajectory on `EuclideanSpace ℝ (Fin 2)` over the bounded closed convex
proper subset $C = [0, 1] \times [0, 1] \subsetneq \mathbb{R}^2$ for the smooth convex objective
$f(x) = \frac{1}{2} \|x\|^2$ with $1$-Lipschitz gradient and unique minimizer $x^* = (0, 0)$:
exhibits admissible parameters ($\mu = 4$, $\sigma = 1/4$, $\delta_{\min} = 1/4$,
$\zeta_{\min} = 1/4$), strict interior forcing parameters $\zeta_{\min} < \zeta_k < 1$, strictly
varying non-diagonal Loewner-antitone scaling matrices $D_k \in \mathcal{D}_4$
($D_{k+1} \le D_k$), strictly inexact projections $w^k \neq \mathcal{P}_C^{D_k}(z^k)$ belonging
to $\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}(x^k, z^k)$, strictly positive summable non-monotonicity
tolerances $\nu_k > 0$, and full iterate convergence $x^k \to x^*$. -/
theorem exists_nondegenerate_algRun_witness :
    ∃ (p : InexProjSGPParameters) (traj : InexProjSGPTrajectory 2)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (C : Set (EuclideanSpace ℝ (Fin 2)))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Bornology.IsBounded C ∧
      C ≠ Set.univ ∧ ConvexOn ℝ C f ∧ Differentiable ℝ f ∧ Continuous (gradient f) ∧
      (∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ 1 * ‖x - y‖) ∧
      xStar ∈ solutionSet f C ∧
      traj.IsAlgRun f C p ∧
      (∀ k, p.zetaMin < traj.zeta k ∧ traj.zeta k < 1) ∧
      (∀ k, 0 < traj.nu k) ∧ Summable traj.nu ∧
      (∀ k, traj.D (k + 1) ≤ traj.D k) ∧
      (∃ k, traj.D k ≠ Matrix.diagonal (fun i ↦ traj.D k i i)) ∧
      (∀ k, traj.w k ∈ inexactProjR C (traj.D k) ((1 - traj.zeta k) / 2) (traj.x k)
        (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k)))) ∧
      (∃ k, traj.w k ≠ exactProj C (traj.D k)
        (traj.x k - traj.alpha k • (traj.D k)⁻¹.toEuclideanLin (gradient f (traj.x k)))) ∧
      Tendsto traj.x atTop (𝓝 xStar) := by
  obtain ⟨hC_ne, hC_closed, hC_conv, hC_bdd, hC_ne_univ⟩ := witnessBoxSet_props
  obtain ⟨hf_diff, hf_grad_cont, hf_conv, hf_lip, hxStar_mem⟩ := witnessQuadObj_props
  obtain ⟨-, -, hD_anti, hD_nondiag, -⟩ := witnessScalingMat_props
  have hnu_sum : Summable witnessTraj.nu := by
    have heq : witnessTraj.nu = fun k ↦ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := funext fun k ↦ by
      dsimp only [witnessTraj]; rw [pow_add, pow_mul]; norm_num; ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hlim : Tendsto witnessTraj.x atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
    obtain ⟨xBar, hxBar_sol, hxBar_lim⟩ :=
      tendsto_solutionSet_of_solutionSet_nonempty witnessTraj_isAlgRun hC_ne hC_closed hC_conv
        hf_diff hf_grad_cont hf_conv witnessTraj_mem_inexactProjR hnu_sum (fun _ ↦ le_rfl)
        summable_zero (fun k ↦ by simp only [add_zero, one_smul]; exact hD_anti k) ⟨0, hxStar_mem⟩
    have hxBar_eq : xBar = 0 := by
      have hle := (mem_solutionSet_iff.mp hxBar_sol).2 (mem_solutionSet_iff.mp hxStar_mem).1
      have hf_zero : witnessQuadObj 0 = 0 := by simp [witnessQuadObj]
      have hf_xBar : witnessQuadObj xBar = 0 := le_antisymm (hle.trans_eq hf_zero)
        (mul_nonneg (by norm_num) (sq_nonneg _))
      have hsq0 : ‖xBar‖ ^ 2 = 0 := by dsimp only [witnessQuadObj] at hf_xBar; linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rwa [hxBar_eq] at hxBar_lim
  exact ⟨witnessParams, witnessTraj, witnessQuadObj, witnessBoxSet, 0, hC_ne, hC_closed,
    hC_conv, hC_bdd, hC_ne_univ, hf_conv, hf_diff, hf_grad_cont, hf_lip, hxStar_mem,
    witnessTraj_isAlgRun, fun _ ↦ by norm_num [witnessParams, witnessTraj],
    fun _ ↦ by dsimp only [witnessTraj]; positivity, hnu_sum, hD_anti, hD_nondiag,
    witnessTraj_mem_inexactProjR, witnessTraj_ne_exactProj, hlim⟩

end NonVacuityWitness

end Papers.arxiv_2106_04786
