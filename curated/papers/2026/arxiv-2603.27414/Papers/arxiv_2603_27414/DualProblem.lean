module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27414.ContinuousObjective
public import Papers.arxiv_2603_27414.Defs
public import Papers.arxiv_2603_27414.SchurAndSDP

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Single-Budget Dual SOCP Reformulation, Strong Duality, KKT Recovery, and SDP Equivalence

Plain PPI specialization, primal variational reformulation, strong Fenchel/SOCP duality,
single-budget
KKT optimality verification, multi-budget SDP fractional epigraph
equivalence, and counterexample to the transposed/inverted dual
constraint typos for `arXiv:2603.27414v1`.

## Source correspondence

* `sections/background.tex`: plain PPI estimator (`\hat{\theta}_{\text{PPI}}`).
* `sections/appendix/dual.tex`: `\label{prop:og-primal}`, `\label{prop:primal-dual}`.
* `sections/appendix/algorithm.tex`: single-budget KKT recovery and multi-budget SDP.
* `sections/appendix/computational.tex`: multi-budget SDP epigraph reduction.

## Formalization Notes

* In `sections/appendix/dual.tex` (`\label{eqn:dual}`, line 19) in `arXiv:2603.27414v1`, the dual
  SOCP constraint is written `‖y‖_{Σ_I}^2 ≤ c_I` (`y_Iᵀ Σ_I y_I ≤ c_I`) instead of
  `y_Iᵀ Σ_I⁻¹ y_I ≤ c_I`; in `sections/appendix/algorithm.tex` (line 11) and
  `sections/appendix/computational.tex` (line 22), it is written `y_Iᵀ Σ_I y_I ≤ c_I⁻¹`. Both
  typos are refuted by `exists_dual_constraint_erratum_counterexample`.
-/

public section

namespace Papers.arxiv_2603_27414

open Matrix

/-! ### 1. Plain PPI specialization (`sections/background.tex`) -/

section PlainPPI

/-- Plain prediction-powered inference (`θ̂_PPI`) specialization of `multiPPIFun` on
`ℐ = {Finset.univ, {1}}` (`k = 2`), obtained from `multiPPIFun_ppiPlus` with `γ = 1`. -/
theorem multiPPIFun_ppi {n : Finset (Fin 2) → ℕ} (h_lab : 0 < n Finset.univ)
    (h_unlab : 0 < n {1})
    (z : SampleSpace ({Finset.univ, {1}} : Finset (Finset (Fin 2))) n) :
    let lam : ∀ I : Finset (Fin 2), I → ℝ := fun I ↦
      if I = Finset.univ then fun i ↦ if i.1 = 0 then 1 else -1
      else if I = {1} then fun _ ↦ 1 else 0
    multiPPIFun ({Finset.univ, {1}} : Finset (Finset (Fin 2))) n lam z =
      (n Finset.univ : ℝ)⁻¹ * (∑ j : Fin (n Finset.univ),
        (z ⟨Finset.univ, by simp⟩ j ⟨0, by simp⟩ -
          z ⟨Finset.univ, by simp⟩ j ⟨1, by simp⟩)) +
      (n {1} : ℝ)⁻¹ * (∑ j : Fin (n {1}), z ⟨{1}, by simp⟩ j ⟨1, by simp⟩) := by
  simpa only [one_mul] using multiPPIFun_ppiPlus h_lab h_unlab 1 z

/-- General pair specialization of `multiPPIFun` on `ℐ = {I_unlab, Finset.univ}`
(`I_unlab ≠ Finset.univ`) recovering `(1/n_lab) ∑ (X_{i₀} - uᵀ X_{I_unlab}) + (1/N) ∑ uᵀ X̃`. -/
theorem multiPPIFun_ppi_pair {k : ℕ} {I_unlab : Finset (Fin k)} (hne : I_unlab ≠ Finset.univ)
    {n : Finset (Fin k) → ℕ} (h_lab : 0 < n Finset.univ) (h_unlab : 0 < n I_unlab)
    (i₀ : Fin k) (u : I_unlab → ℝ)
    (z : SampleSpace ({I_unlab, Finset.univ} : Finset (Finset (Fin k))) n) :
    let ℐ : Finset (Finset (Fin k)) := {I_unlab, Finset.univ}
    let lam : ∀ I : Finset (Fin k), I → ℝ := fun I ↦
      if I = Finset.univ then fun i ↦ (if i.1 = i₀ then 1 else 0) - coordEmbed I_unlab u i.1
      else if hI : I = I_unlab then hI ▸ u else 0
    multiPPIFun ℐ n lam z =
      (n Finset.univ : ℝ)⁻¹ * (∑ j : Fin (n Finset.univ),
        (z ⟨Finset.univ, by simp⟩ j ⟨i₀, Finset.mem_univ _⟩ -
          ∑ r : I_unlab, u r * z ⟨Finset.univ, by simp⟩ j ⟨r.1, Finset.mem_univ _⟩)) +
      (n I_unlab : ℝ)⁻¹ * (∑ j : Fin (n I_unlab),
        ∑ r : I_unlab, u r * z ⟨I_unlab, by simp⟩ j r) := by
  classical
  intro ℐ lam
  have hUniv : (Finset.univ : Finset ℐ) =
      {⟨Finset.univ, by simp [ℐ]⟩, ⟨I_unlab, by simp [ℐ]⟩} := by
    ext ⟨x, hx⟩
    simp only [ℐ, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff] at hx ⊢
    exact hx.symm
  have hp : (⟨Finset.univ, by simp [ℐ]⟩ : ℐ) ≠ ⟨I_unlab, by simp [ℐ]⟩ := by
    intro h
    exact hne (congrArg Subtype.val h).symm
  rw [multiPPIFun_def, hUniv, Finset.sum_pair hp]
  simp only [h_lab, h_unlab, ↓reduceIte]
  refine congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
    (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
  · simp only [dotProduct, lam, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single ⟨i₀, Finset.mem_univ _⟩
        (fun x _ hx ↦ by simp [show x.1 ≠ i₀ from fun h ↦ hx (Subtype.ext h)])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    · let eU : Fin k ≃ (Finset.univ : Finset (Fin k)) :=
        ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Equiv.sum_comp eU]
      simp only [eU, Equiv.coe_fn_mk]
      rw [← Finset.sum_subset (Finset.subset_univ I_unlab)]
      · rw [← Finset.sum_coe_sort I_unlab]
        refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
        rw [coordEmbed_apply_of_mem u hr]
      · intro r _ hr
        rw [coordEmbed_apply_of_notMem u hr, zero_mul]
  · have hlam_unlab : lam I_unlab = u := by
      dsimp [lam]
      split_ifs with h1 h2
      · exact (hne h1).elim
      · rfl
      · exact (h2 rfl).elim
    simp only [dotProduct, hlam_unlab]

end PlainPPI

/-! ### 2. Covariance-induced norms `sigmaNorm` and `sigmaInvNorm` -/

section SigmaNorms

variable {k : ℕ}

private lemma coordEmbed_zero (I : Finset (Fin k)) : coordEmbed I 0 = 0 := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

private lemma coordEmbed_neg (I : Finset (Fin k)) (w : I → ℝ) :
    coordEmbed I (-w) = -coordEmbed I w := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

private lemma coordEmbed_add (I : Finset (Fin k)) (u v : I → ℝ) :
    coordEmbed I (u + v) = coordEmbed I u + coordEmbed I v := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

private lemma coordProjVec_zero (I : Finset (Fin k)) : coordProjVec I (0 : Fin k → ℝ) = 0 := by
  ext i; simp

/-- Covariance-induced norm `‖v‖_{Σ_I} = √(vᵀ Σ_I v)` on `I → ℝ`. -/
noncomputable def sigmaNorm (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k))
    (v : I → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ principalSubmatrix S I *ᵥ v)

/-- Definitional expansion of `sigmaNorm`. -/
theorem sigmaNorm_def (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) (v : I → ℝ) :
    sigmaNorm S I v = Real.sqrt (v ⬝ᵥ principalSubmatrix S I *ᵥ v) := by rfl

/-- Dual covariance-induced norm `‖u‖_{Σ_I⁻¹} = √(uᵀ Σ_I⁻¹ u)` on `I → ℝ`. -/
noncomputable def sigmaInvNorm (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k))
    (u : I → ℝ) : ℝ :=
  Real.sqrt (u ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ u)

/-- Definitional expansion of `sigmaInvNorm`. -/
theorem sigmaInvNorm_def (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) (u : I → ℝ) :
    sigmaInvNorm S I u = Real.sqrt (u ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ u) := by rfl

/-- `sigmaNorm` is always nonnegative. -/
theorem sigmaNorm_nonneg (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) (v : I → ℝ) :
    0 ≤ sigmaNorm S I v :=
  Real.sqrt_nonneg _

/-- `sigmaInvNorm` is always nonnegative. -/
theorem sigmaInvNorm_nonneg (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) (u : I → ℝ) :
    0 ≤ sigmaInvNorm S I u :=
  Real.sqrt_nonneg _

/-- Squared identity `(sigmaNorm S I v) ^ 2 = v ⬝ᵥ principalSubmatrix S I *ᵥ v` for
`S.PosSemidef`. -/
theorem sigmaNorm_sq {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (I : Finset (Fin k))
    (v : I → ℝ) : (sigmaNorm S I v) ^ 2 = v ⬝ᵥ principalSubmatrix S I *ᵥ v :=
  Real.sq_sqrt ((posSemidef_principalSubmatrix hS I).dotProduct_mulVec_nonneg v)

/-- Squared identity `(sigmaInvNorm S I u) ^ 2 = u ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ u` for
`S.PosDef`. -/
theorem sigmaInvNorm_sq {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (I : Finset (Fin k))
    (u : I → ℝ) : (sigmaInvNorm S I u) ^ 2 = u ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ u :=
  Real.sq_sqrt ((posDef_principalSubmatrix_inv hS I).posSemidef.dotProduct_mulVec_nonneg u)

/-- Scaling homogeneity `sigmaNorm S I (r • v) = |r| * sigmaNorm S I v`. -/
@[simp]
theorem sigmaNorm_smul (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) (r : ℝ) (v : I → ℝ) :
    sigmaNorm S I (r • v) = |r| * sigmaNorm S I v := by
  rw [sigmaNorm_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, sigmaNorm_def]

/-- `sigmaNorm S I 0 = 0`. -/
@[simp]
theorem sigmaNorm_zero (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) :
    sigmaNorm S I 0 = 0 := by
  simp [sigmaNorm_def]

/-- Symmetry `sigmaNorm S I (-v) = sigmaNorm S I v`. -/
@[simp]
theorem sigmaNorm_neg (S : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin k)) (v : I → ℝ) :
    sigmaNorm S I (-v) = sigmaNorm S I v := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using sigmaNorm_smul S I (-1) v

/-- For `S.PosDef`, `sigmaNorm S I v = 0 ↔ v = 0`. -/
theorem sigmaNorm_eq_zero_iff {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (I : Finset (Fin k))
    (v : I → ℝ) : sigmaNorm S I v = 0 ↔ v = 0 := by
  have hSI := posDef_principalSubmatrix hS I
  have hnn : 0 ≤ v ⬝ᵥ principalSubmatrix S I *ᵥ v := by
    simpa only [star_trivial] using hSI.posSemidef.dotProduct_mulVec_nonneg v
  rw [sigmaNorm_def, Real.sqrt_eq_zero hnn]
  refine ⟨fun h0 ↦ by_contra fun hv ↦ ?_, fun h ↦ by simp [h]⟩
  have hpos := hSI.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos
  exact hpos.ne' h0

/-- For `S.PosDef`, `0 < sigmaNorm S I v ↔ v ≠ 0`. -/
theorem sigmaNorm_pos_iff {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (I : Finset (Fin k))
    (v : I → ℝ) : 0 < sigmaNorm S I v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (sigmaNorm_nonneg S I v), ne_comm, ne_eq,
    not_iff_not, sigmaNorm_eq_zero_iff hS I v]

private lemma dotProduct_mulVec_comm_of_isHermitian {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  have hT : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hM.eq
  calc u ⬝ᵥ M *ᵥ v = (u ᵥ* M) ⬝ᵥ v := dotProduct_mulVec u M v
    _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [← mulVec_transpose]
    _ = v ⬝ᵥ Mᵀ *ᵥ u := dotProduct_comm _ _
    _ = v ⬝ᵥ M *ᵥ u := by rw [hT]

/-- Dual Cauchy–Schwarz inequality for a positive-definite block:
`|v ⬝ᵥ u| ≤ sigmaNorm S I v * sigmaInvNorm S I u`. -/
theorem abs_dotProduct_le_sigmaNorm_mul_sigmaInvNorm {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) (I : Finset (Fin k)) (v u : I → ℝ) :
    |v ⬝ᵥ u| ≤ sigmaNorm S I v * sigmaInvNorm S I u := by
  set M := principalSubmatrix S I
  have hM : M.PosDef := posDef_principalSubmatrix hS I
  have hMinv : M⁻¹.PosDef := posDef_principalSubmatrix_inv hS I
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  by_cases hv : v = 0
  · simp [hv]
  · set α : ℝ := v ⬝ᵥ M *ᵥ v
    have hα : 0 < α := by
      simpa only [α, star_trivial] using hM.dotProduct_mulVec_pos hv
    set t : ℝ := (v ⬝ᵥ u) / α
    set w : I → ℝ := u - t • (M *ᵥ v)
    have hw_nn : 0 ≤ w ⬝ᵥ M⁻¹ *ᵥ w := hMinv.posSemidef.dotProduct_mulVec_nonneg w
    have hMinv_Mv : M⁻¹ *ᵥ (M *ᵥ v) = v := by
      rw [mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec]
    have h1 : w ⬝ᵥ M⁻¹ *ᵥ w = u ⬝ᵥ M⁻¹ *ᵥ u - (v ⬝ᵥ u) ^ 2 / α := by
      have hcross : u ⬝ᵥ M⁻¹ *ᵥ (M *ᵥ v) = u ⬝ᵥ v := by rw [hMinv_Mv]
      have hcross2 : (M *ᵥ v) ⬝ᵥ M⁻¹ *ᵥ u = u ⬝ᵥ v := by
        rw [dotProduct_mulVec_comm_of_isHermitian hMinv.isHermitian, hcross]
      have hquad : (M *ᵥ v) ⬝ᵥ M⁻¹ *ᵥ (M *ᵥ v) = α := by
        rw [hMinv_Mv, dotProduct_comm]
      simp only [w, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hcross, hcross2, hquad]
      have hcomm : u ⬝ᵥ v = v ⬝ᵥ u := dotProduct_comm u v
      rw [hcomm]
      dsimp [t]
      field_simp [hα.ne']
      ring
    have hsq : (v ⬝ᵥ u) ^ 2 ≤ α * (u ⬝ᵥ M⁻¹ *ᵥ u) := by
      rw [h1, sub_nonneg, div_le_iff₀ hα] at hw_nn
      linarith
    have hsqrt : |v ⬝ᵥ u| ≤ Real.sqrt (α * (u ⬝ᵥ M⁻¹ *ᵥ u)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul hα.le] at hsqrt

/-- Triangle inequality for `sigmaNorm`:
`sigmaNorm S I (u + v) ≤ sigmaNorm S I u + sigmaNorm S I v`. -/
theorem sigmaNorm_add_le {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (I : Finset (Fin k))
    (u v : I → ℝ) : sigmaNorm S I (u + v) ≤ sigmaNorm S I u + sigmaNorm S I v := by
  set M := principalSubmatrix S I
  have hM : M.PosDef := posDef_principalSubmatrix hS I
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  have hcross : |u ⬝ᵥ M *ᵥ v| ≤ sigmaNorm S I u * sigmaNorm S I v := by
    have hcs := abs_dotProduct_le_sigmaNorm_mul_sigmaInvNorm hS I u (M *ᵥ v)
    have hinv_mv : sigmaInvNorm S I (M *ᵥ v) = sigmaNorm S I v := by
      rw [sigmaInvNorm_def, sigmaNorm_def, mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec,
        dotProduct_comm]
    rwa [hinv_mv] at hcs
  have hle_cross : u ⬝ᵥ M *ᵥ v ≤ sigmaNorm S I u * sigmaNorm S I v :=
    (le_abs_self _).trans hcross
  have hsym : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ v :=
    dotProduct_mulVec_comm_of_isHermitian hM.isHermitian v u
  have hsq : (sigmaNorm S I (u + v)) ^ 2 ≤ (sigmaNorm S I u + sigmaNorm S I v) ^ 2 := by
    rw [sigmaNorm_sq hS.posSemidef]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [hsym, ← sigmaNorm_sq hS.posSemidef I u, ← sigmaNorm_sq hS.posSemidef I v]
    nlinarith
  have hnn : 0 ≤ sigmaNorm S I u + sigmaNorm S I v :=
    add_nonneg (sigmaNorm_nonneg S I u) (sigmaNorm_nonneg S I v)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq hnn) |>.trans_eq' rfl

/-- Converse dual norm bound: if `|v ⬝ᵥ u| ≤ r * sigmaNorm S I v` for all `v`, then
`u ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ u ≤ r ^ 2`. -/
theorem sigmaInvNorm_sq_le_of_forall_abs_dotProduct_le {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) (I : Finset (Fin k)) {u : I → ℝ} {r : ℝ}
    (hbound : ∀ v : I → ℝ, |v ⬝ᵥ u| ≤ r * sigmaNorm S I v) :
    u ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ u ≤ r ^ 2 := by
  set M := principalSubmatrix S I
  have hM : M.PosDef := posDef_principalSubmatrix hS I
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  set v : I → ℝ := M⁻¹ *ᵥ u
  have hv_u : v ⬝ᵥ u = u ⬝ᵥ M⁻¹ *ᵥ u := dotProduct_comm v u
  have hv_Mv : v ⬝ᵥ M *ᵥ v = u ⬝ᵥ M⁻¹ *ᵥ u := by
    rw [show M *ᵥ v = u by rw [mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec], hv_u]
  have hstep := hbound v
  have hu_nn : 0 ≤ u ⬝ᵥ M⁻¹ *ᵥ u :=
    (posDef_principalSubmatrix_inv hS I).posSemidef.dotProduct_mulVec_nonneg u
  rw [hv_u, sigmaNorm_def, hv_Mv, abs_of_nonneg hu_nn] at hstep
  set q : ℝ := Real.sqrt (u ⬝ᵥ M⁻¹ *ᵥ u)
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q ^ 2 = u ⬝ᵥ M⁻¹ *ᵥ u := Real.sq_sqrt hu_nn
  rw [← hq_sq] at hstep ⊢
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · rw [← hq0, sq]; nlinarith [sq_nonneg r]
  · have hq_le : q ≤ r := by nlinarith
    exact pow_le_pow_left₀ hq_nn hq_le 2

end SigmaNorms

/-! ### 3. Primal variational reformulation -/

section PrimalReformulation

variable {k : ℕ}

/-- Single-budget continuous optimal variance `V(a)`. -/
noncomputable def singleBudgetOptVal (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → ℝ) (B : ℝ) (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ ν : Finset (Fin k) → ℝ,
    (∀ I ∈ ℐ, 0 ≤ ν I) ∧ (∑ I ∈ ℐ, c I * ν I ≤ B) ∧ CoversSupportReal ℐ a ν ∧
      v = allocMinVar ℐ S a ν}

/-- Definitional expansion of `singleBudgetOptVal`. -/
theorem singleBudgetOptVal_def (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (B : ℝ) (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    singleBudgetOptVal ℐ c B S a = sInf {v : ℝ | ∃ ν : Finset (Fin k) → ℝ,
      (∀ I ∈ ℐ, 0 ≤ ν I) ∧ (∑ I ∈ ℐ, c I * ν I ≤ B) ∧ CoversSupportReal ℐ a ν ∧
        v = allocMinVar ℐ S a ν} := by rfl

/-- `singleBudgetOptVal` equals `contOptimalVariance` specialized to the `m = 1` cost vector
`fun I _ ↦ c I` and budget `fun _ ↦ B`. -/
theorem singleBudgetOptVal_eq_contOptimalVariance (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → ℝ) (B : ℝ) (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    singleBudgetOptVal ℐ c B S a =
      contOptimalVariance ℐ (fun I _ ↦ c I) (fun _ : Fin 1 ↦ B) S a := by
  rw [singleBudgetOptVal_def, contOptimalVariance_def]
  congr 1
  ext v
  constructor
  · rintro ⟨ν, hnn, hbud, hcov, rfl⟩
    let ν' : Finset (Fin k) → ℝ := fun I ↦ if I ∈ ℐ then ν I else 0
    have hmem : ν' ∈ contFeasibleSetCover ℐ (fun I _ ↦ c I) (fun _ : Fin 1 ↦ B) a := by
      rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff]
      refine ⟨⟨⟨fun I hI ↦ by simp [ν', hI, hnn I hI], fun _ ↦ ?_⟩,
          fun I hI ↦ by simp [ν', hI]⟩, ?_⟩
      · calc ∑ I ∈ ℐ, ν' I * c I = ∑ I ∈ ℐ, c I * ν I :=
              Finset.sum_congr rfl fun I hI ↦ by simp [ν', hI, mul_comm]
          _ ≤ B := hbud
      · rw [coversSupportReal_iff] at hcov ⊢
        intro i hai
        obtain ⟨I, hI, hp, hiI⟩ := hcov i hai
        exact ⟨I, hI, by simpa [ν', hI] using hp, hiI⟩
    refine ⟨ν', hmem, ?_⟩
    have hinfo : infoMatrix ℐ S ν' = infoMatrix ℐ S ν := by
      rw [infoMatrix_def, infoMatrix_def]
      exact Finset.sum_congr rfl fun I hI ↦ by simp [ν', hI]
    rw [allocMinVar_def, allocMinVar_def, hinfo]
  · rintro ⟨ν, hmem, rfl⟩
    rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hmem
    refine ⟨ν, hmem.1.1.1, ?_, hmem.2, rfl⟩
    calc ∑ I ∈ ℐ, c I * ν I = ∑ I ∈ ℐ, ν I * c I :=
          Finset.sum_congr rfl fun I _ ↦ mul_comm _ _
      _ ≤ B := hmem.1.1.2 0

private lemma allocMinVar_le_sum_quadForm {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {a : Fin k → ℝ}
    {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I)
    {lam : ∀ I : Finset (Fin k), I → ℝ}
    (hlam : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), coordEmbed I (lam I) = a) :
    allocMinVar ℐ S a ν ≤ ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
      (ν I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) := by
  have hdec := sum_quadForm_eq_allocMinVar_add hS hν hlam
  have hnn_rem : 0 ≤ ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), (ν I)⁻¹ *
      ((lam I - optWeights ℐ S a ν I) ⬝ᵥ principalSubmatrix S I *ᵥ
        (lam I - optWeights ℐ S a ν I)) :=
    Finset.sum_nonneg fun I hI ↦ mul_nonneg (inv_nonneg.mpr (Finset.mem_filter.mp hI).2.le)
      ((posSemidef_principalSubmatrix hS.posSemidef I).dotProduct_mulVec_nonneg _)
  linarith

/-- Equivalence between `singleBudgetOptVal` and the joint infimum over `(ν, lam)` of
`∑_{I ∈ ℐ : 0 < ν I} (ν I)⁻¹ * (lam I ⬝ᵥ Σ_I *ᵥ lam I)` subject to `0 ≤ ν`, `∑ c I * ν I ≤ B`,
and `∑_{I ∈ ℐ : 0 < ν I} coordEmbed I (lam I) = a`. -/
theorem singleBudgetOptVal_eq_joint_inf (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → ℝ) (B : ℝ) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (a : Fin k → ℝ) :
    singleBudgetOptVal ℐ c B S a = sInf {v : ℝ | ∃ (ν : Finset (Fin k) → ℝ)
      (lam : ∀ I : Finset (Fin k), I → ℝ),
      (∀ I ∈ ℐ, 0 ≤ ν I) ∧ (∑ I ∈ ℐ, c I * ν I ≤ B) ∧
        (∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), coordEmbed I (lam I) = a) ∧
        v = ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
          (ν I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)} := by
  classical
  rw [singleBudgetOptVal_def]
  let S₁ : Set ℝ := {v : ℝ | ∃ ν : Finset (Fin k) → ℝ,
    (∀ I ∈ ℐ, 0 ≤ ν I) ∧ (∑ I ∈ ℐ, c I * ν I ≤ B) ∧ CoversSupportReal ℐ a ν ∧
      v = allocMinVar ℐ S a ν}
  let S₂ : Set ℝ := {v : ℝ | ∃ (ν : Finset (Fin k) → ℝ) (lam : ∀ I : Finset (Fin k), I → ℝ),
    (∀ I ∈ ℐ, 0 ≤ ν I) ∧ (∑ I ∈ ℐ, c I * ν I ≤ B) ∧
      (∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), coordEmbed I (lam I) = a) ∧
      v = ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
        (ν I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)}
  change sInf S₁ = sInf S₂
  by_cases hne₁ : S₁.Nonempty
  · have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ ⟨ν, hnn, _, _, hr⟩ ↦
      hr ▸ allocMinVar_nonneg ℐ hS.posSemidef a hnn⟩
    have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ ⟨ν, lam, hnn, _, _, hr⟩ ↦ hr ▸
      Finset.sum_nonneg fun I hI ↦ mul_nonneg (inv_nonneg.mpr (Finset.mem_filter.mp hI).2.le)
        ((posSemidef_principalSubmatrix hS.posSemidef I).dotProduct_mulVec_nonneg (lam I))⟩
    have hsub : S₁ ⊆ S₂ := by
      rintro _ ⟨ν, hnn, hbud, hcov, rfl⟩
      exact ⟨ν, optWeights ℐ S a ν, hnn, hbud, sum_coordEmbed_optWeights hS hnn hcov,
        (sum_optWeights_quadForm_eq_allocMinVar hS hnn hcov).symm⟩
    have hne₂ : S₂.Nonempty := hne₁.mono hsub
    refine le_antisymm ?_ (csInf_le_csInf hS₂_bdd hne₁ hsub)
    refine le_csInf hne₂ ?_
    rintro _ ⟨ν, lam, hnn, hbud, hsum, rfl⟩
    have hcov : CoversSupportReal ℐ a ν := by
      rw [coversSupportReal_iff]
      intro i hai
      obtain ⟨I, hIf, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rwa [← hsum, Finset.sum_apply] at hai)
      rw [Finset.mem_filter] at hIf
      exact ⟨I, hIf.1, hIf.2, by_contra fun hiI ↦ hval (coordEmbed_apply_of_notMem (lam I) hiI)⟩
    have hle_var : sInf S₁ ≤ allocMinVar ℐ S a ν :=
      csInf_le hS₁_bdd ⟨ν, hnn, hbud, hcov, rfl⟩
    exact hle_var.trans (allocMinVar_le_sum_quadForm hS hnn hsum)
  · have hne₂ : ¬ S₂.Nonempty := by
      rintro ⟨_, ν, lam, hnn, hbud, hsum, _⟩
      apply hne₁
      have hcov : CoversSupportReal ℐ a ν := by
        rw [coversSupportReal_iff]
        intro i hai
        obtain ⟨I, hIf, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by rwa [← hsum, Finset.sum_apply] at hai)
        rw [Finset.mem_filter] at hIf
        exact ⟨I, hIf.1, hIf.2, by_contra fun hiI ↦ hval (coordEmbed_apply_of_notMem (lam I) hiI)⟩
      exact ⟨allocMinVar ℐ S a ν, ν, hnn, hbud, hcov, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Set.not_nonempty_iff_eq_empty.mp hne₂]

/-- Reduced primal norm optimization value `U(a)`. -/
noncomputable def primalNormOptVal (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → ℝ) (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) : ℝ :=
  sInf {u : ℝ | ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
    (∑ I ∈ ℐ, coordEmbed I (lam I) = a) ∧
      u = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)}

/-- Definitional expansion of `primalNormOptVal`. -/
theorem primalNormOptVal_def (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    primalNormOptVal ℐ c S a = sInf {u : ℝ | ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
      (∑ I ∈ ℐ, coordEmbed I (lam I) = a) ∧
        u = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)} := by rfl

/-- `primalNormOptVal` is always nonnegative. -/
theorem primalNormOptVal_nonneg (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    0 ≤ primalNormOptVal ℐ c S a :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦
    hr ▸ Finset.sum_nonneg fun I _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sigmaNorm_nonneg S I _)

private lemma exists_sum_coordEmbed_eq {ℐ : Finset (Finset (Fin k))} {b : Fin k → ℝ}
    (hb : ∀ i : Fin k, b i ≠ 0 → ∃ I ∈ ℐ, i ∈ I) :
    ∃ lam : ∀ I : Finset (Fin k), I → ℝ, ∑ I ∈ ℐ, coordEmbed I (lam I) = b := by
  classical
  let cnt : Fin k → ℕ := fun i ↦ (ℐ.filter (fun I ↦ i ∈ I)).card
  refine ⟨fun I i ↦ b i.1 / (cnt i.1 : ℝ), ?_⟩
  ext i
  rw [Finset.sum_apply]
  by_cases hbi : b i = 0
  · refine (Finset.sum_eq_zero fun I _ ↦ ?_).trans hbi.symm
    by_cases hi : i ∈ I
    · simp [coordEmbed_apply_of_mem, hi, hbi]
    · exact coordEmbed_apply_of_notMem _ hi
  · obtain ⟨I₀, hI₀, hi₀⟩ := hb i hbi
    have hcnt : 0 < cnt i := Finset.card_pos.mpr ⟨I₀, Finset.mem_filter.mpr ⟨hI₀, hi₀⟩⟩
    rw [show (∑ I ∈ ℐ, coordEmbed I (fun j : I ↦ b j.1 / (cnt j.1 : ℝ)) i) =
          ∑ I ∈ ℐ, if i ∈ I then b i / (cnt i : ℝ) else 0 from
        Finset.sum_congr rfl fun I _ ↦ by
          by_cases hi : i ∈ I
          · rw [coordEmbed_apply_of_mem _ hi, ite_eq_left_iff.mpr fun hn ↦ (hn hi).elim]
          · rw [coordEmbed_apply_of_notMem _ hi, ite_eq_right_iff.mpr fun hp ↦ (hi hp).elim],
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ (b i) (Nat.cast_ne_zero.mpr hcnt.ne')]

private lemma exists_pos_covering_alloc {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → ℝ}
    (hc : ∀ I ∈ ℐ, 0 < c I) {B : ℝ} (hB : 0 < B) {a : Fin k → ℝ} (ha : a ≠ 0)
    (hcov : ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, i ∈ I) :
    ∃ ν : Finset (Fin k) → ℝ, (∀ I ∈ ℐ, 0 ≤ ν I) ∧ (∑ I ∈ ℐ, c I * ν I ≤ B) ∧
      CoversSupportReal ℐ a ν := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  obtain ⟨I₀, hI₀, _⟩ := hcov i₀ hi₀
  have hcard : (0 : ℝ) < (ℐ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨I₀, hI₀⟩)
  let ν : Finset (Fin k) → ℝ := fun I ↦ if I ∈ ℐ then B / ((ℐ.card : ℝ) * c I) else 0
  refine ⟨ν, fun I hI ↦ by
      simp only [ν, hI, ↓reduceIte]
      exact div_nonneg hB.le (mul_nonneg hcard.le (hc I hI).le),
      ?_, ?_⟩
  · refine le_of_eq ?_
    calc ∑ I ∈ ℐ, c I * ν I
        = ∑ I ∈ ℐ, B / (ℐ.card : ℝ) := Finset.sum_congr rfl fun I hI ↦ by
          have hcI := (hc I hI).ne'
          simp only [ν, hI, ↓reduceIte]
          field_simp [hcI, hcard.ne']
      _ = B := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ B hcard.ne']
  · rw [coversSupportReal_iff]
    intro i hai
    obtain ⟨I, hI, hiI⟩ := hcov i hai
    exact ⟨I, hI, by
      simp only [ν, hI, ↓reduceIte]
      exact div_pos hB (mul_pos hcard (hc I hI)), hiI⟩

/-- Primal variational equivalence:
`singleBudgetOptVal ℐ c B S a = (primalNormOptVal ℐ c S a) ^ 2 / B`. -/
theorem singleBudgetOptVal_eq_primalNormOptVal_sq_div {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → ℝ} (hc : ∀ I ∈ ℐ, 0 < c I) {B : ℝ} (hB : 0 < B)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {a : Fin k → ℝ} (ha : a ≠ 0)
    (hcov : ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, i ∈ I) :
    singleBudgetOptVal ℐ c B S a = (primalNormOptVal ℐ c S a) ^ 2 / B := by
  classical
  set V := singleBudgetOptVal ℐ c B S a
  set U := primalNormOptVal ℐ c S a
  have hU_nn : 0 ≤ U := primalNormOptVal_nonneg ℐ c S a
  have hV_nn : 0 ≤ V := Real.sInf_nonneg fun _ ⟨ν, hnn, _, _, hr⟩ ↦
    hr ▸ allocMinVar_nonneg ℐ hS.posSemidef a hnn
  obtain ⟨lam₀, hlam₀⟩ := exists_sum_coordEmbed_eq hcov
  have hne_U : {u : ℝ | ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
      (∑ I ∈ ℐ, coordEmbed I (lam I) = a) ∧
        u = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)}.Nonempty :=
    ⟨_, lam₀, hlam₀, rfl⟩
  obtain ⟨ν₀, hν₀_nn, hν₀_bud, hν₀_cov⟩ := exists_pos_covering_alloc hc hB ha hcov
  have hne_V : {v : ℝ | ∃ ν : Finset (Fin k) → ℝ,
      (∀ I ∈ ℐ, 0 ≤ ν I) ∧ (∑ I ∈ ℐ, c I * ν I ≤ B) ∧ CoversSupportReal ℐ a ν ∧
        v = allocMinVar ℐ S a ν}.Nonempty :=
    ⟨allocMinVar ℐ S a ν₀, ν₀, hν₀_nn, hν₀_bud, hν₀_cov, rfl⟩
  have hV_le : V ≤ U ^ 2 / B := by
    suffices hsqrt : Real.sqrt (B * V) ≤ U by
      have hsq : B * V ≤ U ^ 2 := by
        calc B * V = (Real.sqrt (B * V)) ^ 2 := (Real.sq_sqrt (mul_nonneg hB.le hV_nn)).symm
          _ ≤ U ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      exact (le_div_iff₀ hB).mpr (by linarith)
    refine le_csInf hne_U ?_
    rintro u ⟨lam, hlam_sum, rfl⟩
    set u_val : ℝ := ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)
    have hu_pos : 0 < u_val := by
      have ha_ne : ∃ i, a i ≠ 0 := Function.ne_iff.mp ha
      obtain ⟨i, hai⟩ := ha_ne
      obtain ⟨I, hI, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rwa [← hlam_sum, Finset.sum_apply] at hai)
      have hlam_ne : lam I ≠ 0 := fun h ↦ hval (by rw [h, coordEmbed_zero]; rfl)
      have hterm_pos : 0 < Real.sqrt (c I) * sigmaNorm S I (lam I) :=
        mul_pos (Real.sqrt_pos.mpr (hc I hI)) ((sigmaNorm_pos_iff hS I (lam I)).mpr hlam_ne)
      exact Finset.sum_pos' (fun J _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sigmaNorm_nonneg S J _))
        ⟨I, hI, hterm_pos⟩
    let ν : Finset (Fin k) → ℝ := fun I ↦
      if I ∈ ℐ then (B / (c I * u_val)) * (Real.sqrt (c I) * sigmaNorm S I (lam I)) else 0
    have hν_nn : ∀ I ∈ ℐ, 0 ≤ ν I := fun I hI ↦ by
      simp only [ν, hI, ↓reduceIte]
      exact mul_nonneg (div_nonneg hB.le (mul_nonneg (hc I hI).le hu_pos.le))
        (mul_nonneg (Real.sqrt_nonneg _) (sigmaNorm_nonneg S I _))
    have hν_bud : ∑ I ∈ ℐ, c I * ν I ≤ B := by
      refine le_of_eq ?_
      calc ∑ I ∈ ℐ, c I * ν I
            = ∑ I ∈ ℐ, (B / u_val) * (Real.sqrt (c I) * sigmaNorm S I (lam I)) :=
              Finset.sum_congr rfl fun I hI ↦ by
                have hcI := (hc I hI).ne'
                simp only [ν, hI, ↓reduceIte]
                field_simp [hcI, hu_pos.ne']
        _ = (B / u_val) * u_val := (Finset.mul_sum _ _ _).symm
        _ = B := div_mul_cancel₀ B hu_pos.ne'
    have hν_cov : CoversSupportReal ℐ a ν := by
      rw [coversSupportReal_iff]
      intro i hai
      obtain ⟨I, hI, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rwa [← hlam_sum, Finset.sum_apply] at hai)
      have hiI : i ∈ I := by_contra fun hn ↦ hval (coordEmbed_apply_of_notMem (lam I) hn)
      have hlam_ne : lam I ≠ 0 := fun h ↦ hval (by rw [h, coordEmbed_zero]; rfl)
      have hνI_pos : 0 < ν I := by
        simp only [ν, hI, ↓reduceIte]
        exact mul_pos (div_pos hB (mul_pos (hc I hI) hu_pos))
          (mul_pos (Real.sqrt_pos.mpr (hc I hI)) ((sigmaNorm_pos_iff hS I (lam I)).mpr hlam_ne))
      exact ⟨I, hI, hνI_pos, hiI⟩
    have hlam_filt : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), coordEmbed I (lam I) = a := by
      rw [← hlam_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_
      have hle0 : ν I ≤ 0 := not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hI, hp⟩)
      have h0 : ν I = 0 := le_antisymm hle0 (hν_nn I hI)
      simp only [ν, hI, ↓reduceIte, mul_eq_zero] at h0
      have hsn0 : sigmaNorm S I (lam I) = 0 := by
        rcases h0 with hdiv | hrt
        · exact ((div_pos hB (mul_pos (hc I hI) hu_pos)).ne' hdiv).elim
        · exact hrt.resolve_left (Real.sqrt_pos.mpr (hc I hI)).ne'
      rw [(sigmaNorm_eq_zero_iff hS I (lam I)).mp hsn0, coordEmbed_zero]
    have hvar_le := allocMinVar_le_sum_quadForm hS hν_nn hlam_filt
    have hsum_val : (∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
          (ν I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) = u_val ^ 2 / B := by
      have hterm_eq : ∀ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
          (ν I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) =
            (u_val / B) * (Real.sqrt (c I) * sigmaNorm S I (lam I)) := by
        intro I hIf
        obtain ⟨hI, hν_pos⟩ := Finset.mem_filter.mp hIf
        have hν_eq : ν I =
            (B / (c I * u_val)) * (Real.sqrt (c I) * sigmaNorm S I (lam I)) := by
          simp only [ν, hI, ↓reduceIte]
        have hsq_c : Real.sqrt (c I) * Real.sqrt (c I) = c I := Real.mul_self_sqrt (hc I hI).le
        rw [← sigmaNorm_sq hS.posSemidef I (lam I), inv_mul_eq_iff_eq_mul₀ hν_pos.ne', hν_eq]
        calc (sigmaNorm S I (lam I)) ^ 2
            = (B / B) * (u_val / u_val) * ((Real.sqrt (c I) * Real.sqrt (c I)) / c I) *
                (sigmaNorm S I (lam I)) ^ 2 := by
              rw [hsq_c, div_self hB.ne', div_self hu_pos.ne', div_self (hc I hI).ne']; ring
          _ = (B / (c I * u_val) * (Real.sqrt (c I) * sigmaNorm S I (lam I))) *
                ((u_val / B) * (Real.sqrt (c I) * sigmaNorm S I (lam I))) := by ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
      have hsub_sum : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
          Real.sqrt (c I) * sigmaNorm S I (lam I) = u_val := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_
        have hle0 : ν I ≤ 0 := not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hI, hp⟩)
        have h0 : ν I = 0 := le_antisymm hle0 (hν_nn I hI)
        simp only [ν, hI, ↓reduceIte, mul_eq_zero] at h0
        rcases h0 with hdiv | hrt
        · exact ((div_pos hB (mul_pos (hc I hI) hu_pos)).ne' hdiv).elim
        · rcases hrt with h1 | h2
          · simp [h1]
          · simp [h2]
      rw [hsub_sum]
      ring
    have hV_le_u : V ≤ u_val ^ 2 / B := by
      have hcs : V ≤ allocMinVar ℐ S a ν :=
        csInf_le ⟨0, fun _ ⟨ν', hnn', _, _, hr⟩ ↦
          hr ▸ allocMinVar_nonneg ℐ hS.posSemidef a hnn'⟩ ⟨ν, hν_nn, hν_bud, hν_cov, rfl⟩
      exact hcs.trans (hvar_le.trans_eq hsum_val)
    have hBV_le : B * V ≤ u_val ^ 2 := by
      rwa [le_div_iff₀ hB, mul_comm V B] at hV_le_u
    exact (Real.sqrt_le_sqrt hBV_le).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun I _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (sigmaNorm_nonneg S I _)))
  have hU_le : U ^ 2 / B ≤ V := by
    refine le_csInf hne_V ?_
    rintro v ⟨ν, hν_nn, hν_bud, hν_cov, rfl⟩
    rw [div_le_iff₀ hB]
    let lam : ∀ I : Finset (Fin k), I → ℝ := fun I ↦
      if I ∈ ℐ.filter (fun I ↦ 0 < ν I) then optWeights ℐ S a ν I else 0
    have hlam_pos : ∀ {I}, I ∈ ℐ.filter (fun I ↦ 0 < ν I) → lam I = optWeights ℐ S a ν I :=
      fun hIf ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hIf).elim
    have hlam_zero : ∀ {I}, I ∉ ℐ.filter (fun I ↦ 0 < ν I) → lam I = 0 :=
      fun hnot ↦ ite_eq_right_iff.mpr fun hp ↦ (hnot hp).elim
    have hlam_sum : ∑ I ∈ ℐ, coordEmbed I (lam I) = a := by
      have hsub : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), coordEmbed I (lam I) =
          ∑ I ∈ ℐ, coordEmbed I (lam I) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun I _ hnot ↦ by
          rw [hlam_zero hnot, coordEmbed_zero]
      rw [← hsub, ← sum_coordEmbed_optWeights hS hν_nn hν_cov]
      refine Finset.sum_congr rfl fun I hIf ↦ ?_
      rw [hlam_pos hIf]
    have hU_le_sum : U ≤ ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I) :=
      csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (sigmaNorm_nonneg S _ _)⟩ ⟨lam, hlam_sum, rfl⟩
    have hsum_eq : ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I) =
        ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
          Real.sqrt (c I * ν I) *
            Real.sqrt ((ν I)⁻¹ * (optWeights ℐ S a ν I ⬝ᵥ
              principalSubmatrix S I *ᵥ optWeights ℐ S a ν I)) := by
      have hsub : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), Real.sqrt (c I) * sigmaNorm S I (lam I) =
          ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun I _ hnot ↦ by
          rw [hlam_zero hnot, sigmaNorm_zero, mul_zero]
      rw [← hsub]
      refine Finset.sum_congr rfl fun I hIf ↦ ?_
      obtain ⟨hI, hν_pos⟩ := Finset.mem_filter.mp hIf
      rw [hlam_pos hIf, sigmaNorm_def,
        ← Real.sqrt_mul (mul_nonneg (hc I hI).le hν_pos.le),
        ← Real.sqrt_mul (hc I hI).le]
      congr 1
      field_simp [hν_pos.ne']
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (ℐ.filter (fun I ↦ 0 < ν I))
      (fun I ↦ Real.sqrt (c I * ν I))
      (fun I ↦ Real.sqrt ((ν I)⁻¹ *
        (optWeights ℐ S a ν I ⬝ᵥ principalSubmatrix S I *ᵥ optWeights ℐ S a ν I)))
    have hsq1 : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), (Real.sqrt (c I * ν I)) ^ 2 ≤ B := by
      calc ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), (Real.sqrt (c I * ν I)) ^ 2
            = ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), c I * ν I :=
              Finset.sum_congr rfl fun I hIf ↦
                Real.sq_sqrt (mul_nonneg (hc I (Finset.mem_filter.mp hIf).1).le
                  (Finset.mem_filter.mp hIf).2.le)
        _ ≤ ∑ I ∈ ℐ, c I * ν I := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun I hI _ ↦
              mul_nonneg (hc I hI).le (hν_nn I hI)
        _ ≤ B := hν_bud
    have hsq2 : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
          (Real.sqrt ((ν I)⁻¹ * (optWeights ℐ S a ν I ⬝ᵥ
            principalSubmatrix S I *ᵥ optWeights ℐ S a ν I))) ^ 2 =
          allocMinVar ℐ S a ν := by
      rw [← sum_optWeights_quadForm_eq_allocMinVar hS hν_nn hν_cov]
      refine Finset.sum_congr rfl fun I hIf ↦ Real.sq_sqrt (mul_nonneg
        (inv_nonneg.mpr (Finset.mem_filter.mp hIf).2.le)
        ((posSemidef_principalSubmatrix hS.posSemidef I).dotProduct_mulVec_nonneg _))
    rw [hsq2] at hcs_sq
    have hU_sq_le : U ^ 2 ≤
        (∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), Real.sqrt (c I * ν I) *
          Real.sqrt ((ν I)⁻¹ * (optWeights ℐ S a ν I ⬝ᵥ
            principalSubmatrix S I *ᵥ optWeights ℐ S a ν I))) ^ 2 := by
      rw [← hsum_eq]
      exact pow_le_pow_left₀ hU_nn hU_le_sum 2
    rw [mul_comm (allocMinVar ℐ S a ν) B]
    exact hU_sq_le.trans (hcs_sq.trans (mul_le_mul_of_nonneg_right hsq1
      (allocMinVar_nonneg ℐ hS.posSemidef a hν_nn)))
  exact le_antisymm hV_le hU_le

end PrimalReformulation

/-! ### 4. Dual SOCP formulation and strong duality -/

section DualProblem

variable {k : ℕ}

/-- Dual SOCP feasible set `{y : Fin k → ℝ | ∀ I ∈ ℐ, y_Iᵀ Σ_I⁻¹ y_I ≤ c_I}`. -/
def dualFeasibleSet (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) : Set (Fin k → ℝ) :=
  {y : Fin k → ℝ | ∀ I ∈ ℐ,
    coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y ≤ c I}

/-- Definitional expansion of `dualFeasibleSet`. -/
theorem dualFeasibleSet_def (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) :
    dualFeasibleSet ℐ c S = {y : Fin k → ℝ | ∀ I ∈ ℐ,
      coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y ≤ c I} := by rfl

/-- Membership characterization for `dualFeasibleSet`. -/
@[simp, grind =]
theorem mem_dualFeasibleSet_iff {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} {y : Fin k → ℝ} :
    y ∈ dualFeasibleSet ℐ c S ↔
      ∀ I ∈ ℐ, coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y ≤ c I :=
  Iff.rfl

/-- Dual SOCP optimal value `sup { a ⬝ᵥ y | y ∈ dualFeasibleSet ℐ c S }`. -/
noncomputable def dualOptVal (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ y ∈ dualFeasibleSet ℐ c S, val = a ⬝ᵥ y}

/-- Definitional expansion of `dualOptVal`. -/
theorem dualOptVal_def (ℐ : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    dualOptVal ℐ c S a = sSup {val : ℝ | ∃ y ∈ dualFeasibleSet ℐ c S, val = a ⬝ᵥ y} := by rfl

private lemma zero_mem_dualFeasibleSet {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → ℝ} (hc_nn : ∀ I ∈ ℐ, 0 ≤ c I) (S : Matrix (Fin k) (Fin k) ℝ) :
    (0 : Fin k → ℝ) ∈ dualFeasibleSet ℐ c S := by
  rw [mem_dualFeasibleSet_iff]
  intro I hI
  rw [coordProjVec_zero I, mulVec_zero, dotProduct_zero]
  exact hc_nn I hI

private lemma dotProduct_le_primalNorm_of_dualFeasible {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → ℝ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) {a y : Fin k → ℝ} (hy : y ∈ dualFeasibleSet ℐ c S)
    {lam : ∀ I : Finset (Fin k), I → ℝ} (hlam : ∑ I ∈ ℐ, coordEmbed I (lam I) = a) :
    a ⬝ᵥ y ≤ ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I) := by
  rw [mem_dualFeasibleSet_iff] at hy
  calc a ⬝ᵥ y
      = (∑ I ∈ ℐ, coordEmbed I (lam I)) ⬝ᵥ y := by rw [hlam]
    _ = ∑ I ∈ ℐ, lam I ⬝ᵥ coordProjVec I y := by
          rw [sum_dotProduct]
          exact Finset.sum_congr rfl fun I _ ↦ coordEmbed_dotProduct I (lam I) y
    _ ≤ ∑ I ∈ ℐ, sigmaNorm S I (lam I) * sigmaInvNorm S I (coordProjVec I y) :=
          Finset.sum_le_sum fun I _ ↦
            (le_abs_self _).trans (abs_dotProduct_le_sigmaNorm_mul_sigmaInvNorm hS I _ _)
    _ ≤ ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I) := by
          refine Finset.sum_le_sum fun I hI ↦ ?_
          rw [mul_comm (sigmaNorm S I (lam I))]
          refine mul_le_mul_of_nonneg_right ?_ (sigmaNorm_nonneg S I (lam I))
          rw [sigmaInvNorm_def]
          exact Real.sqrt_le_sqrt (hy I hI)

/-- Weak duality: `dualOptVal ℐ c S a ≤ primalNormOptVal ℐ c S a`. -/
theorem dualOptVal_le_primalNormOptVal {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → ℝ} (hc_nn : ∀ I ∈ ℐ, 0 ≤ c I) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) {a : Fin k → ℝ} (hcov : ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, i ∈ I) :
    dualOptVal ℐ c S a ≤ primalNormOptVal ℐ c S a := by
  obtain ⟨lam₀, hlam₀⟩ := exists_sum_coordEmbed_eq hcov
  have hne_dual : {val : ℝ | ∃ y ∈ dualFeasibleSet ℐ c S, val = a ⬝ᵥ y}.Nonempty :=
    ⟨0, 0, zero_mem_dualFeasibleSet hc_nn S, (dotProduct_zero a).symm⟩
  have hne_primal : {u : ℝ | ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
      (∑ I ∈ ℐ, coordEmbed I (lam I) = a) ∧
        u = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)}.Nonempty :=
    ⟨_, lam₀, hlam₀, rfl⟩
  rw [dualOptVal_def, primalNormOptVal_def]
  refine le_csInf hne_primal ?_
  rintro u ⟨lam, hlam, rfl⟩
  refine csSup_le hne_dual ?_
  rintro val ⟨y, hy, rfl⟩
  exact dotProduct_le_primalNorm_of_dualFeasible hS hy hlam

/-- Dual attainment for the SOCP: there exists `y ∈ dualFeasibleSet ℐ c S` achieving
`a ⬝ᵥ y = primalNormOptVal ℐ c S a`. -/
theorem exists_dual_eq_primalNormOptVal {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → ℝ} (hc_nn : ∀ I ∈ ℐ, 0 ≤ c I) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) {a : Fin k → ℝ} (hcov : ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, i ∈ I) :
    ∃ y ∈ dualFeasibleSet ℐ c S, a ⬝ᵥ y = primalNormOptVal ℐ c S a := by
  classical
  by_cases ha : a = 0
  · refine ⟨0, zero_mem_dualFeasibleSet hc_nn S, ?_⟩
    have h0_primal : primalNormOptVal ℐ c S a = 0 := by
      refine le_antisymm ?_ (primalNormOptVal_nonneg ℐ c S a)
      rw [primalNormOptVal_def]
      refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (sigmaNorm_nonneg S _ _)⟩ ?_
      refine ⟨fun I ↦ (0 : I → ℝ), ?_, ?_⟩
      · simp only [coordEmbed_zero, Finset.sum_const_zero, ha]
      · simp only [sigmaNorm_zero, mul_zero, Finset.sum_const_zero]
    rw [ha] at h0_primal
    rw [ha, zero_dotProduct, h0_primal]
  · let W : Submodule ℝ (Fin k → ℝ) :=
      { carrier := {b : Fin k → ℝ | ∀ i : Fin k, (∀ I ∈ ℐ, i ∉ I) → b i = 0}
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun hb₁ hb₂ i hi ↦ by simp [hb₁ i hi, hb₂ i hi]
        smul_mem' := fun r b hb i hi ↦ by simp [hb i hi] }
    have haW_mem : a ∈ W := fun i hi ↦ by_contra fun hai ↦
      let ⟨I, hI, hiI⟩ := hcov i hai
      hi I hI hiI
    let aW : W := ⟨a, haW_mem⟩
    have haW_ne : aW ≠ 0 := fun h ↦ ha (congrArg Subtype.val h)
    let p : W → ℝ := fun w ↦ primalNormOptVal ℐ c S w.1
    have hw_cov : ∀ w : W, ∀ i : Fin k, w.1 i ≠ 0 → ∃ I ∈ ℐ, i ∈ I := fun w i hwi ↦ by
      by_contra hno
      push Not at hno
      exact hwi (w.2 i hno)
    have hp_bdd : ∀ w : W, BddBelow {u : ℝ | ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
        (∑ I ∈ ℐ, coordEmbed I (lam I) = w.1) ∧
          u = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)} := fun _ ↦
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (sigmaNorm_nonneg S _ _)⟩
    have hp_ne : ∀ w : W, {u : ℝ | ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
        (∑ I ∈ ℐ, coordEmbed I (lam I) = w.1) ∧
          u = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)}.Nonempty := fun w ↦
      let ⟨lam, hlam⟩ := exists_sum_coordEmbed_eq (hw_cov w)
      ⟨_, lam, hlam, rfl⟩
    have hp_nn : ∀ w : W, 0 ≤ p w := fun w ↦ primalNormOptVal_nonneg ℐ c S w.1
    have hp_zero : p 0 = 0 := by
      refine le_antisymm ?_ (hp_nn 0)
      refine csInf_le (hp_bdd 0) ⟨fun I ↦ (0 : I → ℝ), ?_, ?_⟩
      · simp only [coordEmbed_zero, Finset.sum_const_zero]; rfl
      · simp only [sigmaNorm_zero, mul_zero, Finset.sum_const_zero]
    have hp_hom : ∀ r : ℝ, 0 < r → ∀ w : W, p (r • w) = r * p w := by
      intro r hr w
      refine le_antisymm ?_ ?_
      · have hle_r : p (r • w) / r ≤ p w := by
          refine le_csInf (hp_ne w) ?_
          rintro u ⟨lam, hlam, rfl⟩
          rw [div_le_iff₀ hr]
          have hlam_r : ∑ I ∈ ℐ, coordEmbed I (r • lam I) = (r • w).1 := by
            simp only [coordEmbed_smul, ← Finset.smul_sum, hlam]; rfl
          have hobj : ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (r • lam I) =
              r * ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I) := by
            simp_rw [sigmaNorm_smul, abs_of_pos hr]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun I _ ↦ by ring
          exact (csInf_le (hp_bdd (r • w)) ⟨fun I ↦ r • lam I, hlam_r, hobj.symm⟩).trans_eq
            (mul_comm r _)
        exact ((div_le_iff₀ hr).mp hle_r).trans_eq (mul_comm _ r)
      · refine le_csInf (hp_ne (r • w)) ?_
        rintro u ⟨lam, hlam, rfl⟩
        rw [mul_comm r (p w), ← le_div_iff₀ hr]
        have hlam_inv : ∑ I ∈ ℐ, coordEmbed I (r⁻¹ • lam I) = w.1 := by
          simp only [coordEmbed_smul, ← Finset.smul_sum]
          change r⁻¹ • (∑ I ∈ ℐ, coordEmbed I (lam I)) = w.1
          rw [hlam]
          change r⁻¹ • (r • w.1) = w.1
          rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        have hobj : ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (r⁻¹ • lam I) =
            (∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)) / r := by
          simp_rw [sigmaNorm_smul, abs_of_pos (inv_pos.mpr hr)]
          rw [div_eq_inv_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun I _ ↦ by ring
        exact csInf_le (hp_bdd w) ⟨fun I ↦ r⁻¹ • lam I, hlam_inv, hobj.symm⟩
    have hp_neg : ∀ w : W, p (-w) = p w := by
      intro w
      have hle : ∀ u : W, p (-u) ≤ p u := fun u ↦ by
        refine le_csInf (hp_ne u) ?_
        rintro val ⟨lam, hlam, rfl⟩
        have hlam_n : ∑ I ∈ ℐ, coordEmbed I (-lam I) = (-u).1 := by
          simp_rw [coordEmbed_neg, Finset.sum_neg_distrib, hlam]; rfl
        have hobj : ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (-lam I) =
            ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I) := by
          simp_rw [sigmaNorm_neg]
        exact csInf_le (hp_bdd (-u)) ⟨fun I ↦ -lam I, hlam_n, hobj.symm⟩
      exact le_antisymm (hle w) (by simpa only [neg_neg] using hle (-w))
    have hp_add : ∀ w₁ w₂ : W, p (w₁ + w₂) ≤ p w₁ + p w₂ := by
      intro w₁ w₂
      suffices h1 : ∀ u₂ ∈ {u : ℝ | ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
          (∑ I ∈ ℐ, coordEmbed I (lam I) = w₂.1) ∧
            u = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)},
          p (w₁ + w₂) - u₂ ≤ p w₁ by
        have h2 : p (w₁ + w₂) - p w₁ ≤ p w₂ := by
          refine le_csInf (hp_ne w₂) fun u₂ hu₂ ↦ ?_
          linarith [h1 u₂ hu₂]
        linarith
      rintro u₂ ⟨lam₂, hlam₂, rfl⟩
      refine le_csInf (hp_ne w₁) ?_
      rintro u₁ ⟨lam₁, hlam₁, rfl⟩
      have hlam_add : ∑ I ∈ ℐ, coordEmbed I (lam₁ I + lam₂ I) = (w₁ + w₂).1 := by
        simp_rw [coordEmbed_add, Finset.sum_add_distrib, hlam₁, hlam₂]; rfl
      have hobj_le : p (w₁ + w₂) ≤
          ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam₁ I + lam₂ I) :=
        csInf_le (hp_bdd (w₁ + w₂)) ⟨fun I ↦ lam₁ I + lam₂ I, hlam_add, rfl⟩
      have hsum_le : ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam₁ I + lam₂ I) ≤
          (∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam₁ I)) +
            (∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam₂ I)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun I _ ↦ ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (sigmaNorm_add_le hS I _ _) (Real.sqrt_nonneg _)
      linarith
    let spanA : Submodule ℝ W := LinearMap.range (LinearMap.toSpanSingleton ℝ W aW)
    let eSpan : ℝ ≃ₗ[ℝ] spanA :=
      LinearEquiv.ofInjective (LinearMap.toSpanSingleton ℝ W aW) (smul_left_injective ℝ haW_ne)
    let f₀ : W →ₗ.[ℝ] ℝ :=
      { domain := spanA
        toFun := p aW • eSpan.symm.toLinearMap }
    have hf₀_le : ∀ x : f₀.domain, f₀ x ≤ p x := by
      intro x
      obtain ⟨r, rfl⟩ := eSpan.surjective x
      have hx_val : ((eSpan r : spanA) : W) = r • aW := rfl
      have hf_val : f₀ (eSpan r) = r * p aW := by
        simp [f₀, smul_eq_mul, mul_comm]
      rw [hf_val, hx_val]
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · have hneg : r * p aW ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr.le (hp_nn aW)
        exact hneg.trans (hp_nn (r • aW))
      · rw [zero_smul, zero_mul, hp_zero]
      · rw [hp_hom r hr aW]
    obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f₀ p hp_hom hp_add hf₀_le
    obtain ⟨G, hG_ext⟩ := LinearMap.exists_extend g
    let y : Fin k → ℝ := fun i ↦ G (Pi.single i 1)
    have hG_dot : ∀ b : Fin k → ℝ, G b = b ⬝ᵥ y := by
      intro b
      conv_lhs => rw [pi_eq_sum_univ b]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    have hGa : a ⬝ᵥ y = p aW := by
      rw [← hG_dot a]
      have ha_mem_span : aW ∈ spanA := ⟨1, one_smul ℝ aW⟩
      have hfa : f₀ ⟨aW, ha_mem_span⟩ = p aW := by
        have he1 : eSpan 1 = ⟨aW, ha_mem_span⟩ := Subtype.ext (one_smul ℝ aW)
        rw [← he1]
        simp [f₀, smul_eq_mul]
      calc G a = G (W.subtype aW) := rfl
        _ = g aW := congrArg (fun φ : W →ₗ[ℝ] ℝ ↦ φ aW) hG_ext
        _ = f₀ ⟨aW, ha_mem_span⟩ := hg_ext ⟨aW, ha_mem_span⟩
        _ = p aW := hfa
    have hy_feas : y ∈ dualFeasibleSet ℐ c S := by
      rw [mem_dualFeasibleSet_iff]
      intro I hI
      refine (sigmaInvNorm_sq_le_of_forall_abs_dotProduct_le hS I fun v ↦ ?_).trans_eq
        (Real.sq_sqrt (hc_nn I hI))
      have hv_mem : coordEmbed I v ∈ W := fun i hi ↦
        coordEmbed_apply_of_notMem v fun hiI ↦ hi I hI hiI
      let wv : W := ⟨coordEmbed I v, hv_mem⟩
      let t : ∀ J : Finset (Fin k), J → ℝ := fun J ↦ if hJI : J = I then hJI ▸ v else 0
      have ht_I : t I = v := by
        dsimp [t]; split_ifs with h
        · rfl
        · exact (h rfl).elim
      have ht_ne : ∀ J, J ≠ I → t J = 0 := fun J hne ↦ by
        dsimp [t]; split_ifs with h
        · exact (hne h).elim
        · rfl
      have hp_wv : p wv ≤ Real.sqrt (c I) * sigmaNorm S I v := by
        refine csInf_le (hp_bdd wv) ⟨t, ?_, ?_⟩
        · rw [Finset.sum_eq_single I
            (fun J _ hne ↦ by rw [ht_ne J hne, coordEmbed_zero])
            (fun hno ↦ (hno hI).elim), ht_I]
        · rw [Finset.sum_eq_single I
            (fun J _ hne ↦ by rw [ht_ne J hne, sigmaNorm_zero, mul_zero])
            (fun hno ↦ (hno hI).elim), ht_I]
      have hdot_eq : v ⬝ᵥ coordProjVec I y = g wv := by
        calc v ⬝ᵥ coordProjVec I y
            = coordEmbed I v ⬝ᵥ y := (coordEmbed_dotProduct I v y).symm
          _ = G (W.subtype wv) := (hG_dot (coordEmbed I v)).symm
          _ = g wv := congrArg (fun φ : W →ₗ[ℝ] ℝ ↦ φ wv) hG_ext
      have habs_g : |g wv| ≤ p wv := by
        rw [abs_le]
        refine ⟨?_, hg_le wv⟩
        have hneg_le : g (-wv) ≤ p (-wv) := hg_le (-wv)
        rw [map_neg, hp_neg] at hneg_le
        linarith
      rw [hdot_eq]
      exact habs_g.trans hp_wv
    exact ⟨y, hy_feas, hGa⟩

/-- Strong Fenchel/SOCP duality:
`primalNormOptVal ℐ c S a = dualOptVal ℐ c S a`. -/
theorem primalNormOptVal_eq_dualOptVal {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → ℝ} (hc_nn : ∀ I ∈ ℐ, 0 ≤ c I) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) {a : Fin k → ℝ} (hcov : ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, i ∈ I) :
    primalNormOptVal ℐ c S a = dualOptVal ℐ c S a := by
  obtain ⟨y, hy, hya⟩ := exists_dual_eq_primalNormOptVal hc_nn hS hcov
  have hle1 : primalNormOptVal ℐ c S a ≤ dualOptVal ℐ c S a := by
    rw [← hya, dualOptVal_def]
    refine le_csSup ?_ ⟨y, hy, rfl⟩
    refine ⟨primalNormOptVal ℐ c S a, ?_⟩
    rintro val ⟨y', hy', rfl⟩
    obtain ⟨lam₀, hlam₀⟩ := exists_sum_coordEmbed_eq hcov
    have hweak : ∀ u ∈ {u : ℝ | ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
        (∑ I ∈ ℐ, coordEmbed I (lam I) = a) ∧
          u = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)}, a ⬝ᵥ y' ≤ u := by
      rintro u ⟨lam, hlam, rfl⟩
      exact dotProduct_le_primalNorm_of_dualFeasible hS hy' hlam
    exact le_csInf ⟨_, lam₀, hlam₀, rfl⟩ hweak
  exact le_antisymm hle1 (dualOptVal_le_primalNormOptVal hc_nn hS hcov)

end DualProblem

/-! ### 5. Single-budget KKT recovery and multi-budget SDP fractional equivalence -/

section KKTAndSDP

variable {k m : ℕ}

/-- Single-budget KKT optimality verification: given dual `y` and
multipliers `α_I ≥ 0` satisfying primal feasibility and complementary slackness, the recovered
weights `λ_I = 2 α_I Σ_I⁻¹ y_I` and continuous allocation
`ν_I = (B / c_I) * (√(c_I (λ_Iᵀ Σ_I λ_I)) / ∑_J √(c_J (λ_Jᵀ Σ_J λ_J)))` are feasible and
achieve `allocMinVar ℐ S a ν = dualOptVal ℐ c S a ^ 2 / B`. -/
theorem kkt_primal_recovery {ℐ : Finset (Finset (Fin k))} {c : Finset (Fin k) → ℝ}
    (hc : ∀ I ∈ ℐ, 0 < c I) {B : ℝ} (hB : 0 < B) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {a : Fin k → ℝ} (ha : a ≠ 0) {y : Fin k → ℝ} (hy : y ∈ dualFeasibleSet ℐ c S)
    {α : Finset (Fin k) → ℝ} (hα : ∀ I ∈ ℐ, 0 ≤ α I)
    (hlam_sum : ∑ I ∈ ℐ, coordEmbed I
      ((2 * α I) • ((principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y)) = a)
    (hcs : ∀ I ∈ ℐ, α I *
      (c I - coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y) = 0) :
    let lam : ∀ I : Finset (Fin k), I → ℝ := fun I ↦
      (2 * α I) • ((principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y)
    let U : ℝ := ∑ J ∈ ℐ, Real.sqrt (c J * (lam J ⬝ᵥ principalSubmatrix S J *ᵥ lam J))
    let ν : Finset (Fin k) → ℝ := fun I ↦
      if I ∈ ℐ then (B / c I) *
        (Real.sqrt (c I * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) / U) else 0
    (∀ I ∈ ℐ, 0 ≤ ν I) ∧ (∑ I ∈ ℐ, c I * ν I ≤ B) ∧ CoversSupportReal ℐ a ν ∧
      a ⬝ᵥ y = dualOptVal ℐ c S a ∧
      allocMinVar ℐ S a ν = (dualOptVal ℐ c S a) ^ 2 / B := by
  classical
  intro lam U ν
  have hcov : ∀ i : Fin k, a i ≠ 0 → ∃ I ∈ ℐ, i ∈ I := by
    intro i hai
    obtain ⟨I, hI, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rwa [← hlam_sum, Finset.sum_apply] at hai)
    exact ⟨I, hI, by_contra fun hn ↦ hval (coordEmbed_apply_of_notMem (lam I) hn)⟩
  have hquad_eq : ∀ I ∈ ℐ, lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I = (2 * α I) ^ 2 * c I := by
    intro I hI
    have hM := posDef_principalSubmatrix hS I
    have hdet : IsUnit (principalSubmatrix S I).det :=
      (principalSubmatrix S I).isUnit_iff_isUnit_det.mp hM.isUnit
    have hMinv_M : principalSubmatrix S I *ᵥ
        ((principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y) = coordProjVec I y := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    have hq : lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I =
        (2 * α I) ^ 2 *
          (coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y) := by
      simp only [lam, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hMinv_M]
      rw [dotProduct_comm ((principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y) (coordProjVec I y)]
      ring
    rw [hq]
    rcases eq_or_lt_of_le (hα I hI) with h0 | hpos
    · simp [← h0]
    · have hq_eq :
          coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y = c I := by
        have hslack : c I -
            coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y = 0 :=
          (mul_eq_zero.mp (hcs I hI)).resolve_left hpos.ne'
        linarith
      rw [hq_eq]
  have hsqrt_eq : ∀ I ∈ ℐ,
      Real.sqrt (c I * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) = 2 * α I * c I := by
    intro I hI
    rw [hquad_eq I hI,
      show c I * ((2 * α I) ^ 2 * c I) = (2 * α I * c I) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two (hα I hI)) (hc I hI).le)
  have hterm_eq : ∀ I ∈ ℐ,
      Real.sqrt (c I * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) =
        Real.sqrt (c I) * sigmaNorm S I (lam I) := fun I hI ↦ by
    rw [sigmaNorm_def, ← Real.sqrt_mul (hc I hI).le]
  have hdot_y : a ⬝ᵥ y = U := by
    calc a ⬝ᵥ y
        = (∑ I ∈ ℐ, coordEmbed I (lam I)) ⬝ᵥ y := by rw [hlam_sum]
      _ = ∑ I ∈ ℐ, lam I ⬝ᵥ coordProjVec I y := by
            rw [sum_dotProduct]
            exact Finset.sum_congr rfl fun I _ ↦ coordEmbed_dotProduct I (lam I) y
      _ = ∑ I ∈ ℐ, 2 * α I *
            (coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y) := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            simp only [lam, smul_dotProduct, smul_eq_mul]
            rw [dotProduct_comm ((principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y)
              (coordProjVec I y)]
      _ = ∑ I ∈ ℐ, 2 * α I * c I := by
            refine Finset.sum_congr rfl fun I hI ↦ ?_
            rcases eq_or_lt_of_le (hα I hI) with h0 | hpos
            · simp [← h0]
            · have hq_eq :
                  coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y = c I := by
                have hslack : c I -
                    coordProjVec I y ⬝ᵥ (principalSubmatrix S I)⁻¹ *ᵥ coordProjVec I y = 0 :=
                  (mul_eq_zero.mp (hcs I hI)).resolve_left hpos.ne'
                linarith
              rw [hq_eq]
      _ = U := (Finset.sum_congr rfl fun I hI ↦ hsqrt_eq I hI).symm
  have hU_eq_sum : U = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I) :=
    Finset.sum_congr rfl hterm_eq
  have hdual_eq_U : dualOptVal ℐ c S a = U := by
    have hweak : dualOptVal ℐ c S a ≤ primalNormOptVal ℐ c S a :=
      dualOptVal_le_primalNormOptVal (fun I hI ↦ (hc I hI).le) hS hcov
    have hprimal_le : primalNormOptVal ℐ c S a ≤ U := by
      rw [primalNormOptVal_def]
      refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (sigmaNorm_nonneg S _ _)⟩ ⟨lam, hlam_sum, hU_eq_sum⟩
    have hU_le_dual : U ≤ dualOptVal ℐ c S a := by
      rw [← hdot_y, dualOptVal_def]
      refine le_csSup ?_ ⟨y, hy, rfl⟩
      refine ⟨primalNormOptVal ℐ c S a, ?_⟩
      rintro val ⟨y', hy', rfl⟩
      exact le_csInf ⟨_, lam, hlam_sum, hU_eq_sum⟩ fun _ ⟨lam', hlam', hr⟩ ↦
        hr ▸ dotProduct_le_primalNorm_of_dualFeasible hS hy' hlam'
    linarith
  have hU_pos : 0 < U := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    obtain ⟨I₀, hI₀, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rwa [← hlam_sum, Finset.sum_apply] at hi₀)
    have hlam_ne : lam I₀ ≠ 0 := fun h ↦ hval (by
      change coordEmbed I₀ (lam I₀) i₀ = 0
      rw [h, coordEmbed_zero]; rfl)
    have hpos_term : 0 < Real.sqrt (c I₀ * (lam I₀ ⬝ᵥ principalSubmatrix S I₀ *ᵥ lam I₀)) := by
      rw [hterm_eq I₀ hI₀]
      exact mul_pos (Real.sqrt_pos.mpr (hc I₀ hI₀)) ((sigmaNorm_pos_iff hS I₀ (lam I₀)).mpr hlam_ne)
    exact Finset.sum_pos' (fun J _ ↦ Real.sqrt_nonneg _) ⟨I₀, hI₀, hpos_term⟩
  have hν_nn : ∀ I ∈ ℐ, 0 ≤ ν I := fun I hI ↦ by
    simp only [ν, hI, ↓reduceIte]
    exact mul_nonneg (div_nonneg hB.le (hc I hI).le)
      (div_nonneg (Real.sqrt_nonneg _) hU_pos.le)
  have hν_bud : ∑ I ∈ ℐ, c I * ν I ≤ B := by
    refine le_of_eq ?_
    calc ∑ I ∈ ℐ, c I * ν I
          = ∑ I ∈ ℐ, (B / U) *
              Real.sqrt (c I * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) :=
            Finset.sum_congr rfl fun I hI ↦ by
              have hcI := (hc I hI).ne'
              simp only [ν, hI, ↓reduceIte]
              field_simp [hcI, hU_pos.ne']
      _ = (B / U) * U := (Finset.mul_sum _ _ _).symm
      _ = B := div_mul_cancel₀ B hU_pos.ne'
  have hν_cov : CoversSupportReal ℐ a ν := by
    rw [coversSupportReal_iff]
    intro i hai
    obtain ⟨I, hI, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rwa [← hlam_sum, Finset.sum_apply] at hai)
    have hiI : i ∈ I := by_contra fun hn ↦ hval (coordEmbed_apply_of_notMem (lam I) hn)
    have hlam_ne : lam I ≠ 0 := fun h ↦ hval (by
      change coordEmbed I (lam I) i = 0
      rw [h, coordEmbed_zero]; rfl)
    have hterm_pos : 0 < Real.sqrt (c I * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) := by
      rw [hterm_eq I hI]
      exact mul_pos (Real.sqrt_pos.mpr (hc I hI)) ((sigmaNorm_pos_iff hS I (lam I)).mpr hlam_ne)
    have hν_pos : 0 < ν I := by
      simp only [ν, hI, ↓reduceIte]
      exact mul_pos (div_pos hB (hc I hI)) (div_pos hterm_pos hU_pos)
    exact ⟨I, hI, hν_pos, hiI⟩
  have hlam_filt : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I), coordEmbed I (lam I) = a := by
    rw [← hlam_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_
    have hle0 : ν I ≤ 0 := not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hI, hp⟩)
    have h0 : ν I = 0 := le_antisymm hle0 (hν_nn I hI)
    simp only [ν, hI, ↓reduceIte, mul_eq_zero, div_eq_zero_iff] at h0
    have hsqrt0 : Real.sqrt (c I * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) = 0 :=
      (h0.resolve_left (by rintro (h | h) <;> linarith [hc I hI])).resolve_right hU_pos.ne'
    rw [hterm_eq I hI, mul_eq_zero] at hsqrt0
    have hsn0 := hsqrt0.resolve_left (Real.sqrt_pos.mpr (hc I hI)).ne'
    rw [(sigmaNorm_eq_zero_iff hS I (lam I)).mp hsn0, coordEmbed_zero]
  have hV_le_sum := allocMinVar_le_sum_quadForm hS hν_nn hlam_filt
  have hsum_quad : (∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
        (ν I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I)) = U ^ 2 / B := by
    have hterm_q : ∀ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
        (ν I)⁻¹ * (lam I ⬝ᵥ principalSubmatrix S I *ᵥ lam I) =
          (U / B) * (Real.sqrt (c I) * sigmaNorm S I (lam I)) := by
      intro I hIf
      obtain ⟨hI, hν_pos⟩ := Finset.mem_filter.mp hIf
      have hν_eq : ν I = (B / c I) * (Real.sqrt (c I) * sigmaNorm S I (lam I) / U) := by
        simp only [ν, hI, ↓reduceIte, hterm_eq I hI]
      have hsq_c : Real.sqrt (c I) * Real.sqrt (c I) = c I := Real.mul_self_sqrt (hc I hI).le
      rw [← sigmaNorm_sq hS.posSemidef I (lam I), inv_mul_eq_iff_eq_mul₀ hν_pos.ne', hν_eq]
      calc (sigmaNorm S I (lam I)) ^ 2
          = (B / B) * (U / U) * ((Real.sqrt (c I) * Real.sqrt (c I)) / c I) *
              (sigmaNorm S I (lam I)) ^ 2 := by
            rw [hsq_c, div_self hB.ne', div_self hU_pos.ne', div_self (hc I hI).ne']; ring
        _ = (B / c I * (Real.sqrt (c I) * sigmaNorm S I (lam I) / U)) *
              ((U / B) * (Real.sqrt (c I) * sigmaNorm S I (lam I))) := by ring
    rw [Finset.sum_congr rfl hterm_q, ← Finset.mul_sum]
    have hfilt_U : ∑ I ∈ ℐ.filter (fun I ↦ 0 < ν I),
        Real.sqrt (c I) * sigmaNorm S I (lam I) = U := by
      rw [hU_eq_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_
      have hle0 : ν I ≤ 0 := not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hI, hp⟩)
      have h0 : ν I = 0 := le_antisymm hle0 (hν_nn I hI)
      rw [← hterm_eq I hI]
      simp only [ν, hI, ↓reduceIte, mul_eq_zero, div_eq_zero_iff] at h0
      exact (h0.resolve_left (by rintro (h | h) <;> linarith [hc I hI])).resolve_right hU_pos.ne'
    rw [hfilt_U]
    ring
  have hV_le : allocMinVar ℐ S a ν ≤ (dualOptVal ℐ c S a) ^ 2 / B := by
    rw [hdual_eq_U, ← hsum_quad]
    exact hV_le_sum
  have hV_ge : (dualOptVal ℐ c S a) ^ 2 / B ≤ allocMinVar ℐ S a ν := by
    have hsingle_le : singleBudgetOptVal ℐ c B S a ≤ allocMinVar ℐ S a ν := by
      rw [singleBudgetOptVal_def]
      exact csInf_le ⟨0, fun _ ⟨ν', hnn', _, _, hr⟩ ↦
        hr ▸ allocMinVar_nonneg ℐ hS.posSemidef a hnn'⟩ ⟨ν, hν_nn, hν_bud, hν_cov, rfl⟩
    rw [singleBudgetOptVal_eq_primalNormOptVal_sq_div hc hB hS ha hcov,
      primalNormOptVal_eq_dualOptVal (fun I hI ↦ (hc I hI).le) hS hcov] at hsingle_le
    exact hsingle_le
  refine ⟨hν_nn, hν_bud, hν_cov, hdot_y.trans hdual_eq_U.symm, le_antisymm hV_le hV_ge⟩

/-- Explicit representation `infoMatrix ℐ S ν = ∑ I ∈ ℐ, ν I • submatrixInvPad S I` when
`S.PosDef`. -/
theorem infoMatrix_eq_sum_submatrixInvPad (ℐ : Finset (Finset (Fin k)))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (ν : Finset (Fin k) → ℝ) :
    infoMatrix ℐ S ν = ∑ I ∈ ℐ, ν I • submatrixInvPad S I := by
  rw [infoMatrix_def]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [hermitianPseudoInverse_coordZeroPad_eq hS I]

/-- SDP epigraph block characterization (`\label{sec:multi-budget-alg}`, `computational.tex`):
for `S.PosDef` and `∀ I ∈ ℐ, 0 ≤ ν I`, the bordered matrix
`fromBlocks (infoMatrix ℐ S ν) (replicateCol Unit a) (replicateRow Unit a) [[t]]` is positive
semidefinite iff `CoversSupportReal ℐ a ν ∧ allocMinVar ℐ S a ν ≤ t`. -/
theorem sdpBlock_infoMatrix_posSemidef_iff (ℐ : Finset (Finset (Fin k)))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ)
    {ν : Finset (Fin k) → ℝ} (hν : ∀ I ∈ ℐ, 0 ≤ ν I) (t : ℝ) :
    (fromBlocks (infoMatrix ℐ S ν) (replicateCol Unit a) (replicateRow Unit a)
        (Matrix.of fun _ _ : Unit ↦ t)).PosSemidef ↔
      CoversSupportReal ℐ a ν ∧ allocMinVar ℐ S a ν ≤ t := by
  rw [sdpBlock_posSemidef_iff, allocMinVar_def]
  refine ⟨fun ⟨_, hrange, hle⟩ ↦ ⟨(mem_range_infoMatrix_mulVec_iff hS hν a).mp hrange, hle⟩,
    fun ⟨hcov, hle⟩ ↦ ⟨posSemidef_infoMatrix ℐ hS.posSemidef hν,
      (mem_range_infoMatrix_mulVec_iff hS hν a).mpr hcov, hle⟩⟩

/-- Multi-budget SDP fractional equivalence (`\label{sec:multi-budget-alg}`, `computational.tex`):
the infimum of `t` over continuous feasible `(ν, t)` satisfying the SDP block constraint equals
`contOptimalVariance ℐ c B S a`. -/
theorem sdpOptVal_eq_contOptimalVariance (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) (a : Fin k → ℝ) :
    sInf {t : ℝ | ∃ ν ∈ contFeasibleSet ℐ c B,
      (fromBlocks (infoMatrix ℐ S ν) (replicateCol Unit a) (replicateRow Unit a)
        (Matrix.of fun _ _ : Unit ↦ t)).PosSemidef} =
      contOptimalVariance ℐ c B S a := by
  let S_sdp : Set ℝ := {t : ℝ | ∃ ν ∈ contFeasibleSet ℐ c B,
    (fromBlocks (infoMatrix ℐ S ν) (replicateCol Unit a) (replicateRow Unit a)
      (Matrix.of fun _ _ : Unit ↦ t)).PosSemidef}
  change sInf S_sdp = contOptimalVariance ℐ c B S a
  by_cases hcov : (contFeasibleSetCover ℐ c B a).Nonempty
  · have hne_sdp : S_sdp.Nonempty := by
      obtain ⟨ν₀, hν₀⟩ := hcov
      have hν₀_mem := (mem_contFeasibleSetCover_iff.mp hν₀).1
      have hν₀_cov := (mem_contFeasibleSetCover_iff.mp hν₀).2
      have hν₀_nn : ∀ I ∈ ℐ, 0 ≤ ν₀ I :=
        (satisfiesContBudget_iff.mp (mem_contFeasibleSet_iff.mp hν₀_mem).1).1
      refine ⟨allocMinVar ℐ S a ν₀, ν₀, hν₀_mem, ?_⟩
      exact (sdpBlock_infoMatrix_posSemidef_iff ℐ hS a hν₀_nn _).mpr ⟨hν₀_cov, le_rfl⟩
    refine le_antisymm ?_ ?_
    · refine le_contOptimalVariance (S := S) hcov fun ν hν ↦ ?_
      have hν_mem := (mem_contFeasibleSetCover_iff.mp hν).1
      have hν_cov := (mem_contFeasibleSetCover_iff.mp hν).2
      have hν_nn : ∀ I ∈ ℐ, 0 ≤ ν I :=
        (satisfiesContBudget_iff.mp (mem_contFeasibleSet_iff.mp hν_mem).1).1
      refine csInf_le ⟨0, fun t ⟨ν₁, hν₁, hsdp⟩ ↦ ?_⟩ ⟨ν, hν_mem, ?_⟩
      · have hν₁_nn : ∀ I ∈ ℐ, 0 ≤ ν₁ I :=
          (satisfiesContBudget_iff.mp (mem_contFeasibleSet_iff.mp hν₁).1).1
        have h := (sdpBlock_infoMatrix_posSemidef_iff ℐ hS a hν₁_nn t).mp hsdp
        exact (allocMinVar_nonneg ℐ hS.posSemidef a hν₁_nn).trans h.2
      · exact (sdpBlock_infoMatrix_posSemidef_iff ℐ hS a hν_nn _).mpr ⟨hν_cov, le_rfl⟩
    · refine le_csInf hne_sdp ?_
      rintro t ⟨ν, hν, hsdp⟩
      have hν_nn : ∀ I ∈ ℐ, 0 ≤ ν I :=
        (satisfiesContBudget_iff.mp (mem_contFeasibleSet_iff.mp hν).1).1
      obtain ⟨hcovν, hle⟩ := (sdpBlock_infoMatrix_posSemidef_iff ℐ hS a hν_nn t).mp hsdp
      exact (contOptimalVariance_le_allocMinVar hS.posSemidef
        (mem_contFeasibleSetCover_iff.mpr ⟨hν, hcovν⟩)).trans hle
  · have h_empty_sdp : S_sdp = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨ν, hν, hsdp⟩
      have hν_nn : ∀ I ∈ ℐ, 0 ≤ ν I :=
        (satisfiesContBudget_iff.mp (mem_contFeasibleSet_iff.mp hν).1).1
      obtain ⟨hcovν, _⟩ := (sdpBlock_infoMatrix_posSemidef_iff ℐ hS a hν_nn t).mp hsdp
      exact hcov ⟨ν, mem_contFeasibleSetCover_iff.mpr ⟨hν, hcovν⟩⟩
    rw [h_empty_sdp, contOptimalVariance_def, Set.not_nonempty_iff_eq_empty.mp hcov,
      Set.image_empty]

end KKTAndSDP

/-! ### 6. Erratum 1 counterexample (`dual.tex:19`, `algorithm.tex:11`, `computational.tex:22`) -/

section Erratum1

private lemma finsetUniv_fin1_sum (f : ↥(Finset.univ : Finset (Fin 1)) → ℝ) :
    ∑ x : ↥(Finset.univ : Finset (Fin 1)), f x = f ⟨0, Finset.mem_univ 0⟩ :=
  Finset.sum_eq_single (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 1)))
    (fun b _ hb ↦ (hb (Subtype.ext (Fin.eq_zero b.1))).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)

/-- Counterexample refuting both dual-constraint typos in `arXiv:2603.27414v1`: for `k = 1`,
`ℐ = {Finset.univ}`, `c _ = 4`, `S = 9 • 1`, `a _ = 1`, and `B = 1`, we have
`primalNormOptVal ℐ c S a = 6`, `dualOptVal ℐ c S a = 6`, and `singleBudgetOptVal ℐ c B S a = 36`,
whereas replacing `y_Iᵀ Σ_I⁻¹ y_I ≤ c_I` by `y_Iᵀ Σ_I y_I ≤ c_I` (`dual.tex:19`) gives `2 / 3`
and replacing it by `y_Iᵀ Σ_I y_I ≤ c_I⁻¹` (`algorithm.tex:11`, `computational.tex:22`) gives
`1 / 6`. -/
theorem exists_dual_constraint_erratum_counterexample :
    ∃ (ℐ : Finset (Finset (Fin 1))) (c : Finset (Fin 1) → ℝ)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin 1 → ℝ) (B : ℝ),
      (∀ I ∈ ℐ, 0 < c I) ∧ 0 < B ∧ S.PosDef ∧ a ≠ 0 ∧
      (∀ i : Fin 1, a i ≠ 0 → ∃ I ∈ ℐ, i ∈ I) ∧
      primalNormOptVal ℐ c S a = 6 ∧
      dualOptVal ℐ c S a = 6 ∧
      singleBudgetOptVal ℐ c B S a = 36 ∧
      sSup {val : ℝ | ∃ y : Fin 1 → ℝ,
        (∀ I ∈ ℐ, coordProjVec I y ⬝ᵥ principalSubmatrix S I *ᵥ coordProjVec I y ≤ c I) ∧
          val = a ⬝ᵥ y} = 2 / 3 ∧
      sSup {val : ℝ | ∃ y : Fin 1 → ℝ,
        (∀ I ∈ ℐ, coordProjVec I y ⬝ᵥ principalSubmatrix S I *ᵥ coordProjVec I y ≤ (c I)⁻¹) ∧
          val = a ⬝ᵥ y} = 1 / 6 := by
  let ℐ : Finset (Finset (Fin 1)) := {Finset.univ}
  let c : Finset (Fin 1) → ℝ := fun _ ↦ 4
  let S : Matrix (Fin 1) (Fin 1) ℝ := (9 : ℝ) • 1
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let B : ℝ := 1
  have hc : ∀ I ∈ ℐ, 0 < c I := fun _ _ ↦ by norm_num [c]
  have hB : 0 < B := by norm_num [B]
  have hS : S.PosDef := (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num)
  have ha : a ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [a] at this
  have hcov : ∀ i : Fin 1, a i ≠ 0 → ∃ I ∈ ℐ, i ∈ I := fun i _ ↦
    ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ i⟩
  have hprimal : primalNormOptVal ℐ c S a = 6 := by
    rw [primalNormOptVal_def]
    have hmem_lam : ∀ lam : (∀ I : Finset (Fin 1), I → ℝ),
        (∑ I ∈ ℐ, coordEmbed I (lam I) = a) →
          ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I) = 6 := by
      intro lam hlam
      have hlam0 : lam Finset.univ ⟨0, Finset.mem_univ 0⟩ = 1 := by
        have h0 := congrFun hlam 0
        rw [Finset.sum_apply, Finset.sum_singleton,
          coordEmbed_apply_of_mem _ (Finset.mem_univ 0)] at h0
        exact h0
      have hquad : lam Finset.univ ⬝ᵥ principalSubmatrix S Finset.univ *ᵥ lam Finset.univ = 9 := by
        simp only [dotProduct, mulVec, principalSubmatrix_apply, S, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, finsetUniv_fin1_sum, ↓reduceIte, hlam0]
        norm_num
      rw [Finset.sum_singleton, sigmaNorm_def, hquad]
      dsimp only [c]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
      norm_num
    have hlam1 : ∑ I ∈ ℐ, coordEmbed I (fun _ : I ↦ (1 : ℝ)) = a := by
      ext i; fin_cases i
      rw [Finset.sum_apply, Finset.sum_singleton, coordEmbed_apply_of_mem _ (Finset.mem_univ _)]
    have h6_mem : (6 : ℝ) ∈ {u : ℝ | ∃ lam : ∀ I : Finset (Fin 1), I → ℝ,
        (∑ I ∈ ℐ, coordEmbed I (lam I) = a) ∧
          u = ∑ I ∈ ℐ, Real.sqrt (c I) * sigmaNorm S I (lam I)} :=
      ⟨fun _ _ ↦ 1, hlam1, (hmem_lam _ hlam1).symm⟩
    refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (sigmaNorm_nonneg S _ _)⟩ h6_mem)
      (le_csInf ⟨6, h6_mem⟩ fun u ⟨lam, hlam, hr⟩ ↦ by rw [hr, hmem_lam lam hlam])
  have hdual : dualOptVal ℐ c S a = 6 :=
    (primalNormOptVal_eq_dualOptVal (fun I hI ↦ (hc I hI).le) hS hcov).symm.trans hprimal
  have hsingle : singleBudgetOptVal ℐ c B S a = 36 := by
    rw [singleBudgetOptVal_eq_primalNormOptVal_sq_div hc hB hS ha hcov, hprimal]
    norm_num [B]
  have hquad_S : ∀ y : Fin 1 → ℝ,
      coordProjVec Finset.univ y ⬝ᵥ principalSubmatrix S Finset.univ *ᵥ
          coordProjVec Finset.univ y = 9 * (y 0) ^ 2 := fun y ↦ by
    simp only [dotProduct, mulVec, coordProjVec_apply, principalSubmatrix_apply, S,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, finsetUniv_fin1_sum]
    simp only [↓reduceIte, mul_one]
    ring
  have hdot_y : ∀ y : Fin 1 → ℝ, a ⬝ᵥ y = y 0 := fun y ↦ by
    simp [dotProduct, a]
  have htypo1 : sSup {val : ℝ | ∃ y : Fin 1 → ℝ,
      (∀ I ∈ ℐ, coordProjVec I y ⬝ᵥ principalSubmatrix S I *ᵥ coordProjVec I y ≤ c I) ∧
        val = a ⬝ᵥ y} = 2 / 3 := by
    have hbd : ∀ val ∈ {val : ℝ | ∃ y : Fin 1 → ℝ,
        (∀ I ∈ ℐ, coordProjVec I y ⬝ᵥ principalSubmatrix S I *ᵥ coordProjVec I y ≤ c I) ∧
          val = a ⬝ᵥ y}, val ≤ 2 / 3 := by
      rintro val ⟨y, hy, rfl⟩
      have h9 := hy Finset.univ (Finset.mem_singleton_self _)
      rw [hquad_S] at h9
      rw [hdot_y]
      nlinarith [sq_nonneg (y 0 - 2 / 3)]
    refine le_antisymm
      (csSup_le ⟨0, fun _ ↦ 0,
        by simp only [ℐ, Finset.mem_singleton, forall_eq, hquad_S, c]; norm_num,
        by simp [hdot_y]⟩ hbd)
      (le_csSup ⟨2 / 3, hbd⟩ ⟨fun _ ↦ 2 / 3,
        by simp only [ℐ, Finset.mem_singleton, forall_eq, hquad_S, c]; norm_num,
        by simp [hdot_y]⟩)
  have htypo2 : sSup {val : ℝ | ∃ y : Fin 1 → ℝ,
      (∀ I ∈ ℐ, coordProjVec I y ⬝ᵥ principalSubmatrix S I *ᵥ coordProjVec I y ≤ (c I)⁻¹) ∧
        val = a ⬝ᵥ y} = 1 / 6 := by
    have hbd : ∀ val ∈ {val : ℝ | ∃ y : Fin 1 → ℝ,
        (∀ I ∈ ℐ, coordProjVec I y ⬝ᵥ principalSubmatrix S I *ᵥ coordProjVec I y ≤ (c I)⁻¹) ∧
          val = a ⬝ᵥ y}, val ≤ 1 / 6 := by
      rintro val ⟨y, hy, rfl⟩
      have h9 := hy Finset.univ (Finset.mem_singleton_self _)
      rw [hquad_S] at h9
      rw [hdot_y]
      nlinarith [sq_nonneg (y 0 - 1 / 6)]
    refine le_antisymm
      (csSup_le ⟨0, fun _ ↦ 0,
        by simp only [ℐ, Finset.mem_singleton, forall_eq, hquad_S, c]; norm_num,
        by simp [hdot_y]⟩ hbd)
      (le_csSup ⟨1 / 6, hbd⟩ ⟨fun _ ↦ 1 / 6,
        by simp only [ℐ, Finset.mem_singleton, forall_eq, hquad_S, c]; norm_num,
        by simp [hdot_y]⟩)
  exact ⟨ℐ, c, S, a, B, hc, hB, hS, ha, hcov, hprimal, hdual, hsingle, htypo1, htypo2⟩

end Erratum1

end Papers.arxiv_2603_27414
