module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Shutty, Mary Wootters, "Low-bandwidth
   recovery of linear functions of Reed-Solomon-encoded data", arXiv:2107.11847 (v1),
   https://arxiv.org/abs/2107.11847, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.117. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Trace.Defs

import PaperLib.FieldTheory.Finite.SubfieldLattice

/-!
# Low-Bandwidth Function Evaluation, Reed–Solomon Encoders, and Trace Orthogonal Complements

This module formalizes the foundational definitions and linear-algebraic preliminaries of Shutty
and Wootters, *Low-bandwidth recovery of linear functions of Reed-Solomon-encoded data*
(`arXiv:2107.11847v1`):

1. **Low-bandwidth function evaluation (`EvaluationScheme`, `HasEvaluationScheme`,
   `HasFaultTolerantEvaluationScheme`)**: for a code `C : M → (ι → F)` and a function family
   `ℱ : Set (M → F)`, an evaluation scheme assigns bit lengths `b_j : ℕ`, local encoders
   `g_j : F → (Fin b_j → Bool)`, and a reconstruction function `G : (Fin (∑ j, b_j) → Bool) → F`
   computing `f x` from `(g_j (C x j))_{j ∈ ι}`, with bandwidth bound `∑ j, b_j ≤ b` and failure
   tolerance `b_j = 0` for `j ∈ I`.
2. **Reed–Solomon encoding map (`reedSolomonEncode`)**: the `F`-linear encoder
   `(Fin k → F) →ₗ[F] (ι → F)` sending `f` to `fun i ↦ ∑ j : Fin k, f j * α i ^ (j : ℕ)`, whose
   range equals the canonical `TauCeti.reedSolomonCode α k` and whose matrix presentation is
   `(TauCeti.grsVandermonde α 1 k)ᵀ`.
3. **Field-trace orthogonal complements (`traceOrtho`, `wordTraceOrtho`)**: for a field extension
   `F / B`, the `B`-orthogonal complements `V^{⊥_B} = {x : F | ∀ v ∈ V, Tr_{F/B}(x * v) = 0}` and
   `𝒱^{⊥_B} = {x : ι → F | ∀ v ∈ 𝒱, Tr_{F/B}(x ⬝ᵥ v) = 0}` via Mathlib's `Algebra.trace B F`,
   including product compatibility `wordTraceOrtho_pi`, double-orthogonal involution
   `wordTraceOrtho_wordTraceOrtho`, intersection-sum duality `wordTraceOrtho_inf`, and the
   code-dual identity `wordTraceOrtho_linearCode`.

## Main declarations

* `Papers.arxiv_2107_11847.bitsPiEquiv`: canonical bit-string flattening equivalence.
* `Papers.arxiv_2107_11847.EvaluationScheme`, `Papers.arxiv_2107_11847.HasEvaluationScheme`,
  `Papers.arxiv_2107_11847.HasFaultTolerantEvaluationScheme`: low-bandwidth function evaluation
  schemes and erasure tolerance.
* `Papers.arxiv_2107_11847.reedSolomonEncode`,
  `Papers.arxiv_2107_11847.range_reedSolomonEncode`,
  `Papers.arxiv_2107_11847.reedSolomonEncode_eq_mulVec_transpose`: Reed–Solomon encoder bridged
  to `TauCeti.reedSolomonCode` and `TauCeti.grsVandermonde`.
* `Papers.arxiv_2107_11847.traceOrtho`, `Papers.arxiv_2107_11847.wordTraceOrtho`,
  `Papers.arxiv_2107_11847.wordTraceBilin`, `Papers.arxiv_2107_11847.wordTraceOrtho_pi`,
  `Papers.arxiv_2107_11847.wordTraceOrtho_wordTraceOrtho`,
  `Papers.arxiv_2107_11847.wordTraceOrtho_inf`,
  `Papers.arxiv_2107_11847.wordTraceOrtho_linearCode`: trace-orthogonal subspaces and duality.

## Source correspondence

* `intro.tex:22-38` (Definition 1): `EvaluationScheme`, `EvaluationScheme.HasBandwidth`,
  `EvaluationScheme.ToleratesFailures`, `HasEvaluationScheme`, `HasFaultTolerantEvaluationScheme`.
* `intro.tex:73-79` (Definition 2): `reedSolomonEncode`, `reedSolomonEncode_apply`,
  `range_reedSolomonEncode`.
* `prelim1.tex:18-23`: `traceOrtho`, `wordTraceOrtho`, `wordTraceOrtho_pi`,
  `wordTraceOrtho_wordTraceOrtho`, `wordTraceOrtho_inf`, `wordTraceOrtho_linearCode`.
-/

public section

open Finset Function Matrix Polynomial Submodule TauCeti
open scoped Matrix

namespace Papers.arxiv_2107_11847

/-! ### Low-Bandwidth Function Evaluation Schemes -/

section EvaluationSchemes

/-- Canonical bit-string flattening equivalence identifying dependent node bit-vectors
`∀ j : ι, Fin (b j) → Bool` with a single bit-vector `Fin (∑ j : ι, b j) → Bool`. -/
noncomputable def bitsPiEquiv {ι : Type*} [Fintype ι] (b : ι → ℕ) :
    (∀ j : ι, Fin (b j) → Bool) ≃ (Fin (∑ j : ι, b j) → Bool) :=
  let e : (Σ j : ι, Fin (b j)) ≃ Fin (∑ j : ι, b j) :=
    Fintype.equivFinOfCardEq (by simp)
  { toFun := fun w k ↦ w (e.symm k).1 (e.symm k).2
    invFun := fun v j r ↦ v (e ⟨j, r⟩)
    left_inv := fun w ↦ by ext j r; dsimp only; rw [e.symm_apply_apply]
    right_inv := fun v ↦ by ext k; dsimp only; rw [e.apply_symm_apply] }

/-- A low-bandwidth function evaluation scheme `Φ` for a code `C : M → (ι → F)` and a family of
target functions `ℱ : Set (M → F)`, assigning bit lengths `bits f j`, local node encoders
`localEnc f j`, and a reconstruction map `decode f`. -/
@[ext]
structure EvaluationScheme {M F ι : Type*} [Fintype ι]
    (C : M → (ι → F)) (ℱ : Set (M → F)) where
  /-- Number of bits downloaded from each storage node `j : ι` for target function `f : ℱ`. -/
  bits : ℱ → ι → ℕ
  /-- Local encoding map applied by node `j : ι` to its codeword symbol. -/
  localEnc : ∀ (f : ℱ) (j : ι), F → (Fin (bits f j) → Bool)
  /-- Global decoder reconstructing `f x` from the concatenated node messages. -/
  decode : ∀ (f : ℱ), (Fin (∑ j : ι, bits f j) → Bool) → F
  /-- Exact recovery guarantee across all messages `x : M` and functions `f : ℱ`. -/
  correct : ∀ (f : ℱ) (x : M),
    decode f (bitsPiEquiv (bits f) (fun j ↦ localEnc f j (C x j))) = f.1 x

/-- An evaluation scheme `Φ` has bandwidth at most `b` (measured in bits) when `∑ j, bits f j ≤ b`
for every `f : ℱ`. -/
def EvaluationScheme.HasBandwidth {M F ι : Type*} [Fintype ι]
    {C : M → (ι → F)} {ℱ : Set (M → F)} (Φ : EvaluationScheme C ℱ) (b : ℝ) : Prop :=
  ∀ f : ℱ, ((∑ j : ι, Φ.bits f j : ℕ) : ℝ) ≤ b

/-- Characterization of `EvaluationScheme.HasBandwidth`. -/
@[simp, grind =]
theorem EvaluationScheme.hasBandwidth_iff {M F ι : Type*} [Fintype ι]
    {C : M → (ι → F)} {ℱ : Set (M → F)} (Φ : EvaluationScheme C ℱ) (b : ℝ) :
    Φ.HasBandwidth b ↔ ∀ f : ℱ, ((∑ j : ι, Φ.bits f j : ℕ) : ℝ) ≤ b := Iff.rfl

/-- An evaluation scheme `Φ` tolerates failures in `I : Set ι` when zero bits are downloaded from
every node `j ∈ I` across all target functions `f : ℱ`. -/
def EvaluationScheme.ToleratesFailures {M F ι : Type*} [Fintype ι]
    {C : M → (ι → F)} {ℱ : Set (M → F)} (Φ : EvaluationScheme C ℱ) (I : Set ι) : Prop :=
  ∀ (f : ℱ) (j : ι), j ∈ I → Φ.bits f j = 0

/-- Characterization of `EvaluationScheme.ToleratesFailures`. -/
@[simp, grind =]
theorem EvaluationScheme.toleratesFailures_iff {M F ι : Type*} [Fintype ι]
    {C : M → (ι → F)} {ℱ : Set (M → F)} (Φ : EvaluationScheme C ℱ) (I : Set ι) :
    Φ.ToleratesFailures I ↔ ∀ (f : ℱ) (j : ι), j ∈ I → Φ.bits f j = 0 := Iff.rfl

/-- Existence of an evaluation scheme for `ℱ` and `C` with bandwidth at most `b ≥ 0`. -/
def HasEvaluationScheme {M F ι : Type*} [Fintype ι]
    (C : M → (ι → F)) (ℱ : Set (M → F)) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∃ Φ : EvaluationScheme C ℱ, Φ.HasBandwidth b

/-- Existence of an evaluation scheme for `ℱ` and `C` with bandwidth at most `b ≥ 0` that
tolerates failures in `I`. -/
def HasFaultTolerantEvaluationScheme {M F ι : Type*} [Fintype ι]
    (C : M → (ι → F)) (ℱ : Set (M → F)) (b : ℝ) (I : Set ι) : Prop :=
  0 ≤ b ∧ ∃ Φ : EvaluationScheme C ℱ, Φ.HasBandwidth b ∧ Φ.ToleratesFailures I

/-- Equivalence characterizing `HasEvaluationScheme`. -/
@[simp, grind =]
theorem hasEvaluationScheme_iff {M F ι : Type*} [Fintype ι]
    (C : M → (ι → F)) (ℱ : Set (M → F)) (b : ℝ) :
    HasEvaluationScheme C ℱ b ↔ 0 ≤ b ∧ ∃ Φ : EvaluationScheme C ℱ, Φ.HasBandwidth b := Iff.rfl

/-- Equivalence characterizing `HasFaultTolerantEvaluationScheme`. -/
@[simp, grind =]
theorem hasFaultTolerantEvaluationScheme_iff {M F ι : Type*} [Fintype ι]
    (C : M → (ι → F)) (ℱ : Set (M → F)) (b : ℝ) (I : Set ι) :
    HasFaultTolerantEvaluationScheme C ℱ b I ↔
      0 ≤ b ∧ ∃ Φ : EvaluationScheme C ℱ, Φ.HasBandwidth b ∧ Φ.ToleratesFailures I := Iff.rfl

/-- Any fault-tolerant evaluation scheme also yields a plain evaluation scheme of the same
bandwidth. -/
theorem HasFaultTolerantEvaluationScheme.hasEvaluationScheme {M F ι : Type*} [Fintype ι]
    {C : M → (ι → F)} {ℱ : Set (M → F)} {b : ℝ} {I : Set ι}
    (h : HasFaultTolerantEvaluationScheme C ℱ b I) :
    HasEvaluationScheme C ℱ b :=
  ⟨h.1, h.2.imp fun _ hΦ ↦ hΦ.1⟩

/-- If `Φ` tolerates failures in `I`, then two messages whose codewords agree outside `I` yield
the exact same decoded value. -/
theorem EvaluationScheme.eval_eq_of_eqOn_compl {M F ι : Type*} [Fintype ι]
    {C : M → (ι → F)} {ℱ : Set (M → F)} {Φ : EvaluationScheme C ℱ} {I : Set ι}
    (hI : Φ.ToleratesFailures I) (f : ℱ) {x y : M} (hxy : ∀ j ∉ I, C x j = C y j) :
    f.1 x = f.1 y := by
  rw [← Φ.correct f x, ← Φ.correct f y]
  congr 2
  ext j r
  by_cases hj : j ∈ I
  · have hb0 : Φ.bits f j = 0 := hI f j hj
    have hEmpty : IsEmpty (Fin (Φ.bits f j)) := hb0 ▸ Fin.isEmpty'
    exact False.elim (hEmpty.false r)
  · rw [hxy j hj]

end EvaluationSchemes

/-! ### Reed–Solomon Encoding Map -/

section ReedSolomonEncoder

variable {F ι : Type*} [Field F]

/-- The Reed–Solomon encoding map `(Fin k → F) →ₗ[F] (ι → F)` associated with evaluation points
`α : ι → F`, sending `f` to `(∑ i : Fin k, f i * α j ^ (i : ℕ))_{j ∈ ι}`. -/
@[expose] noncomputable def reedSolomonEncode (α : ι → F) (k : ℕ) : (Fin k → F) →ₗ[F] (ι → F) :=
  (grsEvalLinearMap α 1 k).comp (Polynomial.degreeLTEquiv F k).symm.toLinearMap

/-- Defining equation for `reedSolomonEncode`. -/
theorem reedSolomonEncode_def (α : ι → F) (k : ℕ) :
    reedSolomonEncode α k =
      (grsEvalLinearMap α 1 k).comp (Polynomial.degreeLTEquiv F k).symm.toLinearMap := rfl

/-- Coordinatewise polynomial evaluation formula for `reedSolomonEncode α k`. -/
@[simp, grind =]
theorem reedSolomonEncode_apply (α : ι → F) (k : ℕ) (f : Fin k → F) (j : ι) :
    reedSolomonEncode α k f j = ∑ i : Fin k, f i * α j ^ (i : ℕ) := by
  rw [reedSolomonEncode_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    grsEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
    Polynomial.eval_eq_sum_degreeLTEquiv ((Polynomial.degreeLTEquiv F k).symm f).2,
    LinearEquiv.apply_symm_apply]

/-- The range of `reedSolomonEncode α k` equals the canonical Reed–Solomon linear code
`TauCeti.reedSolomonCode α k`. -/
@[simp]
theorem range_reedSolomonEncode (α : ι → F) (k : ℕ) :
    LinearMap.range (reedSolomonEncode α k) = reedSolomonCode α k := by
  rw [reedSolomonEncode_def, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    ← grsCode_def, ← reedSolomonCode_def]

/-- Matrix representation of `reedSolomonEncode α k` via `(grsVandermonde α 1 k)ᵀ`. -/
theorem reedSolomonEncode_eq_mulVec_transpose (α : ι → F) (k : ℕ) (f : Fin k → F) :
    reedSolomonEncode α k f = (grsVandermonde α 1 k)ᵀ *ᵥ f := by
  ext j
  rw [reedSolomonEncode_apply, Matrix.mulVec_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.transpose_apply, grsVandermonde_apply, mul_comm]

/-- Generator-matrix transpose action `(grsVandermonde α 1 k) *ᵥ w` on a vector `w : ι → F`. -/
theorem grsVandermonde_one_mulVec_apply [Fintype ι] (α : ι → F) (k : ℕ)
    (w : ι → F) (i : Fin k) :
    (grsVandermonde α 1 k *ᵥ w) i = ∑ j : ι, w j * α j ^ (i : ℕ) := by
  rw [Matrix.mulVec_apply, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [grsVandermonde_apply, mul_comm]

/-- When `α` is injective and `k ≤ Fintype.card ι`, `reedSolomonEncode α k` is injective. -/
theorem injective_reedSolomonEncode [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) : Function.Injective (reedSolomonEncode α k) := by
  rw [reedSolomonEncode_def]
  exact (injective_grsEvalLinearMap hα 1 hk).comp (Polynomial.degreeLTEquiv F k).symm.injective

/-- When `α` is injective and `k ≤ Fintype.card ι`, `grsVandermonde α 1 k` has full column rank
(its `mulVecLin` is surjective), so every `p : Fin k → F` is of the form
`grsVandermonde α 1 k *ᵥ w` for some `w : ι → F`. -/
theorem exists_grsVandermonde_mulVec_eq [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) (p : Fin k → F) :
    ∃ w : ι → F, grsVandermonde α 1 k *ᵥ w = p := by
  have hker_eq : LinearMap.ker (grsVandermonde α 1 k).mulVecLin =
      (reedSolomonCode α k).euclideanDual := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_euclideanDual, reedSolomonCode_def,
      ← generatedBy_grsVandermonde α 1 k]
    constructor
    · rintro hw _ hx
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      rw [Matrix.mulVecLin_apply] at hw
      rw [← Matrix.dotProduct_mulVec, hw, dotProduct_zero]
    · intro hw
      ext i
      have hrow : (grsVandermonde α 1 k).row i ∈ (grsVandermonde α 1 k).generatedBy := by
        rw [Matrix.mem_generatedBy_iff]
        refine ⟨Pi.single i 1, ?_⟩
        ext j
        rw [Matrix.vecMul_apply, dotProduct, Finset.sum_eq_single i
          (fun x _ hxi ↦ by simp [hxi])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
        simp [Matrix.row_apply]
      have hdot := hw _ hrow
      simpa [Matrix.mulVec_apply, Matrix.row_apply] using hdot
  have hdual := Submodule.finrank_add_finrank_euclideanDual (reedSolomonCode α k)
  have hcode : Module.finrank F (reedSolomonCode α k) = k := finrank_reedSolomonCode hα hk
  have hrk := LinearMap.finrank_range_add_finrank_ker (grsVandermonde α 1 k).mulVecLin
  rw [hker_eq, Module.finrank_fintype_fun_eq_card] at hrk
  have hrange_fin : Module.finrank F (LinearMap.range (grsVandermonde α 1 k).mulVecLin) =
      Module.finrank F (Fin k → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hrange : LinearMap.range (grsVandermonde α 1 k).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrange_fin
  exact LinearMap.range_eq_top.mp hrange p

end ReedSolomonEncoder

/-! ### Field-Trace Orthogonal Complements -/

section TraceOrthogonal

variable (B F : Type*) [Field B] [Field F] [Algebra B F]

/-- The `B`-orthogonal complement `V^{⊥_B} = {x : F | ∀ v ∈ V, Tr_{F/B}(x * v) = 0}` of a
`B`-subspace `V ≤ F`. -/
def traceOrtho (V : Submodule B F) : Submodule B F where
  carrier := {x : F | ∀ v ∈ V, Algebra.trace B F (x * v) = 0}
  zero_mem' v _ := by simp
  add_mem' hx hy v hv := by rw [add_mul, map_add, hx v hv, hy v hv, add_zero]
  smul_mem' c x hx v hv := by
    have hsmul : (c • x) * v = c • (x * v) := smul_mul_assoc c x v
    rw [hsmul, map_smul, hx v hv, smul_zero]

variable {B F}

/-- Membership characterization for `traceOrtho B F V`. -/
@[simp, grind =]
theorem mem_traceOrtho {V : Submodule B F} {x : F} :
    x ∈ traceOrtho B F V ↔ ∀ v ∈ V, Algebra.trace B F (x * v) = 0 := Iff.rfl

/-- Membership in `traceOrtho B F (Submodule.span B {a})` simplifies to `Tr_{F/B}(x * a) = 0`. -/
@[grind =]
theorem mem_traceOrtho_span_singleton {a x : F} :
    x ∈ traceOrtho B F (Submodule.span B {a}) ↔ Algebra.trace B F (x * a) = 0 := by
  rw [mem_traceOrtho]
  constructor
  · intro h
    exact h a (Submodule.subset_span (Set.mem_singleton a))
  · intro h v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hmul : x * (c • a) = c • (x * a) := mul_smul_comm c x a
    rw [hmul, map_smul, h, smul_zero]

variable (B F)

/-- The `B`-orthogonal complement `𝒱^{⊥_B} = {x : ι → F | ∀ v ∈ 𝒱, Tr_{F/B}(x ⬝ᵥ v) = 0}` of a
`B`-subspace `𝒱 ≤ ι → F`. -/
def wordTraceOrtho (ι : Type*) [Fintype ι] (𝒱 : Submodule B (ι → F)) :
    Submodule B (ι → F) where
  carrier := {x : ι → F | ∀ v ∈ 𝒱, Algebra.trace B F (x ⬝ᵥ v) = 0}
  zero_mem' v _ := by simp
  add_mem' hx hy v hv := by rw [add_dotProduct, map_add, hx v hv, hy v hv, add_zero]
  smul_mem' c x hx v hv := by
    have hsmul : (c • x) ⬝ᵥ v = c • (x ⬝ᵥ v) := by
      simp [dotProduct, Algebra.smul_def, Finset.mul_sum, mul_assoc]
    rw [hsmul, map_smul, hx v hv, smul_zero]

variable {B F}

/-- Membership characterization for `wordTraceOrtho B F ι 𝒱`. -/
@[simp, grind =]
theorem mem_wordTraceOrtho {ι : Type*} [Fintype ι] {𝒱 : Submodule B (ι → F)} {x : ι → F} :
    x ∈ wordTraceOrtho B F ι 𝒱 ↔ ∀ v ∈ 𝒱, Algebra.trace B F (x ⬝ᵥ v) = 0 := Iff.rfl

/-- The `B`-orthogonal complement of a product subspace `∏ i, V i` is the product of the
coordinatewise `B`-orthogonal complements `∏ i, V_i^{⊥_B}`. -/
theorem wordTraceOrtho_pi {ι : Type*} [Fintype ι] (V : ι → Submodule B F) :
    wordTraceOrtho B F ι (Submodule.pi Set.univ V) =
      Submodule.pi Set.univ (fun i ↦ traceOrtho B F (V i)) := by
  classical
  ext x
  simp only [mem_wordTraceOrtho, Submodule.mem_pi, Set.mem_univ, forall_true_left, mem_traceOrtho]
  constructor
  · intro hx i u hu
    have hsingle : ∀ j, (Pi.single i u : ι → F) j ∈ V j := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa using hu
      · simp [hji]
    have h0 := hx (Pi.single i u) hsingle
    have hdot : x ⬝ᵥ (Pi.single i u : ι → F) = x i * u := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rwa [hdot] at h0
  · intro hx v hv
    rw [dotProduct, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hx i (v i) (hv i)

variable (B F)

/-- Symmetric `B`-bilinear trace dot-product form `(x, y) ↦ Tr_{F/B}(x ⬝ᵥ y)` on `ι → F`. -/
@[expose] noncomputable def wordTraceBilin (ι : Type*) [Fintype ι] :
    LinearMap.BilinForm B (ι → F) :=
  LinearMap.mk₂ B (fun x y : ι → F ↦ Algebra.trace B F (x ⬝ᵥ y))
    (fun x₁ x₂ y ↦ by rw [add_dotProduct, map_add])
    (fun c x y ↦ by
      have hsmul : (c • x) ⬝ᵥ y = c • (x ⬝ᵥ y) := by
        simp [dotProduct, Algebra.smul_def, Finset.mul_sum, mul_assoc]
      rw [hsmul, map_smul])
    (fun x y₁ y₂ ↦ by rw [dotProduct_add, map_add])
    (fun c x y ↦ by
      have hsmul : x ⬝ᵥ (c • y) = c • (x ⬝ᵥ y) := by
        simp [dotProduct, Algebra.smul_def, Finset.mul_sum, mul_left_comm]
      rw [hsmul, map_smul])

variable {B F}

/-- Evaluation of `wordTraceBilin`. -/
@[simp]
theorem wordTraceBilin_apply {ι : Type*} [Fintype ι] (x y : ι → F) :
    wordTraceBilin B F ι x y = Algebra.trace B F (x ⬝ᵥ y) := rfl

/-- `wordTraceBilin` is symmetric. -/
theorem isSymm_wordTraceBilin (ι : Type*) [Fintype ι] :
    (wordTraceBilin B F ι).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro x y
  simp [dotProduct_comm]

/-- `wordTraceOrtho B F ι 𝒱` coincides with `Submodule.orthogonalBilin` for `wordTraceBilin`. -/
theorem wordTraceOrtho_eq_orthogonalBilin {ι : Type*} [Fintype ι] (𝒱 : Submodule B (ι → F)) :
    wordTraceOrtho B F ι 𝒱 = 𝒱.orthogonalBilin (wordTraceBilin B F ι) := by
  ext x
  rw [mem_wordTraceOrtho, Submodule.mem_orthogonalBilin]
  refine forall₂_congr fun v _ ↦ ?_
  rw [wordTraceBilin_apply, dotProduct_comm]

/-- When `F` is finite, `wordTraceBilin B F ι` is nondegenerate. -/
theorem nondegenerate_wordTraceBilin [Finite F] (ι : Type*) [Fintype ι] :
    (wordTraceBilin B F ι).Nondegenerate := by
  classical
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  ext i
  rw [Pi.zero_apply]
  by_contra hxi
  obtain ⟨u, hu⟩ := FiniteField.trace_surjective (K := B) (L := F) 1
  have hy := LinearMap.congr_fun hx (Pi.single i ((x i)⁻¹ * u))
  simp only [LinearMap.zero_apply, wordTraceBilin_apply] at hy
  have hdot : x ⬝ᵥ (Pi.single i ((x i)⁻¹ * u) : ι → F) = u := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp [← mul_assoc, mul_inv_cancel₀ hxi]
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hdot, hu] at hy
  exact one_ne_zero hy

/-- Double `B`-orthogonal involution `(𝒱^{⊥_B})^{⊥_B} = 𝒱` in finite extensions. -/
@[simp]
theorem wordTraceOrtho_wordTraceOrtho [Finite F] {ι : Type*} [Fintype ι]
    (𝒱 : Submodule B (ι → F)) :
    wordTraceOrtho B F ι (wordTraceOrtho B F ι 𝒱) = 𝒱 := by
  have _ : Finite B := Finite.of_injective _ (algebraMap B F).injective
  rw [wordTraceOrtho_eq_orthogonalBilin, wordTraceOrtho_eq_orthogonalBilin]
  exact (wordTraceBilin B F ι).orthogonal_orthogonal (nondegenerate_wordTraceBilin ι)
    (isSymm_wordTraceBilin ι).isRefl 𝒱

/-- De Morgan law `(𝒜 ∩ ℬ)^{⊥_B} = 𝒜^{⊥_B} + ℬ^{⊥_B}` for `B`-subspaces of `ι → F`. -/
theorem wordTraceOrtho_inf [Finite F] {ι : Type*} [Fintype ι]
    (𝒜 ℬ : Submodule B (ι → F)) :
    wordTraceOrtho B F ι (𝒜 ⊓ ℬ) = wordTraceOrtho B F ι 𝒜 ⊔ wordTraceOrtho B F ι ℬ := by
  have _ : Finite B := Finite.of_injective _ (algebraMap B F).injective
  have hB := nondegenerate_wordTraceBilin (B := B) (F := F) ι
  have hR := (isSymm_wordTraceBilin (B := B) (F := F) ι).isRefl
  rw [wordTraceOrtho_eq_orthogonalBilin, wordTraceOrtho_eq_orthogonalBilin,
    wordTraceOrtho_eq_orthogonalBilin]
  change (𝒜 ⊓ ℬ).orthogonalBilin (wordTraceBilin B F ι) =
    𝒜.orthogonalBilin (wordTraceBilin B F ι) ⊔ ℬ.orthogonalBilin (wordTraceBilin B F ι)
  have h1 : 𝒜 = (𝒜.orthogonalBilin (wordTraceBilin B F ι)).orthogonalBilin (wordTraceBilin B F ι) :=
    ((wordTraceBilin B F ι).orthogonal_orthogonal hB hR 𝒜).symm
  have h2 : ℬ = (ℬ.orthogonalBilin (wordTraceBilin B F ι)).orthogonalBilin (wordTraceBilin B F ι) :=
    ((wordTraceBilin B F ι).orthogonal_orthogonal hB hR ℬ).symm
  conv_lhs => rw [h1, h2, ← Submodule.orthogonalBilin_sup]
  exact (wordTraceBilin B F ι).orthogonal_orthogonal hB hR _

/-- For an `F`-linear code `C ≤ ι → F`, its `B`-orthogonal complement coincides with its Euclidean
dual `C.euclideanDual` restricted to `B`-scalars. -/
theorem wordTraceOrtho_linearCode [Finite F] {ι : Type*} [Fintype ι]
    (C : LinearCode F ι) :
    wordTraceOrtho B F ι (C.restrictScalars B) = C.euclideanDual.restrictScalars B := by
  ext x
  simp only [mem_wordTraceOrtho, Submodule.restrictScalars_mem, Submodule.mem_euclideanDual]
  constructor
  · intro hx c hc
    by_contra hcx
    obtain ⟨u, hu⟩ := FiniteField.trace_surjective (K := B) (L := F) 1
    have hsmul : (u * (c ⬝ᵥ x)⁻¹) • c ∈ C := C.smul_mem _ hc
    have h0 := hx _ hsmul
    have hdot : x ⬝ᵥ ((u * (c ⬝ᵥ x)⁻¹) • c) = u := by
      calc
        x ⬝ᵥ ((u * (c ⬝ᵥ x)⁻¹) • c) = (u * (c ⬝ᵥ x)⁻¹) * (x ⬝ᵥ c) := by
          simp [dotProduct, Finset.mul_sum, mul_left_comm]
        _ = (u * (c ⬝ᵥ x)⁻¹) * (c ⬝ᵥ x) := by rw [dotProduct_comm]
        _ = u := by rw [mul_assoc, inv_mul_cancel₀ hcx, mul_one]
    rw [hdot, hu] at h0
    exact one_ne_zero h0
  · intro hx c hc
    rw [dotProduct_comm, hx c hc, map_zero]

end TraceOrthogonal

end Papers.arxiv_2107_11847
