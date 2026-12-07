module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Ramírez, Gonzalo Galiano, Emanuele
   Schiavi, "Non-convex non-local flows for saliency detection", arXiv:1805.09408 (v1),
   https://arxiv.org/abs/1805.09408. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1805_09408.YosidaObstacle

/-!
# Spatial Discretization and Explicit Quantized-Kernel Scheme

This module formalizes the spatial pixel/voxel mesh, Gaussian kernel stencil, discrete nonlocal
integration by parts (Section 4.2), explicit truncated patch-based scheme $P_{\varepsilon,0}(u^n)$,
and range-quantized kernel-based scheme (Section 5) from Ramírez, Galiano, and Schiavi
(`arXiv:1805.09408v1`).

## Main declarations

* `Papers.arxiv_1805_09408.pixelCoord`, `Papers.arxiv_1805_09408.voxelCoord`: 2D pixel and 3D
  voxel mesh coordinates in `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_1805_09408.kernelBallIndex`,
  `Papers.arxiv_1805_09408.discreteGaussianWeight`,
  `Papers.arxiv_1805_09408.discreteNonlocalFlux`,
  `Papers.arxiv_1805_09408.discreteSemiImplicitFlux`,
  `Papers.arxiv_1805_09408.IsSpaceTimeIteratedStep`: full space-time discrete problem
  (Eq. (19)) and discrete Green integration-by-parts / sign estimates.
* `Papers.arxiv_1805_09408.clampUnit`,
  `Papers.arxiv_1805_09408.explicitUnclampedUpdate`,
  `Papers.arxiv_1805_09408.explicitTruncatedUpdate`: Section 5 explicit truncated patch scheme
  $P_{\varepsilon,0}(u^n)$ (Eq. (20)).
* `Papers.arxiv_1805_09408.quantizedNonlocalFlux`,
  `Papers.arxiv_1805_09408.discreteNonlocalFlux_eq_quantizedNonlocalFlux`,
  `Papers.arxiv_1805_09408.IsQuantizationPartition`,
  `Papers.arxiv_1805_09408.quantizeNearest`,
  `Papers.arxiv_1805_09408.kernelBasedStep`,
  `Papers.arxiv_1805_09408.kernelBasedStep_sub_explicitTruncated_le`: range-quantized kernel
  scheme (Eq. (23)), exact level-set equivalence, `[0, 1]` range invariance, and half-gap error
  bound against hard clamping.

## Source correspondence (`arXiv:1805.09408v1`, `arxiv.tex`)

* Section 4.2 (`arxiv.tex:893–932`, Eq. (19)): `pixelCoord`, `kernelBallIndex`,
  `discreteGaussianWeight`, `discreteNonlocalFlux`, `discreteSemiImplicitFlux`,
  `IsSpaceTimeIteratedStep`, `sum_discreteSemiImplicitFlux_mul_eq`,
  `sum_discreteSemiImplicitFlux_mul_negPart_nonneg`,
  `sum_discreteSemiImplicitFlux_mul_sub_one_posPart_nonpos`.
* Section 5 (`arxiv.tex:930–1013`, Eqs. (20)–(23)): `clampUnit`, `explicitUnclampedUpdate`,
  `explicitTruncatedUpdate`, `quantizedNonlocalFlux`,
  `discreteNonlocalFlux_eq_quantizedNonlocalFlux`, `IsQuantizationPartition`, `quantizeNearest`,
  `kernelBasedStep`, `kernelBasedStep_sub_explicitTruncated_le`.
* Section 6.4 (`arxiv.tex:1164–1165`): `voxelCoord`.

## Formalization notes

* In Section 5 (`arxiv.tex:971, 975`), Eq. (21) omits the global `(1 - \tau a)^{-1}`
  parentheses around `u^n[k] - \tau b[k]` (present in Eq. (20) and Eq. (23)),
  and line 975 prints `\tilde u^{n+1}[k] = \min(1, \max(0, \tilde u^{n+1}[k]))`;
  `explicitTruncatedUpdate` implements the consistent form from Eq. (20).
-/

public section

noncomputable section

namespace Papers.arxiv_1805_09408

open Set Finset Real
open scoped BigOperators

section SpaceDiscretization

/-- Uniform 2D pixel mesh coordinate `x_k ∈ ℝ²`. -/
def pixelCoord {L M : ℕ} (k : Fin L × Fin M) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(k.1 : ℝ), (k.2 : ℝ)]

/-- Uniform 3D voxel mesh coordinate `x_k ∈ ℝ³`. -/
def voxelCoord {L M D : ℕ} (k : Fin L × Fin M × Fin D) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(k.1 : ℝ), (k.2.1 : ℝ), (k.2.2 : ℝ)]

/-- Local neighborhood index set `I_B^k = {m | ‖x_k - x_m‖ < 2 ρ}`. -/
def kernelBallIndex {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (x : ι → E) (ρ : ℝ) (k : ι) : Finset ι :=
  Finset.univ.filter fun m ↦ ‖x k - x m‖ < 2 * ρ

/-- Membership characterization for `kernelBallIndex`. -/
theorem mem_kernelBallIndex_iff {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (x : ι → E) (ρ : ℝ) (k m : ι) :
    m ∈ kernelBallIndex x ρ k ↔ ‖x k - x m‖ < 2 * ρ := by
  simp [kernelBallIndex]

/-- Symmetry of the ball stencil: `m ∈ I_B^k ↔ k ∈ I_B^m`. -/
theorem mem_kernelBallIndex_symm {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (x : ι → E) (ρ : ℝ) (k m : ι) :
    m ∈ kernelBallIndex x ρ k ↔ k ∈ kernelBallIndex x ρ m := by
  rw [mem_kernelBallIndex_iff, mem_kernelBallIndex_iff, norm_sub_rev]

/-- Discrete Gaussian spatial weight `w[k, m] = gaussianSpatialKernel C ρ (x_k - x_m)`. -/
def discreteGaussianWeight {ι E : Type*} [SeminormedAddCommGroup E]
    (x : ι → E) (C ρ : ℝ) (k m : ι) : ℝ :=
  gaussianSpatialKernel C ρ (x k - x m)

/-- Symmetry of `discreteGaussianWeight`. -/
theorem discreteGaussianWeight_symm {ι E : Type*} [SeminormedAddCommGroup E]
    (x : ι → E) (C ρ : ℝ) (k m : ι) :
    discreteGaussianWeight x C ρ k m = discreteGaussianWeight x C ρ m k := by
  dsimp only [discreteGaussianWeight]
  rw [← neg_sub (x m) (x k), gaussianSpatialKernel_neg]

/-- Nonnegativity of `discreteGaussianWeight` for `0 ≤ C`. -/
theorem discreteGaussianWeight_nonneg {ι E : Type*} [SeminormedAddCommGroup E]
    (x : ι → E) {C : ℝ} (hC : 0 ≤ C) (ρ : ℝ) (k m : ι) :
    0 ≤ discreteGaussianWeight x C ρ k m :=
  gaussianSpatialKernel_nonneg hC ρ (x k - x m)

/-- Discrete explicit nonlocal diffusion operator
`∑_{m ∈ I_B^k} w[k, m] k_{ε,p}(v[m] - v[k])`. -/
def discreteNonlocalFlux {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (ε p : ℝ) (v : ι → ℝ) (k : ι) : ℝ :=
  ∑ m ∈ I k, w k m * diffKernel ε p (v m - v k)

/-- Definitional formula for `discreteNonlocalFlux`. -/
theorem discreteNonlocalFlux_def {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (ε p : ℝ) (v : ι → ℝ) :
    discreteNonlocalFlux w I ε p v = fun k ↦ ∑ m ∈ I k, w k m * diffKernel ε p (v m - v k) := (rfl)

/-- Discrete semi-implicit nonlocal diffusion operator
`∑_{m ∈ I_B^k} w[k, m] \tilde k_{ε,p}(u[m] - u[k], v[m] - v[k])`. -/
def discreteSemiImplicitFlux {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (ε p : ℝ) (u v : ι → ℝ) (k : ι) : ℝ :=
  ∑ m ∈ I k, w k m * semiImplicitKernel ε p (u m - u k) (v m - v k)

/-- Definitional formula for `discreteSemiImplicitFlux`. -/
theorem discreteSemiImplicitFlux_def {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (ε p : ℝ) (u v : ι → ℝ) :
    discreteSemiImplicitFlux w I ε p u v =
      fun k ↦ ∑ m ∈ I k, w k m * semiImplicitKernel ε p (u m - u k) (v m - v k) := (rfl)

/-- On the diagonal `v = u`, `discreteSemiImplicitFlux` reduces to `discreteNonlocalFlux`. -/
theorem discreteSemiImplicitFlux_self {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (ε p : ℝ) (u : ι → ℝ) :
    discreteSemiImplicitFlux w I ε p u u = discreteNonlocalFlux w I ε p u := by
  ext k
  simp [discreteSemiImplicitFlux_def, discreteNonlocalFlux_def]

/-- Full space-time semi-implicit linear problem on discrete spatial nodes. -/
def IsSpaceTimeIteratedStep {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (α ε p rj a τ : ℝ) (b uPrev vPrev vNext : ι → ℝ) : Prop :=
  ∀ k : ι,
    (1 - τ * a) * vNext k - τ * α * discreteSemiImplicitFlux w I ε p uPrev vNext k +
      (τ / rj) * (vNext k * chiZero vPrev k + (vNext k - 1) * chiOne vPrev k) =
      uPrev k - τ * b k

/-- Discrete nonlocal Green integration by parts on any finite mesh with symmetric stencil `I`
and symmetric weights `w`. -/
theorem sum_discreteSemiImplicitFlux_mul_eq {ι : Type*} [Fintype ι]
    {w : ι → ι → ℝ} (hw_symm : ∀ k m, w k m = w m k)
    {I : ι → Finset ι} (hI_symm : ∀ k m, m ∈ I k ↔ k ∈ I m)
    (ε p : ℝ) (u v g : ι → ℝ) :
    ∑ k : ι, discreteSemiImplicitFlux w I ε p u v k * g k =
      -(1 / 2 : ℝ) * ∑ k : ι, ∑ m ∈ I k,
        w k m * semiImplicitKernel ε p (u m - u k) (v m - v k) * (g m - g k) := by
  classical
  let term : ι → ι → ℝ := fun k m ↦
    if m ∈ I k then w k m * semiImplicitKernel ε p (u m - u k) (v m - v k) else 0
  have hterm_symm : ∀ k m, term m k = -term k m := by
    intro k m
    dsimp only [term]
    by_cases hkm : m ∈ I k
    · have hmk : k ∈ I m := (hI_symm k m).mp hkm
      simp only [hkm, hmk, ↓reduceIte]
      rw [hw_symm m k,
        show u k - u m = -(u m - u k) by ring, show v k - v m = -(v m - v k) by ring,
        semiImplicitKernel_neg_left, semiImplicitKernel_neg_right, mul_neg]
    · have hmk : k ∉ I m := fun h ↦ hkm ((hI_symm k m).mpr h)
      simp only [hkm, hmk, ↓reduceIte, neg_zero]
  have h_expand : ∀ f : ι → ι → ℝ,
      ∑ k : ι, ∑ m : ι, term k m * f k m =
        ∑ k : ι, ∑ m ∈ I k, w k m * semiImplicitKernel ε p (u m - u k) (v m - v k) * f k m := by
    intro f
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum_ite : ∑ m : ι, term k m * f k m =
        ∑ m ∈ Finset.univ,
          if m ∈ I k then w k m * semiImplicitKernel ε p (u m - u k) (v m - v k) * f k m
          else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [term]
      split_ifs <;> ring
    have hfilt : (Finset.univ.filter fun m ↦ m ∈ I k) = I k := by
      ext m
      simp
    rw [hsum_ite, ← Finset.sum_filter, hfilt]
  have h1 : ∑ k : ι, discreteSemiImplicitFlux w I ε p u v k * g k =
      ∑ k : ι, ∑ m : ι, term k m * g k := by
    rw [h_expand (fun k _ ↦ g k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [discreteSemiImplicitFlux_def, Finset.sum_mul]
  have h2 : ∑ k : ι, ∑ m : ι, term k m * g k =
      -(∑ k : ι, ∑ m : ι, term k m * g m) := by
    have hneg : ∑ k : ι, ∑ m : ι, term k m * g k =
        -(∑ k : ι, ∑ m : ι, term m k * g k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hterm_symm m k]
      ring
    rw [hneg, Finset.sum_comm]
  have h3 : ∑ k : ι, ∑ m ∈ I k,
      w k m * semiImplicitKernel ε p (u m - u k) (v m - v k) * (g m - g k) =
      ∑ k : ι, ∑ m : ι, term k m * g m - ∑ k : ι, ∑ m : ι, term k m * g k := by
    rw [← h_expand (fun k m ↦ g m - g k), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [h3, h1, h2]
  ring

/-- Discrete positivity `0 ≤ ∑ k, discreteSemiImplicitFlux w I ε p u v k * max (-v k) 0`. -/
theorem sum_discreteSemiImplicitFlux_mul_negPart_nonneg {ι : Type*} [Fintype ι]
    {w : ι → ι → ℝ} (hw_symm : ∀ k m, w k m = w m k) (hw_nonneg : ∀ k m, 0 ≤ w k m)
    {I : ι → Finset ι} (hI_symm : ∀ k m, m ∈ I k ↔ k ∈ I m)
    (ε p : ℝ) (u v : ι → ℝ) :
    0 ≤ ∑ k : ι, discreteSemiImplicitFlux w I ε p u v k * max (-v k) 0 := by
  rw [sum_discreteSemiImplicitFlux_mul_eq hw_symm hI_symm]
  refine mul_nonneg_of_nonpos_of_nonpos (by norm_num) ?_
  refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun m _ ↦ ?_
  rw [mul_assoc]
  refine mul_nonpos_of_nonneg_of_nonpos (hw_nonneg k m) ?_
  exact semiImplicitKernel_sub_mul_nonpos_of_mul_nonpos ε p (u m - u k)
    (sub_mul_sub_nonpos_of_antitone (ψ := fun t : ℝ ↦ max (-t) 0)
      (fun a b hab ↦ max_le_max_right 0 (neg_le_neg hab)) (v m) (v k))

/-- Discrete nonpositivity `∑ k, discreteSemiImplicitFlux w I ε p u v k * max (v k - 1) 0 ≤ 0`. -/
theorem sum_discreteSemiImplicitFlux_mul_sub_one_posPart_nonpos {ι : Type*} [Fintype ι]
    {w : ι → ι → ℝ} (hw_symm : ∀ k m, w k m = w m k) (hw_nonneg : ∀ k m, 0 ≤ w k m)
    {I : ι → Finset ι} (hI_symm : ∀ k m, m ∈ I k ↔ k ∈ I m)
    (ε p : ℝ) (u v : ι → ℝ) :
    ∑ k : ι, discreteSemiImplicitFlux w I ε p u v k * max (v k - 1) 0 ≤ 0 := by
  rw [sum_discreteSemiImplicitFlux_mul_eq hw_symm hI_symm]
  refine mul_nonpos_of_nonpos_of_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
  rw [mul_assoc]
  refine mul_nonneg (hw_nonneg k m) ?_
  exact semiImplicitKernel_sub_mul_nonneg_of_mul_nonneg ε p (u m - u k)
    (sub_mul_sub_nonneg_of_monotone (φ := fun t : ℝ ↦ max (t - 1) 0)
      (fun a b hab ↦ max_le_max_right 0 (sub_le_sub_right hab 1)) (v m) (v k))

end SpaceDiscretization

section ExplicitAndQuantizedKernel

/-- Hard truncation onto `[0, 1]`: `clampUnit t = min 1 (max 0 t)`. -/
def clampUnit (t : ℝ) : ℝ :=
  min 1 (max 0 t)

/-- Definitional formula for `clampUnit`. -/
theorem clampUnit_def (t : ℝ) : clampUnit t = min 1 (max 0 t) := (rfl)

/-- Every value of `clampUnit` lies in `[0, 1]`. -/
theorem clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [clampUnit_def]
  exact ⟨le_min zero_le_one (le_max_left 0 t), min_le_left 1 _⟩

/-- `clampUnit` acts as the identity on `[0, 1]`. -/
theorem clampUnit_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : clampUnit t = t := by
  rw [clampUnit_def, max_eq_right ht0, min_eq_right ht1]

/-- `clampUnit t = 0` when `t ≤ 0`. -/
theorem clampUnit_of_le_zero {t : ℝ} (ht : t ≤ 0) : clampUnit t = 0 := by
  rw [clampUnit_def, max_eq_left ht, min_eq_right zero_le_one]

/-- `clampUnit t = 1` when `1 ≤ t`. -/
theorem clampUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) : clampUnit t = 1 := by
  rw [clampUnit_def, max_eq_right (zero_le_one.trans ht), min_eq_left ht]

/-- Unclamped explicit Euler patch step:
`(1 - τ a)⁻¹ (τ α K_{ε,p}(u^n)[k] + u^n[k] - τ b[k])`. -/
def explicitUnclampedUpdate {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (α ε p τ a : ℝ) (b uPrev : ι → ℝ) (k : ι) : ℝ :=
  (1 - τ * a)⁻¹ * (τ * α * discreteNonlocalFlux w I ε p uPrev k + uPrev k - τ * b k)

/-- Definitional formula for `explicitUnclampedUpdate`. -/
theorem explicitUnclampedUpdate_def {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (α ε p τ a : ℝ) (b uPrev : ι → ℝ) (k : ι) :
    explicitUnclampedUpdate w I α ε p τ a b uPrev k =
      (1 - τ * a)⁻¹ * (τ * α * discreteNonlocalFlux w I ε p uPrev k + uPrev k - τ * b k) := (rfl)

/-- Explicit truncated patch-based update into `[0, 1]`. -/
def explicitTruncatedUpdate {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (α ε p τ a : ℝ) (b uPrev : ι → ℝ) (k : ι) : ℝ :=
  clampUnit (explicitUnclampedUpdate w I α ε p τ a b uPrev k)

/-- The explicit truncated update always lies in `[0, 1]`. -/
theorem explicitTruncatedUpdate_mem_Icc {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (α ε p τ a : ℝ) (b uPrev : ι → ℝ) (k : ι) :
    explicitTruncatedUpdate w I α ε p τ a b uPrev k ∈ Set.Icc (0 : ℝ) 1 :=
  clampUnit_mem_Icc _

/-- Fixed-level discrete convolution operator $K_{\varepsilon,p}^i(v)[k]$
evaluated at quantization level `qi`. -/
def quantizedNonlocalFlux {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (ε p : ℝ) (qi : ℝ) (v : ι → ℝ) (k : ι) : ℝ :=
  ∑ m ∈ I k, w k m * diffKernel ε p (v m - qi)

/-- Definitional formula for `quantizedNonlocalFlux`. -/
theorem quantizedNonlocalFlux_def {ι : Type*} (w : ι → ι → ℝ) (I : ι → Finset ι)
    (ε p qi : ℝ) (v : ι → ℝ) (k : ι) :
    quantizedNonlocalFlux w I ε p qi v k = ∑ m ∈ I k, w k m * diffKernel ε p (v m - qi) := (rfl)

/-- Exact identity `K_{ε,p}(v)[k] = K_{ε,p}^i(v)[k]` whenever `v[k] = q_i`
on quantized values. -/
theorem discreteNonlocalFlux_eq_quantizedNonlocalFlux {ι : Type*} (w : ι → ι → ℝ)
    (I : ι → Finset ι) (ε p : ℝ) {v : ι → ℝ} {k : ι} {qi : ℝ} (hvk : v k = qi) :
    discreteNonlocalFlux w I ε p v k = quantizedNonlocalFlux w I ε p qi v k := by
  rw [discreteNonlocalFlux_def, quantizedNonlocalFlux_def]
  simp only [hvk]

/-- Valid quantization partition `0 = q_0 < q_1 < ... < q_{Q-1} = 1`. -/
structure IsQuantizationPartition {Q : ℕ} (hQ : 0 < Q) (q : Fin Q → ℝ) : Prop where
  strictMono : StrictMono q
  zero_eq : q ⟨0, hQ⟩ = 0
  last_eq : q ⟨Q - 1, Nat.sub_lt hQ Nat.one_pos⟩ = 1

/-- Nearest-level index `argmin_{i} |q_i - y|`. -/
def quantizeNearest {Q : ℕ} (hQ : 0 < Q) (q : Fin Q → ℝ) (y : ℝ) : Fin Q :=
  (Finset.univ.exists_min_image (fun i : Fin Q ↦ |q i - y|)
    ⟨⟨0, hQ⟩, Finset.mem_univ _⟩).choose

/-- Optimality of `quantizeNearest`: `|q (argmin) - y| ≤ |q j - y|` for all `j : Fin Q`. -/
theorem quantizeNearest_le {Q : ℕ} (hQ : 0 < Q) (q : Fin Q → ℝ) (y : ℝ) (j : Fin Q) :
    |q (quantizeNearest hQ q y) - y| ≤ |q j - y| :=
  (Finset.univ.exists_min_image (fun i : Fin Q ↦ |q i - y|)
    ⟨⟨0, hQ⟩, Finset.mem_univ _⟩).choose_spec.2 j (Finset.mem_univ j)

/-- Nearest quantization of `y ≤ 0` equals `0` when `0` is the bottom partition node. -/
theorem quantizeNearest_of_le_zero {Q : ℕ} {hQ : 0 < Q} {q : Fin Q → ℝ}
    (hq : IsQuantizationPartition hQ q) {y : ℝ} (hy : y ≤ 0) :
    q (quantizeNearest hQ q y) = 0 := by
  let j := quantizeNearest hQ q y
  have hmin := quantizeNearest_le hQ q y ⟨0, hQ⟩
  rw [hq.zero_eq] at hmin
  have hj0 : (⟨0, hQ⟩ : Fin Q) ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le j.1)
  have hj_ge : 0 ≤ q j := hq.zero_eq ▸ hq.strictMono.monotone hj0
  rw [abs_of_nonneg (sub_nonneg.mpr (hy.trans hj_ge)),
    abs_of_nonneg (sub_nonneg.mpr hy)] at hmin
  linarith

/-- Nearest quantization of `1 ≤ y` equals `1` when `1` is the top partition node. -/
theorem quantizeNearest_of_one_le {Q : ℕ} {hQ : 0 < Q} {q : Fin Q → ℝ}
    (hq : IsQuantizationPartition hQ q) {y : ℝ} (hy : 1 ≤ y) :
    q (quantizeNearest hQ q y) = 1 := by
  let last : Fin Q := ⟨Q - 1, Nat.sub_lt hQ Nat.one_pos⟩
  let j := quantizeNearest hQ q y
  have hmin := quantizeNearest_le hQ q y last
  rw [hq.last_eq] at hmin
  have hle : j ≤ last := Fin.mk_le_mk.mpr (Nat.le_pred_of_lt j.isLt)
  have hj_le : q j ≤ 1 := (hq.strictMono.monotone hle).trans hq.last_eq.le
  rw [abs_of_nonpos (sub_nonpos.mpr (hj_le.trans hy)),
    abs_of_nonpos (sub_nonpos.mpr hy)] at hmin
  linarith

/-- Quantization rounding error relative to `clampUnit` is at most half the maximum mesh gap. -/
theorem quantizeNearest_sub_clampUnit_le {Q : ℕ} {hQ : 0 < Q} {q : Fin Q → ℝ}
    (hq : IsQuantizationPartition hQ q) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ j : ℕ, (hj : j + 1 < Q) → q ⟨j + 1, hj⟩ - q ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ δ)
    (y : ℝ) :
    |q (quantizeNearest hQ q y) - clampUnit y| ≤ δ / 2 := by
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [quantizeNearest_of_le_zero hq hy0, clampUnit_of_le_zero hy0, sub_self, abs_zero]
    positivity
  · rcases le_or_gt 1 y with hy1 | hy1
    · rw [quantizeNearest_of_one_le hq hy1, clampUnit_of_one_le hy1, sub_self, abs_zero]
      positivity
    · rw [clampUnit_eq_self hy0.le hy1.le]
      let S : Finset (Fin Q) := Finset.univ.filter fun i : Fin Q ↦ q i ≤ y
      have hS_ne : S.Nonempty := ⟨⟨0, hQ⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hq.zero_eq]; exact hy0.le⟩⟩
      let j₀ := S.max' hS_ne
      have hj₀_mem := Finset.max'_mem S hS_ne
      have hqj₀ : q j₀ ≤ y := (Finset.mem_filter.mp hj₀_mem).2
      let last : Fin Q := ⟨Q - 1, Nat.sub_lt hQ Nat.one_pos⟩
      have hj₀_lt_last : j₀ < last := by
        by_contra hnot
        have hle : last ≤ j₀ := not_lt.mp hnot
        have h1 : 1 ≤ q j₀ := hq.last_eq ▸ hq.strictMono.monotone hle
        linarith
      have hj1 : (j₀ : ℕ) + 1 < Q := by
        have : (j₀ : ℕ) < Q - 1 := hj₀_lt_last
        omega
      let j₁ : Fin Q := ⟨(j₀ : ℕ) + 1, hj1⟩
      have hj₀_lt_j₁ : j₀ < j₁ := Nat.lt_succ_self (j₀ : ℕ)
      have hqj₁ : y < q j₁ := by
        by_contra hnot
        have hle : j₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
        exact absurd (Finset.le_max' S j₁ hle) (not_le_of_gt hj₀_lt_j₁)
      have hgap_j := hgap (j₀ : ℕ) hj1
      have hmin0 := quantizeNearest_le hQ q y j₀
      have hmin1 := quantizeNearest_le hQ q y j₁
      rw [abs_of_nonpos (sub_nonpos.mpr hqj₀)] at hmin0
      rw [abs_of_nonneg (sub_nonneg.mpr hqj₁.le)] at hmin1
      linarith

/-- One step of the quantized kernel-based convolution scheme:
given quantized field `k ↦ q (idx k)`, Step 1 evaluates the quantized convolution at level
`idx k` and Step 2 rounds to the nearest quantization index. -/
def kernelBasedStep {ι : Type*} {Q : ℕ} (hQ : 0 < Q) (q : Fin Q → ℝ)
    (w : ι → ι → ℝ) (I : ι → Finset ι) (α ε p τ a : ℝ) (b : ι → ℝ)
    (idx : ι → Fin Q) (k : ι) : Fin Q :=
  let v : ι → ℝ := fun m ↦ q (idx m)
  let qi : ℝ := q (idx k)
  let uTilde : ℝ := (1 - τ * a)⁻¹ * (τ * α * quantizedNonlocalFlux w I ε p qi v k + qi - τ * b k)
  quantizeNearest hQ q uTilde

/-- Step 1 of `kernelBasedStep` agrees identically with `explicitUnclampedUpdate`
on quantized inputs. -/
theorem kernelBasedStep_pre_eq_explicitUnclamped {ι : Type*} {Q : ℕ} (q : Fin Q → ℝ)
    (w : ι → ι → ℝ) (I : ι → Finset ι) (α ε p τ a : ℝ) (b : ι → ℝ) (idx : ι → Fin Q) (k : ι) :
    (1 - τ * a)⁻¹ *
        (τ * α * quantizedNonlocalFlux w I ε p (q (idx k)) (fun m ↦ q (idx m)) k +
          q (idx k) - τ * b k) =
      explicitUnclampedUpdate w I α ε p τ a b (fun m ↦ q (idx m)) k := by
  rw [explicitUnclampedUpdate,
    ← discreteNonlocalFlux_eq_quantizedNonlocalFlux w I ε p
      (v := fun m ↦ q (idx m)) (k := k) (qi := q (idx k)) rfl]

/-- Values produced by `kernelBasedStep` stay inside `Set.range q` and inside `[0, 1]`
when `q` is a quantization partition. -/
theorem kernelBasedStep_mem_Icc {ι : Type*} {Q : ℕ} {hQ : 0 < Q} {q : Fin Q → ℝ}
    (hq : IsQuantizationPartition hQ q) (w : ι → ι → ℝ) (I : ι → Finset ι)
    (α ε p τ a : ℝ) (b : ι → ℝ) (idx : ι → Fin Q) (k : ι) :
    q (kernelBasedStep hQ q w I α ε p τ a b idx k) ∈ Set.Icc (0 : ℝ) 1 := by
  let j := kernelBasedStep hQ q w I α ε p τ a b idx k
  have hj0 : (⟨0, hQ⟩ : Fin Q) ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le j.1)
  have hj1 : j ≤ ⟨Q - 1, Nat.sub_lt hQ Nat.one_pos⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_pred_of_lt j.isLt)
  exact ⟨hq.zero_eq ▸ hq.strictMono.monotone hj0,
    hq.last_eq ▸ hq.strictMono.monotone hj1⟩

/-- Uniform discrepancy bound between the quantized kernel-based update and the explicit
hard-truncated scheme `explicitTruncatedUpdate`. -/
theorem kernelBasedStep_sub_explicitTruncated_le {ι : Type*} {Q : ℕ} {hQ : 0 < Q}
    {q : Fin Q → ℝ} (hq : IsQuantizationPartition hQ q) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ j : ℕ, (hj : j + 1 < Q) → q ⟨j + 1, hj⟩ - q ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ δ)
    (w : ι → ι → ℝ) (I : ι → Finset ι) (α ε p τ a : ℝ) (b : ι → ℝ)
    (idx : ι → Fin Q) (k : ι) :
    |q (kernelBasedStep hQ q w I α ε p τ a b idx k) -
        explicitTruncatedUpdate w I α ε p τ a b (fun m ↦ q (idx m)) k| ≤ δ / 2 := by
  dsimp only [kernelBasedStep]
  rw [kernelBasedStep_pre_eq_explicitUnclamped, explicitTruncatedUpdate]
  exact quantizeNearest_sub_clampUnit_le hq hδ hgap _

end ExplicitAndQuantizedKernel

end Papers.arxiv_1805_09408

end
