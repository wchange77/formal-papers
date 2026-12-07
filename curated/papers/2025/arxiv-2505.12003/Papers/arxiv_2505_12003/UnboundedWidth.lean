module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Takashi Furuya,
   Carola-Bibiane Schönlieb, "Approximation theory for 1-Lipschitz ResNets", arXiv:2505.12003
   (v1), https://arxiv.org/abs/2505.12003. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12003.Basic

/-!
# Universal Approximation for 1-Lipschitz ResNets with Unbounded Width and Depth

Formalizes Section 3.1 and Appendix A.1 of Murari, Furuya, and Schönlieb, *Approximation theory for
1-Lipschitz ResNets* (`arXiv:2505.12003v1`): the class $\mathcal{G}_{d,\sigma}(\mathcal{X},
\mathbb{R})$ of scalar 1-Lipschitz residual networks with unconstrained affine lifting, unit-norm
linear readout, and negative-gradient-flow residual layers, point separation, depth equalization
and parallel composition of two networks, lattice closure under pointwise `max` and `min`, and
universal approximation on arbitrary compact subsets of $\mathbb{R}^d$.

## Main declarations

- `affineLift`, `composeLayers`, `padLayers`, `evalUnboundedResNet`, `unboundedResNetSet`:
  network realization and the function class $\mathcal{G}_{d,\sigma}(\mathcal{X}, \mathbb{R})$.
- `affine_mem_unboundedResNetSet`, `const_mem_unboundedResNetSet`: realization of 1-Lipschitz
  affine and constant maps inside $\mathcal{G}_{d,\sigma}(\mathcal{X}, \mathbb{R})$.
- `unboundedResNetSet_separatesPairs`: pairwise point separation with 1-Lipschitz values
  (Lemma 3.1).
- `blockDiagMatrix`, `l2_opNorm_blockDiag_le`, `unboundedResNetSet_parallel_pair`: depth
  equalization, step-size rescaling, block-diagonal parallelization, and symmetric PSD
  projection of two networks in $\mathcal{G}_{d,\mathrm{ReLU}}(\mathcal{X}, \mathbb{R})$
  (Lemma 3.2).
- `unboundedResNetSet_isFunctionLattice`: closure of $\mathcal{G}_{d,\mathrm{ReLU}}(\mathcal{X},
  \mathbb{R})$ under pointwise `max` and `min`.
- `unboundedResNetSet_universalApprox`: universal approximation theorem for
  $\mathcal{G}_{d,\mathrm{ReLU}}(\mathcal{X}, \mathbb{R})$ on compact sets (Theorem 3.1).

## Source correspondence

- `mainArxiv.tex` (`\label{sec:Proposed-Class}`,
  `arXiv:2505.12003v1`):
  - Section 3: `affineLift`, `composeLayers`, `evalUnboundedResNet`, `unboundedResNetSet`,
    `unboundedResNetSet_universalApprox`.
  - Section 3.1 & Appendix A.1:
    `unboundedResNetSet_separatesPairs`,
    `unboundedResNetSet_parallel_pair`,
    `unboundedResNetSet_isFunctionLattice`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix Set TopologicalSpace Topology WithLp
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2505_12003

/-! ### Network Architecture $\mathcal{G}_{d,\sigma}(\mathcal{X}, \mathbb{R})$ -/

section NetworkDefs

/-- Affine lifting map $Q(x) = \widehat{Q} x + \widehat{q}$ from $\mathbb{R}^d$ to
$\mathbb{R}^h$. -/
noncomputable def affineLift {d h : ℕ} (Qhat : Matrix (Fin h) (Fin d) ℝ)
    (qhat : EuclideanSpace ℝ (Fin h)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin h) :=
  toLp 2 (Qhat *ᵥ x.ofLp) + qhat

lemma affineLift_def {d h : ℕ} (Qhat : Matrix (Fin h) (Fin d) ℝ)
    (qhat : EuclideanSpace ℝ (Fin h)) (x : EuclideanSpace ℝ (Fin d)) :
    affineLift Qhat qhat x = toLp 2 (Qhat *ᵥ x.ofLp) + qhat := rfl

@[simp, grind =]
lemma affineLift_apply {d h : ℕ} (Qhat : Matrix (Fin h) (Fin d) ℝ)
    (qhat : EuclideanSpace ℝ (Fin h)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin h) :
    (affineLift Qhat qhat x).ofLp i = (∑ j : Fin d, Qhat i j * x.ofLp j) + qhat.ofLp i := by
  simp [affineLift, Matrix.mulVec, dotProduct]

/-- Left-to-right composition $\Phi_{L-1} \circ \cdots \circ \Phi_0$ of `L` maps on a type `α`. -/
def composeLayers {α : Type*} : (L : ℕ) → (Fin L → α → α) → α → α
  | 0, _, x => x
  | L + 1, Φ, x => Φ (Fin.last L) (composeLayers L (fun i ↦ Φ i.castSucc) x)

@[simp]
lemma composeLayers_zero {α : Type*} (Φ : Fin 0 → α → α) (x : α) :
    composeLayers 0 Φ x = x := rfl

@[simp]
lemma composeLayers_succ {α : Type*} (L : ℕ) (Φ : Fin (L + 1) → α → α) (x : α) :
    composeLayers (L + 1) Φ x = Φ (Fin.last L) (composeLayers L (fun i ↦ Φ i.castSucc) x) := rfl

/-- Composition of `1`-Lipschitz layers is `1`-Lipschitz. -/
theorem lipschitzWith_composeLayers {α : Type*} [PseudoMetricSpace α] :
    ∀ (L : ℕ) (Φ : Fin L → α → α), (∀ l, LipschitzWith 1 (Φ l)) →
      LipschitzWith 1 (composeLayers L Φ)
  | 0, _, _ => LipschitzWith.id
  | L + 1, Φ, hΦ => by
    have hcomp := (hΦ (Fin.last L)).comp (lipschitzWith_composeLayers L
      (fun i ↦ Φ i.castSucc) (fun i ↦ hΦ i.castSucc))
    rwa [one_mul] at hcomp

/-- Pad a sequence of `L` layers with identity maps to length `L'`. -/
def padLayers {α : Type*} {L : ℕ} (Φ : Fin L → α → α) (L' : ℕ) : Fin L' → α → α :=
  fun i ↦ if hi : (i : ℕ) < L then Φ ⟨i, hi⟩ else id

lemma padLayers_mem_gradFlowLayerSet {h L : ℕ} {σ : ℝ → ℝ}
    {Φ : Fin L → EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h)}
    (hΦ : ∀ l, Φ l ∈ gradFlowLayerSet h σ) (L' : ℕ) (l : Fin L') :
    padLayers Φ L' l ∈ gradFlowLayerSet h σ := by
  dsimp only [padLayers]
  split_ifs with hl
  · exact hΦ ⟨l, hl⟩
  · exact mem_gradFlowLayerSet_id h σ

lemma composeLayers_padLayers_eq {α : Type*} {L : ℕ} (Φ : Fin L → α → α) :
    ∀ {L' : ℕ}, L ≤ L' → composeLayers L' (padLayers Φ L') = composeLayers L Φ
  | 0, hL => by
    have h0 : L = 0 := Nat.eq_zero_of_le_zero hL
    subst h0
    rfl
  | L' + 1, hL => by
    rcases eq_or_lt_of_le hL with heq | hlt
    · obtain rfl : L = L' + 1 := heq
      congr 1
      ext i y
      simp [padLayers, i.isLt]
    · have hle : L ≤ L' := Nat.lt_succ_iff.mp hlt
      ext x
      simp only [composeLayers_succ]
      have hlast : padLayers Φ (L' + 1) (Fin.last L') = id := by
        simp [padLayers, not_lt.mpr hle]
      have hcast : (fun i : Fin L' ↦ padLayers Φ (L' + 1) i.castSucc) = padLayers Φ L' := by
        ext i y
        simp [padLayers]
      rw [hlast, id_eq, hcast, composeLayers_padLayers_eq Φ hle]

/-- Scalar ResNet evaluation $v^\top (\Phi_{L-1} \circ \cdots \circ \Phi_0 (\widehat{Q} x +
\widehat{q}))$. -/
noncomputable def evalUnboundedResNet {d h L : ℕ} (_σ : ℝ → ℝ)
    (Qhat : Matrix (Fin h) (Fin d) ℝ) (qhat : EuclideanSpace ℝ (Fin h))
    (Φ : Fin L → EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h))
    (v : EuclideanSpace ℝ (Fin h)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ v (composeLayers L Φ (affineLift Qhat qhat x))

lemma evalUnboundedResNet_def {d h L : ℕ} (σ : ℝ → ℝ)
    (Qhat : Matrix (Fin h) (Fin d) ℝ) (qhat : EuclideanSpace ℝ (Fin h))
    (Φ : Fin L → EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h))
    (v : EuclideanSpace ℝ (Fin h)) (x : EuclideanSpace ℝ (Fin d)) :
    evalUnboundedResNet σ Qhat qhat Φ v x =
      inner ℝ v (composeLayers L Φ (affineLift Qhat qhat x)) := rfl

/-- The class $\mathcal{G}_{d,\sigma}(\mathcal{X}, \mathbb{R})$ of 1-Lipschitz ResNets with
unconstrained affine lifting, unit-norm linear readout, and residual layers in
$\mathcal{E}_{h,\sigma}$. -/
noncomputable def unboundedResNetSet (d : ℕ) (σ : ℝ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  lipschitzUnitSet X ∩
    {g | ∃ (h L : ℕ) (Qhat : Matrix (Fin h) (Fin d) ℝ) (qhat : EuclideanSpace ℝ (Fin h))
      (Φ : Fin L → EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h))
      (v : EuclideanSpace ℝ (Fin h)),
      ‖v‖ = 1 ∧ (∀ l, Φ l ∈ gradFlowLayerSet h σ) ∧
        g = evalUnboundedResNet σ Qhat qhat Φ v}

lemma unboundedResNetSet_subset_lipschitzUnitSet (d : ℕ) (σ : ℝ → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    unboundedResNetSet d σ X ⊆ lipschitzUnitSet X :=
  inter_subset_left

end NetworkDefs

/-! ### Affine Maps and Point Separation (Lemma 3.1) -/

section PointSeparation

/-- Every 1-Lipschitz affine functional $x \mapsto \langle u, x \rangle + w$ with `‖u‖ ≤ 1` belongs
to `unboundedResNetSet d σ X`. -/
theorem affine_mem_unboundedResNetSet {d : ℕ} (σ : ℝ → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1)
    (w : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x + w) ∈ unboundedResNetSet d σ X := by
  refine ⟨?_, ?_⟩
  · rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsub : inner ℝ u x + w - (inner ℝ u y + w) = inner ℝ u (x - y) := by
      rw [inner_sub_right]
      ring
    rw [hsub]
    exact (abs_real_inner_le_norm u (x - y)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hu)
  · let Qhat : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ u.ofLp j
    let qhat : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ ↦ w)
    let v : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ ↦ (1 : ℝ))
    refine ⟨1, 0, Qhat, qhat, Fin.elim0, v, ?_, fun l ↦ Fin.elim0 l, ?_⟩
    · simp [v, EuclideanSpace.norm_eq]
    · ext x
      simp only [evalUnboundedResNet, composeLayers_zero, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_one, affineLift_apply, Qhat, qhat, v,
        Matrix.of_apply, mul_one]
      simp_rw [mul_comm (x.ofLp _)]

/-- Every constant function on $\mathbb{R}^d$ belongs to `unboundedResNetSet d σ X`. -/
lemma const_mem_unboundedResNetSet {d : ℕ} (σ : ℝ → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ unboundedResNetSet d σ X := by
  simpa using affine_mem_unboundedResNetSet σ X (u := 0) (by simp) c

/-- **Lemma 3.1**: `unboundedResNetSet d σ X` separates pairs of distinct points with 1-Lipschitz
prescribed values. -/
theorem unboundedResNetSet_separatesPairs (d : ℕ) (σ : ℝ → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    SeparatesPairs1Lip X (unboundedResNetSet d σ X) := by
  intro x _ y _ hxy a b hab
  have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let r : ℝ := ‖x - y‖
  let u : EuclideanSpace ℝ (Fin d) := ((a - b) / r ^ 2) • (x - y)
  have hu_norm : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_sq, sq]
    have hmul : |a - b| / (r * r) * r = |a - b| / r := by
      field_simp [hr_pos.ne']
    rw [hmul, div_le_one hr_pos]
    simpa [dist_eq_norm, r] using hab
  let w : ℝ := a - inner ℝ u x
  refine ⟨fun z ↦ inner ℝ u z + w, affine_mem_unboundedResNetSet σ X hu_norm w, ?_, ?_⟩
  · simp [w]
  · have hinner : inner ℝ u (x - y) = a - b := by
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq, r]
      field_simp [hr_pos.ne']
    have hsub : inner ℝ u x - inner ℝ u y = a - b := by
      rw [← inner_sub_right, hinner]
    simp only [w]
    linarith

end PointSeparation

/-! ### Parallelization and Lattice Closure (Lemmas 3.2 and 3.3) -/

section LatticeClosure

/-- Two-by-two block diagonal matrix `diag(A, B)`. -/
def blockDiagMatrix {k₁ k₂ h₁ h₂ : ℕ} (A : Matrix (Fin k₁) (Fin h₁) ℝ)
    (B : Matrix (Fin k₂) (Fin h₂) ℝ) : Matrix (Fin (k₁ + k₂)) (Fin (h₁ + h₂)) ℝ :=
  Matrix.of fun r c ↦
    Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ A i₁ j₁) (fun _ ↦ 0) c)
      (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ B i₂ j₂) c) r

@[simp]
lemma blockDiagMatrix_apply_left_left {k₁ k₂ h₁ h₂ : ℕ} (A : Matrix (Fin k₁) (Fin h₁) ℝ)
    (B : Matrix (Fin k₂) (Fin h₂) ℝ) (i : Fin k₁) (j : Fin h₁) :
    blockDiagMatrix A B (Fin.castAdd k₂ i) (Fin.castAdd h₂ j) = A i j := by
  simp [blockDiagMatrix]

@[simp]
lemma blockDiagMatrix_apply_left_right {k₁ k₂ h₁ h₂ : ℕ} (A : Matrix (Fin k₁) (Fin h₁) ℝ)
    (B : Matrix (Fin k₂) (Fin h₂) ℝ) (i : Fin k₁) (j : Fin h₂) :
    blockDiagMatrix A B (Fin.castAdd k₂ i) (Fin.natAdd h₁ j) = 0 := by
  simp [blockDiagMatrix]

@[simp]
lemma blockDiagMatrix_apply_right_left {k₁ k₂ h₁ h₂ : ℕ} (A : Matrix (Fin k₁) (Fin h₁) ℝ)
    (B : Matrix (Fin k₂) (Fin h₂) ℝ) (i : Fin k₂) (j : Fin h₁) :
    blockDiagMatrix A B (Fin.natAdd k₁ i) (Fin.castAdd h₂ j) = 0 := by
  simp [blockDiagMatrix]

@[simp]
lemma blockDiagMatrix_apply_right_right {k₁ k₂ h₁ h₂ : ℕ} (A : Matrix (Fin k₁) (Fin h₁) ℝ)
    (B : Matrix (Fin k₂) (Fin h₂) ℝ) (i : Fin k₂) (j : Fin h₂) :
    blockDiagMatrix A B (Fin.natAdd k₁ i) (Fin.natAdd h₁ j) = B i j := by
  simp [blockDiagMatrix]

/-- If `‖A‖ ≤ 1` and `‖B‖ ≤ 1` in the Euclidean operator norm, then `‖blockDiagMatrix A B‖ ≤ 1`. -/
theorem l2_opNorm_blockDiag_le {k₁ k₂ h₁ h₂ : ℕ} {A : Matrix (Fin k₁) (Fin h₁) ℝ}
    {B : Matrix (Fin k₂) (Fin h₂) ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖blockDiagMatrix A B‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  let x₁ : EuclideanSpace ℝ (Fin h₁) := toLp 2 (fun j ↦ x.ofLp (Fin.castAdd h₂ j))
  let x₂ : EuclideanSpace ℝ (Fin h₂) := toLp 2 (fun j ↦ x.ofLp (Fin.natAdd h₁ j))
  have hx_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, x₁, x₂]
    rw [Fin.sum_univ_add]
  have hAx : ‖toLp 2 (A *ᵥ x₁.ofLp)‖ ^ 2 ≤ ‖x₁‖ ^ 2 := by
    have h1 := (Matrix.l2_opNorm_mulVec A x₁).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hBx : ‖toLp 2 (B *ᵥ x₂.ofLp)‖ ^ 2 ≤ ‖x₂‖ ^ 2 := by
    have h1 := (Matrix.l2_opNorm_mulVec B x₂).trans (mul_le_of_le_one_left (norm_nonneg _) hB)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have htop : ∀ i : Fin k₁,
      (blockDiagMatrix A B *ᵥ x.ofLp) (Fin.castAdd k₂ i) = (A *ᵥ x₁.ofLp) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, blockDiagMatrix_apply_left_left,
      blockDiagMatrix_apply_left_right, zero_mul, Finset.sum_const_zero, add_zero, x₁]
  have hbot : ∀ i : Fin k₂,
      (blockDiagMatrix A B *ᵥ x.ofLp) (Fin.natAdd k₁ i) = (B *ᵥ x₂.ofLp) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, blockDiagMatrix_apply_right_left,
      blockDiagMatrix_apply_right_right, zero_mul, Finset.sum_const_zero, zero_add, x₂]
  have hWx_sq : ‖toLp 2 (blockDiagMatrix A B *ᵥ x.ofLp)‖ ^ 2 =
      ‖toLp 2 (A *ᵥ x₁.ofLp)‖ ^ 2 + ‖toLp 2 (B *ᵥ x₂.ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_add]
    simp_rw [htop, hbot]
  exact hWx_sq.le.trans (by linarith)

private lemma gradFlowStep_rescale_tau {h k : ℕ} (W₀ : Matrix (Fin k) (Fin h) ℝ)
    (b₀ : EuclideanSpace ℝ (Fin k)) {τ₀ τ : ℝ} (hτ₀0 : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ τ)
    (hW₀ : ‖W₀‖ ≤ 1) :
    ∃ (W : Matrix (Fin k) (Fin h) ℝ) (b : EuclideanSpace ℝ (Fin k)),
      ‖W‖ ≤ 1 ∧ gradFlowStep Real.relu W₀ b₀ τ₀ = gradFlowStep Real.relu W b τ := by
  have hτ0 : 0 ≤ τ := hτ₀0.trans hτ₀_le
  by_cases hτ_zero : τ = 0
  · subst hτ_zero
    have hτ₀_zero : τ₀ = 0 := le_antisymm hτ₀_le hτ₀0
    refine ⟨0, 0, by simp, ?_⟩
    rw [hτ₀_zero]
    ext x j
    simp
  · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_zero)
    let γ : ℝ := Real.sqrt (τ₀ / τ)
    have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
    have hγ_le_one : γ ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hτ_pos).mpr hτ₀_le)
    have hγ_sq : γ ^ 2 = τ₀ / τ := Real.sq_sqrt (div_nonneg hτ₀0 hτ_pos.le)
    refine ⟨γ • W₀, γ • b₀, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
      exact (mul_le_mul_of_nonneg_left hW₀ hγ0).trans (by linarith)
    · ext x j
      simp only [gradFlowStep_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
      congr 1
      have hsum : ∑ i : Fin k,
          (γ * W₀ i j) * Real.relu ((∑ l : Fin h, (γ * W₀ i l) * x.ofLp l) + γ * b₀.ofLp i) =
          γ ^ 2 * ∑ i : Fin k,
            W₀ i j * Real.relu ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlin : (∑ l : Fin h, (γ * W₀ i l) * x.ofLp l) + γ * b₀.ofLp i =
            γ * ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        have hrelu := Real.relu_smul_of_nonneg hγ0
          ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i)
        change Real.relu _ = γ * Real.relu _ at hrelu
        rw [hlin, hrelu]
        ring
      rw [hsum, hγ_sq]
      have hττ₀ : τ * (τ₀ / τ) = τ₀ := mul_div_cancel₀ _ hτ_pos.ne'
      calc
        τ₀ * ∑ i : Fin k, W₀ i j * Real.relu ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i) =
            (τ * (τ₀ / τ)) *
              ∑ i : Fin k, W₀ i j * Real.relu ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i) := by
          rw [hττ₀]
        _ = τ * ((τ₀ / τ) *
              ∑ i : Fin k, W₀ i j * Real.relu ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i)) := by
          ring

private lemma pair_gradFlowLayerSet_parallel {h₁ h₂ : ℕ}
    {Φ₁ : EuclideanSpace ℝ (Fin h₁) → EuclideanSpace ℝ (Fin h₁)}
    {Φ₂ : EuclideanSpace ℝ (Fin h₂) → EuclideanSpace ℝ (Fin h₂)}
    (hΦ₁ : Φ₁ ∈ gradFlowLayerSet h₁ Real.relu) (hΦ₂ : Φ₂ ∈ gradFlowLayerSet h₂ Real.relu) :
    ∃ Φ ∈ gradFlowLayerSet (h₁ + h₂) Real.relu,
      ∀ (u₁ : EuclideanSpace ℝ (Fin h₁)) (u₂ : EuclideanSpace ℝ (Fin h₂)),
        let u : EuclideanSpace ℝ (Fin (h₁ + h₂)) :=
          toLp 2 (Fin.addCases u₁.ofLp u₂.ofLp)
        (∀ i : Fin h₁, (Φ u).ofLp (Fin.castAdd h₂ i) = (Φ₁ u₁).ofLp i) ∧
        (∀ j : Fin h₂, (Φ u).ofLp (Fin.natAdd h₁ j) = (Φ₂ u₂).ofLp j) := by
  obtain ⟨k₁, W₁₀, b₁₀, τ₁, hτ₁0, hτ₁2, hW₁₀, hΦ₁_eq⟩ := hΦ₁
  obtain ⟨k₂, W₂₀, b₂₀, τ₂, hτ₂0, hτ₂2, hW₂₀, hΦ₂_eq⟩ := hΦ₂
  let τ : ℝ := max τ₁ τ₂
  have hτ_le2 : τ ≤ 2 := max_le hτ₁2 hτ₂2
  have hτ_ge0 : 0 ≤ τ := le_max_of_le_left hτ₁0
  obtain ⟨W₁, b₁, hW₁, hΦ₁_τ⟩ :=
    gradFlowStep_rescale_tau W₁₀ b₁₀ hτ₁0 (le_max_left τ₁ τ₂) hW₁₀
  obtain ⟨W₂, b₂, hW₂, hΦ₂_τ⟩ :=
    gradFlowStep_rescale_tau W₂₀ b₂₀ hτ₂0 (le_max_right τ₁ τ₂) hW₂₀
  let W : Matrix (Fin (k₁ + k₂)) (Fin (h₁ + h₂)) ℝ := blockDiagMatrix W₁ W₂
  let b : EuclideanSpace ℝ (Fin (k₁ + k₂)) := toLp 2 (Fin.addCases b₁.ofLp b₂.ofLp)
  refine ⟨gradFlowStep Real.relu W b τ,
    ⟨k₁ + k₂, W, b, τ, hτ_ge0, hτ_le2, l2_opNorm_blockDiag_le hW₁ hW₂, rfl⟩, ?_⟩
  intro u₁ u₂ u
  rw [hΦ₁_eq, hΦ₁_τ, hΦ₂_eq, hΦ₂_τ]
  constructor
  · intro i
    simp only [gradFlowStep_apply, u, W, b, τ, Fin.addCases_left, Fin.sum_univ_add,
      blockDiagMatrix_apply_left_left, blockDiagMatrix_apply_left_right,
      blockDiagMatrix_apply_right_left, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  · intro j
    simp only [gradFlowStep_apply, u, W, b, τ, Fin.addCases_right, Fin.sum_univ_add,
      blockDiagMatrix_apply_left_right, blockDiagMatrix_apply_right_left,
      blockDiagMatrix_apply_right_right, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

/-- **Lemma 3.2**: any two networks `f, g ∈ unboundedResNetSet d Real.relu X` can be realized
simultaneously at a common depth `L` with a symmetric contraction `M` having spectrum in
`[0, 1]`. -/
theorem unboundedResNetSet_parallel_pair {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ unboundedResNetSet d Real.relu X) (hg : g ∈ unboundedResNetSet d Real.relu X) :
    ∃ (L h₁ h₂ : ℕ) (v₁ : EuclideanSpace ℝ (Fin h₁)) (v₂ : EuclideanSpace ℝ (Fin h₂))
      (Qhat : Matrix (Fin (h₁ + h₂)) (Fin d) ℝ) (qhat : EuclideanSpace ℝ (Fin (h₁ + h₂)))
      (Φ : Fin L → EuclideanSpace ℝ (Fin (h₁ + h₂)) → EuclideanSpace ℝ (Fin (h₁ + h₂)))
      (M : Matrix (Fin (h₁ + h₂)) (Fin (h₁ + h₂)) ℝ) (hM : M.IsHermitian),
      ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧ (∀ l, Φ l ∈ gradFlowLayerSet (h₁ + h₂) Real.relu) ∧
      (∀ i : Fin (h₁ + h₂), hM.eigenvalues i ∈ Set.Icc 0 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        let y : EuclideanSpace ℝ (Fin (h₁ + h₂)) :=
          toLp 2 (M *ᵥ (composeLayers L Φ (affineLift Qhat qhat x)).ofLp)
        (∀ i : Fin h₁, y.ofLp (Fin.castAdd h₂ i) = f x * v₁.ofLp i) ∧
        (∀ j : Fin h₂, y.ofLp (Fin.natAdd h₁ j) = g x * v₂.ofLp j) := by
  obtain ⟨_, h₁, L₁, Q₁, q₁, Φ₁₀, v₁, hv₁, hΦ₁₀, hf_eq⟩ := hf
  obtain ⟨_, h₂, L₂, Q₂, q₂, Φ₂₀, v₂, hv₂, hΦ₂₀, hg_eq⟩ := hg
  let L : ℕ := max L₁ L₂
  let Φ₁ : Fin L → EuclideanSpace ℝ (Fin h₁) → EuclideanSpace ℝ (Fin h₁) := padLayers Φ₁₀ L
  let Φ₂ : Fin L → EuclideanSpace ℝ (Fin h₂) → EuclideanSpace ℝ (Fin h₂) := padLayers Φ₂₀ L
  have hΦ₁ : ∀ l, Φ₁ l ∈ gradFlowLayerSet h₁ Real.relu := padLayers_mem_gradFlowLayerSet hΦ₁₀ L
  have hΦ₂ : ∀ l, Φ₂ l ∈ gradFlowLayerSet h₂ Real.relu := padLayers_mem_gradFlowLayerSet hΦ₂₀ L
  choose Φ hΦ_mem hΦ_act using fun l ↦ pair_gradFlowLayerSet_parallel (hΦ₁ l) (hΦ₂ l)
  let Qhat : Matrix (Fin (h₁ + h₂)) (Fin d) ℝ :=
    Matrix.of fun r c ↦ Fin.addCases (fun i ↦ Q₁ i c) (fun j ↦ Q₂ j c) r
  let qhat : EuclideanSpace ℝ (Fin (h₁ + h₂)) := toLp 2 (Fin.addCases q₁.ofLp q₂.ofLp)
  have hcomp : ∀ (k : ℕ) (hk : k ≤ L) (x : EuclideanSpace ℝ (Fin d)),
      (∀ i : Fin h₁,
        (composeLayers k (fun l : Fin k ↦ Φ ⟨l, lt_of_lt_of_le l.isLt hk⟩)
          (affineLift Qhat qhat x)).ofLp (Fin.castAdd h₂ i) =
        (composeLayers k (fun l : Fin k ↦ Φ₁ ⟨l, lt_of_lt_of_le l.isLt hk⟩)
          (affineLift Q₁ q₁ x)).ofLp i) ∧
      (∀ j : Fin h₂,
        (composeLayers k (fun l : Fin k ↦ Φ ⟨l, lt_of_lt_of_le l.isLt hk⟩)
          (affineLift Qhat qhat x)).ofLp (Fin.natAdd h₁ j) =
        (composeLayers k (fun l : Fin k ↦ Φ₂ ⟨l, lt_of_lt_of_le l.isLt hk⟩)
          (affineLift Q₂ q₂ x)).ofLp j) := by
    intro k hk x
    induction k with
    | zero =>
      constructor
      · intro i
        simp [Qhat, qhat, affineLift_apply]
      · intro j
        simp [Qhat, qhat, affineLift_apply]
    | succ k ih =>
      have hk' : k ≤ L := Nat.le_of_succ_le hk
      obtain ⟨ih₁, ih₂⟩ := ih hk'
      let idx : Fin L := ⟨k, hk⟩
      let u₁ := composeLayers k (fun l : Fin k ↦ Φ₁ ⟨l, lt_of_lt_of_le l.isLt hk'⟩)
        (affineLift Q₁ q₁ x)
      let u₂ := composeLayers k (fun l : Fin k ↦ Φ₂ ⟨l, lt_of_lt_of_le l.isLt hk'⟩)
        (affineLift Q₂ q₂ x)
      let u := composeLayers k (fun l : Fin k ↦ Φ ⟨l, lt_of_lt_of_le l.isLt hk'⟩)
        (affineLift Qhat qhat x)
      have hu_eq : u = toLp 2 (Fin.addCases u₁.ofLp u₂.ofLp) := by
        ext r
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
        · simp [u, u₁, ih₁ i]
        · simp [u, u₂, ih₂ j]
      obtain ⟨hact₁, hact₂⟩ := hΦ_act idx u₁ u₂
      constructor
      · intro i
        simp only [composeLayers_succ, Fin.val_castSucc]
        change (Φ idx u).ofLp (Fin.castAdd h₂ i) = (Φ₁ idx u₁).ofLp i
        rw [hu_eq]
        exact hact₁ i
      · intro j
        simp only [composeLayers_succ, Fin.val_castSucc]
        change (Φ idx u).ofLp (Fin.natAdd h₁ j) = (Φ₂ idx u₂).ofLp j
        rw [hu_eq]
        exact hact₂ j
  let M₁ : Matrix (Fin h₁) (Fin h₁) ℝ := Matrix.of fun i j ↦ v₁.ofLp i * v₁.ofLp j
  let M₂ : Matrix (Fin h₂) (Fin h₂) ℝ := Matrix.of fun i j ↦ v₂.ofLp i * v₂.ofLp j
  let M : Matrix (Fin (h₁ + h₂)) (Fin (h₁ + h₂)) ℝ := blockDiagMatrix M₁ M₂
  have hM : M.IsHermitian := by
    ext r c
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) r <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) c <;>
      simp [M, M₁, M₂, mul_comm]
  have hspec : ∀ i : Fin (h₁ + h₂), hM.eigenvalues i ∈ Set.Icc 0 1 := by
    intro i
    let e : EuclideanSpace ℝ (Fin (h₁ + h₂)) := hM.eigenvectorBasis i
    have he_norm : ‖e‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have he_eig : M *ᵥ e.ofLp = (hM.eigenvalues i) • e.ofLp := hM.mulVec_eigenvectorBasis i
    let e₁ : EuclideanSpace ℝ (Fin h₁) := toLp 2 (fun j ↦ e.ofLp (Fin.castAdd h₂ j))
    let e₂ : EuclideanSpace ℝ (Fin h₂) := toLp 2 (fun j ↦ e.ofLp (Fin.natAdd h₁ j))
    have he_split : ‖e₁‖ ^ 2 + ‖e₂‖ ^ 2 = 1 := by
      have hsq : ‖e‖ ^ 2 = ‖e₁‖ ^ 2 + ‖e₂‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, e₁, e₂]
        rw [Fin.sum_univ_add]
      rw [he_norm, one_pow] at hsq
      exact hsq.symm
    have hray : inner ℝ e (toLp 2 (M *ᵥ e.ofLp)) = hM.eigenvalues i := by
      have hMe : toLp 2 (M *ᵥ e.ofLp) = (hM.eigenvalues i) • e := by
        ext r
        simpa using congr_fun he_eig r
      rw [hMe, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
    have hquad : inner ℝ e (toLp 2 (M *ᵥ e.ofLp)) =
        (inner ℝ v₁ e₁) ^ 2 + (inner ℝ v₂ e₂) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_add, Matrix.mulVec, M, M₁, M₂,
        blockDiagMatrix_apply_left_left, blockDiagMatrix_apply_left_right,
        blockDiagMatrix_apply_right_left, blockDiagMatrix_apply_right_right,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add, Matrix.of_apply]
      have h1 : ∑ r : Fin h₁,
          (∑ c : Fin h₁, v₁.ofLp r * v₁.ofLp c * e.ofLp (Fin.castAdd h₂ c)) *
          e.ofLp (Fin.castAdd h₂ r) = (inner ℝ v₁ e₁) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, e₁, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      have h2 : ∑ r : Fin h₂,
          (∑ c : Fin h₂, v₂.ofLp r * v₂.ofLp c * e.ofLp (Fin.natAdd h₁ c)) *
          e.ofLp (Fin.natAdd h₁ r) = (inner ℝ v₂ e₂) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, e₂, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      rw [h1, h2]
    have hcs1 : (inner ℝ v₁ e₁) ^ 2 ≤ ‖e₁‖ ^ 2 := by
      have h := abs_real_inner_le_norm v₁ e₁
      rw [hv₁, one_mul] at h
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using hsq
    have hcs2 : (inner ℝ v₂ e₂) ^ 2 ≤ ‖e₂‖ ^ 2 := by
      have h := abs_real_inner_le_norm v₂ e₂
      rw [hv₂, one_mul] at h
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using hsq
    rw [← hray, hquad]
    exact ⟨by positivity, by linarith⟩
  refine ⟨L, h₁, h₂, v₁, v₂, Qhat, qhat, Φ, M, hM, hv₁, hv₂, hΦ_mem, hspec, ?_⟩
  intro x y
  obtain ⟨hcomp₁, hcomp₂⟩ := hcomp L le_rfl x
  have hcomp₁' : composeLayers L Φ₁ (affineLift Q₁ q₁ x) =
      composeLayers L₁ Φ₁₀ (affineLift Q₁ q₁ x) :=
    congr_fun (composeLayers_padLayers_eq Φ₁₀ (le_max_left L₁ L₂)) _
  have hcomp₂' : composeLayers L Φ₂ (affineLift Q₂ q₂ x) =
      composeLayers L₂ Φ₂₀ (affineLift Q₂ q₂ x) :=
    congr_fun (composeLayers_padLayers_eq Φ₂₀ (le_max_right L₁ L₂)) _
  constructor
  · intro i
    simp only [y, M, M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
      blockDiagMatrix_apply_left_left, blockDiagMatrix_apply_left_right,
      zero_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply]
    have hsum : ∑ c : Fin h₁, v₁.ofLp i * v₁.ofLp c *
        (composeLayers L Φ (affineLift Qhat qhat x)).ofLp (Fin.castAdd h₂ c) =
        f x * v₁.ofLp i := by
      simp_rw [hcomp₁]
      rw [hf_eq, evalUnboundedResNet, ← hcomp₁', EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    exact hsum
  · intro j
    simp only [y, M, M₂, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
      blockDiagMatrix_apply_right_left, blockDiagMatrix_apply_right_right,
      zero_mul, Finset.sum_const_zero, zero_add, Matrix.of_apply]
    have hsum : ∑ c : Fin h₂, v₂.ofLp j * v₂.ofLp c *
        (composeLayers L Φ (affineLift Qhat qhat x)).ofLp (Fin.natAdd h₁ c) =
        g x * v₂.ofLp j := by
      simp_rw [hcomp₂]
      rw [hg_eq, evalUnboundedResNet, ← hcomp₂', EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    exact hsum

/-- Pointwise `max` preserves `lipschitzUnitSet S`. -/
lemma lipschitzUnitSet_max {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {f g : X → ℝ} (hf : f ∈ lipschitzUnitSet S) (hg : g ∈ lipschitzUnitSet S) :
    (fun x ↦ max (f x) (g x)) ∈ lipschitzUnitSet S := by
  rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hfx : |f x - f y| ≤ dist x y := by
    rw [← Real.dist_eq]
    have h0 := hf hx hy
    rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h0
  have hgx : |g x - g y| ≤ dist x y := by
    rw [← Real.dist_eq]
    have h0 := hg hx hy
    rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h0
  rw [abs_le] at hfx hgx ⊢
  have h1 : max (f y) (g y) ≤ max (f x) (g x) + dist x y := by
    rw [← max_add_add_right]
    exact max_le
      (le_max_of_le_left (by linarith [hfx.1])) (le_max_of_le_right (by linarith [hgx.1]))
  have h2 : max (f x) (g x) ≤ max (f y) (g y) + dist x y := by
    rw [← max_add_add_right]
    exact max_le
      (le_max_of_le_left (by linarith [hfx.2])) (le_max_of_le_right (by linarith [hgx.2]))
  exact ⟨by linarith, by linarith⟩

/-- Pointwise `min` preserves `lipschitzUnitSet S`. -/
lemma lipschitzUnitSet_min {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {f g : X → ℝ} (hf : f ∈ lipschitzUnitSet S) (hg : g ∈ lipschitzUnitSet S) :
    (fun x ↦ min (f x) (g x)) ∈ lipschitzUnitSet S := by
  rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hfx : |f x - f y| ≤ dist x y := by
    rw [← Real.dist_eq]
    have h0 := hf hx hy
    rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h0
  have hgx : |g x - g y| ≤ dist x y := by
    rw [← Real.dist_eq]
    have h0 := hg hx hy
    rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h0
  rw [abs_le] at hfx hgx ⊢
  have h1 : min (f y) (g y) ≤ min (f x) (g x) + dist x y := by
    rw [← min_add_add_right]
    exact le_min
      (min_le_of_left_le (by linarith [hfx.1])) (min_le_of_right_le (by linarith [hgx.1]))
  have h2 : min (f x) (g x) ≤ min (f y) (g y) + dist x y := by
    rw [← min_add_add_right]
    exact le_min
      (min_le_of_left_le (by linarith [hfx.2])) (min_le_of_right_le (by linarith [hgx.2]))
  exact ⟨by linarith, by linarith⟩

/-- **Section 3.1 Lattice Lemma**: `unboundedResNetSet d Real.relu X` is closed under pointwise
`max` and pointwise `min`. -/
theorem unboundedResNetSet_isFunctionLattice (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsFunctionLattice (unboundedResNetSet d Real.relu X) := by
  suffices hboth : ∀ f ∈ unboundedResNetSet d Real.relu X, ∀ g ∈ unboundedResNetSet d Real.relu X,
      (fun x ↦ max (f x) (g x)) ∈ unboundedResNetSet d Real.relu X ∧
      (fun x ↦ min (f x) (g x)) ∈ unboundedResNetSet d Real.relu X from
    ⟨fun f hf g hg ↦ (hboth f hf g hg).1, fun f hf g hg ↦ (hboth f hf g hg).2⟩
  intro f hf g hg
  obtain ⟨L, h₁, h₂, v₁, v₂, Qhat, qhat, Φ, M, hM, hv₁, hv₂, hΦ, hspec, hpair⟩ :=
    unboundedResNetSet_parallel_pair hf hg
  let Φ_M : EuclideanSpace ℝ (Fin (h₁ + h₂)) → EuclideanSpace ℝ (Fin (h₁ + h₂)) :=
    fun u ↦ toLp 2 (M *ᵥ u.ofLp)
  have hΦ_M : Φ_M ∈ gradFlowLayerSet (h₁ + h₂) Real.relu :=
    mem_gradFlowLayerSet_of_isHermitian hM hspec
  let c : ℝ := 1 / Real.sqrt 2
  have hc_sq : c ^ 2 = 1 / 2 := by
    rw [show c ^ 2 = (1 / Real.sqrt 2) ^ 2 from rfl, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let W_last : Matrix (Fin 1) (Fin (h₁ + h₂)) ℝ :=
    Matrix.of fun _ r ↦ Fin.addCases (fun i ↦ -c * v₁.ofLp i) (fun j ↦ c * v₂.ofLp j) r
  have hW_last_norm : ‖W_last‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    let u₁ : EuclideanSpace ℝ (Fin h₁) := toLp 2 (fun i ↦ u.ofLp (Fin.castAdd h₂ i))
    let u₂ : EuclideanSpace ℝ (Fin h₂) := toLp 2 (fun j ↦ u.ofLp (Fin.natAdd h₁ j))
    have hu_sq : ‖u‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, u₁, u₂]
      rw [Fin.sum_univ_add]
    have hrow : (W_last *ᵥ u.ofLp) 0 = c * (-inner ℝ v₁ u₁ + inner ℝ v₂ u₂) := by
      simp only [W_last, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, u₁, u₂]
      rw [mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hcs1 : |inner ℝ v₁ u₁| ≤ ‖u₁‖ := by
      simpa [hv₁] using abs_real_inner_le_norm v₁ u₁
    have hcs2 : |inner ℝ v₂ u₂| ≤ ‖u₂‖ := by
      simpa [hv₂] using abs_real_inner_le_norm v₂ u₂
    have habs : |-inner ℝ v₁ u₁ + inner ℝ v₂ u₂| ≤ ‖u₁‖ + ‖u₂‖ :=
      (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hcs1 hcs2)
    have hsq1 : ((-inner ℝ v₁ u₁ + inner ℝ v₂ u₂)) ^ 2 ≤ (‖u₁‖ + ‖u₂‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 : (‖u₁‖ + ‖u₂‖) ^ 2 ≤ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖)]
    have hW0 : ‖toLp 2 (W_last *ᵥ u.ofLp)‖ ^ 2 = ((W_last *ᵥ u.ofLp) 0) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    refine hW0.le.trans ?_
    rw [hrow, mul_pow, hc_sq, hu_sq]
    nlinarith
  let Φ_last : EuclideanSpace ℝ (Fin (h₁ + h₂)) → EuclideanSpace ℝ (Fin (h₁ + h₂)) :=
    gradFlowStep Real.relu W_last 0 2
  have hΦ_last : Φ_last ∈ gradFlowLayerSet (h₁ + h₂) Real.relu :=
    ⟨1, W_last, 0, 2, by norm_num, le_rfl, hW_last_norm, rfl⟩
  let Φ_all : Fin (L + 2) → EuclideanSpace ℝ (Fin (h₁ + h₂)) → EuclideanSpace ℝ (Fin (h₁ + h₂)) :=
    Fin.snoc (Fin.snoc Φ Φ_M) Φ_last
  have hΦ_all : ∀ l : Fin (L + 2), Φ_all l ∈ gradFlowLayerSet (h₁ + h₂) Real.relu := by
    intro l
    refine Fin.lastCases (motive := fun l ↦ Φ_all l ∈ gradFlowLayerSet (h₁ + h₂) Real.relu)
      (by simpa [Φ_all] using hΦ_last)
      (fun l' ↦ Fin.lastCases
        (motive := fun l' ↦ Φ_all l'.castSucc ∈ gradFlowLayerSet (h₁ + h₂) Real.relu)
        (by simpa [Φ_all] using hΦ_M)
        (fun i ↦ by simpa [Φ_all] using hΦ i) l') l
  have hfinal : ∀ x : EuclideanSpace ℝ (Fin d),
      let w := composeLayers (L + 2) Φ_all (affineLift Qhat qhat x)
      (∀ i : Fin h₁, w.ofLp (Fin.castAdd h₂ i) = max (f x) (g x) * v₁.ofLp i) ∧
      (∀ j : Fin h₂, w.ofLp (Fin.natAdd h₁ j) = min (f x) (g x) * v₂.ofLp j) := by
    intro x
    let z := toLp 2 (M *ᵥ (composeLayers L Φ (affineLift Qhat qhat x)).ofLp)
    have hcomp_step : composeLayers (L + 2) Φ_all (affineLift Qhat qhat x) = Φ_last z := by
      simp only [composeLayers_succ, Φ_all, Fin.snoc_last, Fin.snoc_castSucc]
      rfl
    obtain ⟨hz₁, hz₂⟩ := hpair x
    have hv₁_sq : ∑ i : Fin h₁, v₁.ofLp i * v₁.ofLp i = 1 := by
      have h := congr_arg (· ^ 2) hv₁
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs, sq] using h
    have hv₂_sq : ∑ j : Fin h₂, v₂.ofLp j * v₂.ofLp j = 1 := by
      have h := congr_arg (· ^ 2) hv₂
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs, sq] using h
    have hw_in : (∑ r : Fin (h₁ + h₂), W_last 0 r * z.ofLp r) = c * (g x - f x) := by
      rw [Fin.sum_univ_add]
      have hs₁ : ∑ i : Fin h₁, W_last 0 (Fin.castAdd h₂ i) * z.ofLp (Fin.castAdd h₂ i) =
          -c * f x := by
        have hz₁' : ∀ i, z.ofLp (Fin.castAdd h₂ i) = f x * v₁.ofLp i := hz₁
        simp_rw [hz₁']
        simp only [W_last, Matrix.of_apply, Fin.addCases_left]
        calc
          ∑ i : Fin h₁, -c * v₁.ofLp i * (f x * v₁.ofLp i) =
              (-c * f x) * ∑ i : Fin h₁, v₁.ofLp i * v₁.ofLp i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = -c * f x := by rw [hv₁_sq, mul_one]
      have hs₂ : ∑ j : Fin h₂, W_last 0 (Fin.natAdd h₁ j) * z.ofLp (Fin.natAdd h₁ j) =
          c * g x := by
        have hz₂' : ∀ j, z.ofLp (Fin.natAdd h₁ j) = g x * v₂.ofLp j := hz₂
        simp_rw [hz₂']
        simp only [W_last, Matrix.of_apply, Fin.addCases_right]
        calc
          ∑ j : Fin h₂, c * v₂.ofLp j * (g x * v₂.ofLp j) =
              (c * g x) * ∑ j : Fin h₂, v₂.ofLp j * v₂.ofLp j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = c * g x := by rw [hv₂_sq, mul_one]
      rw [hs₁, hs₂]
      ring
    have hrelu_in : Real.relu (c * (g x - f x)) = c * Real.relu (g x - f x) := by
      simpa [smul_eq_mul] using Real.relu_smul_of_nonneg (by positivity : 0 ≤ c) (g x - f x)
    rw [hcomp_step]
    constructor
    · intro i
      simp only [Φ_last, gradFlowStep_apply, Fin.sum_univ_one, PiLp.zero_apply, add_zero, hw_in,
        hrelu_in]
      have hzi : z.ofLp (Fin.castAdd h₂ i) = f x * v₁.ofLp i := hz₁ i
      rw [hzi]
      simp only [W_last, Matrix.of_apply, Fin.addCases_left]
      have hmax : f x + Real.relu (g x - f x) = max (f x) (g x) := by
        rw [Real.relu_def]
        rcases le_total (f x) (g x) with hfg | hgf
        · simp [max_eq_right (sub_nonneg.mpr hfg), max_eq_right hfg]
        · simp [max_eq_left (sub_nonpos.mpr hgf), max_eq_left hgf]
      calc
        f x * v₁.ofLp i - 2 * (-c * v₁.ofLp i * (c * Real.relu (g x - f x))) =
            f x * v₁.ofLp i + 2 * c ^ 2 * (Real.relu (g x - f x) * v₁.ofLp i) := by ring
        _ = (f x + Real.relu (g x - f x)) * v₁.ofLp i := by rw [hc_sq]; ring
        _ = max (f x) (g x) * v₁.ofLp i := by rw [hmax]
    · intro j
      simp only [Φ_last, gradFlowStep_apply, Fin.sum_univ_one, PiLp.zero_apply, add_zero, hw_in,
        hrelu_in]
      have hzj : z.ofLp (Fin.natAdd h₁ j) = g x * v₂.ofLp j := hz₂ j
      rw [hzj]
      simp only [W_last, Matrix.of_apply, Fin.addCases_right]
      have hmin : g x - Real.relu (g x - f x) = min (f x) (g x) := by
        rw [Real.relu_def]
        rcases le_total (f x) (g x) with hfg | hgf
        · simp [max_eq_right (sub_nonneg.mpr hfg), min_eq_left hfg]
        · simp [max_eq_left (sub_nonpos.mpr hgf), min_eq_right hgf]
      calc
        g x * v₂.ofLp j - 2 * (c * v₂.ofLp j * (c * Real.relu (g x - f x))) =
            g x * v₂.ofLp j - 2 * c ^ 2 * (Real.relu (g x - f x) * v₂.ofLp j) := by ring
        _ = (g x - Real.relu (g x - f x)) * v₂.ofLp j := by rw [hc_sq]; ring
        _ = min (f x) (g x) * v₂.ofLp j := by rw [hmin]
  let vmax : EuclideanSpace ℝ (Fin (h₁ + h₂)) :=
    toLp 2 (Fin.addCases v₁.ofLp (fun _ : Fin h₂ ↦ 0))
  let vmin : EuclideanSpace ℝ (Fin (h₁ + h₂)) :=
    toLp 2 (Fin.addCases (fun _ : Fin h₁ ↦ 0) v₂.ofLp)
  have hvmax : ‖vmax‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg vmax])
    simp only [EuclideanSpace.norm_sq_eq, vmax, Fin.sum_univ_add, Fin.addCases_left,
      Fin.addCases_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
    have h := congr_arg (· ^ 2) hv₁
    rwa [EuclideanSpace.norm_sq_eq, one_pow] at h
  have hvmin : ‖vmin‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg vmin])
    simp only [EuclideanSpace.norm_sq_eq, vmin, Fin.sum_univ_add, Fin.addCases_left,
      Fin.addCases_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add]
    have h := congr_arg (· ^ 2) hv₂
    rwa [EuclideanSpace.norm_sq_eq, one_pow] at h
  have hv₁_sq : ∑ i : Fin h₁, v₁.ofLp i * v₁.ofLp i = 1 := by
    have h := congr_arg (· ^ 2) hv₁
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs, sq] using h
  have hv₂_sq : ∑ j : Fin h₂, v₂.ofLp j * v₂.ofLp j = 1 := by
    have h := congr_arg (· ^ 2) hv₂
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs, sq] using h
  refine ⟨⟨lipschitzUnitSet_max hf.1 hg.1, h₁ + h₂, L + 2, Qhat, qhat, Φ_all, vmax, hvmax,
      hΦ_all, ?_⟩,
    ⟨lipschitzUnitSet_min hf.1 hg.1, h₁ + h₂, L + 2, Qhat, qhat, Φ_all, vmin, hvmin,
      hΦ_all, ?_⟩⟩
  · ext x
    obtain ⟨hfin₁, _⟩ := hfinal x
    simp only [evalUnboundedResNet, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, vmax, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero,
      Finset.sum_const_zero, add_zero]
    simp_rw [hfin₁]
    calc
      max (f x) (g x) = max (f x) (g x) * 1 := (mul_one _).symm
      _ = max (f x) (g x) * ∑ i : Fin h₁, v₁.ofLp i * v₁.ofLp i := by rw [hv₁_sq]
      _ = ∑ i : Fin h₁, max (f x) (g x) * v₁.ofLp i * v₁.ofLp i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  · ext x
    obtain ⟨_, hfin₂⟩ := hfinal x
    simp only [evalUnboundedResNet, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, vmin, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero,
      Finset.sum_const_zero, zero_add]
    simp_rw [hfin₂]
    calc
      min (f x) (g x) = min (f x) (g x) * 1 := (mul_one _).symm
      _ = min (f x) (g x) * ∑ j : Fin h₂, v₂.ofLp j * v₂.ofLp j := by rw [hv₂_sq]
      _ = ∑ j : Fin h₂, min (f x) (g x) * v₂.ofLp j * v₂.ofLp j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Main Theorem 3.1 (`thm:gradFreeInner`) -/

/-- **Theorem 3.1**: for any `d : ℕ` and compact set `X : Set (EuclideanSpace ℝ (Fin d))`, the
class $\mathcal{G}_{d,\mathrm{ReLU}}(\mathcal{X}, \mathbb{R})$ satisfies the universal
approximation property for $\mathcal{C}_1(\mathcal{X}, \mathbb{R})$. -/
theorem unboundedResNetSet_universalApprox (d : ℕ) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_comp : IsCompact X) :
    HasUniversalApprox X (unboundedResNetSet d Real.relu X) := by
  by_cases htwo : ∃ x ∈ X, ∃ y ∈ X, x ≠ y
  · exact restricted_stone_weierstrass hX_comp htwo
      (unboundedResNetSet_subset_lipschitzUnitSet d Real.relu X)
      (unboundedResNetSet_isFunctionLattice d X)
      (unboundedResNetSet_separatesPairs d Real.relu X)
  · intro ε hε f _
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨fun _ ↦ 0, const_mem_unboundedResNetSet Real.relu ∅ 0, fun _ hx ↦ False.elim hx⟩
    · refine ⟨fun _ ↦ f x₀, const_mem_unboundedResNetSet Real.relu X (f x₀), fun x hx ↦ ?_⟩
      have hxx₀ : x = x₀ := by
        by_contra hne
        exact htwo ⟨x, hx, x₀, hx₀, hne⟩
      subst hxx₀
      simpa using hε

end LatticeClosure

end Papers.arxiv_2505_12003
