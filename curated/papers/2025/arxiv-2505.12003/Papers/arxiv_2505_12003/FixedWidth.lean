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

public import Papers.arxiv_2505_12003.PiecewiseAffine

/-!
# Fixed-Width 1-Lipschitz ResNet Architecture and 1-Lipschitz Bounds

Formalizes the architectural definitions and 1-Lipschitz bounds of Section 4, Appendix B, and
Appendix C of Murari, Furuya, and Schönlieb, *Approximation theory for 1-Lipschitz ResNets*
(`arXiv:2505.12003v1`): block-constrained affine layers $\widetilde{\mathcal{L}}_m, \mathcal{L}_m,
\widetilde{\mathcal{R}}_{d,m}, \mathcal{R}_{d,m}$, the generalized 1-Lipschitz class
$\mathcal{F}_{d,m}$ and its invariance/projection lemmas (Lemmas B.1 and B.2), the extended
MaxMin-residual layer class $\widetilde{\mathcal{E}}_{h_0,\mathrm{ReLU}} \subseteq
\mathcal{E}_{h_0+3,\mathrm{ReLU}}$ (Lemma 4.1), and the fixed-width architecture
$\widetilde{\mathcal{G}}_{d,\mathrm{ReLU},h_0+3}(\mathcal{X},\mathbb{R})$ together with its
1-Lipschitz property (Lemma 4.2).

## Main declarations

- `BlockLinearConstrained`, `BlockAffineConstrained`, `BlockLiftLinearConstrained`,
  `BlockLiftAffineConstrained`, `BlockLip1MapSet`: block-structured constrained layers and
  generalized 1-Lipschitz class $\mathcal{F}_{d,m}$ (Section 4 & Appendix B).
- `blockAffine_maps_blockLip1`, `l1Proj_lipschitzWith_of_blockLip1`: invariance of
  $\mathcal{F}_{d,m}$ under $\mathcal{L}_m$ and 1-Lipschitz readout under $\|\cdot\|_1 \le 1$
  (Lemmas B.1 and B.2).
- `extendedGradFlowLayerSet`, `extendedGradFlowLayerSet_subset`: extended MaxMin-residual
  layers $\widetilde{\mathcal{E}}_{h_0,\sigma}$ and embedding into $\mathcal{E}_{h_0+3,\sigma}$
  (Lemma 4.1).
- `fixedWidthResNetSet`, `fixedWidthResNetSet_lipschitzWith`: fixed-width network class
  $\widetilde{\mathcal{G}}_{d,\sigma,h_0+3}(\mathcal{X},\mathbb{R})$ and 1-Lipschitz proof
  (Lemma 4.2).

## Source correspondence

- `mainArxiv.tex` (`\label{sec:second}`, Appendix B, Appendix C,
  `arXiv:2505.12003v1`):
  - Block-constrained layers & $\mathcal{F}_{d,m}$: `BlockLinearConstrained`,
    `BlockAffineConstrained`, `BlockLiftLinearConstrained`, `BlockLiftAffineConstrained`,
    `BlockLip1MapSet`.
  - Lemma B.1: `blockAffine_maps_blockLip1`.
  - Lemma B.2: `l1Proj_lipschitzWith_of_blockLip1`.
  - Lemma 4.1: `extendedGradFlowLayerSet_subset`.
  - Lemma 4.2: `fixedWidthResNetSet_lipschitzWith`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix Set TopologicalSpace Topology WithLp
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2505_12003

/-! ### Block-Constrained Affine Layers and Generalized 1-Lipschitz Class (Appendix B) -/

section BlockConstrainedMaps

/-- Projection $\pi_i : \mathbb{R}^{\alpha_m} \to \mathbb{R}^{m_i}$ onto the $i$-th block of a
block-indexed Euclidean vector `u : EuclideanSpace ℝ (Σ j : Fin k, Fin (m j))`. -/
noncomputable def blockProj {k : ℕ} (m : Fin k → ℕ) (i : Fin k)
    (u : EuclideanSpace ℝ (Σ j : Fin k, Fin (m j))) : EuclideanSpace ℝ (Fin (m i)) :=
  toLp 2 (fun r : Fin (m i) ↦ u.ofLp ⟨i, r⟩)

@[simp]
lemma blockProj_apply {k : ℕ} (m : Fin k → ℕ) (i : Fin k)
    (u : EuclideanSpace ℝ (Σ j : Fin k, Fin (m j))) (r : Fin (m i)) :
    (blockProj m i u).ofLp r = u.ofLp ⟨i, r⟩ := rfl

/-- The $(i, j)$ matrix block $A_{ij} \in \mathbb{R}^{m_i \times m_j}$ of a block-indexed
square matrix. -/
def blockEntry {k : ℕ} (m : Fin k → ℕ)
    (A : Matrix (Σ i : Fin k, Fin (m i)) (Σ j : Fin k, Fin (m j)) ℝ)
    (i j : Fin k) : Matrix (Fin (m i)) (Fin (m j)) ℝ :=
  Matrix.of fun r c ↦ A ⟨i, r⟩ ⟨j, c⟩

@[simp]
lemma blockEntry_apply {k : ℕ} (m : Fin k → ℕ)
    (A : Matrix (Σ i : Fin k, Fin (m i)) (Σ j : Fin k, Fin (m j)) ℝ)
    (i j : Fin k) (r : Fin (m i)) (c : Fin (m j)) :
    blockEntry m A i j r c = A ⟨i, r⟩ ⟨j, c⟩ := rfl

/-- The block-row-constrained linear matrix set $\widetilde{\mathcal{L}}_m$: block matrices
$A = (A_{ij})$ satisfying $\sum_{j=1}^k \|A_{ij}\|_2 \le 1$ for every $i = 1, \dots, k$. -/
def BlockLinearConstrained {k : ℕ} (m : Fin k → ℕ) :
    Set (Matrix (Σ i : Fin k, Fin (m i)) (Σ j : Fin k, Fin (m j)) ℝ) :=
  {A | ∀ i : Fin k, (∑ j : Fin k, ‖blockEntry m A i j‖) ≤ 1}

/-- The block-constrained affine map set $\mathcal{L}_m$: affine maps $u \mapsto \widehat{A} u +
\widehat{a}$ with $\widehat{A} \in \widetilde{\mathcal{L}}_m$. -/
noncomputable def BlockAffineConstrained {k : ℕ} (m : Fin k → ℕ) :
    Set (EuclideanSpace ℝ (Σ i : Fin k, Fin (m i)) →
      EuclideanSpace ℝ (Σ i : Fin k, Fin (m i))) :=
  {A | ∃ Ahat ∈ BlockLinearConstrained m,
    ∃ ahat : EuclideanSpace ℝ (Σ i : Fin k, Fin (m i)),
      A = fun u ↦ toLp 2 (Ahat *ᵥ u.ofLp) + ahat}

/-- The block-constrained lifting matrix set $\widetilde{\mathcal{R}}_{d,m}$: matrices $B$ with
row blocks $B_i \in \mathbb{R}^{m_i \times d}$ satisfying $\|B_i\|_2 \le 1$ for all $i$. -/
def BlockLiftLinearConstrained (d : ℕ) {k : ℕ} (m : Fin k → ℕ) :
    Set (Matrix (Σ i : Fin k, Fin (m i)) (Fin d) ℝ) :=
  {B | ∀ i : Fin k, ‖Matrix.of (fun (r : Fin (m i)) (c : Fin d) ↦ B ⟨i, r⟩ c)‖ ≤ 1}

/-- The block-constrained affine lifting set $\mathcal{R}_{d,m}$: affine maps $x \mapsto
\widehat{Q} x + \widehat{q}$ with $\widehat{Q} \in \widetilde{\mathcal{R}}_{d,m}$. -/
noncomputable def BlockLiftAffineConstrained (d : ℕ) {k : ℕ} (m : Fin k → ℕ) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Σ i : Fin k, Fin (m i))) :=
  {Q | ∃ Qhat ∈ BlockLiftLinearConstrained d m,
    ∃ qhat : EuclideanSpace ℝ (Σ i : Fin k, Fin (m i)),
      Q = fun x ↦ toLp 2 (Qhat *ᵥ x.ofLp) + qhat}

/-- The generalized 1-Lipschitz class $\mathcal{F}_{d,m}$ of maps $F : \mathbb{R}^d \to
\mathbb{R}^{\alpha_m}$ whose $i$-th block $\pi_i \circ F : \mathbb{R}^d \to \mathbb{R}^{m_i}$
is 1-Lipschitz for every $i = 1, \dots, k$ (Equation (B.1)). -/
def BlockLip1MapSet (d : ℕ) {k : ℕ} (m : Fin k → ℕ) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Σ i : Fin k, Fin (m i))) :=
  {F | ∀ i : Fin k, LipschitzWith 1 (fun x ↦ blockProj m i (F x))}

/-- Every block-constrained affine lifting $Q \in \mathcal{R}_{d,m}$ belongs to
$\mathcal{F}_{d,m}$. -/
theorem blockLift_mem_blockLip1 {d k : ℕ} {m : Fin k → ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Σ i : Fin k, Fin (m i))}
    (hQ : Q ∈ BlockLiftAffineConstrained d m) :
    Q ∈ BlockLip1MapSet d m := by
  obtain ⟨Qhat, hQhat, qhat, rfl⟩ := hQ
  intro i
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  let Bi : Matrix (Fin (m i)) (Fin d) ℝ := Matrix.of fun r c ↦ Qhat ⟨i, r⟩ c
  have hdiff : blockProj m i (toLp 2 (Qhat *ᵥ x.ofLp) + qhat) -
      blockProj m i (toLp 2 (Qhat *ᵥ y.ofLp) + qhat) = toLp 2 (Bi *ᵥ (x - y).ofLp) := by
    ext r
    simp only [PiLp.sub_apply, blockProj_apply, PiLp.add_apply,
      Matrix.mulVec, dotProduct, Bi, Matrix.of_apply]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hdiff]
  exact (Matrix.l2_opNorm_mulVec Bi (x - y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hQhat i))

/-- **Lemma B.1 (`lemma:closedLinear`)**: if $F \in \mathcal{F}_{d,m}$ and $A \in
\mathcal{L}_m$, then $A \circ F \in \mathcal{F}_{d,m}$. -/
theorem blockAffine_maps_blockLip1 {d k : ℕ} {m : Fin k → ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Σ i : Fin k, Fin (m i))}
    (hF : F ∈ BlockLip1MapSet d m)
    {A : EuclideanSpace ℝ (Σ i : Fin k, Fin (m i)) →
      EuclideanSpace ℝ (Σ i : Fin k, Fin (m i))}
    (hA : A ∈ BlockAffineConstrained m) :
    (fun x ↦ A (F x)) ∈ BlockLip1MapSet d m := by
  obtain ⟨Ahat, hAhat, ahat, rfl⟩ := hA
  intro i
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hdiff : blockProj m i (toLp 2 (Ahat *ᵥ (F x).ofLp) + ahat) -
      blockProj m i (toLp 2 (Ahat *ᵥ (F y).ofLp) + ahat) =
      ∑ j : Fin k, toLp 2 (blockEntry m Ahat i j *ᵥ
        (blockProj m j (F x) - blockProj m j (F y)).ofLp) := by
    ext r
    simp only [PiLp.sub_apply, blockProj_apply, PiLp.add_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sigma, WithLp.ofLp_sum, Finset.sum_apply,
      blockEntry_apply]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hdiff]
  calc
    ‖∑ j : Fin k, toLp 2 (blockEntry m Ahat i j *ᵥ
        (blockProj m j (F x) - blockProj m j (F y)).ofLp)‖ ≤
        ∑ j : Fin k, ‖toLp 2 (blockEntry m Ahat i j *ᵥ
          (blockProj m j (F x) - blockProj m j (F y)).ofLp)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin k, ‖blockEntry m Ahat i j‖ * ‖blockProj m j (F x) - blockProj m j (F y)‖ :=
        Finset.sum_le_sum fun j _ ↦ Matrix.l2_opNorm_mulVec _ _
    _ ≤ ∑ j : Fin k, ‖blockEntry m Ahat i j‖ * ‖x - y‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hFj : ‖blockProj m j (F x) - blockProj m j (F y)‖ ≤ ‖x - y‖ := by
          simpa [dist_eq_norm] using (hF j).dist_le_mul x y
        exact mul_le_mul_of_nonneg_left hFj (norm_nonneg _)
    _ = (∑ j : Fin k, ‖blockEntry m Ahat i j‖) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (hAhat i) (norm_nonneg _)
    _ = ‖x - y‖ := one_mul _

private lemma euclidean_norm_le_l1 {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) :
    ‖w‖ ≤ ∑ r : ι, |w.ofLp r| := by
  classical
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs]
  have hsq : ∀ (s : Finset ι) (a : ι → ℝ), (∀ r ∈ s, 0 ≤ a r) →
      (∑ r ∈ s, a r ^ 2) ≤ (∑ r ∈ s, a r) ^ 2 := by
    intro s a ha
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, add_sq]
      have har : 0 ≤ a r := ha r (Finset.mem_insert_self r s)
      have has : 0 ≤ ∑ x ∈ s, a x := Finset.sum_nonneg fun x hx ↦ ha x (Finset.mem_insert_of_mem hx)
      have ih' := ih fun x hx ↦ ha x (Finset.mem_insert_of_mem hx)
      nlinarith
  exact hsq Finset.univ (fun r ↦ |w.ofLp r|) (fun _ _ ↦ abs_nonneg _)

/-- **Lemma B.2 (`lemma:constrainedProj`)**: if $F \in \mathcal{F}_{d,m}$ and
$v \in \mathbb{R}^{\alpha_m}$ satisfies $\|v\|_1 \le 1$, then $x \mapsto v^\top F(x)$ is
1-Lipschitz. -/
theorem l1Proj_lipschitzWith_of_blockLip1 {d k : ℕ} {m : Fin k → ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Σ i : Fin k, Fin (m i))}
    (hF : F ∈ BlockLip1MapSet d m)
    {v : EuclideanSpace ℝ (Σ i : Fin k, Fin (m i))}
    (hv : (∑ p : Σ i : Fin k, Fin (m i), |v.ofLp p|) ≤ 1) :
    LipschitzWith 1 (fun x ↦ inner ℝ v (F x)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsplit : inner ℝ v (F x) - inner ℝ v (F y) =
      ∑ i : Fin k, inner ℝ (blockProj m i v) (blockProj m i (F x) - blockProj m i (F y)) := by
    rw [← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fintype.sum_sigma, EuclideanSpace.inner_eq_star_dotProduct,
      blockProj_apply, PiLp.sub_apply]
  rw [hsplit]
  calc
    |∑ i : Fin k, inner ℝ (blockProj m i v) (blockProj m i (F x) - blockProj m i (F y))| ≤
        ∑ i : Fin k, |inner ℝ (blockProj m i v) (blockProj m i (F x) - blockProj m i (F y))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, ‖blockProj m i v‖ * ‖blockProj m i (F x) - blockProj m i (F y)‖ :=
        Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
    _ ≤ ∑ i : Fin k, (∑ r : Fin (m i), |v.ofLp ⟨i, r⟩|) * ‖x - y‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hFj : ‖blockProj m i (F x) - blockProj m i (F y)‖ ≤ ‖x - y‖ := by
          simpa [dist_eq_norm] using (hF i).dist_le_mul x y
        exact mul_le_mul (euclidean_norm_le_l1 (blockProj m i v)) hFj
          (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    _ = (∑ p : Σ i : Fin k, Fin (m i), |v.ofLp p|) * ‖x - y‖ := by
        rw [← Finset.sum_mul, Fintype.sum_sigma]
    _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ = ‖x - y‖ := one_mul _

end BlockConstrainedMaps

/-! ### Extended MaxMin-Residual Layers and Fixed-Width ResNets (Lemmas 4.1 & 4.2) -/

section ExtendedGradFlowAndFixedWidth

/-- Block partition $m = (1, 1, 1, h_0)$ of total dimension $h_0 + 3$. -/
def fixedWidthBlocks (h₀ : ℕ) : Fin 4 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => h₀

@[simp]
lemma fixedWidthBlocks_zero (h₀ : ℕ) : fixedWidthBlocks h₀ 0 = 1 := rfl

@[simp]
lemma fixedWidthBlocks_one (h₀ : ℕ) : fixedWidthBlocks h₀ 1 = 1 := rfl

@[simp]
lemma fixedWidthBlocks_two (h₀ : ℕ) : fixedWidthBlocks h₀ 2 = 1 := rfl

@[simp]
lemma fixedWidthBlocks_three (h₀ : ℕ) : fixedWidthBlocks h₀ 3 = h₀ := rfl

/-- Canonical index equivalence between `(Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i))` and
`Fin (h₀ + 3)`. -/
def fixedWidthEquiv (h₀ : ℕ) : (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)) ≃ Fin (h₀ + 3) where
  toFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨2, by omega⟩
    | ⟨3, j⟩ => Fin.addNat j 3
  invFun idx :=
    if h0 : idx.1 = 0 then ⟨0, ⟨0, by simp⟩⟩
    else if h1 : idx.1 = 1 then ⟨1, ⟨0, by simp⟩⟩
    else if h2 : idx.1 = 2 then ⟨2, ⟨0, by simp⟩⟩
    else ⟨3, ⟨idx.1 - 3, by simp; omega⟩⟩
  left_inv := by
    rintro ⟨⟨n, hi⟩, j⟩
    interval_cases n
    · rcases j with ⟨_ | _, hj⟩
      · rfl
      · simp [fixedWidthBlocks] at hj
    · rcases j with ⟨_ | _, hj⟩
      · rfl
      · simp [fixedWidthBlocks] at hj
    · rcases j with ⟨_ | _, hj⟩
      · rfl
      · simp [fixedWidthBlocks] at hj
    · dsimp only
      have h0 : ¬ j.1 + 3 = 0 := by omega
      have h1 : ¬ j.1 + 3 = 1 := by omega
      have h2 : ¬ j.1 + 3 = 2 := by omega
      simp only [Fin.val_addNat, h0, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
      rfl
  right_inv := by
    rintro ⟨n, hn⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [hn0]
    rcases eq_or_ne n 2 with rfl | hn2
    · simp [hn0, hn1]
    · ext
      simp only [hn0, hn1, hn2, ↓reduceDIte, Fin.addNat_mk]
      omega

lemma fixedWidthEquiv_zero (h₀ : ℕ) (r : Fin (fixedWidthBlocks h₀ 0)) :
    fixedWidthEquiv h₀ ⟨0, r⟩ = ⟨0, by omega⟩ := rfl

lemma fixedWidthEquiv_one (h₀ : ℕ) (r : Fin (fixedWidthBlocks h₀ 1)) :
    fixedWidthEquiv h₀ ⟨1, r⟩ = ⟨1, by omega⟩ := rfl

lemma fixedWidthEquiv_two (h₀ : ℕ) (r : Fin (fixedWidthBlocks h₀ 2)) :
    fixedWidthEquiv h₀ ⟨2, r⟩ = ⟨2, by omega⟩ := rfl

lemma fixedWidthEquiv_three (h₀ : ℕ) (j : Fin (fixedWidthBlocks h₀ 3)) :
    fixedWidthEquiv h₀ ⟨3, j⟩ = Fin.addNat j 3 := rfl

lemma fixedWidthEquiv_symm_zero (h₀ : ℕ) :
    (fixedWidthEquiv h₀).symm ⟨0, by omega⟩ = ⟨0, ⟨0, by simp⟩⟩ := rfl

lemma fixedWidthEquiv_symm_one (h₀ : ℕ) :
    (fixedWidthEquiv h₀).symm ⟨1, by omega⟩ = ⟨1, ⟨0, by simp⟩⟩ := by
  simp [fixedWidthEquiv]

lemma fixedWidthEquiv_symm_two (h₀ : ℕ) :
    (fixedWidthEquiv h₀).symm ⟨2, by omega⟩ = ⟨2, ⟨0, by simp⟩⟩ := by
  simp [fixedWidthEquiv]

lemma fixedWidthEquiv_symm_addNat (h₀ : ℕ) (j : Fin h₀) :
    (fixedWidthEquiv h₀).symm (Fin.addNat j 3) = ⟨3, j⟩ := by
  have h0 : ¬ j.1 + 3 = 0 := by omega
  have h1 : ¬ j.1 + 3 = 1 := by omega
  have h2 : ¬ j.1 + 3 = 2 := by omega
  simp only [fixedWidthEquiv, Equiv.coe_fn_symm_mk, Fin.val_addNat, h0, h1, h2, ↓reduceDIte,
    Nat.add_sub_cancel]
  rfl

/-- Reindex a block-partitioned vector in $\mathbb{R}^{1+1+1+h_0}$ as a vector in
$\mathbb{R}^{h_0+3}$. -/
noncomputable def toFixedWidthVec {h₀ : ℕ}
    (u : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i))) :
    EuclideanSpace ℝ (Fin (h₀ + 3)) :=
  toLp 2 (fun idx ↦ u.ofLp ((fixedWidthEquiv h₀).symm idx))

lemma toFixedWidthVec_def {h₀ : ℕ}
    (u : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i))) :
    toFixedWidthVec u = toLp 2 (fun idx ↦ u.ofLp ((fixedWidthEquiv h₀).symm idx)) := rfl

lemma toFixedWidthVec_apply {h₀ : ℕ}
    (u : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)))
    (idx : Fin (h₀ + 3)) :
    (toFixedWidthVec u).ofLp idx = u.ofLp ((fixedWidthEquiv h₀).symm idx) := rfl

/-- Reindex a vector in $\mathbb{R}^{h_0+3}$ as a block-partitioned vector in
$\mathbb{R}^{1+1+1+h_0}$. -/
noncomputable def ofFixedWidthVec {h₀ : ℕ} (u : EuclideanSpace ℝ (Fin (h₀ + 3))) :
    EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)) :=
  toLp 2 (fun p ↦ u.ofLp (fixedWidthEquiv h₀ p))

lemma ofFixedWidthVec_def {h₀ : ℕ} (u : EuclideanSpace ℝ (Fin (h₀ + 3))) :
    ofFixedWidthVec u = toLp 2 (fun p ↦ u.ofLp (fixedWidthEquiv h₀ p)) := rfl

lemma ofFixedWidthVec_apply {h₀ : ℕ} (u : EuclideanSpace ℝ (Fin (h₀ + 3)))
    (p : Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)) :
    (ofFixedWidthVec u).ofLp p = u.ofLp (fixedWidthEquiv h₀ p) := rfl

@[simp]
lemma ofFixedWidthVec_toFixedWidthVec {h₀ : ℕ}
    (u : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i))) :
    ofFixedWidthVec (toFixedWidthVec u) = u := by
  ext p
  simp [ofFixedWidthVec, toFixedWidthVec]

@[simp]
lemma toFixedWidthVec_ofFixedWidthVec {h₀ : ℕ} (u : EuclideanSpace ℝ (Fin (h₀ + 3))) :
    toFixedWidthVec (ofFixedWidthVec u) = u := by
  ext idx
  simp [ofFixedWidthVec, toFixedWidthVec]

private lemma sum_fin_add_three {N : ℕ} (g : Fin (N + 3) → ℝ) :
    ∑ i : Fin (N + 3), g i =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ + ∑ j : Fin N, g (Fin.addNat j 3) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : (0 : Fin (N + 3)) = ⟨0, by omega⟩ := rfl
  have h1 : (0 : Fin (N + 2)).succ = ⟨1, by omega⟩ := rfl
  have h2 : (0 : Fin (N + 1)).succ.succ = ⟨2, by omega⟩ := rfl
  have htail : ∀ j : Fin N, (j.succ.succ.succ : Fin (N + 3)) = Fin.addNat j 3 := by
    intro j; ext; simp
  simp only [h0, h1, h2, htail]
  ring

/-- The extended residual layer set $\widetilde{\mathcal{E}}_{h_0,\sigma}$ acting on
$\mathbb{R}^{h_0 + 3}$ via $\mathrm{MaxMin}$ on the first two coordinates, identity on the
third coordinate, and an element $\widetilde{\Phi}_\theta \in \mathcal{E}_{h_0,\sigma}$ on the
trailing $h_0$ coordinates (Section 4). -/
noncomputable def extendedGradFlowLayerSet (h₀ : ℕ) (σ : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin (h₀ + 3)) → EuclideanSpace ℝ (Fin (h₀ + 3))) :=
  {Φ | ∃ Φtilde ∈ gradFlowLayerSet h₀ σ,
    ∀ x : EuclideanSpace ℝ (Fin (h₀ + 3)),
      (Φ x).ofLp ⟨0, by omega⟩ = max (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩) ∧
      (Φ x).ofLp ⟨1, by omega⟩ = min (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩) ∧
      (Φ x).ofLp ⟨2, by omega⟩ = x.ofLp ⟨2, by omega⟩ ∧
      ∀ j : Fin h₀, (Φ x).ofLp (Fin.addNat j 3) =
        (Φtilde (toLp 2 fun r : Fin h₀ ↦ x.ofLp (Fin.addNat r 3))).ofLp j}

/-- **Lemma 4.1 (`lemma:subset`)**: for $\sigma = \mathrm{ReLU}$, every map in
$\widetilde{\mathcal{E}}_{h_0, \mathrm{ReLU}}$ belongs to $\mathcal{E}_{h_0+3, \mathrm{ReLU}}$. -/
theorem extendedGradFlowLayerSet_subset (h₀ : ℕ) :
    extendedGradFlowLayerSet h₀ Real.relu ⊆ gradFlowLayerSet (h₀ + 3) Real.relu := by
  intro Φ hΦ
  obtain ⟨Φtilde, ⟨k', Wtilde, btilde, τ, hτ0, hτ2, hWtilde_norm, hΦtilde_eq⟩, hΦ_act⟩ := hΦ
  let c : ℝ := 1 / Real.sqrt 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_sq : c ^ 2 = 1 / 2 := by
    rw [show c ^ 2 = (1 / Real.sqrt 2) ^ 2 from rfl, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let γ : ℝ := Real.sqrt (τ / 2)
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ_le_one : γ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hγ_sq : γ ^ 2 = τ / 2 := Real.sq_sqrt (by positivity)
  let W : Matrix (Fin (k' + 3)) (Fin (h₀ + 3)) ℝ :=
    Matrix.of fun r cIdx ↦
      if r.1 = 0 then
        if cIdx.1 = 0 then -c else if cIdx.1 = 1 then c else 0
      else if hr3 : r.1 < 3 then 0
      else if hc3 : 3 ≤ cIdx.1 then
        γ * Wtilde ⟨r.1 - 3, by omega⟩ ⟨cIdx.1 - 3, by omega⟩
      else 0
  let b : EuclideanSpace ℝ (Fin (k' + 3)) :=
    toLp 2 fun r ↦ if hr3 : 3 ≤ r.1 then γ * btilde.ofLp ⟨r.1 - 3, by omega⟩ else 0
  have hW_row0_tail : ∀ j : Fin h₀, W ⟨0, by omega⟩ (Fin.addNat j 3) = 0 := by
    intro j
    simp only [W, Matrix.of_apply, Fin.val_addNat]
    have h1 : ¬ j.1 + 3 = 1 := by omega
    simp [h1]
  have hW_tail_head : ∀ (i : Fin k') (m : Fin (h₀ + 3)), m.1 < 3 →
      W (Fin.addNat i 3) m = 0 := by
    intro i m hm
    simp only [W, Matrix.of_apply, Fin.val_addNat]
    have hnotlt : ¬ i.1 + 3 < 3 := by omega
    have hm3 : ¬ 3 ≤ m.1 := by omega
    simp [hnotlt, hm3]
  have hb0 : b.ofLp ⟨0, by omega⟩ = 0 := by simp [b]
  have hW_norm : ‖W‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    let utail : EuclideanSpace ℝ (Fin h₀) := toLp 2 fun j : Fin h₀ ↦ u.ofLp (Fin.addNat j 3)
    have hu_sq : u.ofLp ⟨0, by omega⟩ ^ 2 + u.ofLp ⟨1, by omega⟩ ^ 2 +
        u.ofLp ⟨2, by omega⟩ ^ 2 + ‖utail‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, utail]
      exact (sum_fin_add_three (fun i ↦ u.ofLp i ^ 2)).symm
    have hrow0 : (W *ᵥ u.ofLp) ⟨0, by omega⟩ =
        c * (u.ofLp ⟨1, by omega⟩ - u.ofLp ⟨0, by omega⟩) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_add_three]
      have htail0 :
          ∑ j : Fin h₀, W ⟨0, by omega⟩ (Fin.addNat j 3) * u.ofLp (Fin.addNat j 3) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hW_row0_tail j, zero_mul]
      rw [htail0]
      simp only [W, Matrix.of_apply, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, zero_mul, add_zero]
      ring
    have htail_row : ∀ i : Fin k',
        (W *ᵥ u.ofLp) (Fin.addNat i 3) = γ * (Wtilde *ᵥ utail.ofLp) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_add_three]
      rw [hW_tail_head i ⟨0, by omega⟩ (by simp),
        hW_tail_head i ⟨1, by omega⟩ (by simp),
        hW_tail_head i ⟨2, by omega⟩ (by simp), Finset.mul_sum]
      simp only [zero_mul, add_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [W, Matrix.of_apply, utail]
      have hnot0 : ¬ i.1 + 3 = 0 := by omega
      have hnotlt : ¬ i.1 + 3 < 3 := by omega
      have hge3 : 3 ≤ j.1 + 3 := by omega
      simp only [Fin.val_addNat, hnot0, ↓reduceIte, hnotlt, hge3, ↓reduceDIte, Nat.add_sub_cancel,
        Fin.eta]
      ring
    have hW_sq : ‖toLp 2 (W *ᵥ u.ofLp)‖ ^ 2 =
        ((W *ᵥ u.ofLp) ⟨0, by omega⟩) ^ 2 + γ ^ 2 * ‖toLp 2 (Wtilde *ᵥ utail.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hr1 : (W *ᵥ u.ofLp) ⟨1, by omega⟩ = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun cIdx _ ↦ ?_
        simp [W]
      have hr2 : (W *ᵥ u.ofLp) ⟨2, by omega⟩ = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun cIdx _ ↦ ?_
        simp [W]
      rw [sum_fin_add_three, hr1, hr2]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [htail_row i]
      ring
    have hWtilde_utail : ‖toLp 2 (Wtilde *ᵥ utail.ofLp)‖ ^ 2 ≤ ‖utail‖ ^ 2 := by
      have h1 := (Matrix.l2_opNorm_mulVec Wtilde utail).trans
        (mul_le_of_le_one_left (norm_nonneg _) hWtilde_norm)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hγ_sq_le : γ ^ 2 * ‖toLp 2 (Wtilde *ᵥ utail.ofLp)‖ ^ 2 ≤ ‖utail‖ ^ 2 := by
      have hγ_sq_le1 : γ ^ 2 ≤ 1 := by linarith
      calc
        γ ^ 2 * ‖toLp 2 (Wtilde *ᵥ utail.ofLp)‖ ^ 2 ≤ 1 * ‖utail‖ ^ 2 :=
          mul_le_mul hγ_sq_le1 hWtilde_utail (sq_nonneg _) zero_le_one
        _ = ‖utail‖ ^ 2 := one_mul _
    refine hW_sq.le.trans ?_
    rw [hrow0, mul_pow, hc_sq, ← hu_sq]
    nlinarith [sq_nonneg (u.ofLp ⟨1, by omega⟩ + u.ofLp ⟨0, by omega⟩),
      sq_nonneg (u.ofLp ⟨2, by omega⟩)]
  refine ⟨k' + 3, W, b, 2, zero_le_two, le_rfl, hW_norm, ?_⟩
  ext x idx
  obtain ⟨h0, h1, h2, htail⟩ := hΦ_act x
  have hpre0 : (∑ cIdx : Fin (h₀ + 3), W ⟨0, by omega⟩ cIdx * x.ofLp cIdx) +
      b.ofLp ⟨0, by omega⟩ = c * (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩) := by
    rw [sum_fin_add_three, hb0]
    have htail0 : ∑ j : Fin h₀, W ⟨0, by omega⟩ (Fin.addNat j 3) * x.ofLp (Fin.addNat j 3) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hW_row0_tail j, zero_mul]
    rw [htail0]
    simp only [W, Matrix.of_apply, ↓reduceIte, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, zero_mul, add_zero]
    ring
  have hrelu0 : Real.relu ((∑ cIdx : Fin (h₀ + 3), W ⟨0, by omega⟩ cIdx * x.ofLp cIdx) +
      b.ofLp ⟨0, by omega⟩) = c * Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩) := by
    rw [hpre0]
    simpa [smul_eq_mul] using
      Real.relu_smul_of_nonneg hc_nonneg (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩)
  have hpre_tail : ∀ i : Fin k',
      (∑ cIdx : Fin (h₀ + 3), W (Fin.addNat i 3) cIdx * x.ofLp cIdx) + b.ofLp (Fin.addNat i 3) =
      γ * ((∑ j : Fin h₀, Wtilde i j * x.ofLp (Fin.addNat j 3)) + btilde.ofLp i) := by
    intro i
    rw [sum_fin_add_three]
    rw [hW_tail_head i ⟨0, by omega⟩ (by simp),
      hW_tail_head i ⟨1, by omega⟩ (by simp),
      hW_tail_head i ⟨2, by omega⟩ (by simp), mul_add, Finset.mul_sum]
    simp only [zero_mul, add_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [W, Matrix.of_apply]
    have hnot0 : ¬ i.1 + 3 = 0 := by omega
    have hnotlt : ¬ i.1 + 3 < 3 := by omega
    have hge3 : 3 ≤ j.1 + 3 := by omega
    simp only [Fin.val_addNat, hnot0, ↓reduceIte, hnotlt, hge3, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.eta]
    ring
  rcases eq_or_ne idx.1 0 with hidx0 | hidx0
  · have hidx_eq : idx = ⟨0, by omega⟩ := Fin.ext hidx0
    rw [hidx_eq, h0]
    simp only [gradFlowStep_apply]
    have hsum : ∑ r : Fin (k' + 3), W r ⟨0, by omega⟩ *
        Real.relu ((∑ cIdx : Fin (h₀ + 3), W r cIdx * x.ofLp cIdx) + b.ofLp r) =
        -c * (c * Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩)) := by
      rw [sum_fin_add_three, hrelu0]
      have htail_zero : ∑ i : Fin k', W (Fin.addNat i 3) ⟨0, by omega⟩ *
          Real.relu ((∑ cIdx : Fin (h₀ + 3),
            W (Fin.addNat i 3) cIdx * x.ofLp cIdx) + b.ofLp (Fin.addNat i 3)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hW_tail_head i ⟨0, by omega⟩ (by simp), zero_mul]
      rw [htail_zero]
      simp [W]
    rw [hsum]
    have hmax : x.ofLp ⟨0, by omega⟩ +
        Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩) =
        max (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩) := by
      rw [Real.relu_def]
      simp only [max_def]
      split_ifs <;> linarith
    have hcc : c * c = 1 / 2 := by rw [← sq, hc_sq]
    calc
      max (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩) =
          x.ofLp ⟨0, by omega⟩ + Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩) :=
        hmax.symm
      _ = x.ofLp ⟨0, by omega⟩ + 2 * (c * c) *
            Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩) := by
        rw [hcc]; ring
      _ = x.ofLp ⟨0, by omega⟩ - 2 * (-c * (c *
            Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩))) := by
        ring
  rcases eq_or_ne idx.1 1 with hidx1 | hidx1
  · have hidx_eq : idx = ⟨1, by omega⟩ := Fin.ext hidx1
    rw [hidx_eq, h1]
    simp only [gradFlowStep_apply]
    have hsum : ∑ r : Fin (k' + 3), W r ⟨1, by omega⟩ *
        Real.relu ((∑ cIdx : Fin (h₀ + 3), W r cIdx * x.ofLp cIdx) + b.ofLp r) =
        c * (c * Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩)) := by
      rw [sum_fin_add_three, hrelu0]
      have htail_zero : ∑ i : Fin k', W (Fin.addNat i 3) ⟨1, by omega⟩ *
          Real.relu ((∑ cIdx : Fin (h₀ + 3),
            W (Fin.addNat i 3) cIdx * x.ofLp cIdx) + b.ofLp (Fin.addNat i 3)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hW_tail_head i ⟨1, by omega⟩ (by simp), zero_mul]
      rw [htail_zero]
      simp [W]
    rw [hsum]
    have hmin : x.ofLp ⟨1, by omega⟩ -
        Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩) =
        min (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩) := by
      rw [Real.relu_def]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    have hcc : c * c = 1 / 2 := by rw [← sq, hc_sq]
    calc
      min (x.ofLp ⟨0, by omega⟩) (x.ofLp ⟨1, by omega⟩) =
          x.ofLp ⟨1, by omega⟩ - Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩) :=
        hmin.symm
      _ = x.ofLp ⟨1, by omega⟩ - 2 * (c * c) *
            Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩) := by
        rw [hcc]; ring
      _ = x.ofLp ⟨1, by omega⟩ - 2 * (c * (c *
            Real.relu (x.ofLp ⟨1, by omega⟩ - x.ofLp ⟨0, by omega⟩))) := by
        ring
  rcases eq_or_ne idx.1 2 with hidx2 | hidx2
  · have hidx_eq : idx = ⟨2, by omega⟩ := Fin.ext hidx2
    rw [hidx_eq, h2]
    simp only [gradFlowStep_apply]
    have hcol2 : ∀ r : Fin (k' + 3), W r ⟨2, by omega⟩ = 0 := by
      intro r
      simp [W]
    simp [hcol2]
  · have hidx_eq : idx = Fin.addNat ⟨idx.1 - 3, by omega⟩ 3 := by
      ext
      simp only [Fin.addNat_mk]
      omega
    rw [hidx_eq, htail, hΦtilde_eq]
    simp only [gradFlowStep_apply]
    congr 1
    rw [sum_fin_add_three]
    have hr012 : W ⟨0, by omega⟩ (Fin.addNat ⟨idx.1 - 3, by omega⟩ 3) = 0 ∧
        W ⟨1, by omega⟩ (Fin.addNat ⟨idx.1 - 3, by omega⟩ 3) = 0 ∧
        W ⟨2, by omega⟩ (Fin.addNat ⟨idx.1 - 3, by omega⟩ 3) = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [W]
    rw [hr012.1, hr012.2.1, hr012.2.2]
    simp only [zero_mul, add_zero, zero_add]
    calc
      τ * ∑ i : Fin k', Wtilde i ⟨idx.1 - 3, by omega⟩ *
          Real.relu ((∑ j : Fin h₀, Wtilde i j * x.ofLp (Fin.addNat j 3)) + btilde.ofLp i) =
          2 * (γ ^ 2 * ∑ i : Fin k', Wtilde i ⟨idx.1 - 3, by omega⟩ *
            Real.relu ((∑ j : Fin h₀, Wtilde i j * x.ofLp (Fin.addNat j 3)) +
              btilde.ofLp i)) := by
        rw [hγ_sq]; ring
      _ = 2 * ∑ i : Fin k', (γ * Wtilde i ⟨idx.1 - 3, by omega⟩) *
            (γ * Real.relu ((∑ j : Fin h₀, Wtilde i j * x.ofLp (Fin.addNat j 3)) +
              btilde.ofLp i)) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 * ∑ i : Fin k', W (Fin.addNat i 3) (Fin.addNat ⟨idx.1 - 3, by omega⟩ 3) *
            Real.relu ((∑ cIdx : Fin (h₀ + 3),
              W (Fin.addNat i 3) cIdx * x.ofLp cIdx) + b.ofLp (Fin.addNat i 3)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrelu_i := Real.relu_smul_of_nonneg hγ0
          ((∑ j : Fin h₀, Wtilde i j * x.ofLp (Fin.addNat j 3)) + btilde.ofLp i)
        change Real.relu _ = γ * Real.relu _ at hrelu_i
        rw [hpre_tail i, hrelu_i]
        simp only [W, Matrix.of_apply]
        have hnot0 : ¬ i.1 + 3 = 0 := by omega
        have hnotlt : ¬ i.1 + 3 < 3 := by omega
        have hge3 : 3 ≤ (idx.1 - 3) + 3 := by omega
        simp only [Fin.val_addNat, hnot0, ↓reduceIte, hnotlt, hge3, ↓reduceDIte, Nat.add_sub_cancel,
          Fin.eta]

/-- Alternating composition $\Phi_L \circ A_{L-1} \circ \cdots \circ A_1 \circ \Phi_1$ of $L$
residual maps and $L - 1$ affine maps (Equation (4.2)). -/
def composeAlternating {α : Type*} :
    (L : ℕ) → (Fin L → α → α) → (Fin (L - 1) → α → α) → α → α
  | 0, _, _, x => x
  | 1, Φ, _, x => Φ 0 x
  | L' + 2, Φ, A, x =>
    Φ (Fin.last (L' + 1)) (A (Fin.last L')
      (composeAlternating (L' + 1) (fun i ↦ Φ i.castSucc) (fun i ↦ A i.castSucc) x))

@[simp]
lemma composeAlternating_zero {α : Type*} (Φ : Fin 0 → α → α) (A : Fin 0 → α → α) (x : α) :
    composeAlternating 0 Φ A x = x := rfl

@[simp]
lemma composeAlternating_one {α : Type*} (Φ : Fin 1 → α → α) (A : Fin 0 → α → α) (x : α) :
    composeAlternating 1 Φ A x = Φ 0 x := rfl

@[simp]
lemma composeAlternating_succ_succ {α : Type*} (L' : ℕ) (Φ : Fin (L' + 2) → α → α)
    (A : Fin (L' + 1) → α → α) (x : α) :
    composeAlternating (L' + 2) Φ A x =
      Φ (Fin.last (L' + 1)) (A (Fin.last L')
        (composeAlternating (L' + 1) (fun i ↦ Φ i.castSucc) (fun i ↦ A i.castSucc) x)) := rfl

/-- The fixed-width 1-Lipschitz ResNet class $\widetilde{\mathcal{G}}_{d,\sigma,h_0+3}
(\mathcal{X}, \mathbb{R})$ of width $h = h_0 + 3 \ge 3$ (Equation (4.2)). -/
noncomputable def fixedWidthResNetSet (d : ℕ) (σ : ℝ → ℝ) (h₀ : ℕ)
    (_X : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {g | ∃ (L : ℕ)
    (Q : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)))
    (v : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)))
    (A : Fin (L - 1) →
      EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)) →
      EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)))
    (Φ : Fin L → EuclideanSpace ℝ (Fin (h₀ + 3)) → EuclideanSpace ℝ (Fin (h₀ + 3))),
    Q ∈ BlockLiftAffineConstrained d (fixedWidthBlocks h₀) ∧
    (∑ p : Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i), |v.ofLp p|) ≤ 1 ∧
    (∀ l, A l ∈ BlockAffineConstrained (fixedWidthBlocks h₀)) ∧
    (∀ l, Φ l ∈ extendedGradFlowLayerSet h₀ σ) ∧
    g = fun x ↦ inner ℝ v
      (ofFixedWidthVec (composeAlternating L Φ
        (fun l u ↦ toFixedWidthVec (A l (ofFixedWidthVec u)))
        (toFixedWidthVec (Q x))))}

private lemma norm_fin_block_one {n : ℕ} (hn : n = 1) (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ = |z.ofLp ⟨0, by omega⟩| := by
  subst hn
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma extendedGradFlowLayer_maps_blockLip1 {d h₀ : ℕ}
    {F : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i))}
    (hF : F ∈ BlockLip1MapSet d (fixedWidthBlocks h₀))
    {Φ : EuclideanSpace ℝ (Fin (h₀ + 3)) → EuclideanSpace ℝ (Fin (h₀ + 3))}
    (hΦ : Φ ∈ extendedGradFlowLayerSet h₀ Real.relu) :
    (fun x ↦ ofFixedWidthVec (Φ (toFixedWidthVec (F x)))) ∈
      BlockLip1MapSet d (fixedWidthBlocks h₀) := by
  obtain ⟨Φtilde, hΦtilde, hΦ_act⟩ := hΦ
  have hrelu_lip : LipschitzWith 1 Real.relu := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, Real.relu_def]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  have hrelu_mono : Monotone Real.relu := fun a b hab ↦ by
    simp only [Real.relu_def]
    exact max_le_max le_rfl hab
  have hΦtilde_lip : LipschitzWith 1 Φtilde :=
    gradFlowLayerSet_subset_lipschitzWith hrelu_lip hrelu_mono hΦtilde
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    have h0 : (fun x ↦ blockProj (fixedWidthBlocks h₀) 0
          (ofFixedWidthVec (Φ (toFixedWidthVec (F x))))) =
        fun x ↦ toLp 2 fun _ : Fin (fixedWidthBlocks h₀ 0) ↦ max
          ((blockProj (fixedWidthBlocks h₀) 0 (F x)).ofLp ⟨0, by simp⟩)
          ((blockProj (fixedWidthBlocks h₀) 1 (F x)).ofLp ⟨0, by simp⟩) := by
      ext x r
      have hr0 : r = ⟨0, by simp⟩ := Fin.ext (by have := r.isLt; simp at this; omega)
      rw [hr0]
      have hact0 := (hΦ_act (toFixedWidthVec (F x))).1
      rw [blockProj_apply, ofFixedWidthVec_apply, fixedWidthEquiv_zero, hact0,
        toFixedWidthVec_apply, toFixedWidthVec_apply,
        fixedWidthEquiv_symm_zero, fixedWidthEquiv_symm_one]
      rfl
    change LipschitzWith 1 (fun x ↦ blockProj (fixedWidthBlocks h₀) 0
      (ofFixedWidthVec (Φ (toFixedWidthVec (F x)))))
    rw [h0, lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      norm_fin_block_one (fixedWidthBlocks_zero h₀)]
    simp only [PiLp.sub_apply]
    have hmax_lip : (fun z ↦ max
        ((blockProj (fixedWidthBlocks h₀) 0 (F z)).ofLp ⟨0, by simp⟩)
        ((blockProj (fixedWidthBlocks h₀) 1 (F z)).ofLp ⟨0, by simp⟩)) ∈
        lipschitzUnitSet Set.univ := by
      refine lipschitzUnitSet_max ?_ ?_
      · rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
        intro u _ w _
        have hF0 := (hF 0).dist_le_mul u w
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          norm_fin_block_one (fixedWidthBlocks_zero h₀), PiLp.sub_apply] at hF0
        simpa [Real.dist_eq, dist_eq_norm] using hF0
      · rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
        intro u _ w _
        have hF1 := (hF 1).dist_le_mul u w
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          norm_fin_block_one (fixedWidthBlocks_one h₀), PiLp.sub_apply] at hF1
        simpa [Real.dist_eq, dist_eq_norm] using hF1
    have hxy := hmax_lip (Set.mem_univ x) (Set.mem_univ y)
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg, Real.dist_eq, dist_eq_norm] at hxy
    exact hxy
  · simp only [Fin.mk_one, Fin.isValue]
    have h1 : (fun x ↦ blockProj (fixedWidthBlocks h₀) 1
          (ofFixedWidthVec (Φ (toFixedWidthVec (F x))))) =
        fun x ↦ toLp 2 fun _ : Fin (fixedWidthBlocks h₀ 1) ↦ min
          ((blockProj (fixedWidthBlocks h₀) 0 (F x)).ofLp ⟨0, by simp⟩)
          ((blockProj (fixedWidthBlocks h₀) 1 (F x)).ofLp ⟨0, by simp⟩) := by
      ext x r
      have hr0 : r = ⟨0, by simp⟩ := Fin.ext (by have := r.isLt; simp at this; omega)
      rw [hr0]
      have hact1 := (hΦ_act (toFixedWidthVec (F x))).2.1
      rw [blockProj_apply, ofFixedWidthVec_apply, fixedWidthEquiv_one, hact1,
        toFixedWidthVec_apply, toFixedWidthVec_apply,
        fixedWidthEquiv_symm_zero, fixedWidthEquiv_symm_one]
      rfl
    change LipschitzWith 1 (fun x ↦ blockProj (fixedWidthBlocks h₀) 1
      (ofFixedWidthVec (Φ (toFixedWidthVec (F x)))))
    rw [h1, lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      norm_fin_block_one (fixedWidthBlocks_one h₀)]
    simp only [PiLp.sub_apply]
    have hmin_lip : (fun z ↦ min
        ((blockProj (fixedWidthBlocks h₀) 0 (F z)).ofLp ⟨0, by simp⟩)
        ((blockProj (fixedWidthBlocks h₀) 1 (F z)).ofLp ⟨0, by simp⟩)) ∈
        lipschitzUnitSet Set.univ := by
      refine lipschitzUnitSet_min ?_ ?_
      · rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
        intro u _ w _
        have hF0 := (hF 0).dist_le_mul u w
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          norm_fin_block_one (fixedWidthBlocks_zero h₀), PiLp.sub_apply] at hF0
        simpa [Real.dist_eq, dist_eq_norm] using hF0
      · rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
        intro u _ w _
        have hF1 := (hF 1).dist_le_mul u w
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          norm_fin_block_one (fixedWidthBlocks_one h₀), PiLp.sub_apply] at hF1
        simpa [Real.dist_eq, dist_eq_norm] using hF1
    have hxy := hmin_lip (Set.mem_univ x) (Set.mem_univ y)
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg, Real.dist_eq, dist_eq_norm] at hxy
    exact hxy
  · simp only [Fin.reduceFinMk, Fin.isValue]
    have h2 : (fun x ↦ blockProj (fixedWidthBlocks h₀) 2
          (ofFixedWidthVec (Φ (toFixedWidthVec (F x))))) =
        fun x ↦ blockProj (fixedWidthBlocks h₀) 2 (F x) := by
      ext x r
      have hr0 : r = ⟨0, by simp⟩ := Fin.ext (by have := r.isLt; simp at this; omega)
      rw [hr0]
      have hact2 := (hΦ_act (toFixedWidthVec (F x))).2.2.1
      rw [blockProj_apply, ofFixedWidthVec_apply, fixedWidthEquiv_two, hact2,
        toFixedWidthVec_apply, fixedWidthEquiv_symm_two]
      rfl
    change LipschitzWith 1 (fun x ↦ blockProj (fixedWidthBlocks h₀) 2
      (ofFixedWidthVec (Φ (toFixedWidthVec (F x)))))
    rw [h2]
    exact hF 2
  · simp only [Fin.reduceFinMk]
    have h3 : (fun x ↦ blockProj (fixedWidthBlocks h₀) 3
          (ofFixedWidthVec (Φ (toFixedWidthVec (F x))))) =
        fun x ↦ Φtilde (blockProj (fixedWidthBlocks h₀) 3 (F x)) := by
      ext x j
      have hact3 := (hΦ_act (toFixedWidthVec (F x))).2.2.2 j
      have harg : (toLp 2 fun r : Fin h₀ ↦ (toFixedWidthVec (F x)).ofLp (Fin.addNat r 3)) =
          blockProj (fixedWidthBlocks h₀) 3 (F x) := by
        ext r
        simp [blockProj, toFixedWidthVec, fixedWidthEquiv_symm_addNat]
      rw [harg] at hact3
      simpa [blockProj, ofFixedWidthVec, fixedWidthEquiv_three] using hact3
    change LipschitzWith 1 (fun x ↦ blockProj (fixedWidthBlocks h₀) 3
      (ofFixedWidthVec (Φ (toFixedWidthVec (F x)))))
    rw [h3]
    have hcomp := hΦtilde_lip.comp (hF 3)
    rwa [one_mul] at hcomp

/-- **Lemma 4.2 (`lem:tilde-G-1-Lip`)**: every network in
$\widetilde{\mathcal{G}}_{d,\mathrm{ReLU},h_0+3}(\mathcal{X},\mathbb{R})$ is 1-Lipschitz on
$\mathbb{R}^d$. -/
theorem fixedWidthResNetSet_lipschitzWith (d h₀ : ℕ) (X : Set (EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ fixedWidthResNetSet d Real.relu h₀ X) :
    LipschitzWith 1 g := by
  obtain ⟨L, Q, v, A, Φ, hQ, hv, hA, hΦ, rfl⟩ := hg
  have hiter : ∀ (L : ℕ)
      (Φ : Fin L → EuclideanSpace ℝ (Fin (h₀ + 3)) → EuclideanSpace ℝ (Fin (h₀ + 3)))
      (A : Fin (L - 1) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i))),
      (∀ l, Φ l ∈ extendedGradFlowLayerSet h₀ Real.relu) →
      (∀ l, A l ∈ BlockAffineConstrained (fixedWidthBlocks h₀)) →
      (fun x ↦ ofFixedWidthVec (composeAlternating L Φ
        (fun l u ↦ toFixedWidthVec (A l (ofFixedWidthVec u)))
        (toFixedWidthVec (Q x)))) ∈ BlockLip1MapSet d (fixedWidthBlocks h₀) := by
    intro L
    induction L with
    | zero =>
      intro Φ A _ _
      simpa using blockLift_mem_blockLip1 hQ
    | succ L' ih =>
      rcases L' with _ | L''
      · intro Φ A hΦ' _
        simpa using extendedGradFlowLayer_maps_blockLip1 (blockLift_mem_blockLip1 hQ) (hΦ' 0)
      · intro Φ A hΦ' hA'
        have hprev := ih (fun i ↦ Φ i.castSucc) (fun i ↦ A i.castSucc)
          (fun i ↦ hΦ' i.castSucc) (fun i ↦ hA' i.castSucc)
        have hafter := blockAffine_maps_blockLip1 hprev (hA' (Fin.last L''))
        have hstep := extendedGradFlowLayer_maps_blockLip1 hafter (hΦ' (Fin.last (L'' + 1)))
        simpa [composeAlternating_succ_succ] using hstep
  exact l1Proj_lipschitzWith_of_blockLip1 (hiter L Φ A hΦ hA) hv

end ExtendedGradFlowAndFixedWidth

end Papers.arxiv_2505_12003
