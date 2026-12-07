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

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Preliminaries for 1-Lipschitz ResNets and Restricted Stone–Weierstrass

Formalizes Section 2 of Murari, Furuya, and Schönlieb, *Approximation theory for 1-Lipschitz
ResNets* (`arXiv:2505.12003v1`): spaces of 1-Lipschitz maps, the universal approximation property,
function lattices, pairwise point separation for 1-Lipschitz targets, the Restricted
Stone–Weierstrass theorem, explicit-Euler residual layers of negative gradient flows, their
1-Lipschitz contractivity, and realization of symmetric contractions with spectrum in `[0, 1]`.

## Main declarations

- `lipschitzUnitSet`, `lipschitzUnitVecSet`: sets $\mathcal{C}_1(\mathcal{X}, \mathbb{R})$ and
  $\mathcal{C}_1(\mathcal{X}, \mathbb{R}^c)$ of 1-Lipschitz maps on a domain.
- `HasUniversalApprox`, `hasUniversalApprox_iff_sSup_lt`: uniform approximation property on compact
  sets for $\mathcal{C}_1(\mathcal{X}, \mathbb{R})$.
- `IsFunctionLattice`, `SeparatesPairs1Lip`: pointwise max/min closure and 1-Lipschitz two-point
  interpolation.
- `restricted_stone_weierstrass`: Restricted Stone–Weierstrass theorem on compact metric spaces
  with at least two points.
- `gradFlowStep`, `gradFlowLayerSet`: negative-gradient-flow explicit Euler step
  $x \mapsto x - \tau W^\top \sigma(W x + b)$ and the family $\mathcal{E}_{h,\sigma}$.
- `lipschitzWith_gradFlowStep`, `gradFlowLayerSet_subset_lipschitzWith`: 1-Lipschitz property of
  gradient-flow residual steps for 1-Lipschitz monotone activations.
- `mem_gradFlowLayerSet_id`, `mem_gradFlowLayerSet_of_isHermitian`: realization of the identity
  and of symmetric matrices with eigenvalues in `[0, 1]` inside $\mathcal{E}_{h,\mathrm{ReLU}}$.

## Source correspondence

- `mainArxiv.tex` (`\label{sec:preliminaries}`,
  `arXiv:2505.12003v1`):
  - Section 2.1: `lipschitzUnitSet`, `lipschitzUnitVecSet`.
  - Section 2.2, Definitions 2.1–2.3 & Theorem 2.1:
    `HasUniversalApprox`, `IsFunctionLattice`, `SeparatesPairs1Lip`,
    `restricted_stone_weierstrass`.
  - Section 2.3, Proposition 2.1, definition of $\mathcal{E}_{h,\sigma}$,
    and Lemma 2.1: `gradFlowStep`, `gradFlowLayerSet`,
    `lipschitzWith_gradFlowStep`, `mem_gradFlowLayerSet_of_isHermitian`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix Set TopologicalSpace Topology WithLp
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2505_12003

/-! ### 1-Lipschitz Spaces, Universal Approximation, and Restricted Stone–Weierstrass -/

section RestrictedStoneWeierstrass

/-- The set $\mathcal{C}_1(\mathcal{X}, \mathbb{R})$ of scalar 1-Lipschitz functions on `S`. -/
def lipschitzUnitSet {X : Type*} [PseudoMetricSpace X] (S : Set X) : Set (X → ℝ) :=
  {g | LipschitzOnWith 1 g S}

lemma lipschitzUnitSet_def {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    lipschitzUnitSet S = {g | LipschitzOnWith 1 g S} := rfl

@[simp, grind =]
lemma mem_lipschitzUnitSet_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} {g : X → ℝ} :
    g ∈ lipschitzUnitSet S ↔ LipschitzOnWith 1 g S := Iff.rfl

/-- The set $\mathcal{C}_1(\mathcal{X}, \mathbb{R}^c)$ of 1-Lipschitz maps into Euclidean
`c`-space. -/
def lipschitzUnitVecSet {X : Type*} [PseudoMetricSpace X] (S : Set X) (c : ℕ) :
    Set (X → EuclideanSpace ℝ (Fin c)) :=
  {g | LipschitzOnWith 1 g S}

lemma lipschitzUnitVecSet_def {X : Type*} [PseudoMetricSpace X] (S : Set X) (c : ℕ) :
    lipschitzUnitVecSet S c = {g | LipschitzOnWith 1 g S} := rfl

@[simp, grind =]
lemma mem_lipschitzUnitVecSet_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} {c : ℕ}
    {g : X → EuclideanSpace ℝ (Fin c)} :
    g ∈ lipschitzUnitVecSet S c ↔ LipschitzOnWith 1 g S := Iff.rfl

/-- A set `A` of functions satisfies the universal approximation property for
$\mathcal{C}_1(S, \mathbb{R})$ if every `f ∈ lipschitzUnitSet S` can be approximated uniformly on
`S` to any tolerance `ε > 0` by an element `g ∈ A`. -/
def HasUniversalApprox {X : Type*} [PseudoMetricSpace X] (S : Set X) (A : Set (X → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ f ∈ lipschitzUnitSet S, ∃ g ∈ A, ∀ x ∈ S, |f x - g x| < ε

lemma hasUniversalApprox_def {X : Type*} [PseudoMetricSpace X] (S : Set X) (A : Set (X → ℝ)) :
    HasUniversalApprox S A ↔
      ∀ ε : ℝ, 0 < ε → ∀ f ∈ lipschitzUnitSet S, ∃ g ∈ A, ∀ x ∈ S, |f x - g x| < ε := Iff.rfl

/-- On a nonempty compact set `S`, `HasUniversalApprox S A` for a family `A` of functions continuous
on `S` is equivalent to approximating every `f ∈ lipschitzUnitSet S` with supremum error strictly
less than `ε`. -/
theorem hasUniversalApprox_iff_sSup_lt {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) {A : Set (X → ℝ)}
    (hA_cont : ∀ g ∈ A, ContinuousOn g S) :
    HasUniversalApprox S A ↔
      ∀ ε : ℝ, 0 < ε → ∀ f ∈ lipschitzUnitSet S,
        ∃ g ∈ A, sSup ((fun x ↦ |f x - g x|) '' S) < ε := by
  constructor
  · intro hUAP ε hε f hf
    obtain ⟨g, hgA, hlt⟩ := hUAP (ε / 2) (half_pos hε) f hf
    refine ⟨g, hgA, ?_⟩
    have hle : sSup ((fun x ↦ |f x - g x|) '' S) ≤ ε / 2 :=
      csSup_le (hS_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (hlt x hx).le)
    linarith
  · intro hSup ε hε f hf
    obtain ⟨g, hgA, hlt⟩ := hSup ε hε f hf
    have hcont : ContinuousOn (fun x ↦ |f x - g x|) S :=
      (hf.continuousOn.sub (hA_cont g hgA)).abs
    have hbdd : BddAbove ((fun x ↦ |f x - g x|) '' S) :=
      (hS_comp.image_of_continuousOn hcont).bddAbove
    refine ⟨g, hgA, fun x hx ↦ ?_⟩
    exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans_lt hlt

/-- A set `A` of real-valued functions is a lattice if it is closed under pointwise `max` and
pointwise `min`. -/
def IsFunctionLattice {X : Type*} (A : Set (X → ℝ)) : Prop :=
  (∀ f ∈ A, ∀ g ∈ A, (fun x ↦ max (f x) (g x)) ∈ A) ∧
    (∀ f ∈ A, ∀ g ∈ A, (fun x ↦ min (f x) (g x)) ∈ A)

/-- A set `A` separates pairs of distinct points in `S` with 1-Lipschitz prescribed values if for
every `x ≠ y` in `S` and `a, b ∈ ℝ` with `|a - b| ≤ dist x y`, there is `f ∈ A` with `f x = a`
and `f y = b`. -/
def SeparatesPairs1Lip {X : Type*} [PseudoMetricSpace X] (S : Set X) (A : Set (X → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ a b : ℝ, |a - b| ≤ dist x y → ∃ f ∈ A, f x = a ∧ f y = b

private lemma mem_closure_sublattice_of_separates_target {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] (L : Set C(Y, ℝ)) (hL_ne : L.Nonempty)
    (hL_inf : ∀ f ∈ L, ∀ g ∈ L, f ⊓ g ∈ L) (hL_sup : ∀ f ∈ L, ∀ g ∈ L, f ⊔ g ∈ L)
    (f : C(Y, ℝ)) (hsep : ∀ x y : Y, ∃ g ∈ L, g x = f x ∧ g y = f y) :
    f ∈ closure L := by
  refine Filter.Frequently.mem_closure
    ((Filter.HasBasis.frequently_iff Metric.nhds_basis_ball).mpr fun ε pos ↦ ?_)
  simp only [Metric.mem_ball]
  by_cases nY : Nonempty Y
  swap
  · exact ⟨hL_ne.some, (ContinuousMap.dist_lt_iff pos).mpr fun x ↦ False.elim (nY ⟨x⟩),
      hL_ne.choose_spec⟩
  choose g hg w₁ w₂ using hsep
  let U : Y → Y → Set Y := fun x y ↦ {z | f z - ε < g x y z}
  have U_nhds_y : ∀ x y, U x y ∈ 𝓝 y := by
    intro x y
    refine IsOpen.mem_nhds ?_ ?_
    · apply isOpen_lt <;> fun_prop
    · rw [Set.mem_ofPred_eq, w₂]
      exact sub_lt_self _ pos
  let ys : Y → Finset Y := fun x ↦ (CompactSpace.elim_nhds_subcover (U x) (U_nhds_y x)).choose
  let ys_w : ∀ x, ⋃ y ∈ ys x, U x y = ⊤ := fun x ↦
    (CompactSpace.elim_nhds_subcover (U x) (U_nhds_y x)).choose_spec
  have ys_nonempty : ∀ x, (ys x).Nonempty := fun x ↦
    Set.nonempty_of_union_eq_top_of_nonempty _ _ nY (ys_w x)
  let h : Y → L := fun x ↦
    ⟨(ys x).sup' (ys_nonempty x) fun y ↦ (g x y : C(Y, ℝ)),
      Finset.sup'_mem _ hL_sup _ _ _ fun y _ ↦ hg x y⟩
  have lt_h : ∀ x z, f z - ε < (h x : Y → ℝ) z := by
    intro x z
    obtain ⟨y, ym, zm⟩ := Set.exists_set_mem_of_union_eq_top _ _ (ys_w x) z
    dsimp [h]
    simp only [ContinuousMap.coe_sup', Finset.sup'_apply, Finset.lt_sup'_iff]
    exact ⟨y, ym, zm⟩
  have h_eq : ∀ x, (h x : Y → ℝ) x = f x := by intro x; simp [h, w₁]
  let W : Y → Set Y := fun x ↦ {z | (h x : Y → ℝ) z < f z + ε}
  have W_nhds : ∀ x, W x ∈ 𝓝 x := by
    intro x
    refine IsOpen.mem_nhds ?_ ?_
    · apply isOpen_lt <;> fun_prop
    · dsimp only [W, Set.mem_ofPred_eq]
      rw [h_eq]
      exact lt_add_of_pos_right _ pos
  let xs : Finset Y := (CompactSpace.elim_nhds_subcover W W_nhds).choose
  let xs_w : ⋃ x ∈ xs, W x = ⊤ := (CompactSpace.elim_nhds_subcover W W_nhds).choose_spec
  have xs_nonempty : xs.Nonempty := Set.nonempty_of_union_eq_top_of_nonempty _ _ nY xs_w
  let k : (L : Type _) :=
    ⟨xs.inf' xs_nonempty fun x ↦ (h x : C(Y, ℝ)),
      Finset.inf'_mem _ hL_inf _ _ _ fun x _ ↦ (h x).2⟩
  refine ⟨k.1, ?_, k.2⟩
  rw [ContinuousMap.dist_lt_iff pos]
  intro z
  rw [show ∀ a b ε : ℝ, dist a b < ε ↔ a < b + ε ∧ b - ε < a by
    intros; simp only [← Metric.mem_ball, Real.ball_eq_Ioo, Set.mem_Ioo, and_comm]]
  constructor
  · simp only [k, Finset.inf'_lt_iff, ContinuousMap.inf'_apply]
    exact Set.exists_set_mem_of_union_eq_top _ _ xs_w z
  · simp only [k, Finset.lt_inf'_iff, ContinuousMap.inf'_apply]
    rintro x -
    apply lt_h

/-- **Restricted Stone–Weierstrass Theorem**: on a compact subset `S` of a metric space with at
least two points, any function lattice `A ⊆ lipschitzUnitSet S` separating pairs of distinct
points with 1-Lipschitz values satisfies the universal approximation property for
$\mathcal{C}_1(S, \mathbb{R})$. -/
theorem restricted_stone_weierstrass {X : Type*} [MetricSpace X] {S : Set X}
    (hS_comp : IsCompact S) (hS_two : ∃ x ∈ S, ∃ y ∈ S, x ≠ y)
    {A : Set (X → ℝ)} (hA_sub : A ⊆ lipschitzUnitSet S)
    (hA_lat : IsFunctionLattice A) (hA_sep : SeparatesPairs1Lip S A) :
    HasUniversalApprox S A := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  obtain ⟨x₀, hx₀, y₀, hy₀, hx₀y₀⟩ := hS_two
  let L : Set C(S, ℝ) := {φ | ∃ g ∈ A, ∀ x : S, φ x = g x}
  have hL_ne : L.Nonempty := by
    obtain ⟨g₀, hg₀A, _, _⟩ := hA_sep x₀ hx₀ y₀ hy₀ hx₀y₀ 0 0 (by simp)
    exact ⟨⟨fun x : S ↦ g₀ x, (hA_sub hg₀A).continuousOn.domRestrict⟩, g₀, hg₀A, fun _ ↦ rfl⟩
  have hL_inf : ∀ φ ∈ L, ∀ ψ ∈ L, φ ⊓ ψ ∈ L := by
    rintro φ ⟨g₁, hg₁, hφ⟩ ψ ⟨g₂, hg₂, hψ⟩
    exact ⟨fun x ↦ min (g₁ x) (g₂ x), hA_lat.2 g₁ hg₁ g₂ hg₂, fun x ↦ by simp [hφ x, hψ x]⟩
  have hL_sup : ∀ φ ∈ L, ∀ ψ ∈ L, φ ⊔ ψ ∈ L := by
    rintro φ ⟨g₁, hg₁, hφ⟩ ψ ⟨g₂, hg₂, hψ⟩
    exact ⟨fun x ↦ max (g₁ x) (g₂ x), hA_lat.1 g₁ hg₁ g₂ hg₂, fun x ↦ by simp [hφ x, hψ x]⟩
  intro ε hε f hf
  let fC : C(S, ℝ) := ⟨fun x : S ↦ f x, hf.continuousOn.domRestrict⟩
  have hsep_fC : ∀ x y : S, ∃ φ ∈ L, φ x = fC x ∧ φ y = fC y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      by_cases hx_eq : (x : X) = x₀
      · have hdist : |f x - f y₀| ≤ dist (x : X) y₀ := by
          rw [← Real.dist_eq]
          have h0 := hf x.2 hy₀
          rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
            ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h0
        obtain ⟨g, hgA, hgx, hgy₀⟩ := hA_sep x x.2 y₀ hy₀ (hx_eq ▸ hx₀y₀) (f x) (f y₀) hdist
        exact ⟨⟨fun z : S ↦ g z, (hA_sub hgA).continuousOn.domRestrict⟩,
          ⟨g, hgA, fun _ ↦ rfl⟩, hgx, hgx⟩
      · have hdist : |f x - f x₀| ≤ dist (x : X) x₀ := by
          rw [← Real.dist_eq]
          have h0 := hf x.2 hx₀
          rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
            ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h0
        obtain ⟨g, hgA, hgx, hgx₀⟩ := hA_sep x x.2 x₀ hx₀ hx_eq (f x) (f x₀) hdist
        exact ⟨⟨fun z : S ↦ g z, (hA_sub hgA).continuousOn.domRestrict⟩,
          ⟨g, hgA, fun _ ↦ rfl⟩, hgx, hgx⟩
    · have hne : (x : X) ≠ (y : X) := fun h ↦ hxy (Subtype.ext h)
      have hdist : |f x - f y| ≤ dist (x : X) y := by
        rw [← Real.dist_eq]
        have h0 := hf x.2 y.2
        rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
          ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h0
      obtain ⟨g, hgA, hgx, hgy⟩ := hA_sep x x.2 y y.2 hne (f x) (f y) hdist
      exact ⟨⟨fun z : S ↦ g z, (hA_sub hgA).continuousOn.domRestrict⟩,
        ⟨g, hgA, fun _ ↦ rfl⟩, hgx, hgy⟩
  have hfC_mem : fC ∈ closure L :=
    mem_closure_sublattice_of_separates_target L hL_ne hL_inf hL_sup fC hsep_fC
  obtain ⟨φ, hφL, hdist⟩ := Metric.mem_closure_iff.mp hfC_mem ε hε
  obtain ⟨g, hgA, hφg⟩ := hφL
  refine ⟨g, hgA, fun x hx ↦ ?_⟩
  have hpt : dist (fC ⟨x, hx⟩) (φ ⟨x, hx⟩) ≤ dist fC φ := ContinuousMap.dist_apply_le_dist _
  rw [Real.dist_eq, hφg ⟨x, hx⟩] at hpt
  exact hpt.trans_lt hdist

end RestrictedStoneWeierstrass

/-! ### Negative-Gradient-Flow Residual Layers -/

section GradientFlowLayers

/-- Explicit Euler step of size `τ` for a negative gradient flow:
$\Phi_\theta(x) = x - \tau W^\top \sigma(W x + b)$. -/
noncomputable def gradFlowStep {h k : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin k) (Fin h) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (τ : ℝ) (x : EuclideanSpace ℝ (Fin h)) :
    EuclideanSpace ℝ (Fin h) :=
  x - τ • toLp 2 (Wᵀ *ᵥ fun i ↦ σ ((W *ᵥ x.ofLp) i + b.ofLp i))

lemma gradFlowStep_def {h k : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin k) (Fin h) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (τ : ℝ) (x : EuclideanSpace ℝ (Fin h)) :
    gradFlowStep σ W b τ x =
      x - τ • toLp 2 (Wᵀ *ᵥ fun i ↦ σ ((W *ᵥ x.ofLp) i + b.ofLp i)) := rfl

@[simp, grind =]
lemma gradFlowStep_apply {h k : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin k) (Fin h) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) (τ : ℝ) (x : EuclideanSpace ℝ (Fin h)) (j : Fin h) :
    (gradFlowStep σ W b τ x).ofLp j =
      x.ofLp j - τ * ∑ i : Fin k, W i j * σ ((∑ l : Fin h, W i l * x.ofLp l) + b.ofLp i) := by
  simp [gradFlowStep, Matrix.mulVec, dotProduct]

/-- The set $\mathcal{E}_{h,\sigma}$ of negative-gradient-flow residual maps on $\mathbb{R}^h$
with step size `0 ≤ τ ≤ 2` and spectral norm `‖W‖ ≤ 1`. -/
def gradFlowLayerSet (h : ℕ) (σ : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h)) :=
  {Φ | ∃ (k : ℕ) (W : Matrix (Fin k) (Fin h) ℝ) (b : EuclideanSpace ℝ (Fin k)) (τ : ℝ),
    0 ≤ τ ∧ τ ≤ 2 ∧ ‖W‖ ≤ 1 ∧ Φ = gradFlowStep σ W b τ}

lemma gradFlowLayerSet_def (h : ℕ) (σ : ℝ → ℝ) :
    gradFlowLayerSet h σ =
      {Φ | ∃ (k : ℕ) (W : Matrix (Fin k) (Fin h) ℝ) (b : EuclideanSpace ℝ (Fin k)) (τ : ℝ),
        0 ≤ τ ∧ τ ≤ 2 ∧ ‖W‖ ≤ 1 ∧ Φ = gradFlowStep σ W b τ} := rfl

/-- If `σ : ℝ → ℝ` is 1-Lipschitz and nondecreasing and `0 ≤ τ` with `τ * ‖W‖ ^ 2 ≤ 2`, then the
residual step `gradFlowStep σ W b τ` is 1-Lipschitz on `EuclideanSpace ℝ (Fin h)`. -/
theorem lipschitzWith_gradFlowStep {h k : ℕ} {σ : ℝ → ℝ} (hσ_lip : LipschitzWith 1 σ)
    (hσ_mono : Monotone σ) {W : Matrix (Fin k) (Fin h) ℝ}
    (b : EuclideanSpace ℝ (Fin k)) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτW : τ * ‖W‖ ^ 2 ≤ 2) :
    LipschitzWith 1 (gradFlowStep σ W b τ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y x
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  let d : EuclideanSpace ℝ (Fin h) := y - x
  let u : Fin k → ℝ := fun i ↦ (W *ᵥ x.ofLp) i + b.ofLp i
  let v : Fin k → ℝ := fun i ↦ (W *ᵥ y.ofLp) i + b.ofLp i
  let δ : EuclideanSpace ℝ (Fin k) := toLp 2 (fun i ↦ σ (v i) - σ (u i))
  let g : EuclideanSpace ℝ (Fin h) := toLp 2 (Wᵀ *ᵥ δ.ofLp)
  have hdiff : gradFlowStep σ W b τ y - gradFlowStep σ W b τ x = d - τ • g := by
    ext j
    have hg_j : g.ofLp j =
        ∑ i : Fin k, W i j * (σ ((∑ l : Fin h, W i l * y.ofLp l) + b.ofLp i) -
          σ ((∑ l : Fin h, W i l * x.ofLp l) + b.ofLp i)) := by
      simp [g, δ, u, v, Matrix.mulVec, dotProduct]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradFlowStep_apply, d, hg_j]
    rw [sub_sub_sub_comm, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0]
  have hvu : ∀ i, v i - u i = (W *ᵥ d.ofLp) i := by
    intro i
    simp only [v, u, d, Matrix.mulVec, dotProduct, PiLp.sub_apply]
    have hsum : (∑ j : Fin h, W i j * y.ofLp j) - (∑ j : Fin h, W i j * x.ofLp j) =
        ∑ j : Fin h, W i j * (y.ofLp j - x.ofLp j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hcoord : ∀ i, (δ.ofLp i) ^ 2 ≤ δ.ofLp i * (v i - u i) := by
    intro i
    have hlip_i : |σ (v i) - σ (u i)| ≤ |v i - u i| := by
      simpa [Real.dist_eq] using hσ_lip.dist_le_mul (v i) (u i)
    rcases le_total (u i) (v i) with huv | hvu_le
    · have hnonneg : 0 ≤ σ (v i) - σ (u i) := sub_nonneg.mpr (hσ_mono huv)
      have habs : σ (v i) - σ (u i) ≤ v i - u i := by
        rwa [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr huv)] at hlip_i
      nlinarith
    · have hnonpos : σ (v i) - σ (u i) ≤ 0 := sub_nonpos.mpr (hσ_mono hvu_le)
      have habs : -(σ (v i) - σ (u i)) ≤ -(v i - u i) := by
        rwa [abs_of_nonpos hnonpos, abs_of_nonpos (sub_nonpos.mpr hvu_le)] at hlip_i
      nlinarith
  have hinner : ‖δ‖ ^ 2 ≤ inner ℝ d g := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, g, δ, Matrix.mulVec, Matrix.transpose_apply,
      Real.norm_eq_abs, sq_abs]
    calc
      ∑ i : Fin k, (σ (v i) - σ (u i)) ^ 2
        ≤ ∑ i : Fin k, (σ (v i) - σ (u i)) * (v i - u i) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ∑ i : Fin k, (σ (v i) - σ (u i)) * (∑ j : Fin h, W i j * d.ofLp j) := by
          simp_rw [hvu, Matrix.mulVec, dotProduct]
      _ = ∑ j : Fin h, d.ofLp j * ∑ i : Fin k, W i j * (σ (v i) - σ (u i)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin h, (∑ i : Fin k, W i j * (σ (v i) - σ (u i))) * d.ofLp j := by
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hg_norm : ‖g‖ ≤ ‖W‖ * ‖δ‖ := by
    have h1 : ‖toLp 2 (Wᴴ *ᵥ δ.ofLp)‖ ≤ ‖Wᴴ‖ * ‖δ‖ := Matrix.l2_opNorm_mulVec Wᴴ δ
    rw [Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  have hg_sq : ‖g‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖δ‖ ^ 2 := by
    calc ‖g‖ ^ 2 ≤ (‖W‖ * ‖δ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
      _ = ‖W‖ ^ 2 * ‖δ‖ ^ 2 := by ring
  have h1 : τ * ‖g‖ ^ 2 ≤ τ * (‖W‖ ^ 2 * ‖δ‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hg_sq hτ0
  have h2 : τ * (‖W‖ ^ 2 * ‖δ‖ ^ 2) ≤ 2 * ‖δ‖ ^ 2 := by
    calc
      τ * (‖W‖ ^ 2 * ‖δ‖ ^ 2) = (τ * ‖W‖ ^ 2) * ‖δ‖ ^ 2 := by ring
      _ ≤ 2 * ‖δ‖ ^ 2 := mul_le_mul_of_nonneg_right hτW (sq_nonneg _)
  have h3 : (τ * ‖g‖) ^ 2 ≤ 2 * τ * inner ℝ d g := by
    calc
      (τ * ‖g‖) ^ 2 = τ * (τ * ‖g‖ ^ 2) := by ring
      _ ≤ τ * (2 * ‖δ‖ ^ 2) := mul_le_mul_of_nonneg_left (h1.trans h2) hτ0
      _ = 2 * τ * ‖δ‖ ^ 2 := by ring
      _ ≤ 2 * τ * inner ℝ d g := mul_le_mul_of_nonneg_left hinner (by positivity)
  rw [real_inner_smul_right]
  linarith

/-- Every layer in `gradFlowLayerSet h σ` is 1-Lipschitz whenever `σ` is 1-Lipschitz and
nondecreasing. -/
theorem gradFlowLayerSet_subset_lipschitzWith {h : ℕ} {σ : ℝ → ℝ}
    (hσ_lip : LipschitzWith 1 σ) (hσ_mono : Monotone σ)
    {Φ : EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h)}
    (hΦ : Φ ∈ gradFlowLayerSet h σ) :
    LipschitzWith 1 Φ := by
  obtain ⟨k, W, b, τ, hτ0, hτ2, hW, rfl⟩ := hΦ
  have hWsq : ‖W‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg W]
  exact lipschitzWith_gradFlowStep hσ_lip hσ_mono b hτ0 (by nlinarith)

/-- The identity map on `EuclideanSpace ℝ (Fin h)` belongs to `gradFlowLayerSet h σ`. -/
lemma mem_gradFlowLayerSet_id (h : ℕ) (σ : ℝ → ℝ) :
    (id : EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h)) ∈ gradFlowLayerSet h σ := by
  refine ⟨0, 0, 0, 0, le_rfl, by norm_num, by simp, ?_⟩
  ext x j
  simp

/-- Any symmetric matrix `M : Matrix (Fin h) (Fin h) ℝ` whose eigenvalues lie in `[0, 1]` induces
a linear map belonging to `gradFlowLayerSet h Real.relu`. -/
theorem mem_gradFlowLayerSet_of_isHermitian {h : ℕ} {M : Matrix (Fin h) (Fin h) ℝ}
    (hM : M.IsHermitian) (hspec : ∀ i : Fin h, hM.eigenvalues i ∈ Set.Icc 0 1) :
    (fun x : EuclideanSpace ℝ (Fin h) ↦ toLp 2 (M *ᵥ x.ofLp)) ∈ gradFlowLayerSet h Real.relu := by
  have hIM : (1 - M).IsHermitian := Matrix.IsHermitian.sub Matrix.isHermitian_one hM
  let U : Matrix (Fin h) (Fin h) ℝ := (hIM.eigenvectorUnitary : Matrix (Fin h) (Fin h) ℝ)
  let μ : Fin h → ℝ := fun i ↦ Real.sqrt (hIM.eigenvalues i)
  let Λ : Matrix (Fin h) (Fin h) ℝ := Matrix.diagonal μ
  let V : Matrix (Fin h) (Fin h) ℝ := Λ * Uᵀ
  have heig_IM : ∀ i : Fin h, hIM.eigenvalues i ∈ Set.Icc 0 1 := by
    intro i
    have hmem1 : hIM.eigenvalues i ∈ spectrum ℝ (1 - M) := hIM.eigenvalues_mem_spectrum_real i
    have hmem2 : 1 - hIM.eigenvalues i ∈ spectrum ℝ M := by
      rw [spectrum.mem_iff] at hmem1 ⊢
      intro hunit
      apply hmem1
      have heq : algebraMap ℝ (Matrix (Fin h) (Fin h) ℝ) (hIM.eigenvalues i) - (1 - M) =
          -(algebraMap ℝ (Matrix (Fin h) (Fin h) ℝ) (1 - hIM.eigenvalues i) - M) := by
        simp only [map_sub, map_one]
        abel
      rw [heq]
      exact hunit.neg
    rw [hM.spectrum_real_eq_range_eigenvalues] at hmem2
    obtain ⟨j, hj⟩ := hmem2
    have := hspec j
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hU_orth1 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hIM.eigenvectorUnitary
  have hVTV : Vᵀ * V = 1 - M := by
    have hΛ_diag : Λ * Λ = Matrix.diagonal hIM.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1 with i
      exact Real.mul_self_sqrt (heig_IM i).1
    have hspec_eq : 1 - M = U * Matrix.diagonal hIM.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
        hIM.spectral_theorem
    calc
      Vᵀ * V = (U * Λᵀ) * (Λ * Uᵀ) := by simp [V, Matrix.transpose_mul]
      _ = U * (Λ * Λ) * Uᵀ := by
        rw [Matrix.diagonal_transpose]
        dsimp only [Λ]
        simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hIM.eigenvalues * Uᵀ := by rw [hΛ_diag]
      _ = 1 - M := hspec_eq.symm
  have hU_norm : ‖U‖ ≤ 1 := by
    have h1 : ‖(1 : Matrix (Fin h) (Fin h) ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      have hct : ‖Uᵀ * U‖ = ‖U‖ * ‖U‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose_mul_self U
      rw [← hct, hU_orth1]
      exact h1
    nlinarith [norm_nonneg U]
  have hV_norm : ‖V‖ ≤ 1 := by
    have hΛ_norm : ‖Λ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (heig_IM i).2
    have hUT_norm : ‖Uᵀ‖ ≤ 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose U).le.trans hU_norm
    calc ‖V‖ = ‖Λ * Uᵀ‖ := rfl
      _ ≤ ‖Λ‖ * ‖Uᵀ‖ := Matrix.l2_opNorm_mul Λ Uᵀ
      _ ≤ 1 * 1 := mul_le_mul hΛ_norm hUT_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let c : ℝ := 1 / Real.sqrt 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_sq : c ^ 2 = 1 / 2 := by
    rw [show c ^ 2 = (1 / Real.sqrt 2) ^ 2 from rfl, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let W : Matrix (Fin (h + h)) (Fin h) ℝ :=
    Matrix.of fun r j ↦ Fin.addCases (fun i ↦ c * V i j) (fun i ↦ -c * V i j) r
  have hW_norm : ‖W‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have hVx : ‖toLp 2 (V *ᵥ x.ofLp)‖ ≤ ‖x‖ :=
      (Matrix.l2_opNorm_mulVec V x).trans (mul_le_of_le_one_left (norm_nonneg _) hV_norm)
    have hWx_sq : ‖toLp 2 (W *ᵥ x.ofLp)‖ ^ 2 = ‖toLp 2 (V *ᵥ x.ofLp)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_add]
      have htop : ∀ i : Fin h, (W *ᵥ x.ofLp) (Fin.castAdd h i) = c * (V *ᵥ x.ofLp) i := by
        intro i
        simp only [W, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.addCases_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hbot : ∀ i : Fin h, (W *ᵥ x.ofLp) (Fin.natAdd h i) = -c * (V *ᵥ x.ofLp) i := by
        intro i
        simp only [W, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.addCases_right,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [htop, hbot]
      have hsum1 : ∑ i : Fin h, (c * (V *ᵥ x.ofLp) i) ^ 2 =
          (1 / 2) * ∑ i : Fin h, ((V *ᵥ x.ofLp) i) ^ 2 := by
        simp_rw [mul_pow, hc_sq, ← Finset.mul_sum]
      have hsum2 : ∑ i : Fin h, (-c * (V *ᵥ x.ofLp) i) ^ 2 =
          (1 / 2) * ∑ i : Fin h, ((V *ᵥ x.ofLp) i) ^ 2 := by
        simp_rw [mul_pow, neg_sq, hc_sq, ← Finset.mul_sum]
      linarith
    exact hWx_sq.le.trans (pow_le_pow_left₀ (norm_nonneg _) hVx 2)
  refine ⟨h + h, W, 0, 2, by norm_num, le_rfl, hW_norm, ?_⟩
  ext x j
  simp only [gradFlowStep_apply, PiLp.zero_apply, add_zero]
  rw [Fin.sum_univ_add]
  have hrow1 : ∀ i : Fin h,
      W (Fin.castAdd h i) j * Real.relu (∑ l : Fin h, W (Fin.castAdd h i) l * x.ofLp l) =
        (1 / 2) * (V i j * Real.relu ((V *ᵥ x.ofLp) i)) := by
    intro i
    have hlin : (∑ l : Fin h, W (Fin.castAdd h i) l * x.ofLp l) = c * (V *ᵥ x.ofLp) i := by
      simp only [W, Matrix.of_apply, Fin.addCases_left, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hlin, Real.relu_smul_of_nonneg hc_nonneg]
    simp only [W, Matrix.of_apply, Fin.addCases_left]
    calc
      c * V i j * (c • Real.relu ((V *ᵥ x.ofLp) i)) =
          c ^ 2 * (V i j * Real.relu ((V *ᵥ x.ofLp) i)) := by simp only [smul_eq_mul]; ring
      _ = (1 / 2) * (V i j * Real.relu ((V *ᵥ x.ofLp) i)) := by rw [hc_sq]
  have hrow2 : ∀ i : Fin h,
      W (Fin.natAdd h i) j * Real.relu (∑ l : Fin h, W (Fin.natAdd h i) l * x.ofLp l) =
        -(1 / 2) * (V i j * Real.relu (-((V *ᵥ x.ofLp) i))) := by
    intro i
    have hlin : (∑ l : Fin h, W (Fin.natAdd h i) l * x.ofLp l) = c * (-((V *ᵥ x.ofLp) i)) := by
      simp only [W, Matrix.of_apply, Fin.addCases_right, Matrix.mulVec, dotProduct]
      calc
        ∑ l : Fin h, -c * V i l * x.ofLp l = -c * ∑ l : Fin h, V i l * x.ofLp l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = c * -∑ l : Fin h, V i l * x.ofLp l := by ring
    rw [hlin, Real.relu_smul_of_nonneg hc_nonneg]
    simp only [W, Matrix.of_apply, Fin.addCases_right]
    calc
      -c * V i j * (c • Real.relu (-((V *ᵥ x.ofLp) i))) =
          -(c ^ 2) * (V i j * Real.relu (-((V *ᵥ x.ofLp) i))) := by simp only [smul_eq_mul]; ring
      _ = -(1 / 2) * (V i j * Real.relu (-((V *ᵥ x.ofLp) i))) := by rw [hc_sq]
  simp_rw [hrow1, hrow2]
  have hcombine :
      (∑ i : Fin h, (1 / 2) * (V i j * Real.relu ((V *ᵥ x.ofLp) i))) +
        ∑ i : Fin h, -(1 / 2) * (V i j * Real.relu (-((V *ᵥ x.ofLp) i))) =
      (1 / 2) * ((Vᵀ * V) *ᵥ x.ofLp) j := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin h,
        (1 / 2) * (V i j * Real.relu ((V *ᵥ x.ofLp) i)) +
          -(1 / 2) * (V i j * Real.relu (-((V *ᵥ x.ofLp) i))) =
        (1 / 2) * (V i j * (V *ᵥ x.ofLp) i) := by
      intro i
      have hrelu : Real.relu ((V *ᵥ x.ofLp) i) - Real.relu (-((V *ᵥ x.ofLp) i)) =
          (V *ᵥ x.ofLp) i := Real.relu_sub_relu_neg _
      calc
        (1 / 2) * (V i j * Real.relu ((V *ᵥ x.ofLp) i)) +
            -(1 / 2) * (V i j * Real.relu (-((V *ᵥ x.ofLp) i))) =
            (1 / 2) * (V i j * (Real.relu ((V *ᵥ x.ofLp) i) -
              Real.relu (-((V *ᵥ x.ofLp) i)))) := by ring
        _ = (1 / 2) * (V i j * (V *ᵥ x.ofLp) i) := by rw [hrelu]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcombine, hVTV]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  ring

end GradientFlowLayers

end Papers.arxiv_2505_12003
