module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qing He and Wei Cai,
"Deep Neural Networks with Symplectic Preservation Properties", arXiv:2407.00294 (v1),
https://arxiv.org/abs/2407.00294v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2407_00294.SymplecticShearing
public import Papers.arxiv_2407_00294.SymplecticStretching

/-!
# SymplectoNet (SpNN) Architecture and Explicit Invertibility

This module formalizes the Symplectomorphism Neural Network (`SymplectoNet`, or `SpNN`)
architecture of He and Cai (`arXiv:2407.00294v1`, Sections 3.1 and 3.2):

1. **SymplectoNet layers and arbitrary finite compositions (`SpNNLayer`, `SpNN`)**:
   - The three elementary symplectic building blocks on $\mathbb{R}^{2n}$: $q$-shearing
     $\mathrm{qSh}_F$, $p$-shearing $\mathrm{pSh}_G$, and coordinate stretching $\mathrm{St}_\Phi$,
     and arbitrary finite compositions `SpNN n` evaluated from right to left.
   - Feedforward neural network instantiation (`ANNSpNNLayer`, `ANNSpNN`) backed by
     `NeuralNetwork.ANN` networks with $n$-dimensional input and $1$-dimensional output.
2. **Global symplecticity, volume preservation, and pullback invariance**:
   - Every $C^2$-regular `SpNN` defines a global symplectomorphism (`SpNN.isSymplecticMap_eval`)
     with symplectic Jacobian matrix $J(z) \in \mathrm{Sp}(2n, \mathbb{R})$ and unit determinant
     $\det J(z) = 1$, and every $C^\infty$-regular `SpNN` preserves the standard symplectic
     $2$-form $\varphi^* \omega = \omega$ (`SpNN.mpullback_stdSymplecticForm`).
   - Automatic $C^\infty$ symplecticity for `Real.tanh`-activated `ANNSpNN` networks.
3. **Explicit Invertible Neural Network (INN) structure (`SpNN.inv`)**:
   - Closed-form layerwise inversion $(\mathrm{qSh}_F)^{-1} = \mathrm{qSh}_{-F}$,
     $(\mathrm{pSh}_G)^{-1} = \mathrm{pSh}_{-G}$, $(\mathrm{St}_\Phi)^{-1} = \mathrm{St}_{-\Phi}$,
     and reversed-order network inversion
     $(f_1 \circ f_2 \circ \cdots \circ f_k)^{-1} = f_k^{-1} \circ \cdots \circ f_2^{-1} \circ
     f_1^{-1}$, bundled as `Equiv.Perm`, `Homeomorph`, and `Diffeomorph`.
   - Specialization to the canonical three-block architecture
     $\mathrm{pSh}_G \circ \mathrm{St}_\Phi \circ \mathrm{qSh}_F$ (`threeBlockSpNN`) and its
     explicit inverse $\mathrm{qSh}_{-F} \circ \mathrm{St}_{-\Phi} \circ \mathrm{pSh}_{-G}$.

## Main declarations

- `SpNNLayer`, `SpNNLayer.eval`, `SpNNLayer.inv`, `SpNNLayer.IsContDiff`.
- `SpNN`, `SpNN.empty`, `SpNN.single`, `SpNN.comp`, `SpNN.eval`, `SpNN.inv`,
  `SpNN.inv_eval_eval`, `SpNN.eval_inv_eval`, `SpNN.toEquiv`, `SpNN.toHomeomorph`,
  `SpNN.toDiffeomorph`, `SpNN.IsContDiff`, `SpNN.contDiff_eval`, `SpNN.isSymplecticMap_eval`,
  `SpNN.phaseJacobian_mem_symplecticGroup`, `SpNN.det_phaseJacobian_eq_one`,
  `SpNN.mpullback_stdSymplecticForm`.
- `ANNSpNNLayer`, `ANNSpNN`, `ANNSpNN.toSpNN`, `ANNSpNN.eval`, `ANNSpNN.inv`,
  `ANNSpNN.isContDiff_toSpNN`, `ANNSpNN.isSymplecticMap_eval`, `ANNSpNN.toDiffeomorph`,
  `ANNSpNN.isSymplecticMap_eval_tanh`.
- `threeBlockSpNN`, `threeBlockSpNN_eval`, `threeBlockSpNN_inv`, `threeBlockSpNN_inv_eval`,
  `isSymplecticMap_threeBlockSpNN`, `exists_threeBlockANNSpNN_tanh`.

## Source correspondence

- `main.tex` (`arXiv:2407.00294v1`):
  - Section 3.1 (lines 272–297) and Figure 3
    (`imgs/spnnstruct.tex`): definition of SymplectoNet (`SpNN`,
    `ANNSpNN`) as an arbitrary finite composition of $\mathrm{qSh}_F$, $\mathrm{pSh}_G$, and
    $\mathrm{St}_\Phi$, and the three-block network `threeBlockSpNN`.
  - Section 3.2, Eqs. (25) and (26)
    (lines 301–345): explicit INN inversion `SpNNLayer.inv`, `SpNN.inv`, `SpNN.inv_eval_eval`,
    `SpNN.eval_inv_eval`, and `threeBlockSpNN_inv_eval`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Gradient InnerProductSpace Manifold

namespace Papers.arxiv_2407_00294

/-! ### SymplectoNet Layers and Compositions -/

section Architecture

/-- Elementary building block of a SymplectoNet on phase space $\mathbb{R}^{2n}$:
a $q$-shearing $\mathrm{qSh}_F$, a $p$-shearing $\mathrm{pSh}_G$, or a symplectic coordinate
stretching $\mathrm{St}_\Phi$, parameterized by a scalar potential on $\mathbb{R}^n$. -/
inductive SpNNLayer (n : ℕ) where
  /-- $q$-shearing block $(q, p) \mapsto (q, p + \nabla F(q))$. -/
  | qSh (F : EuclideanSpace ℝ (Fin n) → ℝ) : SpNNLayer n
  /-- $p$-shearing block $(q, p) \mapsto (q + \nabla G(p), p)$. -/
  | pSh (G : EuclideanSpace ℝ (Fin n) → ℝ) : SpNNLayer n
  /-- Symplectic stretching block
  $(q, p) \mapsto (\mathrm{e}^{\nabla \Phi(q \odot p)} \odot q,
  \mathrm{e}^{-\nabla \Phi(q \odot p)} \odot p)$. -/
  | st (Φ : EuclideanSpace ℝ (Fin n) → ℝ) : SpNNLayer n

/-- Phase-space transformation realized by a single `SpNNLayer`. -/
@[expose]
noncomputable def SpNNLayer.eval {n : ℕ} :
    SpNNLayer n →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  | .qSh F => qShear F
  | .pSh G => pShear G
  | .st Φ => symplecticStretch Φ

/-- Evaluation of a $q$-shearing layer. -/
@[simp, grind =]
lemma SpNNLayer.eval_qSh {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    (SpNNLayer.qSh F).eval = qShear F := rfl

/-- Evaluation of a $p$-shearing layer. -/
@[simp, grind =]
lemma SpNNLayer.eval_pSh {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) :
    (SpNNLayer.pSh G).eval = pShear G := rfl

/-- Evaluation of a symplectic stretching layer. -/
@[simp, grind =]
lemma SpNNLayer.eval_st {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (SpNNLayer.st Φ).eval = symplecticStretch Φ := rfl

/-- Explicit inverse layer of an `SpNNLayer`, obtained by negating its scalar potential:
$(\mathrm{qSh}_F)^{-1} = \mathrm{qSh}_{-F}$, $(\mathrm{pSh}_G)^{-1} = \mathrm{pSh}_{-G}$,
$(\mathrm{St}_\Phi)^{-1} = \mathrm{St}_{-\Phi}$. -/
@[expose]
def SpNNLayer.inv {n : ℕ} : SpNNLayer n → SpNNLayer n
  | .qSh F => .qSh (-F)
  | .pSh G => .pSh (-G)
  | .st Φ => .st (-Φ)

/-- Inverse of a $q$-shearing layer. -/
@[simp, grind =]
lemma SpNNLayer.inv_qSh {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    (SpNNLayer.qSh F).inv = SpNNLayer.qSh (-F) := rfl

/-- Inverse of a $p$-shearing layer. -/
@[simp, grind =]
lemma SpNNLayer.inv_pSh {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) :
    (SpNNLayer.pSh G).inv = SpNNLayer.pSh (-G) := rfl

/-- Inverse of a symplectic stretching layer. -/
@[simp, grind =]
lemma SpNNLayer.inv_st {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (SpNNLayer.st Φ).inv = SpNNLayer.st (-Φ) := rfl

/-- Involution property of `SpNNLayer.inv`: `(L.inv).inv = L`. -/
@[simp, grind =]
lemma SpNNLayer.inv_inv {n : ℕ} (L : SpNNLayer n) : L.inv.inv = L := by
  cases L <;> simp

/-- Left inverse law for every elementary `SpNNLayer`. -/
@[simp, grind =]
theorem SpNNLayer.inv_eval_eval {n : ℕ} (L : SpNNLayer n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    L.inv.eval (L.eval z) = z := by
  cases L <;> simp

/-- Right inverse law for every elementary `SpNNLayer`. -/
@[simp, grind =]
theorem SpNNLayer.eval_inv_eval {n : ℕ} (L : SpNNLayer n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    L.eval (L.inv.eval z) = z := by
  cases L <;> simp

/-- A Symplectomorphism Neural Network (`SymplectoNet`, `SpNN`) on $\mathbb{R}^{2n}$, defined as an
arbitrary finite sequence of symplectic building blocks `SpNNLayer n` composed from right to left
(`L₁ :: L₂ :: ... :: Lₖ` denotes $L_1 \circ L_2 \circ \cdots \circ L_k$). -/
@[ext]
structure SpNN (n : ℕ) where
  /-- Ordered list of elementary symplectic blocks from output layer to input layer. -/
  layers : List (SpNNLayer n)

/-- Empty (zero-layer) SymplectoNet realizing the identity transformation. -/
@[expose]
def SpNN.empty (n : ℕ) : SpNN n := ⟨[]⟩

/-- Single-layer SymplectoNet formed from one elementary block. -/
@[expose]
def SpNN.single {n : ℕ} (L : SpNNLayer n) : SpNN n := ⟨[L]⟩

/-- Sequential composition `net₁.comp net₂` corresponding to $f_1 \circ f_2$. -/
@[expose]
def SpNN.comp {n : ℕ} (net₁ net₂ : SpNN n) : SpNN n :=
  ⟨net₁.layers ++ net₂.layers⟩

/-- Phase-space map realized by a SymplectoNet via right-to-left layer composition
$L_1 \circ L_2 \circ \cdots \circ L_k$. -/
@[expose]
noncomputable def SpNN.eval {n : ℕ} (net : SpNN n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  net.layers.foldr (fun L acc ↦ L.eval acc) z

/-- Definitional equation for `SpNN.eval`. -/
lemma SpNN.eval_def {n : ℕ} (net : SpNN n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    net.eval z = net.layers.foldr (fun L acc ↦ L.eval acc) z := rfl

/-- Evaluation of the empty SymplectoNet is the identity map. -/
@[simp, grind =]
lemma SpNN.eval_empty {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (SpNN.empty n).eval z = z := rfl

/-- Evaluation of a network with empty layer list is the identity map. -/
@[simp, grind =]
lemma SpNN.eval_nil {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (SpNN.mk []).eval z = z := rfl

/-- Evaluation of a single-layer SymplectoNet coincides with `SpNNLayer.eval`. -/
@[simp, grind =]
lemma SpNN.eval_single {n : ℕ} (L : SpNNLayer n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (SpNN.single L).eval z = L.eval z := rfl

/-- Evaluation of a prepended layer `L :: Ls` applies `L` after `⟨Ls⟩`. -/
@[simp, grind =]
lemma SpNN.eval_cons {n : ℕ} (L : SpNNLayer n) (Ls : List (SpNNLayer n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (SpNN.mk (L :: Ls)).eval z = L.eval ((SpNN.mk Ls).eval z) := rfl

/-- Composition compatibility of `SpNN.eval`:
`(net₁.comp net₂).eval z = net₁.eval (net₂.eval z)`. -/
@[simp, grind =]
theorem SpNN.eval_comp {n : ℕ} (net₁ net₂ : SpNN n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (net₁.comp net₂).eval z = net₁.eval (net₂.eval z) := by
  rcases net₁ with ⟨Ls₁⟩
  rcases net₂ with ⟨Ls₂⟩
  induction Ls₁ with
  | nil => rfl
  | cons L Ls ih =>
    simp only [SpNN.comp, List.cons_append, SpNN.eval_cons] at ih ⊢
    exact congrArg L.eval ih

end Architecture

/-! ### Explicit Invertibility (INN Structure) -/

section Invertibility

/-- Closed-form inverse SymplectoNet of `net`: if `net` is $f_1 \circ f_2 \circ \cdots \circ f_k$,
then `net.inv` is $f_k^{-1} \circ \cdots \circ f_2^{-1} \circ f_1^{-1}$, obtained by reversing the
layer list and negating each block's potential. -/
@[expose]
def SpNN.inv {n : ℕ} (net : SpNN n) : SpNN n :=
  ⟨net.layers.reverse.map SpNNLayer.inv⟩

/-- Definitional equation for `SpNN.inv`. -/
lemma SpNN.inv_def {n : ℕ} (net : SpNN n) :
    net.inv = ⟨net.layers.reverse.map SpNNLayer.inv⟩ := rfl

/-- Inverse of the empty SymplectoNet is empty. -/
@[simp, grind =]
lemma SpNN.inv_empty (n : ℕ) : (SpNN.empty n).inv = SpNN.empty n := rfl

/-- Inverse of a single-layer SymplectoNet is the single inverse layer. -/
@[simp, grind =]
lemma SpNN.inv_single {n : ℕ} (L : SpNNLayer n) :
    (SpNN.single L).inv = SpNN.single L.inv := rfl

/-- Anti-homomorphism law for SymplectoNet inversion:
`(net₁.comp net₂).inv = net₂.inv.comp net₁.inv`. -/
@[simp, grind =]
theorem SpNN.inv_comp {n : ℕ} (net₁ net₂ : SpNN n) :
    (net₁.comp net₂).inv = net₂.inv.comp net₁.inv := by
  simp [SpNN.inv, SpNN.comp, List.reverse_append]

/-- Involution law for SymplectoNet inversion: `net.inv.inv = net`. -/
@[simp, grind =]
theorem SpNN.inv_inv {n : ℕ} (net : SpNN n) : net.inv.inv = net := by
  rcases net with ⟨Ls⟩
  ext1
  simp [SpNN.inv, List.map_reverse, Function.comp_def]

/-- **Left inverse theorem for SymplectoNet**: for every finite composition of symplectic shearing
and stretching layers, `net.inv.eval (net.eval z) = z`. -/
@[simp, grind =]
theorem SpNN.inv_eval_eval {n : ℕ} (net : SpNN n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    net.inv.eval (net.eval z) = z := by
  rcases net with ⟨Ls⟩
  induction Ls generalizing z with
  | nil => rfl
  | cons L Ls ih =>
    have hcons : SpNN.mk (L :: Ls) = (SpNN.single L).comp (SpNN.mk Ls) := rfl
    rw [hcons, SpNN.eval_comp, SpNN.inv_comp, SpNN.eval_comp, SpNN.inv_single,
      SpNN.eval_single, SpNN.eval_single, SpNNLayer.inv_eval_eval, ih]

/-- **Right inverse theorem for SymplectoNet**: for every finite composition of symplectic shearing
and stretching layers, `net.eval (net.inv.eval z) = z`. -/
@[simp, grind =]
theorem SpNN.eval_inv_eval {n : ℕ} (net : SpNN n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    net.eval (net.inv.eval z) = z := by
  simpa using net.inv.inv_eval_eval z

/-- Injectivity of every SymplectoNet phase-space transformation. -/
theorem SpNN.injective_eval {n : ℕ} (net : SpNN n) : Function.Injective net.eval := by
  intro z₁ z₂ h
  have h' := congrArg net.inv.eval h
  simpa using h'

/-- Surjectivity of every SymplectoNet phase-space transformation. -/
theorem SpNN.surjective_eval {n : ℕ} (net : SpNN n) : Function.Surjective net.eval :=
  fun z ↦ ⟨net.inv.eval z, net.eval_inv_eval z⟩

/-- Algebraic permutation equivalence on phase space induced by a SymplectoNet and its
closed-form inverse `net.inv`. -/
@[expose]
noncomputable def SpNN.toEquiv {n : ℕ} (net : SpNN n) :
    Equiv.Perm (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun := net.eval
  invFun := net.inv.eval
  left_inv := net.inv_eval_eval
  right_inv := net.eval_inv_eval

/-- Forward evaluation of `SpNN.toEquiv`. -/
@[simp, grind =]
lemma SpNN.toEquiv_apply {n : ℕ} (net : SpNN n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    net.toEquiv z = net.eval z := rfl

/-- Inverse evaluation of `SpNN.toEquiv`. -/
@[simp, grind =]
lemma SpNN.toEquiv_symm_apply {n : ℕ} (net : SpNN n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    net.toEquiv.symm z = net.inv.eval z := rfl

end Invertibility

/-! ### Regularity, Global Symplecticity, and Pullback Invariance -/

section Symplecticity

/-- $C^k$ regularity of the scalar potential in an `SpNNLayer`. -/
@[expose]
def SpNNLayer.IsContDiff {n : ℕ} (k : WithTop ℕ∞) : SpNNLayer n → Prop
  | .qSh F => ContDiff ℝ k F
  | .pSh G => ContDiff ℝ k G
  | .st Φ => ContDiff ℝ k Φ

/-- Negation preserves layer potential regularity. -/
lemma SpNNLayer.IsContDiff.inv {n : ℕ} {k : WithTop ℕ∞} {L : SpNNLayer n}
    (hL : L.IsContDiff k) : L.inv.IsContDiff k := by
  cases L <;> exact hL.neg

/-- Monotonicity of layer potential regularity in the smoothness order `k`. -/
lemma SpNNLayer.isContDiff_of_le {n : ℕ} {m k : WithTop ℕ∞} {L : SpNNLayer n}
    (hL : L.IsContDiff k) (hmk : m ≤ k) : L.IsContDiff m := by
  cases L with
  | qSh _ => exact hL.of_le hmk
  | pSh _ => exact hL.of_le hmk
  | st _ => exact hL.of_le hmk

/-- $C^k$ regularity transfer for a single `SpNNLayer`. -/
theorem SpNNLayer.contDiff_eval {n : ℕ} {m k : WithTop ℕ∞} {L : SpNNLayer n}
    (hL : L.IsContDiff k) (hmk : m + 1 ≤ k) :
    ContDiff ℝ m L.eval := by
  cases L with
  | qSh F => exact contDiff_qShear hL hmk
  | pSh G => exact contDiff_pShear hL hmk
  | st Φ => exact contDiff_symplecticStretch hL hmk

/-- Global symplecticity of a single $C^2$ `SpNNLayer`. -/
theorem SpNNLayer.isSymplecticMap_eval {n : ℕ} {L : SpNNLayer n}
    (hL : L.IsContDiff 2) : IsSymplecticMap L.eval := by
  cases L with
  | qSh F => exact isSymplecticMap_qShear hL
  | pSh G => exact isSymplecticMap_pShear hL
  | st Φ => exact isSymplecticMap_symplecticStretch hL

/-- Layerwise $C^k$ regularity of all scalar potentials in a SymplectoNet. -/
@[expose]
def SpNN.IsContDiff {n : ℕ} (k : WithTop ℕ∞) (net : SpNN n) : Prop :=
  ∀ L ∈ net.layers, L.IsContDiff k

/-- Layerwise $C^k$ regularity passes to the inverse SymplectoNet `net.inv`. -/
theorem SpNN.IsContDiff.inv {n : ℕ} {k : WithTop ℕ∞} {net : SpNN n}
    (h : net.IsContDiff k) : net.inv.IsContDiff k := by
  intro L hL
  rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
  exact (h L₀ (List.mem_reverse.mp hL₀)).inv

/-- $C^k$ regularity transfer for `SpNN.eval`: if every block potential is $C^k$ with
$m + 1 \le k$, then `net.eval` is $C^m$. -/
theorem SpNN.contDiff_eval {n : ℕ} {m k : WithTop ℕ∞} {net : SpNN n}
    (h : net.IsContDiff k) (hmk : m + 1 ≤ k) :
    ContDiff ℝ m net.eval := by
  rcases net with ⟨Ls⟩
  induction Ls with
  | nil => exact contDiff_id
  | cons L Ls ih =>
    have hL : L.IsContDiff k := h L (List.mem_cons_self ..)
    have hLs : (SpNN.mk Ls).IsContDiff k := fun L' hL' ↦ h L' (List.mem_cons_of_mem _ hL')
    exact (SpNNLayer.contDiff_eval hL hmk).comp (ih hLs)

/-- Continuity of `net.eval` when every block potential is $C^1$. -/
theorem SpNN.continuous_eval {n : ℕ} {net : SpNN n} (h : net.IsContDiff 1) :
    Continuous net.eval :=
  (net.contDiff_eval h (m := 0) (by norm_num)).continuous

/-- Homeomorphism packaging of a $C^1$-regular SymplectoNet. -/
@[expose]
noncomputable def SpNN.toHomeomorph {n : ℕ} (net : SpNN n) (h : net.IsContDiff 1) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := net.toEquiv
  continuous_toFun := net.continuous_eval h
  continuous_invFun := net.inv.continuous_eval h.inv

/-- Forward evaluation of `SpNN.toHomeomorph`. -/
@[simp, grind =]
lemma SpNN.toHomeomorph_apply {n : ℕ} (net : SpNN n) (h : net.IsContDiff 1)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    net.toHomeomorph h z = net.eval z := rfl

/-- Inverse evaluation of `SpNN.toHomeomorph`. -/
@[simp, grind =]
lemma SpNN.toHomeomorph_symm_apply {n : ℕ} (net : SpNN n) (h : net.IsContDiff 1)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (net.toHomeomorph h).symm z = net.inv.eval z := rfl

/-- Smooth diffeomorphism packaging of a $C^\infty$-regular SymplectoNet. -/
@[expose]
noncomputable def SpNN.toDiffeomorph {n : ℕ} (net : SpNN n) (h : net.IsContDiff ∞) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₘ⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := net.toEquiv
  contMDiff_toFun := (net.contDiff_eval h le_rfl).contMDiff
  contMDiff_invFun := (net.inv.contDiff_eval h.inv le_rfl).contMDiff

/-- Forward evaluation of `SpNN.toDiffeomorph`. -/
@[simp, grind =]
lemma SpNN.toDiffeomorph_apply {n : ℕ} (net : SpNN n) (h : net.IsContDiff ∞)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    net.toDiffeomorph h z = net.eval z := rfl

/-- Inverse evaluation of `SpNN.toDiffeomorph`. -/
@[simp, grind =]
lemma SpNN.toDiffeomorph_symm_apply {n : ℕ} (net : SpNN n) (h : net.IsContDiff ∞)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (net.toDiffeomorph h).symm z = net.inv.eval z := rfl

/-- **Main Symplecticity Theorem for SymplectoNet**: every finite composition of $C^2$
$q$-shearing, $p$-shearing, and symplectic stretching blocks defines a global symplectomorphism
on $\mathbb{R}^{2n}$. -/
theorem SpNN.isSymplecticMap_eval {n : ℕ} {net : SpNN n} (h : net.IsContDiff 2) :
    IsSymplecticMap net.eval := by
  rcases net with ⟨Ls⟩
  induction Ls with
  | nil => exact isSymplecticMap_id
  | cons L Ls ih =>
    have hL : L.IsContDiff 2 := h L (List.mem_cons_self ..)
    have hLs : (SpNN.mk Ls).IsContDiff 2 := fun L' hL' ↦ h L' (List.mem_cons_of_mem _ hL')
    exact (SpNNLayer.isSymplecticMap_eval hL).comp (ih hLs)

/-- Every $C^2$ SymplectoNet has phase-space Jacobian in the symplectic group
$\mathrm{Sp}(2n, \mathbb{R})$ at every point. -/
theorem SpNN.phaseJacobian_mem_symplecticGroup {n : ℕ} {net : SpNN n} (h : net.IsContDiff 2)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseJacobian net.eval z ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  (isSymplecticAt_iff_mem_symplecticGroup (net.isSymplecticMap_eval h z).differentiableAt).mp
    (net.isSymplecticMap_eval h z)

/-- Every $C^2$ SymplectoNet is volume-preserving ($\det J(z) = 1$ everywhere). -/
theorem SpNN.det_phaseJacobian_eq_one {n : ℕ} {net : SpNN n} (h : net.IsContDiff 2)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (phaseJacobian net.eval z).det = 1 :=
  (net.isSymplecticMap_eval h z).det_phaseJacobian_eq_one

/-- Every $C^\infty$ SymplectoNet pulls back the standard symplectic $2$-form $\omega$ to itself
($\varphi^* \omega = \omega$). -/
theorem SpNN.mpullback_stdSymplecticForm {n : ℕ} {net : SpNN n} (h : net.IsContDiff ∞) :
    TauCeti.SmoothForm.mpullback net.eval (net.contDiff_eval h le_rfl).contMDiff
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth :=
  (mpullback_stdSymplecticForm_eq_iff_isSymplecticMap
    (net.contDiff_eval h le_rfl).contMDiff).mpr
    (net.isSymplecticMap_eval fun L hL ↦ SpNNLayer.isContDiff_of_le (h L hL) (by simp))

end Symplecticity

/-! ### Neural-Network-Backed SymplectoNet (`ANNSpNN`) -/

section NeuralNetworkInstantiation

/-- A SymplectoNet building block whose scalar potential is parameterized by a feedforward
artificial neural network `net : NeuralNetwork.ANN` with $n$-dimensional input and
$1$-dimensional output. -/
inductive ANNSpNNLayer (n : ℕ) where
  /-- Neural $q$-shearing block $\mathrm{qSh}_F$. -/
  | qSh (net : NeuralNetwork.ANN) (h_in : net.inDim = n) (h_out : net.outDim = 1) :
      ANNSpNNLayer n
  /-- Neural $p$-shearing block $\mathrm{pSh}_G$. -/
  | pSh (net : NeuralNetwork.ANN) (h_in : net.inDim = n) (h_out : net.outDim = 1) :
      ANNSpNNLayer n
  /-- Neural symplectic stretching block $\mathrm{St}_\Phi$. -/
  | st (net : NeuralNetwork.ANN) (h_in : net.inDim = n) (h_out : net.outDim = 1) :
      ANNSpNNLayer n

/-- Underlying feedforward neural network of an `ANNSpNNLayer`. -/
@[expose]
def ANNSpNNLayer.ann {n : ℕ} : ANNSpNNLayer n → NeuralNetwork.ANN
  | .qSh net _ _ => net
  | .pSh net _ _ => net
  | .st net _ _ => net

/-- Realize an `ANNSpNNLayer` as an `SpNNLayer` using scalar activation function `a : ℝ → ℝ`. -/
@[expose]
noncomputable def ANNSpNNLayer.toLayer {n : ℕ} (a : ℝ → ℝ) : ANNSpNNLayer n → SpNNLayer n
  | .qSh net h_in h_out => .qSh (net.realizeEuclidScalar a h_in h_out)
  | .pSh net h_in h_out => .pSh (net.realizeEuclidScalar a h_in h_out)
  | .st net h_in h_out => .st (net.realizeEuclidScalar a h_in h_out)

/-- Smoothness transfer from the activation function `a` to the realized layer potential. -/
theorem ANNSpNNLayer.isContDiff_toLayer {n : ℕ} {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (L : ANNSpNNLayer n) :
    (L.toLayer a).IsContDiff k := by
  cases L with
  | qSh net h_in h_out => exact net.contDiff_realizeEuclidScalar ha h_in h_out
  | pSh net h_in h_out => exact net.contDiff_realizeEuclidScalar ha h_in h_out
  | st net h_in h_out => exact net.contDiff_realizeEuclidScalar ha h_in h_out

/-- Feedforward neural network instantiation of SymplectoNet (`ANNSpNN n`), composed of finitely
many neural $q$-shearing, $p$-shearing, and symplectic stretching blocks. -/
@[ext]
structure ANNSpNN (n : ℕ) where
  /-- Ordered list of neural symplectic blocks from output layer to input layer. -/
  layers : List (ANNSpNNLayer n)

/-- Positivity of all layer dimensions across every subnetwork in an `ANNSpNN`. -/
@[expose]
def ANNSpNN.HasPosDims {n : ℕ} (net : ANNSpNN n) : Prop :=
  ∀ L ∈ net.layers, L.ann.HasPosDims

/-- Realize an `ANNSpNN` as an `SpNN` using scalar activation function `a : ℝ → ℝ`. -/
@[expose]
noncomputable def ANNSpNN.toSpNN {n : ℕ} (net : ANNSpNN n) (a : ℝ → ℝ) : SpNN n :=
  ⟨net.layers.map (ANNSpNNLayer.toLayer a)⟩

/-- Phase-space transformation realized by an `ANNSpNN` with scalar activation `a`. -/
@[expose]
noncomputable def ANNSpNN.eval {n : ℕ} (net : ANNSpNN n) (a : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (net.toSpNN a).eval z

/-- Explicit inverse `SpNN` of an `ANNSpNN` realized with scalar activation `a`. -/
@[expose]
noncomputable def ANNSpNN.inv {n : ℕ} (net : ANNSpNN n) (a : ℝ → ℝ) : SpNN n :=
  (net.toSpNN a).inv

/-- Left inverse identity for `ANNSpNN`. -/
@[simp, grind =]
theorem ANNSpNN.inv_eval_eval {n : ℕ} (net : ANNSpNN n) (a : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (net.inv a).eval (net.eval a z) = z :=
  (net.toSpNN a).inv_eval_eval z

/-- Right inverse identity for `ANNSpNN`. -/
@[simp, grind =]
theorem ANNSpNN.eval_inv_eval {n : ℕ} (net : ANNSpNN n) (a : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    net.eval a ((net.inv a).eval z) = z :=
  (net.toSpNN a).eval_inv_eval z

/-- Smoothness transfer from a $C^k$ activation `a` to `(net.toSpNN a)`. -/
theorem ANNSpNN.isContDiff_toSpNN {n : ℕ} {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (net : ANNSpNN n) :
    (net.toSpNN a).IsContDiff k := by
  intro L hL
  rcases List.mem_map.mp hL with ⟨L₀, _, rfl⟩
  exact L₀.isContDiff_toLayer ha

/-- Every `ANNSpNN` with a $C^2$ activation function defines a global symplectomorphism. -/
theorem ANNSpNN.isSymplecticMap_eval {n : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (net : ANNSpNN n) : IsSymplecticMap (net.eval a) :=
  (net.toSpNN a).isSymplecticMap_eval (net.isContDiff_toSpNN ha)

/-- Every `Real.tanh`-activated `ANNSpNN` is $C^\infty$ smooth. -/
theorem ANNSpNN.isContDiff_toSpNN_tanh {n : ℕ} (net : ANNSpNN n) :
    (net.toSpNN Real.tanh).IsContDiff ∞ :=
  net.isContDiff_toSpNN (NeuralNetwork.contDiff_tanh.of_le le_top)

/-- Every `Real.tanh`-activated `ANNSpNN` defines a global symplectomorphism on
$\mathbb{R}^{2n}$. -/
theorem ANNSpNN.isSymplecticMap_eval_tanh {n : ℕ} (net : ANNSpNN n) :
    IsSymplecticMap (net.eval Real.tanh) :=
  (net.toSpNN Real.tanh).isSymplecticMap_eval
    (fun L hL ↦ SpNNLayer.isContDiff_of_le (net.isContDiff_toSpNN_tanh L hL) (by simp))

/-- Smooth diffeomorphism on phase space induced by a `Real.tanh`-activated `ANNSpNN`. -/
@[expose]
noncomputable def ANNSpNN.toDiffeomorphTanh {n : ℕ} (net : ANNSpNN n) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₘ⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (net.toSpNN Real.tanh).toDiffeomorph net.isContDiff_toSpNN_tanh

end NeuralNetworkInstantiation

/-! ### Canonical Three-Block SymplectoNet (`pSh_G ∘ St_Φ ∘ qSh_F`) -/

section ThreeBlock

/-- Canonical three-block SymplectoNet $\mathrm{pSh}_G \circ \mathrm{St}_\Phi \circ \mathrm{qSh}_F$
combining one $q$-shearing layer, one symplectic stretching layer, and one $p$-shearing layer. -/
@[expose]
def threeBlockSpNN {n : ℕ}
    (G Φ F : EuclideanSpace ℝ (Fin n) → ℝ) : SpNN n :=
  ⟨[.pSh G, .st Φ, .qSh F]⟩

/-- Evaluation of `threeBlockSpNN G Φ F` equals
`pShear G ∘ symplecticStretch Φ ∘ qShear F`. -/
@[simp, grind =]
theorem threeBlockSpNN_eval {n : ℕ}
    (G Φ F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (threeBlockSpNN G Φ F).eval z =
      pShear G (symplecticStretch Φ (qShear F z)) := rfl

/-- Explicit inverse network of `threeBlockSpNN G Φ F` is
`⟨[.qSh (-F), .st (-Φ), .pSh (-G)]⟩`. -/
@[simp, grind =]
theorem threeBlockSpNN_inv {n : ℕ}
    (G Φ F : EuclideanSpace ℝ (Fin n) → ℝ) :
    (threeBlockSpNN G Φ F).inv = ⟨[.qSh (-F), .st (-Φ), .pSh (-G)]⟩ := rfl

/-- Closed-form inverse evaluation of the three-block SymplectoNet:
$(\mathrm{pSh}_G \circ \mathrm{St}_\Phi \circ \mathrm{qSh}_F)^{-1}(z) =
(\mathrm{qSh}_{-F} \circ \mathrm{St}_{-\Phi} \circ \mathrm{pSh}_{-G})(z)$. -/
theorem threeBlockSpNN_inv_eval {n : ℕ}
    (G Φ F : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (threeBlockSpNN G Φ F).inv.eval z =
      qShear (-F) (symplecticStretch (-Φ) (pShear (-G) z)) := rfl

/-- Global symplecticity of the three-block SymplectoNet when $F$, $G$, and $\Phi$ are $C^2$. -/
theorem isSymplecticMap_threeBlockSpNN {n : ℕ}
    {G Φ F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiff ℝ 2 G) (hΦ : ContDiff ℝ 2 Φ) (hF : ContDiff ℝ 2 F) :
    IsSymplecticMap (threeBlockSpNN G Φ F).eval := by
  refine SpNN.isSymplecticMap_eval fun L hL ↦ ?_
  simp only [threeBlockSpNN, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · exact hG
  · exact hΦ
  · exact hF

/-- Non-vacuity witness: for every positive phase-space half-dimension `0 < n`, there exists a
`HasPosDims` three-block `ANNSpNN n` (with hidden width `m > 0`) whose `Real.tanh` realization
is a $C^\infty$ globally invertible symplectomorphism with non-identity action. -/
theorem exists_threeBlockANNSpNN_tanh {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ net : ANNSpNN n,
      ∃ (G Φ F : NeuralNetwork.ANN)
        (hG_in : G.inDim = n) (hG_out : G.outDim = 1)
        (hΦ_in : Φ.inDim = n) (hΦ_out : Φ.outDim = 1)
        (hF_in : F.inDim = n) (hF_out : F.outDim = 1),
        net.layers = [.pSh G hG_in hG_out, .st Φ hΦ_in hΦ_out, .qSh F hF_in hF_out] ∧
        G.dims = [n, m, 1] ∧ Φ.dims = [n, m, 1] ∧ F.dims = [n, m, 1] ∧
        net.HasPosDims ∧
        IsSymplecticMap (net.eval Real.tanh) ∧
        ∃ z, net.eval Real.tanh z ≠ z := by
  let i₀ : Fin n := ⟨0, hn⟩
  let j₀ : Fin m := ⟨0, hm⟩
  let W₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r c ↦ if r = j₀ ∧ c = i₀ then 1 else 0
  let W₂ : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ c ↦ if c = j₀ then 1 else 0
  let annF : NeuralNetwork.ANN :=
    ⟨n, 1, NeuralNetwork.ANNChain.cons ⟨W₁, 0⟩ (NeuralNetwork.ANNChain.single ⟨W₂, 0⟩)⟩
  let annZero : NeuralNetwork.ANN :=
    ⟨n, 1, NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer n m)
      (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer m 1))⟩
  have hposF : annF.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn, hm, Nat.zero_lt_one⟩
  have hposZ : annZero.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn, hm, Nat.zero_lt_one⟩
  let net : ANNSpNN n :=
    ⟨[.pSh annZero rfl rfl, .st annZero rfl rfl, .qSh annF rfl rfl]⟩
  refine ⟨net, annZero, annZero, annF, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, ?_, net.isSymplecticMap_eval_tanh, ?_⟩
  · intro L hL
    simp only [net, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact hposZ
    · exact hposZ
    · exact hposF
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    refine ⟨(e₀, 0), fun heq ↦ ?_⟩
    have hsnd := congrArg (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      w.2.ofLp i₀) heq
    have hzeroF : annZero.realizeEuclidScalar Real.tanh rfl rfl = 0 := by
      ext q
      rw [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_rfl]
      simp [annZero, NeuralNetwork.AffineLayer.eval_apply]
    simp only [ANNSpNN.eval, ANNSpNN.toSpNN, net, List.map_cons, List.map_nil,
      ANNSpNNLayer.toLayer, SpNN.eval_cons, SpNN.eval_nil, SpNNLayer.eval_pSh,
      SpNNLayer.eval_st, SpNNLayer.eval_qSh, hzeroF, pShear_zero, symplecticStretch_zero,
      qShear_snd, PiLp.zero_apply, zero_add] at hsnd
    have hdiffF : DifferentiableAt ℝ (annF.realizeEuclidScalar Real.tanh rfl rfl) e₀ :=
      (annF.contDiff_realizeEuclidScalar
        (NeuralNetwork.contDiff_tanh.of_le le_top) rfl rfl).differentiable
        (n := ∞) (by simp) e₀
    have hgrad : (∇ (annF.realizeEuclidScalar Real.tanh rfl rfl) e₀).ofLp i₀ =
        fderiv ℝ (annF.realizeEuclidScalar Real.tanh rfl rfl) e₀ e₀ := by
      have hf := hdiffF.hasGradientAt.hasFDerivAt.fderiv
      have hi := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L e₀) hf
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
        EuclideanSpace.inner_single_left] at hi
      simpa [e₀] using hi.symm
    rw [hgrad] at hsnd
    have h1d : HasDerivAt (fun t : ℝ ↦ annF.realizeEuclidScalar Real.tanh rfl rfl (t • e₀))
        (fderiv ℝ (annF.realizeEuclidScalar Real.tanh rfl rfl) e₀ e₀) 1 := by
      have hdiffF1 : DifferentiableAt ℝ (annF.realizeEuclidScalar Real.tanh rfl rfl)
          ((1 : ℝ) • e₀) := by simpa using hdiffF
      have hray : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const e₀
      simpa [Function.comp_def] using
        (HasFDerivAt.comp (1 : ℝ) hdiffF1.hasFDerivAt hray.hasFDerivAt).hasDerivAt
    have hformula : (fun t : ℝ ↦ annF.realizeEuclidScalar Real.tanh rfl rfl (t • e₀)) =
        Real.tanh := by
      ext t
      rw [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_rfl]
      simp only [annF, NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
        NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
        Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
      have hsum1 : W₁.mulVec (t • e₀.ofLp) j₀ = t := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i₀]
        · simp [W₁, e₀, Pi.smul_apply, smul_eq_mul]
        · intro c _ hc
          simp [W₁, hc]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      rw [Finset.sum_eq_single j₀]
      · simp [W₂, NeuralNetwork.multidimAct_apply, hsum1]
      · intro c _ hc
        simp [W₂, hc]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    rw [hformula] at h1d
    have hasDeriv_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
      have hfun : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [hfun]
      refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
        (Real.cosh_pos x).ne').congr_deriv ?_
      have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
      have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
      field_simp [hch]
    have hval := h1d.unique (hasDeriv_tanh 1)
    rw [hsnd] at hval
    have hb1 : Real.tanh 1 ^ 2 < 1 := by
      have hlt : |Real.tanh 1| < 1 := by
        rw [abs_lt]
        exact ⟨Real.neg_one_lt_tanh 1, Real.tanh_lt_one 1⟩
      nlinarith [sq_abs (Real.tanh 1), abs_nonneg (Real.tanh 1)]
    linarith

end ThreeBlock

end Papers.arxiv_2407_00294
end
