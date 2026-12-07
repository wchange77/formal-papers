module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Derbeko, Shlomi Dolev, "PolyDNN:
   Polynomial Representation of NN for Communication-less SMPC Inference", arXiv:2104.00863,
   https://arxiv.org/abs/2104.00863. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2104_00863.SingleNode
public import TauCeti.Geometry.Neuromanifold.Convolution.Chain
public import TauCeti.Geometry.Neuromanifold.MLP.Polynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Multi-Layer Polynomial Representation, Nesting & Architecture Hiding

This module formalizes Section 4 (`\label{sec:multiple layers approximation}`, `main.tex:183-297`)
and the connection-count bound from Section 7 (`main.tex:362-363`) of Philip Derbeko and
Shlomi Dolev, *"PolyDNN: Polynomial Representation of NN for Communication-less SMPC Inference"*
(`arXiv:2104.00863`).

## Main definitions

* `Papers.arxiv_2104_00863.PolyNet`: a multi-layer feedforward network of depth `L` with
  per-unit univariate activation polynomials `act l j` (`main.tex:218-231`), supporting both
  nested layer-by-layer evaluation (`PolyNet.eval`) and expanded single-polynomial construction
  (`PolyNet.polyRealize`, Equation (5) `eq:general nested poly`).
* `Papers.arxiv_2104_00863.PolyNet.ofMLPSpec`: embedding of `TauCeti.Neuromanifold.MLPSpec`
  with polynomial hidden activations into `PolyNet`.
* `Papers.arxiv_2104_00863.ContNet`: a multi-layer real neural network with continuous
  per-unit activations.
* `Papers.arxiv_2104_00863.exampleTwoHiddenNet`: the explicit 2-hidden-layer example network
  of Figure 4 and Equation (6) (`eq:network polynomial`, `main.tex:203-246`).
* `Papers.arxiv_2104_00863.nestedEvalCount`, `Papers.arxiv_2104_00863.expandedTreeEvalCount`,
  and `Papers.arxiv_2104_00863.connectionCount`: neuron-evaluation counts for nested versus
  naive expanded evaluation (Section 4.1, `main.tex:246, 259-270`) and dense edge count
  (`main.tex:362-363`).
* `Papers.arxiv_2104_00863.PolyNet.maskWeights`: embedding a non-dense / sparse connectivity
  mask into a dense network via zeroed pseudo-connections (`main.tex:248-257`).
* `Papers.arxiv_2104_00863.PolyNet.insertPseudoUnits`: architecture hiding by inserting
  pseudo-units at arbitrary positions with zeroed outgoing edge weights (Section 4.2,
  `main.tex:272-296`, Figure 5).

## Main results

* `Papers.arxiv_2104_00863.PolyNet.eval_polyRealize`: nested layer-by-layer inference equals
  evaluating the expanded single multivariate polynomial `polyRealize` (`main.tex:22, 187, 230`).
* `Papers.arxiv_2104_00863.PolyNet.totalDegree_polyRealize_le_pow` and
  `Papers.arxiv_2104_00863.PolyNet.totalDegree_polyRealize_sharp`: the expanded polynomial has
  total degree at most `d ^ L`, and this bound is sharp (`main.tex:233, 266-270`).
* `Papers.arxiv_2104_00863.exampleTwoHiddenNet_eval_eq_expanded` and
  `Papers.arxiv_2104_00863.exampleTwoHiddenNet_hidden2_totalDegree_le`: Equation (6) expansion
  and `d ^ 2` hidden-layer degree bound (`main.tex:233-244`).
* `Papers.arxiv_2104_00863.exists_polyNet_approx_contNet`: uniform approximation of any
  multi-layer continuous real DNN on any compact box `[-R, R]^n` by a single multivariate
  polynomial (`main.tex:185-187, 347`).
* `Papers.arxiv_2104_00863.nestedEvalCount_lt_expandedTreeEvalCount` and
  `Papers.arxiv_2104_00863.connectionCount_le_quadratic`: nesting eliminates redundant
  evaluations (5 vs 7 on Figure 4, with factor 2 on layer 1) and dense connections are quadratic
  in layer width (`main.tex:246, 268-270, 362-363`).
* `Papers.arxiv_2104_00863.PolyNet.polyRealize_insertPseudoUnits`,
  `Papers.arxiv_2104_00863.PolyNet.eval_insertPseudoUnits`, and
  `Papers.arxiv_2104_00863.zero_input_weights_insufficient`: zeroing outgoing weights of
  pseudo-units preserves exact inference for arbitrary activations, whereas zeroing incoming
  weights fails in general (`main.tex:277-283`).
-/

public section

namespace Papers.arxiv_2104_00863

open MvPolynomial

/-! ### Multi-Layer Polynomial Networks (`main.tex:214-244`) -/

section PolyNetDefs

/-- A multi-layer dense feedforward network of depth `L` over a commutative ring `R` with layer
widths `width : Fin (L + 1) → ℕ` and per-unit activation polynomials `act l j`
(`main.tex:215-231`). -/
@[ext]
structure PolyNet (R : Type*) [CommRing R] {L : ℕ} (width : Fin (L + 1) → ℕ) where
  /-- Weight matrices `W_l` from layer `l` to layer `l + 1`. -/
  weight : (l : Fin L) → Matrix (Fin (width l.succ)) (Fin (width l.castSucc)) R
  /-- Neuron bias vectors `b_l` subtracted from the weighted sum (`main.tex:112, 117`). -/
  bias : (l : Fin L) → Fin (width l.succ) → R
  /-- Per-unit univariate activation polynomials `Pol_{l, j}` (`main.tex:230`). -/
  act : (l : Fin L) → Fin (width l.succ) → Polynomial R

namespace PolyNet

variable {R : Type*} [CommRing R] {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Nested layer-by-layer prefix evaluation of `net` on input `x` (`main.tex:230, 268-270`). -/
def evalPrefix (net : PolyNet R width) (x : Fin (width 0) → R) :
    (l : Fin (L + 1)) → Fin (width l) → R :=
  Fin.induction x fun l prev o =>
    (net.act l o).eval ((∑ j : Fin (width l.castSucc), net.weight l o j * prev j) - net.bias l o)

/-- Base case of nested evaluation: layer `0` is the raw input vector `x`. -/
@[simp]
theorem evalPrefix_zero (net : PolyNet R width) (x : Fin (width 0) → R) :
    net.evalPrefix x 0 = x :=
  Fin.induction_zero ..

/-- Recursive step of nested evaluation: layer `l + 1` applies `Pol_{l, o}` to the weighted sum
minus bias of layer `l`. -/
@[simp]
theorem evalPrefix_succ (net : PolyNet R width) (x : Fin (width 0) → R) (l : Fin L) :
    net.evalPrefix x l.succ = fun o =>
      (net.act l o).eval
        ((∑ j : Fin (width l.castSucc), net.weight l o j * net.evalPrefix x l.castSucc j) -
          net.bias l o) :=
  Fin.induction_succ ..

/-- Final nested output of `net` on input `x`. -/
def eval (net : PolyNet R width) (x : Fin (width 0) → R) : Fin (width (Fin.last L)) → R :=
  net.evalPrefix x (Fin.last L)

/-- The final output of `net` is the last-layer prefix evaluation. -/
theorem eval_eq_evalPrefix_last (net : PolyNet R width) (x : Fin (width 0) → R) :
    net.eval x = net.evalPrefix x (Fin.last L) := by
  rfl

/-- Prefix multivariate polynomials `P_{l, o}` constructed by Equation (5)
(`eq:general nested poly`, `main.tex:230`):
`P_{0, j} = X_j` and `P_{l+1, o} = Pol_{l, o}(∑_j w_{l, o, j} P_{l, j} - b_{l, o})`. -/
noncomputable def polyPrefix (net : PolyNet R width) :
    (l : Fin (L + 1)) → Fin (width l) → MvPolynomial (Fin (width 0)) R :=
  Fin.induction (fun j => X j) fun l prev o =>
    Polynomial.aeval
      ((∑ j : Fin (width l.castSucc), C (net.weight l o j) * prev j) - C (net.bias l o))
      (net.act l o)

/-- Layer `0` prefix polynomials are the input indeterminates `X j`. -/
@[simp]
theorem polyPrefix_zero (net : PolyNet R width) :
    net.polyPrefix 0 = fun j => X j :=
  Fin.induction_zero ..

/-- Recursive step of the nested polynomial construction (Equation (5), `main.tex:230`). -/
@[simp]
theorem polyPrefix_succ (net : PolyNet R width) (l : Fin L) :
    net.polyPrefix l.succ = fun o =>
      Polynomial.aeval
        ((∑ j : Fin (width l.castSucc), C (net.weight l o j) * net.polyPrefix l.castSucc j) -
          C (net.bias l o))
        (net.act l o) :=
  Fin.induction_succ ..

/-- The single expanded multivariate polynomial tuple representing the entire network
(`main.tex:22, 187, 235-244`). -/
noncomputable def polyRealize (net : PolyNet R width) :
    Fin (width (Fin.last L)) → MvPolynomial (Fin (width 0)) R :=
  net.polyPrefix (Fin.last L)

/-- **Exact Single-Polynomial Representation (prefix form)**: evaluating the expanded polynomial
`P_{l, o}` at input `x` equals the nested layer-by-layer value `evalPrefix x l o`
(`main.tex:227-244`). -/
theorem eval_polyPrefix (net : PolyNet R width) (x : Fin (width 0) → R)
    (l : Fin (L + 1)) (o : Fin (width l)) :
    MvPolynomial.eval x (net.polyPrefix l o) = net.evalPrefix x l o := by
  induction l using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [polyPrefix_succ, evalPrefix_succ]
    have hcomp :
        MvPolynomial.eval x
            (Polynomial.aeval
              ((∑ j : Fin (width l.castSucc), C (net.weight l o j) * net.polyPrefix l.castSucc j) -
                C (net.bias l o))
              (net.act l o)) =
          (net.act l o).eval
            (MvPolynomial.eval x
              ((∑ j : Fin (width l.castSucc), C (net.weight l o j) * net.polyPrefix l.castSucc j) -
                C (net.bias l o))) := by
      have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := R) x)
        ((∑ j : Fin (width l.castSucc), C (net.weight l o j) * net.polyPrefix l.castSucc j) -
          C (net.bias l o))
        (net.act l o)
      simpa only [MvPolynomial.aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using h.symm
    rw [hcomp]
    simp [ih]

/-- **Exact Single-Polynomial Representation (`main.tex:22, 42-44, 187, 235-244`)**:
evaluating the expanded single polynomial `net.polyRealize o` at `x` yields the exact same output
as layer-by-layer nested inference `net.eval x o`. -/
theorem eval_polyRealize (net : PolyNet R width) (x : Fin (width 0) → R)
    (o : Fin (width (Fin.last L))) :
    MvPolynomial.eval x (net.polyRealize o) = net.eval x o :=
  net.eval_polyPrefix x (Fin.last L) o

/-! ### Bridge to `TauCeti.Neuromanifold.MLPSpec` and `ConvolutionSpec` -/

/-- Convert a `TauCeti.Neuromanifold.MLPSpec` with hidden activation polynomials `q` and affine
parameters `θ` into a `PolyNet` (matching `W *ᵥ x + b` via negated biases `-b`). -/
noncomputable def ofMLPSpec (A : TauCeti.Neuromanifold.MLPSpec R L)
    (q : Fin (L - 1) → Polynomial R) (θ : A.Parameters) : PolyNet R A.width where
  weight l := (θ l).1
  bias l o := -((θ l).2 o)
  act l _ := TauCeti.Neuromanifold.MLPSpec.layerPolynomial q l

/-- `PolyNet.ofMLPSpec` computes the exact same prefix values as `MLPSpec.evalPrefix`. -/
theorem evalPrefix_ofMLPSpec (A : TauCeti.Neuromanifold.MLPSpec R L)
    {q : Fin (L - 1) → Polynomial R} (hq : ∀ j t, A.activation j t = (q j).eval t)
    (θ : A.Parameters) (x : Fin (A.width 0) → R) (l : Fin (L + 1)) (o : Fin (A.width l)) :
    (ofMLPSpec A q θ).evalPrefix x l o = A.evalPrefix θ x l o := by
  induction l using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [evalPrefix_succ, A.evalPrefix_succ]
    simp only [ih]
    simp only [ofMLPSpec, sub_neg_eq_add, Matrix.mulVec, dotProduct,
      A.layerActivation_eq_eval_layerPolynomial hq]

/-- `PolyNet.ofMLPSpec` realizes the exact same function as `TauCeti.Neuromanifold.MLPSpec.realize`
and agrees with `MLPSpec.polynomialRealize`. -/
theorem eval_polyRealize_ofMLPSpec (A : TauCeti.Neuromanifold.MLPSpec R L)
    {q : Fin (L - 1) → Polynomial R} (hq : ∀ j t, A.activation j t = (q j).eval t)
    (θ : A.Parameters) (x : Fin (A.width 0) → R) (o : Fin (A.width (Fin.last L))) :
    MvPolynomial.eval x ((ofMLPSpec A q θ).polyRealize o) = A.realize θ x o := by
  rw [eval_polyRealize, eval, evalPrefix_ofMLPSpec A hq θ x (Fin.last L) o, A.realize_def]

/-- Upstream recall (`TauCeti.Neuromanifold.ConvolutionSpec.realize_eq_mlp`): any multi-layer
convolutional network embeds into a dense MLP with zeroed non-patch weights
(`main.tex:248-257`). -/
theorem convolutionSpec_embed_dense {K : Type*} [CommSemiring K]
    (A : TauCeti.Neuromanifold.ConvolutionSpec K L) :
    A.realize = A.toMLPSpec.realize ∘ A.denseParameters :=
  A.realize_eq_mlp

/-! ### Total Degree Bounds & Sharpness (`main.tex:233, 266-270`) -/

private theorem totalDegree_pow_le {σ : Type*} (q : MvPolynomial σ R) (k : ℕ) :
    (q ^ k).totalDegree ≤ k * q.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add ih le_rfl)

private theorem totalDegree_aeval_le {σ : Type*} (q : MvPolynomial σ R) (p : Polynomial R) :
    (Polynomial.aeval q p).totalDegree ≤ p.natDegree * q.totalDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine totalDegree_finsetSum_le fun k hk => ?_
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsmul : (p.coeff k • q ^ k).totalDegree ≤ (q ^ k).totalDegree := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C])
  exact hsmul.trans ((totalDegree_pow_le q k).trans (Nat.mul_le_mul_right _ hk_le))

/-- **Layer-wise Total Degree Bound**: if layer `k` has activation polynomials of degree at most
`degs k`, then every prefix polynomial at layer `l` has total degree at most
`∏ k : Fin L with k.val < l.val, degs k`. -/
theorem totalDegree_polyPrefix_le (net : PolyNet R width) (degs : Fin L → ℕ)
    (hdeg : ∀ k : Fin L, ∀ o : Fin (width k.succ), (net.act k o).natDegree ≤ degs k)
    (l : Fin (L + 1)) (o : Fin (width l)) :
    (net.polyPrefix l o).totalDegree ≤
      ∏ k ∈ Finset.univ.filter (fun k : Fin L => k.val < l.val), degs k := by
  induction l using Fin.induction with
  | zero =>
    have hfilt : (Finset.univ.filter (fun k : Fin L => k.val < (0 : Fin (L + 1)).val)) = ∅ := by
      ext k; simp
    rw [hfilt, Finset.prod_empty, polyPrefix_zero]
    simpa [X] using totalDegree_monomial_le (R := R) (s := Finsupp.single o 1) (c := (1 : R))
  | succ l ih =>
    rw [polyPrefix_succ]
    set S := Finset.univ.filter (fun k : Fin L => k.val < l.castSucc.val)
    set S' := Finset.univ.filter (fun k : Fin L => k.val < l.succ.val)
    have hS' : S' = insert l S := by
      ext k
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hl_not_mem : l ∉ S := by
      simp [S]
    have hprod : ∏ k ∈ S', degs k = degs l * ∏ k ∈ S, degs k := by
      rw [hS', Finset.prod_insert hl_not_mem]
    rw [hprod]
    set lin : MvPolynomial (Fin (width 0)) R :=
      (∑ j : Fin (width l.castSucc), C (net.weight l o j) * net.polyPrefix l.castSucc j) -
        C (net.bias l o)
    have hlin : lin.totalDegree ≤ ∏ k ∈ S, degs k := by
      rw [show lin = (∑ j, C (net.weight l o j) * net.polyPrefix l.castSucc j) +
          (-C (net.bias l o)) from sub_eq_add_neg _ _]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine totalDegree_finsetSum_le fun j _ => ?_
        exact (totalDegree_mul _ _).trans (by simpa [totalDegree_C] using ih j)
      · rw [totalDegree_neg, totalDegree_C]
        exact Nat.zero_le _
    exact (totalDegree_aeval_le lin (net.act l o)).trans (Nat.mul_le_mul (hdeg l o) hlin)

/-- **Uniform Exponential Degree Bound (`main.tex:233, 266-270`)**: if every activation polynomial
has degree at most `d`, then every output polynomial of an `L`-layer network has total degree at
most `d ^ L`. -/
theorem totalDegree_polyRealize_le_pow (net : PolyNet R width) {d : ℕ}
    (hdeg : ∀ k : Fin L, ∀ o : Fin (width k.succ), (net.act k o).natDegree ≤ d)
    (o : Fin (width (Fin.last L))) :
    (net.polyRealize o).totalDegree ≤ d ^ L := by
  have h := net.totalDegree_polyPrefix_le (fun _ => d) hdeg (Fin.last L) o
  have hfilt : Finset.univ.filter (fun k : Fin L => k.val < (Fin.last L).val) = Finset.univ := by
    ext k
    simp
  rw [hfilt, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- **Degree Bound Sharpness**: for a width-`1` network of depth `L` over any nontrivial
commutative ring with `X ^ d` activations, unit weights, and zero biases, the output polynomial is
`(X 0) ^ (d ^ L)` and attains exact total degree `d ^ L`. -/
theorem totalDegree_polyRealize_sharp [Nontrivial R] (L d : ℕ) :
    let net : PolyNet R (fun _ : Fin (L + 1) => 1) :=
      { weight := fun _ => Matrix.of fun _ _ => 1
        bias := fun _ _ => 0
        act := fun _ _ => Polynomial.X ^ d }
    net.polyRealize 0 = (X 0) ^ (d ^ L) ∧ (net.polyRealize 0).totalDegree = d ^ L := by
  intro net
  have hprefix : ∀ l : Fin (L + 1), net.polyPrefix l 0 = (X 0) ^ (d ^ l.val) := by
    intro l
    induction l using Fin.induction with
    | zero => simp [net]
    | succ l ih =>
      rw [polyPrefix_succ]
      simp [net, ih, ← pow_mul, pow_succ]
  have hreal : net.polyRealize 0 = (X 0) ^ (d ^ L) := by
    simpa [polyRealize] using hprefix (Fin.last L)
  refine ⟨hreal, ?_⟩
  rw [hreal, X_pow_eq_monomial, totalDegree_monomial _ one_ne_zero]
  simp

/-! ### Non-Dense / Sparse Mask Embedding (`main.tex:248-257`) -/

/-- Zero out all weights outside a connectivity mask `conn` (`main.tex:255-257`: "the network is
considered to be dense, but the weights of the pseudo-connections are set to zero"). -/
noncomputable def maskWeights (net : PolyNet R width)
    (conn : (l : Fin L) → Fin (width l.succ) → Fin (width l.castSucc) → Prop) :
    PolyNet R width where
  weight l := by
    classical
    exact Matrix.of fun o j => if conn l o j then net.weight l o j else 0
  bias := net.bias
  act := net.act

/-- Sparse / non-dense evaluation restricting each neuron's sum to its connected inputs in `conn`
(`main.tex:248-254`). -/
noncomputable def evalPrefixSparse (net : PolyNet R width)
    (conn : (l : Fin L) → Fin (width l.succ) → Fin (width l.castSucc) → Prop)
    (x : Fin (width 0) → R) : (l : Fin (L + 1)) → Fin (width l) → R :=
  Fin.induction x fun l prev o => by
    classical
    exact (net.act l o).eval
      ((∑ j ∈ Finset.univ.filter (fun j => conn l o j), net.weight l o j * prev j) -
        net.bias l o)

/-- If every weight outside the connectivity mask `conn` is already `0`, masking leaves `net`
unchanged. -/
theorem maskWeights_eq_self (net : PolyNet R width)
    (conn : (l : Fin L) → Fin (width l.succ) → Fin (width l.castSucc) → Prop)
    (hzero : ∀ l o j, ¬ conn l o j → net.weight l o j = 0) :
    net.maskWeights conn = net := by
  classical
  ext l o j
  · simp only [maskWeights, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact (hzero l o j h).symm
  · rfl
  · rfl

/-- **Sparse-to-Dense Zero-Weight Embedding (`main.tex:255-257`)**: evaluating a sparse network on
masked connections `conn` yields the exact same activations at every layer as evaluating the dense
network with non-connected weights set to `0`. -/
theorem evalPrefix_maskWeights_eq_sparse (net : PolyNet R width)
    (conn : (l : Fin L) → Fin (width l.succ) → Fin (width l.castSucc) → Prop)
    (x : Fin (width 0) → R) (l : Fin (L + 1)) :
    (net.maskWeights conn).evalPrefix x l = net.evalPrefixSparse conn x l := by
  classical
  induction l using Fin.induction with
  | zero =>
    simp [evalPrefixSparse]
  | succ l ih =>
    funext o
    rw [evalPrefix_succ]
    dsimp only
    rw [ih]
    simp only [evalPrefixSparse, Fin.induction_succ, maskWeights, Matrix.of_apply]
    congr 2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-! ### Section 4.2: Architecture Hiding via Pseudo-Units (`main.tex:272-296`) -/

/-- Layer width function obtained by inserting `p` pseudo-units into layer `l₀.succ`. -/
def widthWithPseudo (width : Fin (L + 1) → ℕ) (l₀ : Fin L) (p : ℕ) (l : Fin (L + 1)) : ℕ :=
  if l = l₀.succ then width l + p else width l

/-- Insert `p` pseudo-units into hidden layer `l₀.succ` (`l₀.val + 1 < L`) at positions outside
the arbitrary placement embedding `emb : Fin (width l₀.succ) ↪ Fin (width l₀.succ + p)`, with
completely arbitrary incoming weights, biases, and activations for the pseudo-units and **zeroed**
outgoing edge weights into layer `l₀.succ + 1` (`main.tex:277-296`, Figure 5). -/
noncomputable def insertPseudoUnits (net : PolyNet R width)
    (l₀ : Fin L) (hl₀ : l₀.val + 1 < L) (p : ℕ)
    (emb : Fin (width l₀.succ) ↪ Fin (width l₀.succ + p))
    (pseudoWeight : Fin (width l₀.succ + p) → Fin (width l₀.castSucc) → R)
    (pseudoBias : Fin (width l₀.succ + p) → R)
    (pseudoAct : Fin (width l₀.succ + p) → Polynomial R) :
    PolyNet R (widthWithPseudo width l₀ p) :=
  let nextIdx : Fin L := ⟨l₀.val + 1, hl₀⟩
  have hcast_next : nextIdx.castSucc = l₀.succ := by ext; simp [nextIdx]
  { weight := fun l => by
      classical
      exact if h1 : l = l₀ then
        Matrix.of fun o j =>
          let o' : Fin (width l₀.succ + p) :=
            Fin.cast (by simp [widthWithPseudo, h1]) o
          let j' : Fin (width l₀.castSucc) :=
            Fin.cast (by
              have hne : l₀.castSucc ≠ l₀.succ := by
                intro heq
                have := congrArg Fin.val heq
                simp at this
              simp [widthWithPseudo, h1, hne]) j
          if hex : ∃ u, emb u = o' then net.weight l₀ (Classical.choose hex) j'
          else pseudoWeight o' j'
      else if h2 : l = nextIdx then
        Matrix.of fun o j =>
          let o' : Fin (width nextIdx.succ) :=
            Fin.cast (by
              have hne : nextIdx.succ ≠ l₀.succ := by
                intro heq
                have := congrArg Fin.val heq
                simp [nextIdx] at this
              simp [widthWithPseudo, h2, hne]) o
          let j' : Fin (width l₀.succ + p) :=
            Fin.cast (by simp [widthWithPseudo, h2, hcast_next]) j
          if hex : ∃ u, emb u = j' then
            net.weight nextIdx o' (Fin.cast (by rw [hcast_next]) (Classical.choose hex))
          else 0
      else
        Matrix.of fun o j =>
          have ho : l.succ ≠ l₀.succ := fun heq => h1 (Fin.succ_inj.mp heq)
          have hj : l.castSucc ≠ l₀.succ := by
            intro heq
            apply h2
            ext
            have := congrArg Fin.val heq
            simpa [nextIdx] using this
          net.weight l
            (Fin.cast (by simp [widthWithPseudo, ho]) o)
            (Fin.cast (by simp [widthWithPseudo, hj]) j)
    bias := fun l o => by
      classical
      exact if h1 : l = l₀ then
        let o' : Fin (width l₀.succ + p) :=
          Fin.cast (by simp [widthWithPseudo, h1]) o
        if hex : ∃ u, emb u = o' then net.bias l₀ (Classical.choose hex)
        else pseudoBias o'
      else
        have ho : l.succ ≠ l₀.succ := fun heq => h1 (Fin.succ_inj.mp heq)
        net.bias l (Fin.cast (by simp [widthWithPseudo, ho]) o)
    act := fun l o => by
      classical
      exact if h1 : l = l₀ then
        let o' : Fin (width l₀.succ + p) :=
          Fin.cast (by simp [widthWithPseudo, h1]) o
        if hex : ∃ u, emb u = o' then net.act l₀ (Classical.choose hex)
        else pseudoAct o'
      else
        have ho : l.succ ≠ l₀.succ := fun heq => h1 (Fin.succ_inj.mp heq)
        net.act l (Fin.cast (by simp [widthWithPseudo, ho]) o) }

/-- Away from the modified layer `l₀.succ`, `widthWithPseudo` preserves the original layer width. -/
theorem widthWithPseudo_eq_of_ne (width : Fin (L + 1) → ℕ) (l₀ : Fin L) (p : ℕ)
    {l : Fin (L + 1)} (hl : l ≠ l₀.succ) :
    widthWithPseudo width l₀ p l = width l := by
  simp [widthWithPseudo, hl]

/-- **Section 4.2 Pseudo-Unit Invariance (Polynomial Level, `main.tex:277-296`)**: inserting any
number of pseudo-units at arbitrary randomized positions into hidden layer `l₀.succ`, with
arbitrary incoming weights, biases, and activation polynomials and zeroed outgoing weights,
preserves the exact expanded multivariate polynomial of the network. -/
theorem polyRealize_insertPseudoUnits (net : PolyNet R width)
    (l₀ : Fin L) (hl₀ : l₀.val + 1 < L) (p : ℕ)
    (emb : Fin (width l₀.succ) ↪ Fin (width l₀.succ + p))
    (pseudoWeight : Fin (width l₀.succ + p) → Fin (width l₀.castSucc) → R)
    (pseudoBias : Fin (width l₀.succ + p) → R)
    (pseudoAct : Fin (width l₀.succ + p) → Polynomial R)
    (o : Fin (width (Fin.last L))) :
    let net' := net.insertPseudoUnits l₀ hl₀ p emb pseudoWeight pseudoBias pseudoAct
    have h0 : widthWithPseudo width l₀ p 0 = width 0 :=
      widthWithPseudo_eq_of_ne width l₀ p (Fin.succ_ne_zero l₀).symm
    have hL : widthWithPseudo width l₀ p (Fin.last L) = width (Fin.last L) := by
      refine widthWithPseudo_eq_of_ne width l₀ p ?_
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    MvPolynomial.rename (Fin.cast h0) (net'.polyRealize (Fin.cast hL.symm o)) =
      net.polyRealize o := by
  classical
  intro net' h0 hL
  have hprefix : ∀ (l : Fin (L + 1)),
      (∀ (hl : l ≠ l₀.succ) (u : Fin (width l)),
        MvPolynomial.rename (Fin.cast h0)
            (net'.polyPrefix l
              (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u)) =
          net.polyPrefix l u) ∧
      (∀ (hl : l = l₀.succ) (u : Fin (width l₀.succ)),
        MvPolynomial.rename (Fin.cast h0)
            (net'.polyPrefix l
              (Fin.cast (by simp [widthWithPseudo, hl]) (emb u))) =
          net.polyPrefix l₀.succ u) := by
    intro l
    induction l using Fin.induction with
    | zero =>
      refine ⟨fun hl u => ?_, fun hl => absurd hl.symm (Fin.succ_ne_zero l₀)⟩
      simp [MvPolynomial.rename_X]
    | succ l ih =>
      by_cases h1 : l = l₀
      · subst h1
        refine ⟨fun hl => absurd rfl hl, fun _ u => ?_⟩
        rw [polyPrefix_succ, polyPrefix_succ]
        have hcast_ne : l.castSucc ≠ l.succ := by
          intro heq
          have := congrArg Fin.val heq
          simp at this
        have hcast_eq : widthWithPseudo width l p l.castSucc = width l.castSucc :=
          widthWithPseudo_eq_of_ne width l p hcast_ne
        have hex : ∃ v, emb v = emb u := ⟨u, rfl⟩
        have hch : Classical.choose hex = u := emb.injective (Classical.choose_spec hex)
        have hact :
            net'.act l (Fin.cast (by simp [widthWithPseudo]) (emb u)) = net.act l u := by
          simp [net', insertPseudoUnits]
        have hbias :
            net'.bias l (Fin.cast (by simp [widthWithPseudo]) (emb u)) = net.bias l u := by
          simp [net', insertPseudoUnits]
        have hren :
            MvPolynomial.rename (Fin.cast h0)
                (Polynomial.aeval
                  ((∑ j : Fin (widthWithPseudo width l p l.castSucc),
                      C (net'.weight l (Fin.cast (by simp [widthWithPseudo]) (emb u)) j) *
                        net'.polyPrefix l.castSucc j) -
                    C (net'.bias l (Fin.cast (by simp [widthWithPseudo]) (emb u))))
                  (net'.act l (Fin.cast (by simp [widthWithPseudo]) (emb u)))) =
              Polynomial.aeval
                (MvPolynomial.rename (Fin.cast h0)
                  ((∑ j : Fin (widthWithPseudo width l p l.castSucc),
                      C (net'.weight l (Fin.cast (by simp [widthWithPseudo]) (emb u)) j) *
                        net'.polyPrefix l.castSucc j) -
                    C (net'.bias l (Fin.cast (by simp [widthWithPseudo]) (emb u)))))
                (net'.act l (Fin.cast (by simp [widthWithPseudo]) (emb u))) := by
          exact (Polynomial.aeval_algHom_apply (MvPolynomial.rename (Fin.cast h0)) _ _).symm
        rw [hren, hact, hbias]
        refine congrArg (fun q => Polynomial.aeval q (net.act l u)) ?_
        rw [map_sub, rename_C, map_sum]
        refine congrArg (· - C (net.bias l u)) ?_
        refine Fintype.sum_equiv (Fin.castOrderIso hcast_eq).toEquiv _ _ fun j => ?_
        rw [map_mul, rename_C]
        have hwt :
            net'.weight l (Fin.cast (by simp [widthWithPseudo]) (emb u)) j =
              net.weight l u (Fin.cast hcast_eq j) := by
          simp [net', insertPseudoUnits]
        have hpre := ih.1 hcast_ne (Fin.cast hcast_eq j)
        have hj_eq : Fin.cast hcast_eq.symm (Fin.cast hcast_eq j) = j := by ext; rfl
        rw [hj_eq] at hpre
        rw [hwt, hpre]
        rfl
      · have hne_succ : l.succ ≠ l₀.succ := fun heq => h1 (Fin.succ_inj.mp heq)
        refine ⟨fun hl u => ?_, fun hl => absurd hl hne_succ⟩
        rw [polyPrefix_succ, polyPrefix_succ]
        have hact :
            net'.act l (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u) =
              net.act l u := by
          simp [net', insertPseudoUnits, h1]
        have hbias :
            net'.bias l (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u) =
              net.bias l u := by
          simp [net', insertPseudoUnits, h1]
        have hren :
            MvPolynomial.rename (Fin.cast h0)
                (Polynomial.aeval
                  ((∑ j, C (net'.weight l
                      (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u) j) *
                        net'.polyPrefix l.castSucc j) -
                    C (net'.bias l
                      (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u)))
                  (net'.act l (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u))) =
              Polynomial.aeval
                (MvPolynomial.rename (Fin.cast h0)
                  ((∑ j, C (net'.weight l
                      (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u) j) *
                        net'.polyPrefix l.castSucc j) -
                    C (net'.bias l
                      (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u))))
                (net'.act l (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u)) :=
          (Polynomial.aeval_algHom_apply (MvPolynomial.rename (Fin.cast h0)) _ _).symm
        rw [hren, hact, hbias]
        refine congrArg (fun q => Polynomial.aeval q (net.act l u)) ?_
        rw [map_sub, rename_C, map_sum]
        refine congrArg (· - C (net.bias l u)) ?_
        let nextIdx : Fin L := ⟨l₀.val + 1, hl₀⟩
        by_cases h2 : l = nextIdx
        · subst h2
          have hcast_eq_succ : nextIdx.castSucc = l₀.succ := by ext; simp [nextIdx]
          have hw_cast :
              widthWithPseudo width l₀ p nextIdx.castSucc = width l₀.succ + p := by
            simp [widthWithPseudo, hcast_eq_succ]
          have hsum_img :
              (∑ j : Fin (widthWithPseudo width l₀ p nextIdx.castSucc),
                  MvPolynomial.rename (Fin.cast h0)
                    (C (net'.weight nextIdx
                        (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u) j) *
                      net'.polyPrefix nextIdx.castSucc j)) =
                ∑ j ∈ Finset.univ.image
                    (fun v : Fin (width l₀.succ) => Fin.cast hw_cast.symm (emb v)),
                  MvPolynomial.rename (Fin.cast h0)
                    (C (net'.weight nextIdx
                        (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u) j) *
                      net'.polyPrefix nextIdx.castSucc j) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            have hnotex : ¬ ∃ v, emb v = Fin.cast hw_cast j := by
              rintro ⟨v, hv⟩
              apply hj
              rw [Finset.mem_image]
              refine ⟨v, Finset.mem_univ v, ?_⟩
              ext
              simpa using congrArg Fin.val hv
            have hwt0 :
                net'.weight nextIdx
                    (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u) j = 0 := by
              simp [net', insertPseudoUnits, h1, nextIdx, hnotex]
            simp [hwt0]
          have hw_eq : width nextIdx.castSucc = width l₀.succ := congrArg width hcast_eq_succ
          rw [hsum_img, Finset.sum_image]
          · refine Fintype.sum_equiv (Fin.castOrderIso hw_eq).toEquiv.symm _ _ fun v => ?_
            rw [map_mul, rename_C]
            have hwt :
                net'.weight nextIdx
                    (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u)
                    (Fin.cast hw_cast.symm (emb v)) =
                  net.weight nextIdx u (Fin.cast hw_eq.symm v) := by
              simp [net', insertPseudoUnits, h1, nextIdx]
            have hpre :
                MvPolynomial.rename (Fin.cast h0)
                    (net'.polyPrefix nextIdx.castSucc (Fin.cast hw_cast.symm (emb v))) =
                  net.polyPrefix nextIdx.castSucc (Fin.cast hw_eq.symm v) := by
              have hpre0 := ih.2 hcast_eq_succ v
              have hpre1 :
                  net.polyPrefix nextIdx.castSucc (Fin.cast hw_eq.symm v) =
                    net.polyPrefix l₀.succ v := by
                cases hcast_eq_succ
                rfl
              rw [hpre1]
              exact hpre0
            rw [hwt, hpre]
            rfl
          · intro v₁ _ v₂ _ heq
            have hval := congrArg Fin.val heq
            exact emb.injective (Fin.ext (by simpa using hval))
        · have hcast_ne : l.castSucc ≠ l₀.succ := by
            intro heq
            apply h2
            ext
            have := congrArg Fin.val heq
            simpa [nextIdx] using this
          have hcast_eq : widthWithPseudo width l₀ p l.castSucc = width l.castSucc :=
            widthWithPseudo_eq_of_ne width l₀ p hcast_ne
          refine Fintype.sum_equiv (Fin.castOrderIso hcast_eq).toEquiv _ _ fun j => ?_
          rw [map_mul, rename_C]
          have hwt :
              net'.weight l (Fin.cast (widthWithPseudo_eq_of_ne width l₀ p hl).symm u) j =
                net.weight l u (Fin.cast hcast_eq j) := by
            have h2' : l ≠ ⟨l₀.val + 1, hl₀⟩ := h2
            simp [net', insertPseudoUnits, h1, h2']
          have hpre := ih.1 hcast_ne (Fin.cast hcast_eq j)
          have hj_eq : Fin.cast hcast_eq.symm (Fin.cast hcast_eq j) = j := by ext; rfl
          rw [hj_eq] at hpre
          rw [hwt, hpre]
          rfl
  exact (hprefix (Fin.last L)).1 (by
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega) o

/-- **Section 4.2 Pseudo-Unit Invariance (Inference Evaluation)**: evaluating the hidden network
with inserted pseudo-units yields the exact same output on every input `x` (`main.tex:277-296`). -/
theorem eval_insertPseudoUnits (net : PolyNet R width)
    (l₀ : Fin L) (hl₀ : l₀.val + 1 < L) (p : ℕ)
    (emb : Fin (width l₀.succ) ↪ Fin (width l₀.succ + p))
    (pseudoWeight : Fin (width l₀.succ + p) → Fin (width l₀.castSucc) → R)
    (pseudoBias : Fin (width l₀.succ + p) → R)
    (pseudoAct : Fin (width l₀.succ + p) → Polynomial R)
    (x : Fin (width 0) → R) (o : Fin (width (Fin.last L))) :
    let net' := net.insertPseudoUnits l₀ hl₀ p emb pseudoWeight pseudoBias pseudoAct
    have h0 : widthWithPseudo width l₀ p 0 = width 0 :=
      widthWithPseudo_eq_of_ne width l₀ p (Fin.succ_ne_zero l₀).symm
    have hL : widthWithPseudo width l₀ p (Fin.last L) = width (Fin.last L) := by
      refine widthWithPseudo_eq_of_ne width l₀ p ?_
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    net'.eval (fun i => x (Fin.cast h0 i)) (Fin.cast hL.symm o) = net.eval x o := by
  intro net' h0 hL
  rw [← net'.eval_polyRealize, ← net.eval_polyRealize]
  have hpoly := net.polyRealize_insertPseudoUnits l₀ hl₀ p emb pseudoWeight pseudoBias pseudoAct o
  rw [← hpoly, MvPolynomial.eval_rename]
  rfl

end PolyNet

end PolyNetDefs

/-! ### Explicit 2-Hidden-Layer Example (`eq:network polynomial`, `main.tex:203-246`) -/

section ExampleNetwork

variable {R : Type*} [CommRing R]

/-- The 2-input, 2-hidden-layer (`U₁, U₂`), 1-output example network of Figure 4 and Equation (6)
(`eq:network polynomial`, `main.tex:203-246`). -/
def exampleTwoHiddenNet
    (w11 w12 w21 w22 wo : Fin 2 → R)
    (pol11 pol12 pol21 pol22 polSm : Polynomial R) :
    PolyNet R (![2, 2, 2, 1] : Fin 4 → ℕ) where
  weight l := match l with
    | ⟨0, _⟩ => Matrix.of ![w11, w12]
    | ⟨1, _⟩ => Matrix.of ![w21, w22]
    | ⟨2, _⟩ => Matrix.of ![wo]
  bias _ _ := 0
  act l := match l with
    | ⟨0, _⟩ => ![pol11, pol12]
    | ⟨1, _⟩ => ![pol21, pol22]
    | ⟨2, _⟩ => ![polSm]

/-- **Equation (6) (`eq:network polynomial`, `main.tex:235-244`)**: evaluating the 2-hidden-layer
example network equals the exact expanded nested expression in lines 240–241 of `main.tex`. -/
theorem exampleTwoHiddenNet_eval_eq_expanded
    (w11 w12 w21 w22 wo : Fin 2 → R)
    (pol11 pol12 pol21 pol22 polSm : Polynomial R)
    (I : Fin 2 → R) :
    (exampleTwoHiddenNet w11 w12 w21 w22 wo pol11 pol12 pol21 pol22 polSm).eval I ⟨0, by decide⟩ =
      polSm.eval
        (wo 0 * pol21.eval
            (w21 0 * pol11.eval (w11 0 * I 0 + w11 1 * I 1) +
              w21 1 * pol12.eval (w12 0 * I 0 + w12 1 * I 1)) +
          wo 1 * pol22.eval
            (w22 0 * pol11.eval (w11 0 * I 0 + w11 1 * I 1) +
              w22 1 * pol12.eval (w12 0 * I 0 + w12 1 * I 1))) := by
  let net := exampleTwoHiddenNet w11 w12 w21 w22 wo pol11 pol12 pol21 pol22 polSm
  have h1 : ∀ o : Fin 2,
      net.evalPrefix I (1 : Fin 4) o =
        (net.act 0 o).eval (∑ j : Fin 2, net.weight 0 o j * I j) := by
    intro o
    have hs := congrFun (net.evalPrefix_succ I (0 : Fin 3)) o
    have hz : net.evalPrefix I (0 : Fin 3).castSucc = I := net.evalPrefix_zero I
    have hb : net.bias 0 o = 0 := rfl
    rw [hz, hb, sub_zero] at hs
    exact hs
  have h2 : ∀ o : Fin 2,
      net.evalPrefix I (2 : Fin 4) o =
        (net.act 1 o).eval (∑ j : Fin 2, net.weight 1 o j * net.evalPrefix I (1 : Fin 4) j) := by
    intro o
    have hs := congrFun (net.evalPrefix_succ I (1 : Fin 3)) o
    have hb : net.bias 1 o = 0 := rfl
    rw [hb, sub_zero] at hs
    exact hs
  have h3 :
      net.eval I ⟨0, by decide⟩ =
        (net.act 2 ⟨0, by decide⟩).eval
          (∑ j : Fin 2, net.weight 2 ⟨0, by decide⟩ j * net.evalPrefix I (2 : Fin 4) j) := by
    have hs := congrFun (net.evalPrefix_succ I (2 : Fin 3)) ⟨0, by decide⟩
    have hb : net.bias 2 ⟨0, by decide⟩ = 0 := rfl
    rw [hb, sub_zero] at hs
    exact hs
  change net.eval I ⟨0, by decide⟩ = _
  rw [h3]
  simp only [Fin.sum_univ_two, h2, h1]
  rfl

/-- **Hidden-Layer Degree Bound (`main.tex:233`)**: when hidden activation polynomials have degree
at most `d`, the layer-2 polynomials `P_{21}` and `P_{22}` of Figure 4 have total degree at most
`d ^ 2`. -/
theorem exampleTwoHiddenNet_hidden2_totalDegree_le
    (w11 w12 w21 w22 wo : Fin 2 → R)
    (pol11 pol12 pol21 pol22 polSm : Polynomial R) {d : ℕ}
    (h11 : pol11.natDegree ≤ d) (h12 : pol12.natDegree ≤ d)
    (h21 : pol21.natDegree ≤ d) (h22 : pol22.natDegree ≤ d) (j : Fin 2) :
    ((exampleTwoHiddenNet w11 w12 w21 w22 wo pol11 pol12 pol21 pol22 polSm).polyPrefix
      (2 : Fin 4) j).totalDegree ≤ d ^ 2 := by
  let net := exampleTwoHiddenNet w11 w12 w21 w22 wo pol11 pol12 pol21 pol22 polSm
  let degs : Fin 3 → ℕ := ![d, d, polSm.natDegree]
  have hdeg : ∀ k : Fin 3, ∀ o, (net.act k o).natDegree ≤ degs k := by
    intro k o
    fin_cases k
    · fin_cases o
      · exact h11
      · exact h12
    · fin_cases o
      · exact h21
      · exact h22
    · fin_cases o
      exact le_rfl
  have h := net.totalDegree_polyPrefix_le degs hdeg (2 : Fin 4) j
  have hprod :
      (∏ k ∈ Finset.univ.filter (fun k : Fin 3 => k.val < (2 : Fin 4).val), degs k) = d ^ 2 := by
    have hfilt :
        Finset.univ.filter (fun k : Fin 3 => k.val < (2 : Fin 4).val) =
          {(0 : Fin 3), (1 : Fin 3)} := by
      ext k
      fin_cases k <;> simp
    rw [hfilt, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp [degs, sq]
  rwa [hprod] at h

end ExampleNetwork

/-! ### Multi-Layer Uniform Approximation of Continuous Real DNNs (`main.tex:185-187, 347`) -/

section ContinuousApprox

/-- A multi-layer real feedforward neural network with arbitrary continuous per-unit activation
functions `act l j : ℝ → ℝ` (covering ReLU, Leaky ReLU, Sigmoid, `tanh`, etc.). -/
structure ContNet {L : ℕ} (width : Fin (L + 1) → ℕ) where
  /-- Weight matrices `W_l` from layer `l` to layer `l + 1`. -/
  weight : (l : Fin L) → Matrix (Fin (width l.succ)) (Fin (width l.castSucc)) ℝ
  /-- Neuron bias vectors `b_l`. -/
  bias : (l : Fin L) → Fin (width l.succ) → ℝ
  /-- Per-unit activation functions `f_{l, j} : ℝ → ℝ`. -/
  act : (l : Fin L) → Fin (width l.succ) → ℝ → ℝ
  /-- Continuity of every activation function. -/
  continuous_act : ∀ l j, Continuous (act l j)

namespace ContNet

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Layer-by-layer evaluation of a continuous neural network `ContNet`. -/
def evalPrefix (net : ContNet width) (x : Fin (width 0) → ℝ) :
    (l : Fin (L + 1)) → Fin (width l) → ℝ :=
  Fin.induction x fun l prev o =>
    net.act l o ((∑ j : Fin (width l.castSucc), net.weight l o j * prev j) - net.bias l o)

/-- Layer `0` prefix of `ContNet` is the input vector `x`. -/
@[simp]
theorem evalPrefix_zero (net : ContNet width) (x : Fin (width 0) → ℝ) :
    net.evalPrefix x 0 = x :=
  Fin.induction_zero ..

/-- Recursive step of `ContNet.evalPrefix`. -/
@[simp]
theorem evalPrefix_succ (net : ContNet width) (x : Fin (width 0) → ℝ) (l : Fin L) :
    net.evalPrefix x l.succ = fun o =>
      net.act l o
        ((∑ j : Fin (width l.castSucc), net.weight l o j * net.evalPrefix x l.castSucc j) -
          net.bias l o) :=
  Fin.induction_succ ..

/-- Final output of a continuous neural network. -/
def eval (net : ContNet width) (x : Fin (width 0) → ℝ) : Fin (width (Fin.last L)) → ℝ :=
  net.evalPrefix x (Fin.last L)

/-- Every coordinate of `ContNet.evalPrefix` is continuous in the input `x`. -/
@[fun_prop]
theorem continuous_evalPrefix (net : ContNet width) (l : Fin (L + 1)) (o : Fin (width l)) :
    Continuous (fun x : Fin (width 0) → ℝ => net.evalPrefix x l o) := by
  induction l using Fin.induction with
  | zero => exact continuous_apply o
  | succ l ih =>
    have hEq :
        (fun x => net.evalPrefix x l.succ o) =
          fun x => net.act l o
            ((∑ j : Fin (width l.castSucc), net.weight l o j * net.evalPrefix x l.castSucc j) -
              net.bias l o) := by
      funext x; exact congrFun (net.evalPrefix_succ x l) o
    rw [hEq]
    refine (net.continuous_act l o).comp ?_
    refine (continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (ih j)).sub continuous_const

/-- Restrict a `(L + 1)`-layer `ContNet` to its first `L` layers. -/
def init {L : ℕ} {width : Fin (L + 2) → ℕ} (net : ContNet width) :
    ContNet (fun l : Fin (L + 1) => width l.castSucc) where
  weight l := net.weight l.castSucc
  bias l := net.bias l.castSucc
  act l := net.act l.castSucc
  continuous_act l j := net.continuous_act l.castSucc j

private theorem evalPrefix_init {L : ℕ} {width : Fin (L + 2) → ℕ} (net : ContNet width)
    (x : Fin (width 0) → ℝ) (l : Fin (L + 1)) :
    net.init.evalPrefix x l = net.evalPrefix x l.castSucc := by
  induction l using Fin.induction with
  | zero => rfl
  | succ l ih =>
    funext o
    have h1 := congrFun (net.init.evalPrefix_succ x l) o
    have h2 := congrFun (net.evalPrefix_succ x l.castSucc) o
    change net.init.evalPrefix x l.succ o = net.evalPrefix x l.castSucc.succ o
    rw [h1, h2, ih]
    rfl

end ContNet

/-- **Multi-Layer Uniform Polynomial Approximation (`main.tex:185-187, 347`)**: for every
continuous multi-layer real neural network `net : ContNet width`, every compact input cube
`[-R, R]^{width 0}` (`0 ≤ R`), and every accuracy `ε > 0`, there exist per-unit activation
polynomials `actPoly` such that the single expanded multivariate polynomial `polyRealize`
approximates `net.eval` uniformly within `ε` on `[-R, R]^{width 0}`. -/
theorem exists_polyNet_approx_contNet :
    ∀ {L : ℕ} {width : Fin (L + 1) → ℕ} (net : ContNet width)
      (R : ℝ) (_hR : 0 ≤ R) (ε : ℝ) (_hε : 0 < ε),
      ∃ actPoly : (l : Fin L) → Fin (width l.succ) → Polynomial ℝ,
        ∀ x : Fin (width 0) → ℝ, (∀ i, |x i| ≤ R) →
          ∀ o : Fin (width (Fin.last L)),
            |MvPolynomial.eval x
                ((⟨net.weight, net.bias, actPoly⟩ : PolyNet ℝ width).polyRealize o) -
              net.eval x o| < ε
  | 0, width, net, _R, _hR, ε, hε => by
    refine ⟨fun l => Fin.elim0 l, ?_⟩
    intro x _ o
    simp [PolyNet.polyRealize, ContNet.eval, hε]
  | L + 1, width, net, R, hR, ε, hε => by
    let K : Set (Fin (width 0) → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-R) R
    have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hK_mem : ∀ x : Fin (width 0) → ℝ, (∀ i, |x i| ≤ R) ↔ x ∈ K := by
      intro x
      simp only [K, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc, abs_le]
    have h0_mem : (0 : Fin (width 0) → ℝ) ∈ K :=
      (hK_mem 0).mp fun _ => by simpa using hR
    let lLast : Fin (L + 1) := Fin.last L
    let preAct : Fin (width lLast.succ) → (Fin (width 0) → ℝ) → ℝ :=
      fun o x =>
        (∑ j : Fin (width lLast.castSucc),
          net.weight lLast o j * net.init.eval x j) - net.bias lLast o
    have hpre_cont : ∀ o, Continuous (preAct o) := fun o =>
      (continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul (net.init.continuous_evalPrefix (Fin.last L) j)).sub continuous_const
    -- Uniform bound `B ≥ 0` on all pre-activations over the compact cube `K`
    have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ o, ∀ x ∈ K, |preAct o x| ≤ B := by
      have hex : ∀ o, ∃ B_o : ℝ, 0 ≤ B_o ∧ ∀ x ∈ K, |preAct o x| ≤ B_o := by
        intro o
        obtain ⟨x₀, _, hmax⟩ :=
          hK_compact.exists_isMaxOn ⟨0, h0_mem⟩ (continuous_abs.comp (hpre_cont o)).continuousOn
        exact ⟨|preAct o x₀|, abs_nonneg _, fun x hx => hmax hx⟩
      choose B_o hB0 hBle using hex
      refine ⟨∑ o, B_o o, Finset.sum_nonneg fun o _ => hB0 o, fun o x hx => ?_⟩
      exact (hBle o x hx).trans
        (Finset.single_le_sum (fun o' _ => hB0 o') (Finset.mem_univ o))
    obtain ⟨B, hB0, hBle⟩ := hbound
    let I : Set ℝ := Set.Icc (-(B + 1)) (B + 1)
    -- Step 1: Approximate each last-layer activation on `[-(B+1), B+1]` within `ε / 2`
    have hpoly_last : ∀ o : Fin (width lLast.succ),
        ∃ p : Polynomial ℝ, ∀ t ∈ I, |p.eval t - net.act lLast o t| < ε / 2 := fun o =>
      exists_poly_approx_of_continuous (net.act lLast o) (net.continuous_act lLast o)
        (-(B + 1)) (B + 1) (ε / 2) (half_pos hε)
    choose pLast hpLast using hpoly_last
    -- Step 2: Uniform continuity of each `pLast o` on `[-(B+1), B+1]` gives a common `δ ∈ (0, 1]`
    have huc_last : ∀ o : Fin (width lLast.succ),
        ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ I, ∀ v ∈ I, |u - v| < δ →
          |(pLast o).eval u - (pLast o).eval v| < ε / 2 := by
      intro o
      have huc : UniformContinuousOn (fun t => (pLast o).eval t) I :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          (Polynomial.continuous (pLast o)).continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (half_pos hε)
      exact ⟨δ, hδpos, fun u hu v hv huv => by
        simpa only [Real.dist_eq] using hδ u hu v hv (by simpa only [Real.dist_eq] using huv)⟩
    choose δ_o hδ_pos hδ_spec using huc_last
    have hδ_common : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ o, δ ≤ δ_o o := by
      refine ⟨Finset.univ.inf' Finset.univ_nonempty
          (fun x : Option (Fin (width lLast.succ)) =>
            match x with | none => (1 : ℝ) | some o => δ_o o),
        ?_, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro x _
        cases x with
        | none => norm_num
        | some o => exact hδ_pos o
      · exact Finset.inf'_le _ (Finset.mem_univ none)
      · intro o
        exact Finset.inf'_le _ (Finset.mem_univ (some o))
    obtain ⟨δ, hδ_pos', hδ_le1, hδ_le_o⟩ := hδ_common
    -- Step 3: Recursively approximate the first `L` layers within `δ / M_W`
    let M_W : ℝ := 1 + ∑ o : Fin (width lLast.succ),
      ∑ j : Fin (width lLast.castSucc), |net.weight lLast o j|
    have hMW_pos : 0 < M_W := by
      have hsum_nonneg :
          0 ≤ ∑ o : Fin (width lLast.succ),
            ∑ j : Fin (width lLast.castSucc), |net.weight lLast o j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    obtain ⟨actInit, hInit⟩ :=
      exists_polyNet_approx_contNet net.init R hR (δ / M_W) (div_pos hδ_pos' hMW_pos)
    let actFull : (l : Fin (L + 1)) → Fin (width l.succ) → Polynomial ℝ :=
      Fin.lastCases pLast actInit
    refine ⟨actFull, ?_⟩
    intro x hx o
    set pNet : PolyNet ℝ width := ⟨net.weight, net.bias, actFull⟩
    set pInit : PolyNet ℝ (fun l : Fin (L + 1) => width l.castSucc) :=
      ⟨net.init.weight, net.init.bias, actInit⟩
    have hpref_init : ∀ l : Fin (L + 1), pNet.evalPrefix x l.castSucc = pInit.evalPrefix x l := by
      intro l
      induction l using Fin.induction with
      | zero => rfl
      | succ l ih =>
        funext u
        have h1 := congrFun (pNet.evalPrefix_succ x l.castSucc) u
        have h2 := congrFun (pInit.evalPrefix_succ x l) u
        change pNet.evalPrefix x l.castSucc.succ u = pInit.evalPrefix x l.succ u
        rw [h1, h2, ih]
        simp [pNet, pInit, actFull, ContNet.init]
    rw [pNet.eval_polyRealize]
    have hpeval :
        pNet.eval x o =
          (pLast o).eval
            ((∑ j : Fin (width lLast.castSucc),
                net.weight lLast o j * pInit.eval x j) - net.bias lLast o) := by
      change pNet.evalPrefix x lLast.succ o = _
      rw [PolyNet.evalPrefix_succ, hpref_init (Fin.last L)]
      simp [pNet, actFull, lLast, PolyNet.eval]
    have hceval : net.eval x o = net.act lLast o (preAct o x) := by
      change net.evalPrefix x lLast.succ o = _
      rw [ContNet.evalPrefix_succ, ← net.evalPrefix_init x (Fin.last L)]
      rfl
    rw [hpeval, hceval]
    set z' : ℝ :=
      (∑ j : Fin (width lLast.castSucc), net.weight lLast o j * pInit.eval x j) - net.bias lLast o
    set z : ℝ := preAct o x
    have hz_in : z ∈ I := by
      have hz_abs : |z| ≤ B := hBle o x ((hK_mem x).mp hx)
      exact abs_le.mp (hz_abs.trans (by linarith))
    have hdiff_z : |z' - z| < δ := by
      have hsub :
          z' - z = ∑ j : Fin (width lLast.castSucc),
            net.weight lLast o j * (pInit.eval x j - net.init.eval x j) := by
        simp only [z', z, preAct, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
          ← mul_sub]
      rw [hsub]
      have hstep1 :
          |∑ j : Fin (width lLast.castSucc),
              net.weight lLast o j * (pInit.eval x j - net.init.eval x j)| ≤
            ∑ j : Fin (width lLast.castSucc),
              |net.weight lLast o j| * |pInit.eval x j - net.init.eval x j| := by
        calc |∑ j, net.weight lLast o j * (pInit.eval x j - net.init.eval x j)|
            ≤ ∑ j, |net.weight lLast o j * (pInit.eval x j - net.init.eval x j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |net.weight lLast o j| * |pInit.eval x j - net.init.eval x j| := by
              refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      have hstep2 :
          ∑ j : Fin (width lLast.castSucc),
              |net.weight lLast o j| * |pInit.eval x j - net.init.eval x j| ≤
            (∑ j : Fin (width lLast.castSucc), |net.weight lLast o j|) * (δ / M_W) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : |pInit.eval x j - net.init.eval x j| < δ / M_W :=
          (pInit.eval_polyRealize x j) ▸ hInit x hx j
        exact mul_le_mul_of_nonneg_left hj.le (abs_nonneg _)
      have hsum_lt_MW :
          ∑ j : Fin (width lLast.castSucc), |net.weight lLast o j| < M_W := by
        have hle :
            ∑ j : Fin (width lLast.castSucc), |net.weight lLast o j| ≤
              ∑ o' : Fin (width lLast.succ),
                ∑ j : Fin (width lLast.castSucc), |net.weight lLast o' j| :=
          Finset.single_le_sum
            (f := fun o' => ∑ j : Fin (width lLast.castSucc), |net.weight lLast o' j|)
            (fun o' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ o)
        linarith
      calc |∑ j, net.weight lLast o j * (pInit.eval x j - net.init.eval x j)|
          ≤ (∑ j, |net.weight lLast o j|) * (δ / M_W) := hstep1.trans hstep2
        _ < M_W * (δ / M_W) :=
            mul_lt_mul_of_pos_right hsum_lt_MW (div_pos hδ_pos' hMW_pos)
        _ = δ := mul_div_cancel₀ δ hMW_pos.ne'
    have hz'_in : z' ∈ I := by
      have hz_abs : |z| ≤ B := hBle o x ((hK_mem x).mp hx)
      have habs : |z'| ≤ B + 1 := by
        calc |z'| = |(z' - z) + z| := by ring_nf
          _ ≤ |z' - z| + |z| := abs_add_le _ _
          _ ≤ δ + B := add_le_add hdiff_z.le hz_abs
          _ ≤ B + 1 := by linarith
      exact abs_le.mp habs
    have h1 := hδ_spec o z' hz'_in z hz_in (lt_of_lt_of_le hdiff_z (hδ_le_o o))
    have h2 := hpLast o z hz_in
    calc |(pLast o).eval z' - net.act lLast o z|
        = |((pLast o).eval z' - (pLast o).eval z) +
            ((pLast o).eval z - net.act lLast o z)| := by ring_nf
      _ ≤ |(pLast o).eval z' - (pLast o).eval z| +
            |(pLast o).eval z - net.act lLast o z| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-! ### Section 4.2 Pseudo-Unit Invariance for General Activations (`main.tex:280-282`) -/

/-- **Why zeroing input weights fails (`main.tex:280-282`)**: a concrete 2-layer real network with
a pseudo-unit using the `Real.sigmoid` activation (where `sigmoid 0 = 1 / 2 ≠ 0`) whose incoming
edge weight is zeroed still alters the network output by `1 / 2 ≠ 0` when its outgoing weight is
`1`, showing why outgoing weights must be zeroed instead. -/
theorem zero_input_weights_insufficient :
    let origOut : ℝ → ℝ := fun x => Real.sigmoid x
    let withInputZeroedPseudo : ℝ → ℝ := fun x => Real.sigmoid x + 1 * Real.sigmoid (0 * x)
    ∀ x : ℝ, withInputZeroedPseudo x = origOut x + 1 / 2 ∧
      withInputZeroedPseudo x ≠ origOut x := by
  intro origOut withInputZeroedPseudo x
  have h : withInputZeroedPseudo x = origOut x + 1 / 2 := by
    simp [withInputZeroedPseudo, origOut, Real.sigmoid_zero, one_div]
  refine ⟨h, ?_⟩
  linarith

end ContinuousApprox

/-! ### Section 4.1 & Section 7 Complexity Counts (`main.tex:246, 259-270, 362-363`) -/

section ComplexityCounts

/-- Number of unit polynomial evaluations in the **nested** layer-by-layer schedule: each unit
`P_{l, j}` is evaluated once (`main.tex:268-270`). -/
def nestedEvalCount {L : ℕ} (width : Fin (L + 1) → ℕ) : ℕ :=
  ∑ l : Fin L, width l.succ

/-- Number of unit polynomial evaluations in the **naive expanded tree** where each unit at layer
`l` is recomputed independently for every path from layer `l` to the output layer
(`main.tex:246, 268-270`). -/
def expandedTreeEvalCount {L : ℕ} (width : Fin (L + 1) → ℕ) : ℕ :=
  ∑ l : Fin L, ∏ k ∈ Finset.univ.filter (fun k : Fin L => l.val ≤ k.val), width k.succ

/-- Total number of weighted edges across all dense layers (`main.tex:362-363`). -/
def connectionCount {L : ℕ} (width : Fin (L + 1) → ℕ) : ℕ :=
  ∑ l : Fin L, width l.castSucc * width l.succ

/-- Whenever all layer widths are nonzero, nested evaluation never performs more unit polynomial
evaluations than naive expanded-tree evaluation (`main.tex:268-270`). -/
theorem nestedEvalCount_le_expandedTreeEvalCount {L : ℕ} (width : Fin (L + 1) → ℕ)
    (hpos : ∀ l : Fin L, 1 ≤ width l.succ) :
    nestedEvalCount width ≤ expandedTreeEvalCount width := by
  refine Finset.sum_le_sum fun l _ => ?_
  set S := Finset.univ.filter (fun k : Fin L => l.val ≤ k.val)
  have hl : l ∈ S := by simp [S]
  rw [← Finset.mul_prod_erase S _ hl]
  have hprod_ge : 1 ≤ ∏ k ∈ S.erase l, width k.succ :=
    Finset.one_le_prod fun k _ => hpos k
  exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hprod_ge)

/-- **Strict Redundancy Elimination (`main.tex:246, 268-270`)**: if all layer widths are at least
`1` and there is a hidden layer `l₁` followed by a layer `l₂` (`l₁ < l₂`) of width at least `2`,
then nesting strictly reduces the number of polynomial evaluations. -/
theorem nestedEvalCount_lt_expandedTreeEvalCount {L : ℕ} (width : Fin (L + 1) → ℕ)
    (hpos : ∀ l : Fin L, 1 ≤ width l.succ)
    {l₁ l₂ : Fin L} (hlt : l₁.val < l₂.val) (hw2 : 2 ≤ width l₂.succ) :
    nestedEvalCount width < expandedTreeEvalCount width := by
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨l₁, Finset.mem_univ l₁, ?_⟩
  · set S := Finset.univ.filter (fun k : Fin L => l.val ≤ k.val)
    have hl : l ∈ S := by simp [S]
    rw [← Finset.mul_prod_erase S _ hl]
    exact Nat.le_mul_of_pos_right _
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.one_le_prod fun k _ => hpos k))
  · set S := Finset.univ.filter (fun k : Fin L => l₁.val ≤ k.val)
    have hl₁ : l₁ ∈ S := by simp [S]
    have hl₂ : l₂ ∈ S.erase l₁ := by
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.ne_of_gt hlt, hlt.le⟩
    rw [← Finset.mul_prod_erase S _ hl₁, ← Finset.mul_prod_erase (S.erase l₁) _ hl₂]
    have hrest : 1 ≤ ∏ k ∈ (S.erase l₁).erase l₂, width k.succ :=
      Finset.one_le_prod fun k _ => hpos k
    have hge2 : 2 ≤ width l₂.succ * ∏ k ∈ (S.erase l₁).erase l₂, width k.succ :=
      hw2.trans (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hrest))
    have hw1 : 1 ≤ width l₁.succ := hpos l₁
    nlinarith

/-- On the Figure 4 example network (`width = ![2, 2, 2, 1]`, `main.tex:246`), nesting evaluates
each of the 5 units once (`nestedEvalCount = 5`), whereas the expanded formula evaluates `P₁₁` and
`P₁₂` twice (`expandedTreeEvalCount = 7`). -/
theorem exampleTwoHiddenNet_evalCounts :
    nestedEvalCount (![2, 2, 2, 1] : Fin 4 → ℕ) = 5 ∧
      expandedTreeEvalCount (![2, 2, 2, 1] : Fin 4 → ℕ) = 7 := by
  decide

/-- **Quadratic Dense Connection Bound (`main.tex:362-363`)**: if every layer has at most `W`
neurons, the total number of weighted connections across `L` dense layers is at most `L * W ^ 2`. -/
theorem connectionCount_le_quadratic {L : ℕ} (width : Fin (L + 1) → ℕ) {W : ℕ}
    (hW : ∀ l : Fin (L + 1), width l ≤ W) :
    connectionCount width ≤ L * W ^ 2 := by
  calc connectionCount width
      = ∑ l : Fin L, width l.castSucc * width l.succ := rfl
    _ ≤ ∑ _l : Fin L, W ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [sq]
        exact Nat.mul_le_mul (hW l.castSucc) (hW l.succ)
    _ = L * W ^ 2 := by simp

end ComplexityCounts

end Papers.arxiv_2104_00863
