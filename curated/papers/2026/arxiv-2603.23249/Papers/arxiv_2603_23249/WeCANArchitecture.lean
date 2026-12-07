module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.NeuralWeCAN
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Canonical Neural Network Instantiation of the WeCAN Architecture

Formalization of the end-to-end Stage-I WeCAN neural architecture on canonical
`PaperLib` neural network and transformer carriers (`NeuralNetwork.AffineLayer`,
`NeuralNetwork.ANNChain`, `NeuralNetwork.AttentionHead`, `NeuralNetwork.MultiHeadAttention`,
`Real.gelu`, and `Real.sigmoid`), together with arbitrary-dimension compatibility separation,
end-to-end differentiability, and REINFORCE policy gradient instantiation (Sections 4.3–4.4 and
Appendix F.1–F.2 of Zhou, Zou, Zhou, Sun, and Wen, `arXiv:2603.23249v2`,
`https://arxiv.org/abs/2603.23249v2`):

1. **Differentiability of canonical neural building blocks**:
   `differentiable_affineLayer_eval`, `differentiableAt_affineLayer_eval_comp`,
   `differentiable_gelu`, `differentiable_sigmoid`, `differentiable_annChain_realize`,
   `DifferentiableANNChainAt`, and `differentiableAt_annChain_realize_comp`.
2. **Initial raw feature extraction and GELU MLP embeddings**:
   `rawTaskFeature`, `rawPoolFeature`, `compatMatrix`, `initTaskEmbed`, `initPoolEmbed`.
3. **Multi-head WeCA, LDDGNN layer, and alternating encoder blocks**:
   `wecaHead`, `wecaHead_eq_weca_of_bias_zero`, `multiHeadWeCA`, `multiHeadWeCAPools`,
   `lddgnnLayerANN`, `WeCANEncoderBlock`, `WeCANEncoderBlock.eval`, and `wecanEncode`.
4. **Canonical decoder and full forward pass with automatic skip positivity**:
   `decoderTaskPoolScoreANN`, `decoderSkipParamsANN`, `isPositive_decoderSkipParamsANN`,
   `WeCANModel`, `wecanForward`, and `isPositive_wecanForward_skip`.
5. **Arbitrary-dimension compatibility separation**:
   `weca_separates_wecaInside_general` for arbitrary index types, dimensions, and projections.
6. **Modular and end-to-end differentiability, REINFORCE policy gradients, and non-vacuity**:
   `DifferentiableWeCANModelAt`, `differentiableAt_scaledDotLogits`, `differentiableAt_wecaHead`,
   `differentiableAt_multiHeadWeCA`, `differentiableAt_multiHeadWeCAPools`,
   `differentiableAt_lddAttentionHead`, `differentiableAt_lddgnnLayerANN`,
   `differentiableAt_wecanEncoderBlock_eval`, `differentiableAt_wecanEncode`,
   `differentiableAt_initTaskEmbed`, `differentiableAt_initPoolEmbed`,
   `differentiableAt_decoderTaskPoolScoreANN`, `differentiableAt_decoderSkipParamsANN`,
   `differentiableAt_wecanForward`, `reinforce_gradient_wecan`,
   `reinforce_gradient_wecan_batch`, and `exists_nontrivial_wecanModel`.

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 4.3 (line 774) & Appendix F.2 (line 1862): `rawTaskFeature`, `rawPoolFeature`,
    `compatMatrix`, `initTaskEmbed`, `initPoolEmbed`.
  - Section 4.3 (lines 776–789): `wecaHead`, `wecaHead_eq_weca_of_bias_zero`, `multiHeadWeCA`,
    `multiHeadWeCAPools`, `weca_separates_wecaInside_general`.
  - Section 4.3 (lines 790–802) & Appendix F.1–F.2 (lines 1815–1862): `lddgnnLayerANN`,
    `WeCANEncoderBlock`, `WeCANEncoderBlock.eval`, `wecanEncode`.
  - Section 4.3 (lines 803–810) & Appendix F.2 (line 1862): `decoderTaskPoolScoreANN`,
    `decoderSkipParamsANN`, `isPositive_decoderSkipParamsANN`, `WeCANModel`, `wecanForward`,
    `isPositive_wecanForward_skip`.
  - Section 4.4 (lines 811–828): `DifferentiableWeCANModelAt`, `differentiableAt_wecaHead`,
    `differentiableAt_multiHeadWeCA`, `differentiableAt_multiHeadWeCAPools`,
    `differentiableAt_lddAttentionHead`, `differentiableAt_lddgnnLayerANN`,
    `differentiableAt_decoderTaskPoolScoreANN`, `differentiableAt_decoderSkipParamsANN`,
    `differentiableAt_wecanForward`, `reinforce_gradient_wecan`, `reinforce_gradient_wecan_batch`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset

section CanonicalDifferentiability

/-- Every fixed `NeuralNetwork.AffineLayer m n` defines a globally differentiable map
`(Fin m → ℝ) → (Fin n → ℝ)`. -/
theorem differentiable_affineLayer_eval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    Differentiable ℝ L.eval := by
  refine differentiable_pi.mpr fun i ↦ ?_
  have hEq : (fun x : Fin m → ℝ ↦ L.eval x i) =
      fun x ↦ (∑ j : Fin m, L.weight i j * x j) + L.bias i := by
    ext x
    simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  rw [hEq]
  refine (Differentiable.fun_sum fun j _ ↦ ?_).add (differentiable_const _)
  exact (differentiable_const _).mul (differentiable_apply j)

/-- Pointwise differentiability of a parameter-dependent affine layer evaluation
`θ' ↦ (L θ').eval (x θ')` at `θ`. -/
theorem differentiableAt_affineLayer_eval_comp {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {m n : ℕ} {L : Θ → NeuralNetwork.AffineLayer m n}
    {x : Θ → Fin m → ℝ} {θ : Θ}
    (hW : ∀ i j, DifferentiableAt ℝ (fun θ' ↦ (L θ').weight i j) θ)
    (hb : ∀ i, DifferentiableAt ℝ (fun θ' ↦ (L θ').bias i) θ)
    (hx : DifferentiableAt ℝ x θ) :
    DifferentiableAt ℝ (fun θ' ↦ (L θ').eval (x θ')) θ := by
  refine differentiableAt_pi.mpr fun i ↦ ?_
  have hEq : (fun θ' ↦ (L θ').eval (x θ') i) =
      fun θ' ↦ (∑ j : Fin m, (L θ').weight i j * x θ' j) + (L θ').bias i := by
    ext θ'
    simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  rw [hEq]
  refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).add (hb i)
  exact (hW i j).mul ((differentiableAt_pi.mp hx) j)

/-- `Real.gelu` is globally differentiable on `ℝ`, derived from `Real.hasDerivAt_gelu`. -/
theorem differentiable_gelu : Differentiable ℝ Real.gelu :=
  fun x ↦ (Real.hasDerivAt_gelu x).differentiableAt

/-- `Real.sigmoid` is globally differentiable on `ℝ`, derived from `analyticAt_sigmoid`. -/
theorem differentiable_sigmoid : Differentiable ℝ Real.sigmoid :=
  fun x ↦ (_root_.analyticAt_sigmoid (x := x)).differentiableAt

/-- Realization of any `NeuralNetwork.ANNChain m n` with a differentiable scalar activation
`act : ℝ → ℝ` is globally differentiable on `Fin m → ℝ`. -/
theorem differentiable_annChain_realize {m n : ℕ} (net : NeuralNetwork.ANNChain m n)
    {act : ℝ → ℝ} (hact : Differentiable ℝ act) :
    Differentiable ℝ (net.realize act) := by
  induction net with
  | single L =>
    exact differentiable_affineLayer_eval L
  | @cons _ k _ head tail ih =>
    have hactVec : Differentiable ℝ (NeuralNetwork.multidimAct act (d := k)) :=
      differentiable_pi.mpr fun i ↦ hact.comp (differentiable_apply i)
    exact ih.comp (hactVec.comp (differentiable_affineLayer_eval head))

/-- Parameter-wise differentiability predicate at `θ` for a family of affine layers
`L : Θ → NeuralNetwork.AffineLayer m n`. -/
@[expose] def DifferentiableAffineLayerAt {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {m n : ℕ} (L : Θ → NeuralNetwork.AffineLayer m n) (θ : Θ) : Prop :=
  (∀ i j, DifferentiableAt ℝ (fun θ' ↦ (L θ').weight i j) θ) ∧
    (∀ i, DifferentiableAt ℝ (fun θ' ↦ (L θ').bias i) θ)

/-- Definitional characterization of `DifferentiableAffineLayerAt`. -/
@[simp, grind =] theorem differentiableAffineLayerAt_iff {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {m n : ℕ} (L : Θ → NeuralNetwork.AffineLayer m n) (θ : Θ) :
    DifferentiableAffineLayerAt L θ ↔
      (∀ i j, DifferentiableAt ℝ (fun θ' ↦ (L θ').weight i j) θ) ∧
        (∀ i, DifferentiableAt ℝ (fun θ' ↦ (L θ').bias i) θ) :=
  .rfl

/-- Depth-indexed recursive helper defining parameter-wise differentiability of a family of
feedforward chains `net : Θ → NeuralNetwork.ANNChain m n` at `θ`. -/
@[expose] def DifferentiableANNChainAtAux {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] :
    ℕ → {m n : ℕ} → (Θ → NeuralNetwork.ANNChain m n) → Θ → Prop
  | 0, _, _, _, _ => False
  | d + 1, m, n, net, θ =>
    (∃ L : Θ → NeuralNetwork.AffineLayer m n,
      net = (fun θ' ↦ .single (L θ')) ∧ DifferentiableAffineLayerAt L θ) ∨
    (∃ (k : ℕ) (head : Θ → NeuralNetwork.AffineLayer m k)
        (tail : Θ → NeuralNetwork.ANNChain k n),
      net = (fun θ' ↦ .cons (head θ') (tail θ')) ∧
        DifferentiableAffineLayerAt head θ ∧ DifferentiableANNChainAtAux d tail θ)

/-- Recursive parameter-wise differentiability predicate at `θ` for a family of feedforward
chains `net : Θ → NeuralNetwork.ANNChain m n`. -/
@[expose] def DifferentiableANNChainAt {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {m n : ℕ} (net : Θ → NeuralNetwork.ANNChain m n) (θ : Θ) : Prop :=
  DifferentiableANNChainAtAux (net θ).length net θ

/-- Characterization of `DifferentiableANNChainAt` on single-layer chains. -/
@[simp] theorem differentiableANNChainAt_single_iff {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {m n : ℕ} (L : Θ → NeuralNetwork.AffineLayer m n) (θ : Θ) :
    DifferentiableANNChainAt (fun θ' ↦ NeuralNetwork.ANNChain.single (L θ')) θ ↔
      DifferentiableAffineLayerAt L θ := by
  simp only [DifferentiableANNChainAt, NeuralNetwork.ANNChain.length_single,
    DifferentiableANNChainAtAux]
  constructor
  · rintro (⟨L', hEq, hL'⟩ | ⟨_, _, _, hEq, _⟩)
    · have hL : L = L' := funext fun θ' ↦ NeuralNetwork.ANNChain.single.inj (congrFun hEq θ')
      rwa [hL]
    · exact absurd (congrFun hEq θ) (by simp)
  · intro hL
    exact Or.inl ⟨L, rfl, hL⟩

/-- Characterization of `DifferentiableANNChainAt` on prepended chains `cons head tail`. -/
@[simp] theorem differentiableANNChainAt_cons_iff {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {m k n : ℕ} (head : Θ → NeuralNetwork.AffineLayer m k)
    (tail : Θ → NeuralNetwork.ANNChain k n) (θ : Θ) :
    DifferentiableANNChainAt (fun θ' ↦ NeuralNetwork.ANNChain.cons (head θ') (tail θ')) θ ↔
      DifferentiableAffineLayerAt head θ ∧ DifferentiableANNChainAt tail θ := by
  simp only [DifferentiableANNChainAt, NeuralNetwork.ANNChain.length_cons,
    DifferentiableANNChainAtAux]
  constructor
  · rintro (⟨_, hEq, _⟩ | ⟨k', head', tail', hEq, hhead', htail'⟩)
    · exact absurd (congrFun hEq θ) (by simp)
    · have h0 := congrFun hEq θ
      injection h0 with _ hk _ _
      subst hk
      have hhead : head = head' := funext fun θ' ↦ by
        have h1 := congrFun hEq θ'
        injection h1
      have htail : tail = tail' := funext fun θ' ↦ by
        have h1 := congrFun hEq θ'
        injection h1
      subst hhead htail
      exact ⟨hhead', htail'⟩
  · rintro ⟨hhead, htail⟩
    exact Or.inr ⟨k, head, tail, rfl, hhead, htail⟩

private theorem differentiableAt_annChain_realize_comp_aux {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {act : ℝ → ℝ} (hact : Differentiable ℝ act) :
    ∀ (d : ℕ) {m n : ℕ} {net : Θ → NeuralNetwork.ANNChain m n} {x : Θ → Fin m → ℝ} {θ : Θ},
      DifferentiableANNChainAtAux d net θ →
      DifferentiableAt ℝ x θ →
      DifferentiableAt ℝ (fun θ' ↦ (net θ').realize act (x θ')) θ
  | 0, _, _, _, _, _, h, _ => False.elim h
  | d + 1, _, _, net, x, θ, h, hx => by
    rcases h with ⟨L, hEq, hL⟩ | ⟨k, head, tail, hEq, hhead, htail⟩
    · have hFun : (fun θ' ↦ (net θ').realize act (x θ')) = fun θ' ↦ (L θ').eval (x θ') := by
        ext θ'; rw [congrFun hEq θ']; rfl
      rw [hFun]
      exact differentiableAt_affineLayer_eval_comp hL.1 hL.2 hx
    · have hFun : (fun θ' ↦ (net θ').realize act (x θ')) =
          fun θ' ↦ (tail θ').realize act (NeuralNetwork.multidimAct act ((head θ').eval (x θ')))
            := by
        ext θ'; rw [congrFun hEq θ']; rfl
      rw [hFun]
      have h1 : DifferentiableAt ℝ (fun θ' ↦ (head θ').eval (x θ')) θ :=
        differentiableAt_affineLayer_eval_comp hhead.1 hhead.2 hx
      have h2 : DifferentiableAt ℝ
          (fun θ' ↦ NeuralNetwork.multidimAct act ((head θ').eval (x θ'))) θ :=
        differentiableAt_pi.mpr fun i ↦
          (hact ((head θ).eval (x θ) i)).comp θ ((differentiableAt_pi.mp h1) i)
      exact differentiableAt_annChain_realize_comp_aux hact d htail h2

/-- Pointwise differentiability of a parameter-dependent `NeuralNetwork.ANNChain` realization
`θ' ↦ (net θ').realize act (x θ')` at `θ`. -/
theorem differentiableAt_annChain_realize_comp {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {m n : ℕ} {net : Θ → NeuralNetwork.ANNChain m n} {act : ℝ → ℝ}
    (hact : Differentiable ℝ act) {x : Θ → Fin m → ℝ} {θ : Θ}
    (hnet : DifferentiableANNChainAt net θ) (hx : DifferentiableAt ℝ x θ) :
    DifferentiableAt ℝ (fun θ' ↦ (net θ').realize act (x θ')) θ :=
  differentiableAt_annChain_realize_comp_aux hact (net θ).length hnet hx

end CanonicalDifferentiability

section FeatureExtractionAndEmbeddings

/-- Raw task feature vector `(t(v), ρ(v)) ∈ ℝ^{1 + r}` with coordinate `0` equal to `P.baseTime v`
and coordinate `k + 1` equal to `P.demand v k`. -/
@[expose] def rawTaskFeature {V C : Type*} {r : ℕ} (P : Problem V C r) (v : V)
    (i : Fin (1 + r)) : ℝ :=
  if hi : i.1 = 0 then P.baseTime v else P.demand v ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `rawTaskFeature`. -/
lemma rawTaskFeature_def {V C : Type*} {r : ℕ} (P : Problem V C r) (v : V) :
    rawTaskFeature P v = fun i : Fin (1 + r) ↦
      if hi : i.1 = 0 then P.baseTime v else P.demand v ⟨i.1 - 1, by omega⟩ :=
  rfl

/-- Coordinate `0` of `rawTaskFeature P v` is `P.baseTime v`. -/
@[simp, grind =] theorem rawTaskFeature_zero {V C : Type*} {r : ℕ} (P : Problem V C r) (v : V) :
    rawTaskFeature P v 0 = P.baseTime v :=
  rfl

/-- Coordinate `k + 1` of `rawTaskFeature P v` is `P.demand v k`. -/
@[simp, grind =] theorem rawTaskFeature_succ {V C : Type*} {r : ℕ} (P : Problem V C r)
    (v : V) (k : Fin r) :
    rawTaskFeature P v ⟨k.1 + 1, by omega⟩ = P.demand v k :=
  rfl

/-- Raw resource pool feature vector `λ(c) ∈ ℝ^r` given by `P.capacity c`. -/
@[expose] def rawPoolFeature {V C : Type*} {r : ℕ} (P : Problem V C r) (c : C)
    (l : Fin r) : ℝ :=
  P.capacity c l

/-- Definitional unfolding of `rawPoolFeature`. -/
lemma rawPoolFeature_def {V C : Type*} {r : ℕ} (P : Problem V C r) (c : C) :
    rawPoolFeature P c = fun l : Fin r ↦ P.capacity c l :=
  rfl

/-- Coordinate evaluation of `rawPoolFeature`. -/
@[simp, grind =] theorem rawPoolFeature_apply {V C : Type*} {r : ℕ} (P : Problem V C r)
    (c : C) (l : Fin r) :
    rawPoolFeature P c l = P.capacity c l :=
  rfl

/-- Compatibility matrix `K_acc(v, c) = P.compat v c` extracted from `P`. -/
@[expose] def compatMatrix {V C : Type*} {r : ℕ} (P : Problem V C r) (v : V) (c : C) : ℝ :=
  P.compat v c

/-- Definitional unfolding of `compatMatrix`. -/
lemma compatMatrix_def {V C : Type*} {r : ℕ} (P : Problem V C r) :
    compatMatrix P = fun v c ↦ P.compat v c :=
  rfl

/-- Pointwise evaluation of `compatMatrix`. -/
@[simp, grind =] theorem compatMatrix_apply {V C : Type*} {r : ℕ} (P : Problem V C r)
    (v : V) (c : C) :
    compatMatrix P v c = P.compat v c :=
  rfl

/-- Initial task embedding `h_v^{(0)} = GELU(MLP_task(x_v))` applying `Real.gelu` to each
coordinate of `taskMLP.realize Real.gelu (xTask v)` (Appendix F.2). -/
@[expose] noncomputable def initTaskEmbed {V : Type*} {r d : ℕ}
    (taskMLP : NeuralNetwork.ANNChain (1 + r) d) (xTask : V → Fin (1 + r) → ℝ)
    (v : V) : Fin d → ℝ :=
  fun i ↦ Real.gelu (taskMLP.realize Real.gelu (xTask v) i)

/-- Definitional unfolding of `initTaskEmbed`. -/
lemma initTaskEmbed_def {V : Type*} {r d : ℕ}
    (taskMLP : NeuralNetwork.ANNChain (1 + r) d) (xTask : V → Fin (1 + r) → ℝ) :
    initTaskEmbed taskMLP xTask = fun v i ↦ Real.gelu (taskMLP.realize Real.gelu (xTask v) i) :=
  rfl

/-- Pointwise evaluation of `initTaskEmbed`. -/
@[simp, grind =] theorem initTaskEmbed_apply {V : Type*} {r d : ℕ}
    (taskMLP : NeuralNetwork.ANNChain (1 + r) d) (xTask : V → Fin (1 + r) → ℝ) (v : V) :
    initTaskEmbed taskMLP xTask v = fun i ↦ Real.gelu (taskMLP.realize Real.gelu (xTask v) i) :=
  rfl

/-- Initial pool embedding `z_c^{(0)} = GELU(MLP_pool(x_c))` applying `Real.gelu` to each
coordinate of `poolMLP.realize Real.gelu (xPool c)` (Appendix F.2). -/
@[expose] noncomputable def initPoolEmbed {C : Type*} {r d : ℕ}
    (poolMLP : NeuralNetwork.ANNChain r d) (xPool : C → Fin r → ℝ)
    (c : C) : Fin d → ℝ :=
  fun i ↦ Real.gelu (poolMLP.realize Real.gelu (xPool c) i)

/-- Definitional unfolding of `initPoolEmbed`. -/
lemma initPoolEmbed_def {C : Type*} {r d : ℕ}
    (poolMLP : NeuralNetwork.ANNChain r d) (xPool : C → Fin r → ℝ) :
    initPoolEmbed poolMLP xPool = fun c i ↦ Real.gelu (poolMLP.realize Real.gelu (xPool c) i) :=
  rfl

/-- Pointwise evaluation of `initPoolEmbed`. -/
@[simp, grind =] theorem initPoolEmbed_apply {C : Type*} {r d : ℕ}
    (poolMLP : NeuralNetwork.ANNChain r d) (xPool : C → Fin r → ℝ) (c : C) :
    initPoolEmbed poolMLP xPool c = fun i ↦ Real.gelu (poolMLP.realize Real.gelu (xPool c) i) :=
  rfl

end FeatureExtractionAndEmbeddings

section EncoderArchitecture

/-- Single-head `WeCA` instantiated on a canonical `NeuralNetwork.AttentionHead d d' d'` via
`wecaOfQKV`. -/
@[expose] noncomputable def wecaHead {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ}
    (head : NeuralNetwork.AttentionHead d d' d') (H : ιV → Fin d → ℝ)
    (Z : ιC → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) (v : ιV) (j : Fin d') : ℝ :=
  wecaOfQKV (fun v' ↦ head.wq.eval (H v')) (fun c' ↦ head.wk.eval (Z c'))
    (fun c' ↦ head.wv.eval (Z c')) Kacc v j

/-- Definitional unfolding of `wecaHead`. -/
lemma wecaHead_def {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ}
    (head : NeuralNetwork.AttentionHead d d' d') (H : ιV → Fin d → ℝ)
    (Z : ιC → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) :
    wecaHead head H Z Kacc =
      wecaOfQKV (fun v' ↦ head.wq.eval (H v')) (fun c' ↦ head.wk.eval (Z c'))
        (fun c' ↦ head.wv.eval (Z c')) Kacc :=
  rfl

private lemma affineLayer_eval_eq_linearProj_of_bias_zero {ι : Type*} {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (hb : L.bias = 0) (X : ι → Fin m → ℝ) :
    (fun i ↦ L.eval (X i)) = linearProj X (fun k j ↦ L.weight j k) := by
  ext i j
  simp [NeuralNetwork.AffineLayer.eval_apply, hb, Matrix.mulVec, dotProduct, mul_comm]

/-- When `head.wq`, `head.wk`, and `head.wv` have zero bias vectors, `wecaHead` agrees identically
with `weca` applied to the transposed weight matrices. -/
theorem wecaHead_eq_weca_of_bias_zero {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ}
    (head : NeuralNetwork.AttentionHead d d' d') (H : ιV → Fin d → ℝ)
    (Z : ιC → Fin d → ℝ) (Kacc : ιV → ιC → ℝ)
    (hbq : head.wq.bias = 0) (hbk : head.wk.bias = 0) (hbv : head.wv.bias = 0) :
    wecaHead head H Z Kacc =
      weca H Z Kacc (fun k j ↦ head.wq.weight j k) (fun k j ↦ head.wk.weight j k)
        (fun k j ↦ head.wv.weight j k) := by
  rw [wecaHead_def, weca_def,
    affineLayer_eval_eq_linearProj_of_bias_zero head.wq hbq H,
    affineLayer_eval_eq_linearProj_of_bias_zero head.wk hbk Z,
    affineLayer_eval_eq_linearProj_of_bias_zero head.wv hbv Z]

/-- Multi-head `WeCA` task update with residual connection
`H v + mha.wo.eval (concatHeads ...)`. -/
@[expose] noncomputable def multiHeadWeCA {ιV ιC : Type*} [Fintype ιC] {nHead d dHead : ℕ}
    (mha : NeuralNetwork.MultiHeadAttention nHead d dHead dHead) (H : ιV → Fin d → ℝ)
    (Z : ιC → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) (v : ιV) : Fin d → ℝ :=
  H v + mha.wo.eval (concatHeads fun j l ↦ wecaHead (mha.heads j) H Z Kacc v l)

/-- Definitional unfolding of `multiHeadWeCA`. -/
lemma multiHeadWeCA_def {ιV ιC : Type*} [Fintype ιC] {nHead d dHead : ℕ}
    (mha : NeuralNetwork.MultiHeadAttention nHead d dHead dHead) (H : ιV → Fin d → ℝ)
    (Z : ιC → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) :
    multiHeadWeCA mha H Z Kacc = fun v ↦
      H v + mha.wo.eval (concatHeads fun j l ↦ wecaHead (mha.heads j) H Z Kacc v l) :=
  rfl

/-- Symmetric multi-head `WeCA` pool update using transposed compatibility `Kaccᵀ`. -/
@[expose] noncomputable def multiHeadWeCAPools {ιV ιC : Type*} [Fintype ιV] {nHead d dHead : ℕ}
    (mha : NeuralNetwork.MultiHeadAttention nHead d dHead dHead) (Z : ιC → Fin d → ℝ)
    (H : ιV → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) (c : ιC) : Fin d → ℝ :=
  multiHeadWeCA mha Z H (fun c' v' ↦ Kacc v' c') c

/-- Definitional unfolding of `multiHeadWeCAPools`. -/
lemma multiHeadWeCAPools_def {ιV ιC : Type*} [Fintype ιV] {nHead d dHead : ℕ}
    (mha : NeuralNetwork.MultiHeadAttention nHead d dHead dHead) (Z : ιC → Fin d → ℝ)
    (H : ιV → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) :
    multiHeadWeCAPools mha Z H Kacc =
      multiHeadWeCA mha Z H (fun c' v' ↦ Kacc v' c') :=
  rfl

/-- Full LDDGNN layer built from canonical `NeuralNetwork.AttentionHead` modules, LDD-masked and
LDD-biased attention `lddAttentionHead`, output projection `wo`, residual connection, and a
feedforward `NeuralNetwork.ANNChain` with `Real.gelu` activations. -/
@[expose] noncomputable def lddgnnLayerANN {V : Type*} [Fintype V] {nHead Dmax d dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (heads : Fin nHead → NeuralNetwork.AttentionHead d dHead dHead)
    (wo : NeuralNetwork.AffineLayer (nHead * dHead) d)
    (biasTable : Fin (2 * Dmax + 1) → ℝ)
    (ffn : NeuralNetwork.ANNChain d d)
    (h : V → Fin d → ℝ) (v : V) : Fin d → ℝ :=
  let hHat : Fin d → ℝ := h v + wo.eval (concatHeads fun j l ↦
    ∑ w : V, lddAttentionHead hn hD D j
      (fun v' ↦ (heads j).wq.eval (h v'))
      (fun w' ↦ (heads j).wk.eval (h w'))
      biasTable v w * (heads j).wv.eval (h w) l)
  hHat + ffn.realize Real.gelu hHat

/-- Definitional unfolding of `lddgnnLayerANN`. -/
lemma lddgnnLayerANN_def {V : Type*} [Fintype V] {nHead Dmax d dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (heads : Fin nHead → NeuralNetwork.AttentionHead d dHead dHead)
    (wo : NeuralNetwork.AffineLayer (nHead * dHead) d)
    (biasTable : Fin (2 * Dmax + 1) → ℝ)
    (ffn : NeuralNetwork.ANNChain d d)
    (h : V → Fin d → ℝ) :
    lddgnnLayerANN hn hD D heads wo biasTable ffn h = fun v ↦
      let hHat : Fin d → ℝ := h v + wo.eval (concatHeads fun j l ↦
        ∑ w : V, lddAttentionHead hn hD D j
          (fun v' ↦ (heads j).wq.eval (h v'))
          (fun w' ↦ (heads j).wk.eval (h w'))
          biasTable v w * (heads j).wv.eval (h w) l)
      hHat + ffn.realize Real.gelu hHat :=
  rfl

/-- One alternating WeCAN encoder block combining a task-updating `MultiHeadAttention` WeCA layer,
an LDDGNN layer (`lddMHA`, `biasTable`, `ffn`), and a pool-updating `MultiHeadAttention` WeCA
layer. -/
@[ext] structure WeCANEncoderBlock (nHead Dmax dHead : ℕ) where
  /-- Multi-head attention projections for the LDDGNN sub-layer. -/
  lddMHA : NeuralNetwork.MultiHeadAttention nHead (nHead * dHead) dHead dHead
  /-- Learnable bias table indexed by folded longest directed distance in `Fin (2 * Dmax + 1)`. -/
  biasTable : Fin (2 * Dmax + 1) → ℝ
  /-- Feedforward MLP sub-layer in the LDDGNN residual block. -/
  ffn : NeuralNetwork.ANNChain (nHead * dHead) (nHead * dHead)
  /-- Task-updating multi-head `WeCA` layer. -/
  taskWeCA : NeuralNetwork.MultiHeadAttention nHead (nHead * dHead) dHead dHead
  /-- Pool-updating multi-head `WeCA` layer. -/
  poolWeCA : NeuralNetwork.MultiHeadAttention nHead (nHead * dHead) dHead dHead

/-- Evaluate a single `WeCANEncoderBlock` on task embeddings `H` and pool embeddings `Z`:
updates `H` via `taskWeCA` followed by `lddgnnLayerANN`, then updates `Z` via `poolWeCA`. -/
@[expose] noncomputable def WeCANEncoderBlock.eval {V C : Type*} [Fintype V] [Fintype C]
    {nHead Dmax dHead : ℕ} (block : WeCANEncoderBlock nHead Dmax dHead)
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (Kacc : V → C → ℝ)
    (H : V → Fin (nHead * dHead) → ℝ) (Z : C → Fin (nHead * dHead) → ℝ) :
    (V → Fin (nHead * dHead) → ℝ) × (C → Fin (nHead * dHead) → ℝ) :=
  let H₁ := multiHeadWeCA block.taskWeCA H Z Kacc
  let H₂ := lddgnnLayerANN hn hD D block.lddMHA.heads block.lddMHA.wo
    block.biasTable block.ffn H₁
  let Z' := multiHeadWeCAPools block.poolWeCA Z H₂ Kacc
  (H₂, Z')

/-- Definitional unfolding of `WeCANEncoderBlock.eval`. -/
lemma WeCANEncoderBlock.eval_def {V C : Type*} [Fintype V] [Fintype C]
    {nHead Dmax dHead : ℕ} (block : WeCANEncoderBlock nHead Dmax dHead)
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (Kacc : V → C → ℝ)
    (H : V → Fin (nHead * dHead) → ℝ) (Z : C → Fin (nHead * dHead) → ℝ) :
    block.eval hn hD D Kacc H Z =
      let H₁ := multiHeadWeCA block.taskWeCA H Z Kacc
      let H₂ := lddgnnLayerANN hn hD D block.lddMHA.heads block.lddMHA.wo
        block.biasTable block.ffn H₁
      let Z' := multiHeadWeCAPools block.poolWeCA Z H₂ Kacc
      (H₂, Z') :=
  rfl

/-- Multi-layer WeCAN encoder folding a sequence of `WeCANEncoderBlock` layers over initial
task and pool embeddings `(H₀, Z₀)`. -/
@[expose] noncomputable def wecanEncode {V C : Type*} [Fintype V] [Fintype C]
    {nHead Dmax dHead : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (blocks : List (WeCANEncoderBlock nHead Dmax dHead))
    (Kacc : V → C → ℝ)
    (H₀ : V → Fin (nHead * dHead) → ℝ)
    (Z₀ : C → Fin (nHead * dHead) → ℝ) :
    (V → Fin (nHead * dHead) → ℝ) × (C → Fin (nHead * dHead) → ℝ) :=
  blocks.foldl (fun hz block ↦ block.eval hn hD D Kacc hz.1 hz.2) (H₀, Z₀)

/-- Evaluating `wecanEncode` on an empty block list returns `(H₀, Z₀)`. -/
@[simp, grind =] theorem wecanEncode_nil {V C : Type*} [Fintype V] [Fintype C]
    {nHead Dmax dHead : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (Kacc : V → C → ℝ) (H₀ : V → Fin (nHead * dHead) → ℝ)
    (Z₀ : C → Fin (nHead * dHead) → ℝ) :
    wecanEncode hn hD D [] Kacc H₀ Z₀ = (H₀, Z₀) :=
  rfl

/-- Evaluating `wecanEncode` on `block :: blocks` applies `block.eval` first and then folds
`blocks`. -/
@[simp, grind =] theorem wecanEncode_cons {V C : Type*} [Fintype V] [Fintype C]
    {nHead Dmax dHead : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (block : WeCANEncoderBlock nHead Dmax dHead)
    (blocks : List (WeCANEncoderBlock nHead Dmax dHead))
    (Kacc : V → C → ℝ) (H₀ : V → Fin (nHead * dHead) → ℝ)
    (Z₀ : C → Fin (nHead * dHead) → ℝ) :
    wecanEncode hn hD D (block :: blocks) Kacc H₀ Z₀ =
      let hz := block.eval hn hD D Kacc H₀ Z₀
      wecanEncode hn hD D blocks Kacc hz.1 hz.2 :=
  rfl

end EncoderArchitecture

section DecoderAndModel

/-- Decoder task-pool score `u_{(v, c)} = ⟨wsQ(h_v), wsK(z_c)⟩ + log K_acc(v, c)` when
`0 < K_acc(v, c)`. -/
@[expose] noncomputable def decoderTaskPoolScoreANN {V C : Type*} {d d' : ℕ}
    (wsQ wsK : NeuralNetwork.AffineLayer d d') (h : V → Fin d → ℝ)
    (z : C → Fin d → ℝ) (Kacc : V → C → ℝ) (v : V) (c : C) : ℝ :=
  (∑ l : Fin d', wsQ.eval (h v) l * wsK.eval (z c) l) +
    @ite ℝ (0 < Kacc v c) (Classical.propDecidable _) (Real.log (Kacc v c)) 0

/-- Definitional unfolding of `decoderTaskPoolScoreANN`. -/
lemma decoderTaskPoolScoreANN_def {V C : Type*} {d d' : ℕ}
    (wsQ wsK : NeuralNetwork.AffineLayer d d') (h : V → Fin d → ℝ)
    (z : C → Fin d → ℝ) (Kacc : V → C → ℝ) :
    decoderTaskPoolScoreANN wsQ wsK h z Kacc = fun v c ↦
      (∑ l : Fin d', wsQ.eval (h v) l * wsK.eval (z c) l) +
        @ite ℝ (0 < Kacc v c) (Classical.propDecidable _) (Real.log (Kacc v c)) 0 :=
  rfl

/-- Decoder skip parameters `ψ = (α, β, γ)` produced by applying `Real.sigmoid` coordinatewise
to the `3`-dimensional output of `skipMLP.realize Real.gelu (meanTaskEmbedding h)`. -/
@[expose] noncomputable def decoderSkipParamsANN {V : Type*} [Fintype V] {d : ℕ}
    (skipMLP : NeuralNetwork.ANNChain d 3) (h : V → Fin d → ℝ) : SkipParams :=
  let out := skipMLP.realize Real.gelu (meanTaskEmbedding h)
  { α := Real.sigmoid (out 0)
    β := Real.sigmoid (out 1)
    γ := Real.sigmoid (out 2) }

/-- Definitional unfolding of `decoderSkipParamsANN`. -/
lemma decoderSkipParamsANN_def {V : Type*} [Fintype V] {d : ℕ}
    (skipMLP : NeuralNetwork.ANNChain d 3) (h : V → Fin d → ℝ) :
    decoderSkipParamsANN skipMLP h =
      let out := skipMLP.realize Real.gelu (meanTaskEmbedding h)
      { α := Real.sigmoid (out 0)
        β := Real.sigmoid (out 1)
        γ := Real.sigmoid (out 2) } :=
  rfl

/-- Because `Real.sigmoid` is strictly positive everywhere on `ℝ`, `decoderSkipParamsANN`
unconditionally produces strictly positive skip parameters `ψ.IsPositive`. -/
theorem isPositive_decoderSkipParamsANN {V : Type*} [Fintype V] {d : ℕ}
    (skipMLP : NeuralNetwork.ANNChain d 3) (h : V → Fin d → ℝ) :
    (decoderSkipParamsANN skipMLP h).IsPositive :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_pos _, Real.sigmoid_pos _⟩

/-- Full parameterized WeCAN encoder-decoder model bundling initial task and pool MLPs,
alternating encoder blocks, decoder query/key affine projections, and the skip-parameter MLP. -/
@[ext] structure WeCANModel (r nHead Dmax dHead d' : ℕ) where
  /-- Initial task embedding MLP (`1 + r → nHead * dHead`). -/
  taskMLP : NeuralNetwork.ANNChain (1 + r) (nHead * dHead)
  /-- Initial pool embedding MLP (`r → nHead * dHead`). -/
  poolMLP : NeuralNetwork.ANNChain r (nHead * dHead)
  /-- Sequence of alternating WeCA + LDDGNN encoder blocks. -/
  blocks : List (WeCANEncoderBlock nHead Dmax dHead)
  /-- Decoder task query affine projection. -/
  wsQ : NeuralNetwork.AffineLayer (nHead * dHead) d'
  /-- Decoder pool key affine projection. -/
  wsK : NeuralNetwork.AffineLayer (nHead * dHead) d'
  /-- Decoder skip-parameter MLP (`nHead * dHead → 3`). -/
  skipMLP : NeuralNetwork.ANNChain (nHead * dHead) 3

/-- End-to-end forward pass of a `WeCANModel` on a heterogeneous DAG scheduling problem `P`,
returning the task-pool score matrix `u : V → C → ℝ` and skip parameters `ψ : SkipParams`. -/
@[expose] noncomputable def wecanForward {V C : Type*} [Fintype V] [Fintype C]
    {r nHead Dmax dHead d' : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax)
    (M : WeCANModel r nHead Dmax dHead d') (P : Problem V C r) :
    (V → C → ℝ) × SkipParams :=
  let H₀ := initTaskEmbed M.taskMLP (rawTaskFeature P)
  let Z₀ := initPoolEmbed M.poolMLP (rawPoolFeature P)
  let hz := wecanEncode hn hD P.dag M.blocks (compatMatrix P) H₀ Z₀
  (decoderTaskPoolScoreANN M.wsQ M.wsK hz.1 hz.2 (compatMatrix P),
    decoderSkipParamsANN M.skipMLP hz.1)

/-- Definitional unfolding of `wecanForward`. -/
lemma wecanForward_def {V C : Type*} [Fintype V] [Fintype C]
    {r nHead Dmax dHead d' : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax)
    (M : WeCANModel r nHead Dmax dHead d') (P : Problem V C r) :
    wecanForward hn hD M P =
      let H₀ := initTaskEmbed M.taskMLP (rawTaskFeature P)
      let Z₀ := initPoolEmbed M.poolMLP (rawPoolFeature P)
      let hz := wecanEncode hn hD P.dag M.blocks (compatMatrix P) H₀ Z₀
      (decoderTaskPoolScoreANN M.wsQ M.wsK hz.1 hz.2 (compatMatrix P),
        decoderSkipParamsANN M.skipMLP hz.1) :=
  rfl

/-- The skip parameters `(wecanForward hn hD M P).2` produced by `wecanForward` are
unconditionally strictly positive. -/
theorem isPositive_wecanForward_skip {V C : Type*} [Fintype V] [Fintype C]
    {r nHead Dmax dHead d' : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax)
    (M : WeCANModel r nHead Dmax dHead d') (P : Problem V C r) :
    (wecanForward hn hD M P).2.IsPositive :=
  isPositive_decoderSkipParamsANN M.skipMLP _

end DecoderAndModel

section GeneralSeparation

/-- General arbitrary-dimension separation theorem between `weca` and `wecaInside` (Section 4.3):
for arbitrary task and pool index sets `ιV`, `ιC` and arbitrary dimensions `d`, `d'`, whenever all
pools share an identical embedding `∀ c, Z c = z₀`, two tasks `v₁, v₂` each have at least one
strictly compatible pool, their softmax-weighted compatibility totals differ, and the projected
value vector `z₀ Wv` is nonzero, `wecaInside` collapses `v₁` and `v₂` to the same output whereas
`weca` separates them. -/
theorem weca_separates_wecaInside_general {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ}
    (H : ιV → Fin d → ℝ) (Z : ιC → Fin d → ℝ) (z₀ : Fin d → ℝ) (hZ : ∀ c, Z c = z₀)
    (Kacc : ιV → ιC → ℝ) (Wq Wk Wv : Fin d → Fin d' → ℝ) {v₁ v₂ : ιV}
    (hcompat : (∃ c, 0 < Kacc v₁ c) ∧ (∃ c, 0 < Kacc v₂ c))
    (hdist :
      ∑ c : ιC, softmaxRows (scaledDotLogits (linearProj H Wq) (linearProj Z Wk)) v₁ c *
        Kacc v₁ c ≠
      ∑ c : ιC, softmaxRows (scaledDotLogits (linearProj H Wq) (linearProj Z Wk)) v₂ c *
        Kacc v₂ c)
    (hval : ∃ j : Fin d', (∑ k : Fin d, z₀ k * Wv k j) ≠ 0) :
    wecaInside H Z Kacc Wq Wk Wv v₁ = wecaInside H Z Kacc Wq Wk Wv v₂ ∧
      weca H Z Kacc Wq Wk Wv v₁ ≠ weca H Z Kacc Wq Wk Wv v₂ := by
  refine ⟨?_, ?_⟩
  · ext j
    rw [wecaInside_eq_const_of_identical_pools H Z z₀ hZ Kacc Wq Wk Wv hcompat.1 j,
      wecaInside_eq_const_of_identical_pools H Z z₀ hZ Kacc Wq Wk Wv hcompat.2 j]
  · intro heq
    obtain ⟨j, hj⟩ := hval
    have hcoord := congrFun heq j
    have hform : ∀ v : ιV, weca H Z Kacc Wq Wk Wv v j =
        (∑ c : ιC, softmaxRows (scaledDotLogits (linearProj H Wq) (linearProj Z Wk)) v c *
          Kacc v c) * (∑ k : Fin d, z₀ k * Wv k j) := by
      intro v
      rw [weca_def, wecaOfQKV_def]
      simp only [wecaWeights_apply, linearProj_apply, hZ, ← Finset.sum_mul]
    rw [hform v₁, hform v₂] at hcoord
    exact hdist (mul_right_cancel₀ hj hcoord)

end GeneralSeparation

section EndToEndDifferentiabilityAndREINFORCE

section ModelDifferentiability

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Parameter-wise differentiability predicate at `θ` for a family of single attention heads. -/
@[expose] def DifferentiableAttentionHeadAt {d_model d_k d_v : ℕ}
    (head : Θ → NeuralNetwork.AttentionHead d_model d_k d_v) (θ : Θ) : Prop :=
  DifferentiableAffineLayerAt (fun θ' ↦ (head θ').wq) θ ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (head θ').wk) θ ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (head θ').wv) θ

/-- Parameter-wise differentiability predicate at `θ` for a family of multi-head attention
modules. -/
@[expose] def DifferentiableMultiHeadAttentionAt {h d_model d_k d_v : ℕ}
    (mha : Θ → NeuralNetwork.MultiHeadAttention h d_model d_k d_v) (θ : Θ) : Prop :=
  (∀ j, DifferentiableAttentionHeadAt (fun θ' ↦ (mha θ').heads j) θ) ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (mha θ').wo) θ

/-- Parameter-wise differentiability predicate at `θ` for a family of `WeCANEncoderBlock`
layers. -/
@[expose] def DifferentiableWeCANEncoderBlockAt {nHead Dmax dHead : ℕ}
    (block : Θ → WeCANEncoderBlock nHead Dmax dHead) (θ : Θ) : Prop :=
  DifferentiableMultiHeadAttentionAt (fun θ' ↦ (block θ').lddMHA) θ ∧
    (∀ idx : Fin (2 * Dmax + 1), DifferentiableAt ℝ (fun θ' ↦ (block θ').biasTable idx) θ) ∧
    DifferentiableANNChainAt (fun θ' ↦ (block θ').ffn) θ ∧
    DifferentiableMultiHeadAttentionAt (fun θ' ↦ (block θ').taskWeCA) θ ∧
    DifferentiableMultiHeadAttentionAt (fun θ' ↦ (block θ').poolWeCA) θ

/-- Length-indexed recursive helper defining parameter-wise differentiability for a family of
encoder block lists `blocks : Θ → List (WeCANEncoderBlock nHead Dmax dHead)`. -/
@[expose] def DifferentiableWeCANBlockListAtAux {nHead Dmax dHead : ℕ} :
    ℕ → (Θ → List (WeCANEncoderBlock nHead Dmax dHead)) → Θ → Prop
  | 0, blocks, _ => blocks = fun _ ↦ []
  | k + 1, blocks, θ =>
    ∃ (hd : Θ → WeCANEncoderBlock nHead Dmax dHead)
      (tl : Θ → List (WeCANEncoderBlock nHead Dmax dHead)),
      blocks = (fun θ' ↦ hd θ' :: tl θ') ∧
        DifferentiableWeCANEncoderBlockAt hd θ ∧ DifferentiableWeCANBlockListAtAux k tl θ

/-- Recursive parameter-wise differentiability predicate at `θ` for a family of encoder block
lists `blocks : Θ → List (WeCANEncoderBlock nHead Dmax dHead)`. -/
@[expose] def DifferentiableWeCANBlockListAt {nHead Dmax dHead : ℕ}
    (blocks : Θ → List (WeCANEncoderBlock nHead Dmax dHead)) (θ : Θ) : Prop :=
  DifferentiableWeCANBlockListAtAux (blocks θ).length blocks θ

/-- Empty encoder block lists are trivially parameter-wise differentiable. -/
theorem differentiableWeCANBlockListAt_nil {nHead Dmax dHead : ℕ} (θ : Θ) :
    DifferentiableWeCANBlockListAt
      (fun _ : Θ ↦ ([] : List (WeCANEncoderBlock nHead Dmax dHead))) θ :=
  rfl

/-- Characterization of `DifferentiableWeCANBlockListAt` on `hd :: tl`. -/
@[simp] theorem differentiableWeCANBlockListAt_cons_iff {nHead Dmax dHead : ℕ}
    (hd : Θ → WeCANEncoderBlock nHead Dmax dHead)
    (tl : Θ → List (WeCANEncoderBlock nHead Dmax dHead)) (θ : Θ) :
    DifferentiableWeCANBlockListAt (fun θ' ↦ hd θ' :: tl θ') θ ↔
      DifferentiableWeCANEncoderBlockAt hd θ ∧ DifferentiableWeCANBlockListAt tl θ := by
  simp only [DifferentiableWeCANBlockListAt, List.length_cons, DifferentiableWeCANBlockListAtAux]
  constructor
  · rintro ⟨hd', tl', hEq, hhd', htl'⟩
    have hhd : hd = hd' := funext fun θ' ↦ by
      have h1 := congrFun hEq θ'
      injection h1
    have htl : tl = tl' := funext fun θ' ↦ by
      have h1 := congrFun hEq θ'
      injection h1
    subst hhd htl
    exact ⟨hhd', htl'⟩
  · rintro ⟨hhd, htl⟩
    exact ⟨hd, tl, rfl, hhd, htl⟩

/-- Parameter-wise differentiability predicate at `θ` for a full parameterized `WeCANModel`
`M : Θ → WeCANModel r nHead Dmax dHead d'`. -/
@[expose] def DifferentiableWeCANModelAt {r nHead Dmax dHead d' : ℕ}
    (M : Θ → WeCANModel r nHead Dmax dHead d') (θ : Θ) : Prop :=
  DifferentiableANNChainAt (fun θ' ↦ (M θ').taskMLP) θ ∧
    DifferentiableANNChainAt (fun θ' ↦ (M θ').poolMLP) θ ∧
    DifferentiableWeCANBlockListAt (fun θ' ↦ (M θ').blocks) θ ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (M θ').wsQ) θ ∧
    DifferentiableAffineLayerAt (fun θ' ↦ (M θ').wsK) θ ∧
    DifferentiableANNChainAt (fun θ' ↦ (M θ').skipMLP) θ

/-- Pointwise differentiability of scaled dot-product attention logits
`θ' ↦ scaledDotLogits (Q θ') (K θ') v c` at `θ`. -/
theorem differentiableAt_scaledDotLogits {ιQ ιK : Type*} {d' : ℕ}
    {Q : Θ → ιQ → Fin d' → ℝ} {K : Θ → ιK → Fin d' → ℝ} {θ : Θ}
    (hQ : ∀ v, DifferentiableAt ℝ (fun θ' ↦ Q θ' v) θ)
    (hK : ∀ c, DifferentiableAt ℝ (fun θ' ↦ K θ' c) θ) (v : ιQ) (c : ιK) :
    DifferentiableAt ℝ (fun θ' ↦ scaledDotLogits (Q θ') (K θ') v c) θ := by
  have hEq : (fun θ' ↦ scaledDotLogits (Q θ') (K θ') v c) =
      fun θ' ↦ (1 / Real.sqrt d') * ∑ l : Fin d', Q θ' v l * K θ' c l := by
    ext θ'; exact scaledDotLogits_apply (Q θ') (K θ') v c
  rw [hEq]
  refine (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun l _ ↦ ?_)
  exact ((differentiableAt_pi.mp (hQ v)) l).mul ((differentiableAt_pi.mp (hK c)) l)

/-- Pointwise differentiability of single-head weighted cross-attention `wecaHead` at `θ`. -/
theorem differentiableAt_wecaHead {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ}
    {head : Θ → NeuralNetwork.AttentionHead d d' d'} {H : Θ → ιV → Fin d → ℝ}
    {Z : Θ → ιC → Fin d → ℝ} {θ : Θ}
    (hhead : DifferentiableAttentionHeadAt head θ)
    (hH : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H θ' v) θ)
    (hZ : ∀ c, DifferentiableAt ℝ (fun θ' ↦ Z θ' c) θ)
    (Kacc : ιV → ιC → ℝ) (v : ιV) :
    DifferentiableAt ℝ (fun θ' ↦ wecaHead (head θ') (H θ') (Z θ') Kacc v) θ := by
  let Q : Θ → ιV → Fin d' → ℝ := fun θ' v' ↦ (head θ').wq.eval (H θ' v')
  let K : Θ → ιC → Fin d' → ℝ := fun θ' c' ↦ (head θ').wk.eval (Z θ' c')
  let V : Θ → ιC → Fin d' → ℝ := fun θ' c' ↦ (head θ').wv.eval (Z θ' c')
  have hQ : ∀ v', DifferentiableAt ℝ (fun θ' ↦ Q θ' v') θ := fun v' ↦
    differentiableAt_affineLayer_eval_comp hhead.1.1 hhead.1.2 (hH v')
  have hK : ∀ c', DifferentiableAt ℝ (fun θ' ↦ K θ' c') θ := fun c' ↦
    differentiableAt_affineLayer_eval_comp hhead.2.1.1 hhead.2.1.2 (hZ c')
  have hV : ∀ c', DifferentiableAt ℝ (fun θ' ↦ V θ' c') θ := fun c' ↦
    differentiableAt_affineLayer_eval_comp hhead.2.2.1 hhead.2.2.2 (hZ c')
  refine differentiableAt_pi.mpr fun j ↦ ?_
  have hEq : (fun θ' ↦ wecaHead (head θ') (H θ') (Z θ') Kacc v j) =
      fun θ' ↦ ∑ c : ιC,
        Finset.univ.softmax (scaledDotLogits (Q θ') (K θ') v) c * Kacc v c * V θ' c j := by
    ext θ'
    simp only [wecaHead_def, wecaOfQKV_def, wecaWeights_apply, softmaxRows_apply, Q, K, V]
  rw [hEq]
  refine DifferentiableAt.fun_sum fun c _ ↦ ?_
  let : Nonempty ιC := ⟨c⟩
  have hlogits : DifferentiableAt ℝ (fun θ' ↦ scaledDotLogits (Q θ') (K θ') v) θ :=
    differentiableAt_pi.mpr fun c' ↦ differentiableAt_scaledDotLogits hQ hK v c'
  have hsoft : DifferentiableAt ℝ
      (fun θ' ↦ Finset.univ.softmax (scaledDotLogits (Q θ') (K θ') v) c) θ :=
    (hasFDerivAt_softmax_apply hlogits.hasFDerivAt c).differentiableAt
  exact ((hsoft.mul (differentiableAt_const _)).mul ((differentiableAt_pi.mp (hV c)) j))

/-- Pointwise differentiability of task-updating multi-head weighted cross-attention
`multiHeadWeCA` at `θ`. -/
theorem differentiableAt_multiHeadWeCA {ιV ιC : Type*} [Fintype ιC] {nHead d dHead : ℕ}
    {mha : Θ → NeuralNetwork.MultiHeadAttention nHead d dHead dHead}
    {H : Θ → ιV → Fin d → ℝ} {Z : Θ → ιC → Fin d → ℝ} {θ : Θ}
    (hmha : DifferentiableMultiHeadAttentionAt mha θ)
    (hH : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H θ' v) θ)
    (hZ : ∀ c, DifferentiableAt ℝ (fun θ' ↦ Z θ' c) θ)
    (Kacc : ιV → ιC → ℝ) (v : ιV) :
    DifferentiableAt ℝ (fun θ' ↦ multiHeadWeCA (mha θ') (H θ') (Z θ') Kacc v) θ := by
  have hcat : DifferentiableAt ℝ
      (fun θ' ↦ concatHeads fun j l ↦ wecaHead ((mha θ').heads j) (H θ') (Z θ') Kacc v l) θ := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simp only [concatHeads_def]
    have hd : 0 < dHead := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; exact Nat.not_lt_zero _ i.isLt
    let j : Fin nHead := ⟨i.1 / dHead, (Nat.div_lt_iff_lt_mul hd).mpr (by simp)⟩
    let l : Fin dHead := ⟨i.1 % dHead, Nat.mod_lt _ hd⟩
    exact (differentiableAt_pi.mp (differentiableAt_wecaHead (hmha.1 j) hH hZ Kacc v)) l
  exact (hH v).add (differentiableAt_affineLayer_eval_comp hmha.2.1 hmha.2.2 hcat)

/-- Pointwise differentiability of pool-updating multi-head weighted cross-attention
`multiHeadWeCAPools` at `θ`, proved via `differentiableAt_multiHeadWeCA` on transposed
compatibility `fun c' v' ↦ Kacc v' c'`. -/
theorem differentiableAt_multiHeadWeCAPools {ιV ιC : Type*} [Fintype ιV] {nHead d dHead : ℕ}
    {mha : Θ → NeuralNetwork.MultiHeadAttention nHead d dHead dHead}
    {Z : Θ → ιC → Fin d → ℝ} {H : Θ → ιV → Fin d → ℝ} {θ : Θ}
    (hmha : DifferentiableMultiHeadAttentionAt mha θ)
    (hZ : ∀ c, DifferentiableAt ℝ (fun θ' ↦ Z θ' c) θ)
    (hH : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H θ' v) θ)
    (Kacc : ιV → ιC → ℝ) (c : ιC) :
    DifferentiableAt ℝ (fun θ' ↦ multiHeadWeCAPools (mha θ') (Z θ') (H θ') Kacc c) θ :=
  differentiableAt_multiHeadWeCA hmha hZ hH (fun c' v' ↦ Kacc v' c') c

/-- Pointwise differentiability of LDD-masked and LDD-biased attention weights
`lddAttentionHead` at `θ`. -/
theorem differentiableAt_lddAttentionHead {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (j : Fin nHead)
    {q k : Θ → V → Fin dHead → ℝ} {biasTable : Θ → Fin (2 * Dmax + 1) → ℝ} {θ : Θ}
    (hq : ∀ v, DifferentiableAt ℝ (fun θ' ↦ q θ' v) θ)
    (hk : ∀ w, DifferentiableAt ℝ (fun θ' ↦ k θ' w) θ)
    (hbias : ∀ idx, DifferentiableAt ℝ (fun θ' ↦ biasTable θ' idx) θ) (v w : V) :
    DifferentiableAt ℝ
      (fun θ' ↦ lddAttentionHead hn hD D j (q θ') (k θ') (biasTable θ') v w) θ := by
  by_cases hw : w ∈ lddHeadUnmaskedSet hn j D v
  · let S := lddHeadUnmaskedSet hn j D v
    let : Nonempty {x : V // x ∈ S} := ⟨⟨w, hw⟩⟩
    let z : Θ → {x : V // x ∈ S} → ℝ := fun θ' x ↦
      scaledDotLogits (q θ') (k θ') v x.1 + lddBias hD (biasTable θ') (longestDirectedDist D v x.1)
    have hz : DifferentiableAt ℝ z θ := differentiableAt_pi.mpr fun x ↦ by
      simp only [z, lddBias_apply]
      exact (differentiableAt_scaledDotLogits hq hk v x.1).add (hbias _)
    have hEq : (fun θ' ↦ lddAttentionHead hn hD D j (q θ') (k θ') (biasTable θ') v w) =
        fun θ' ↦ Finset.univ.softmax (z θ') ⟨w, hw⟩ := by
      ext θ'
      rw [lddAttentionHead_def]
      dsimp only
      rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hnot ↦ absurd hw hnot]
      simp only [Finset.softmax_apply, z]
      rw [← Finset.sum_coe_sort (lddHeadUnmaskedSet hn j D v)]
    rw [hEq]
    exact (hasFDerivAt_softmax_apply hz.hasFDerivAt ⟨w, hw⟩).differentiableAt
  · have hEq : (fun θ' ↦ lddAttentionHead hn hD D j (q θ') (k θ') (biasTable θ') v w) =
        fun _ ↦ (0 : ℝ) := by
      ext θ'
      exact lddAttentionHead_masked_zero hn hD D j (q θ') (k θ') (biasTable θ')
        (fun h ↦ hw ((mem_lddHeadUnmaskedSet hn j D v w).mpr h))
    rw [hEq]
    exact differentiableAt_const (0 : ℝ)

/-- Pointwise differentiability of the full LDDGNN layer `lddgnnLayerANN` at `θ`. -/
theorem differentiableAt_lddgnnLayerANN {V : Type*} [Fintype V] {nHead Dmax d dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    {heads : Θ → Fin nHead → NeuralNetwork.AttentionHead d dHead dHead}
    {wo : Θ → NeuralNetwork.AffineLayer (nHead * dHead) d}
    {biasTable : Θ → Fin (2 * Dmax + 1) → ℝ}
    {ffn : Θ → NeuralNetwork.ANNChain d d}
    {h : Θ → V → Fin d → ℝ} {θ : Θ}
    (hheads : ∀ j, DifferentiableAttentionHeadAt (fun θ' ↦ heads θ' j) θ)
    (hwo : DifferentiableAffineLayerAt wo θ)
    (hbias : ∀ idx, DifferentiableAt ℝ (fun θ' ↦ biasTable θ' idx) θ)
    (hffn : DifferentiableANNChainAt ffn θ)
    (hh : ∀ v, DifferentiableAt ℝ (fun θ' ↦ h θ' v) θ) (v : V) :
    DifferentiableAt ℝ
      (fun θ' ↦ lddgnnLayerANN hn hD D (heads θ') (wo θ') (biasTable θ') (ffn θ') (h θ') v) θ := by
  let hHat : Θ → V → Fin d → ℝ := fun θ' v' ↦
    h θ' v' + (wo θ').eval (concatHeads fun j l ↦
      ∑ w : V, lddAttentionHead hn hD D j
        (fun u ↦ (heads θ' j).wq.eval (h θ' u))
        (fun u ↦ (heads θ' j).wk.eval (h θ' u))
        (biasTable θ') v' w * (heads θ' j).wv.eval (h θ' w) l)
  have hhHat : DifferentiableAt ℝ (fun θ' ↦ hHat θ' v) θ := by
    refine (hh v).add (differentiableAt_affineLayer_eval_comp hwo.1 hwo.2 ?_)
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simp only [concatHeads_def]
    refine DifferentiableAt.fun_sum fun w _ ↦ ?_
    have hd : 0 < dHead := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; exact Nat.not_lt_zero _ i.isLt
    let j : Fin nHead := ⟨i.1 / dHead, (Nat.div_lt_iff_lt_mul hd).mpr (by simp)⟩
    let l : Fin dHead := ⟨i.1 % dHead, Nat.mod_lt _ hd⟩
    have hq : ∀ u, DifferentiableAt ℝ (fun θ' ↦ (heads θ' j).wq.eval (h θ' u)) θ := fun u ↦
      differentiableAt_affineLayer_eval_comp (hheads j).1.1 (hheads j).1.2 (hh u)
    have hk : ∀ u, DifferentiableAt ℝ (fun θ' ↦ (heads θ' j).wk.eval (h θ' u)) θ := fun u ↦
      differentiableAt_affineLayer_eval_comp (hheads j).2.1.1 (hheads j).2.1.2 (hh u)
    have hv : DifferentiableAt ℝ (fun θ' ↦ (heads θ' j).wv.eval (h θ' w)) θ :=
      differentiableAt_affineLayer_eval_comp (hheads j).2.2.1 (hheads j).2.2.2 (hh w)
    exact (differentiableAt_lddAttentionHead hn hD D j hq hk hbias v w).mul
      ((differentiableAt_pi.mp hv) l)
  change DifferentiableAt ℝ (fun θ' ↦ hHat θ' v + (ffn θ').realize Real.gelu (hHat θ' v)) θ
  exact hhHat.add (differentiableAt_annChain_realize_comp differentiable_gelu hffn hhHat)

/-- Pointwise differentiability of a single alternating encoder block `WeCANEncoderBlock.eval`
at `θ`. -/
theorem differentiableAt_wecanEncoderBlock_eval {V C : Type*} [Fintype V] [Fintype C]
    {nHead Dmax dHead : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (Kacc : V → C → ℝ)
    {block : Θ → WeCANEncoderBlock nHead Dmax dHead}
    {H : Θ → V → Fin (nHead * dHead) → ℝ} {Z : Θ → C → Fin (nHead * dHead) → ℝ} {θ : Θ}
    (hblock : DifferentiableWeCANEncoderBlockAt block θ)
    (hH : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H θ' v) θ)
    (hZ : ∀ c, DifferentiableAt ℝ (fun θ' ↦ Z θ' c) θ) :
    (∀ v, DifferentiableAt ℝ
      (fun θ' ↦ ((block θ').eval hn hD D Kacc (H θ') (Z θ')).1 v) θ) ∧
    (∀ c, DifferentiableAt ℝ
      (fun θ' ↦ ((block θ').eval hn hD D Kacc (H θ') (Z θ')).2 c) θ) := by
  have hH₁ : ∀ v, DifferentiableAt ℝ
      (fun θ' ↦ multiHeadWeCA (block θ').taskWeCA (H θ') (Z θ') Kacc v) θ := fun v ↦
    differentiableAt_multiHeadWeCA hblock.2.2.2.1 hH hZ Kacc v
  have hH₂ : ∀ v, DifferentiableAt ℝ
      (fun θ' ↦ ((block θ').eval hn hD D Kacc (H θ') (Z θ')).1 v) θ := fun v ↦
    differentiableAt_lddgnnLayerANN hn hD D hblock.1.1 hblock.1.2 hblock.2.1 hblock.2.2.1 hH₁ v
  have hZ₁ : ∀ c, DifferentiableAt ℝ
      (fun θ' ↦ ((block θ').eval hn hD D Kacc (H θ') (Z θ')).2 c) θ := fun c ↦
    differentiableAt_multiHeadWeCAPools hblock.2.2.2.2 hZ hH₂ Kacc c
  exact ⟨hH₂, hZ₁⟩

private lemma differentiableAt_wecanEncode_aux {V C : Type*} [Fintype V] [Fintype C]
    {nHead Dmax dHead : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (Kacc : V → C → ℝ) :
    ∀ (k : ℕ) {blocks : Θ → List (WeCANEncoderBlock nHead Dmax dHead)}
      {H₀ : Θ → V → Fin (nHead * dHead) → ℝ} {Z₀ : Θ → C → Fin (nHead * dHead) → ℝ} {θ : Θ},
      DifferentiableWeCANBlockListAtAux k blocks θ →
      (∀ v, DifferentiableAt ℝ (fun θ' ↦ H₀ θ' v) θ) →
      (∀ c, DifferentiableAt ℝ (fun θ' ↦ Z₀ θ' c) θ) →
      (∀ v, DifferentiableAt ℝ
        (fun θ' ↦ (wecanEncode hn hD D (blocks θ') Kacc (H₀ θ') (Z₀ θ')).1 v) θ) ∧
      (∀ c, DifferentiableAt ℝ
        (fun θ' ↦ (wecanEncode hn hD D (blocks θ') Kacc (H₀ θ') (Z₀ θ')).2 c) θ)
  | 0, blocks, _, _, _, h0, hH₀, hZ₀ => by
    subst h0
    exact ⟨hH₀, hZ₀⟩
  | k + 1, blocks, H₀, Z₀, θ, hblocks, hH₀, hZ₀ => by
    rcases hblocks with ⟨hd, tl, hEq, hhd, htl⟩
    obtain ⟨hH₂, hZ₁⟩ := differentiableAt_wecanEncoderBlock_eval hn hD D Kacc hhd hH₀ hZ₀
    have hStep : (fun θ' ↦ wecanEncode hn hD D (blocks θ') Kacc (H₀ θ') (Z₀ θ')) =
        fun θ' ↦ wecanEncode hn hD D (tl θ') Kacc
          (fun v ↦ ((hd θ').eval hn hD D Kacc (H₀ θ') (Z₀ θ')).1 v)
          (fun c ↦ ((hd θ').eval hn hD D Kacc (H₀ θ') (Z₀ θ')).2 c) := by
      funext θ'
      rw [congrFun hEq θ', wecanEncode_cons]
    have ih := differentiableAt_wecanEncode_aux hn hD D Kacc k htl hH₂ hZ₁
    refine ⟨fun v ↦ ?_, fun c ↦ ?_⟩
    · have hv : (fun θ' ↦ (wecanEncode hn hD D (blocks θ') Kacc (H₀ θ') (Z₀ θ')).1 v) =
          fun θ' ↦ (wecanEncode hn hD D (tl θ') Kacc
            (fun v' ↦ ((hd θ').eval hn hD D Kacc (H₀ θ') (Z₀ θ')).1 v')
            (fun c' ↦ ((hd θ').eval hn hD D Kacc (H₀ θ') (Z₀ θ')).2 c')).1 v := by
        ext θ'; rw [congrFun hStep θ']
      rw [hv]
      exact ih.1 v
    · have hc : (fun θ' ↦ (wecanEncode hn hD D (blocks θ') Kacc (H₀ θ') (Z₀ θ')).2 c) =
          fun θ' ↦ (wecanEncode hn hD D (tl θ') Kacc
            (fun v' ↦ ((hd θ').eval hn hD D Kacc (H₀ θ') (Z₀ θ')).1 v')
            (fun c' ↦ ((hd θ').eval hn hD D Kacc (H₀ θ') (Z₀ θ')).2 c')).2 c := by
        funext θ'
        exact congrFun (congrArg Prod.snd (congrFun hStep θ')) c
      rw [hc]
      exact ih.2 c

/-- Pointwise differentiability of the multi-block encoder `wecanEncode` at `θ` for any
parameter-wise differentiable sequence of `WeCANEncoderBlock` layers and differentiable initial
embeddings `(H₀, Z₀)`. -/
theorem differentiableAt_wecanEncode {V C : Type*} [Fintype V] [Fintype C]
    {nHead Dmax dHead : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (Kacc : V → C → ℝ)
    {blocks : Θ → List (WeCANEncoderBlock nHead Dmax dHead)}
    {H₀ : Θ → V → Fin (nHead * dHead) → ℝ} {Z₀ : Θ → C → Fin (nHead * dHead) → ℝ} {θ : Θ}
    (hblocks : DifferentiableWeCANBlockListAt blocks θ)
    (hH₀ : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H₀ θ' v) θ)
    (hZ₀ : ∀ c, DifferentiableAt ℝ (fun θ' ↦ Z₀ θ' c) θ) :
    (∀ v, DifferentiableAt ℝ
      (fun θ' ↦ (wecanEncode hn hD D (blocks θ') Kacc (H₀ θ') (Z₀ θ')).1 v) θ) ∧
    (∀ c, DifferentiableAt ℝ
      (fun θ' ↦ (wecanEncode hn hD D (blocks θ') Kacc (H₀ θ') (Z₀ θ')).2 c) θ) :=
  differentiableAt_wecanEncode_aux hn hD D Kacc (blocks θ).length hblocks hH₀ hZ₀

/-- Pointwise differentiability of initial task embeddings `initTaskEmbed` at `θ`. -/
theorem differentiableAt_initTaskEmbed {V : Type*} {r d : ℕ}
    {taskMLP : Θ → NeuralNetwork.ANNChain (1 + r) d} {θ : Θ}
    (htask : DifferentiableANNChainAt taskMLP θ)
    (xTask : V → Fin (1 + r) → ℝ) (v : V) :
    DifferentiableAt ℝ (fun θ' ↦ initTaskEmbed (taskMLP θ') xTask v) θ :=
  differentiableAt_pi.mpr fun i ↦
    differentiable_gelu.differentiableAt.comp θ
      ((differentiableAt_pi.mp
        (differentiableAt_annChain_realize_comp differentiable_gelu htask
          (differentiableAt_const _))) i)

/-- Pointwise differentiability of initial pool embeddings `initPoolEmbed` at `θ`. -/
theorem differentiableAt_initPoolEmbed {C : Type*} {r d : ℕ}
    {poolMLP : Θ → NeuralNetwork.ANNChain r d} {θ : Θ}
    (hpool : DifferentiableANNChainAt poolMLP θ)
    (xPool : C → Fin r → ℝ) (c : C) :
    DifferentiableAt ℝ (fun θ' ↦ initPoolEmbed (poolMLP θ') xPool c) θ :=
  differentiableAt_pi.mpr fun i ↦
    differentiable_gelu.differentiableAt.comp θ
      ((differentiableAt_pi.mp
        (differentiableAt_annChain_realize_comp differentiable_gelu hpool
          (differentiableAt_const _))) i)

/-- Pointwise differentiability of decoder task-pool scores `decoderTaskPoolScoreANN` at `θ`. -/
theorem differentiableAt_decoderTaskPoolScoreANN {V C : Type*} {d d' : ℕ}
    {wsQ wsK : Θ → NeuralNetwork.AffineLayer d d'}
    {h : Θ → V → Fin d → ℝ} {z : Θ → C → Fin d → ℝ} {θ : Θ}
    (hwsQ : DifferentiableAffineLayerAt wsQ θ)
    (hwsK : DifferentiableAffineLayerAt wsK θ)
    (hh : ∀ v, DifferentiableAt ℝ (fun θ' ↦ h θ' v) θ)
    (hz : ∀ c, DifferentiableAt ℝ (fun θ' ↦ z θ' c) θ)
    (Kacc : V → C → ℝ) (v : V) (c : C) :
    DifferentiableAt ℝ
      (fun θ' ↦ decoderTaskPoolScoreANN (wsQ θ') (wsK θ') (h θ') (z θ') Kacc v c) θ := by
  have hEq :
      (fun θ' ↦ decoderTaskPoolScoreANN (wsQ θ') (wsK θ') (h θ') (z θ') Kacc v c) =
        fun θ' ↦ (∑ l : Fin d', (wsQ θ').eval (h θ' v) l * (wsK θ').eval (z θ' c) l) +
          @ite ℝ (0 < Kacc v c) (Classical.propDecidable _) (Real.log (Kacc v c)) 0 := by
    ext θ'
    rfl
  rw [hEq]
  have hq := differentiableAt_affineLayer_eval_comp hwsQ.1 hwsQ.2 (hh v)
  have hk := differentiableAt_affineLayer_eval_comp hwsK.1 hwsK.2 (hz c)
  refine (DifferentiableAt.fun_sum fun l _ ↦ ?_).add (differentiableAt_const _)
  exact ((differentiableAt_pi.mp hq) l).mul ((differentiableAt_pi.mp hk) l)

/-- Pointwise differentiability of all three decoder skip parameters `(α, β, γ)` produced by
`decoderSkipParamsANN` at `θ`. -/
theorem differentiableAt_decoderSkipParamsANN {V : Type*} [Fintype V] {d : ℕ}
    {skipMLP : Θ → NeuralNetwork.ANNChain d 3} {h : Θ → V → Fin d → ℝ} {θ : Θ}
    (hskip : DifferentiableANNChainAt skipMLP θ)
    (hh : ∀ v, DifferentiableAt ℝ (fun θ' ↦ h θ' v) θ) :
    DifferentiableAt ℝ (fun θ' ↦ (decoderSkipParamsANN (skipMLP θ') (h θ')).α) θ ∧
      DifferentiableAt ℝ (fun θ' ↦ (decoderSkipParamsANN (skipMLP θ') (h θ')).β) θ ∧
      DifferentiableAt ℝ (fun θ' ↦ (decoderSkipParamsANN (skipMLP θ') (h θ')).γ) θ := by
  have hmean : DifferentiableAt ℝ (fun θ' ↦ meanTaskEmbedding (h θ')) θ := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    have hEq : (fun θ' ↦ meanTaskEmbedding (h θ') i) =
        fun θ' ↦ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, h θ' v i := by
      ext θ'; exact meanTaskEmbedding_apply _ i
    rw [hEq]
    exact (differentiableAt_const _).mul
      (DifferentiableAt.fun_sum fun v _ ↦ (differentiableAt_pi.mp (hh v)) i)
  have hout : DifferentiableAt ℝ
      (fun θ' ↦ (skipMLP θ').realize Real.gelu (meanTaskEmbedding (h θ'))) θ :=
    differentiableAt_annChain_realize_comp differentiable_gelu hskip hmean
  have hcoord : ∀ idx : Fin 3, DifferentiableAt ℝ
      (fun θ' ↦ Real.sigmoid
        ((skipMLP θ').realize Real.gelu (meanTaskEmbedding (h θ')) idx)) θ :=
    fun idx ↦ (_root_.analyticAt_sigmoid).differentiableAt.comp θ
      ((differentiableAt_pi.mp hout) idx)
  exact ⟨hcoord 0, hcoord 1, hcoord 2⟩

/-- End-to-end differentiability of `wecanForward` at `θ` from `DifferentiableWeCANModelAt M θ`:
both the task-pool action scores `u v c` and all three skip parameters `(α, β, γ)` are
differentiable at `θ`. -/
theorem differentiableAt_wecanForward {V C : Type*} [Fintype V] [Fintype C]
    {r nHead Dmax dHead d' : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax)
    {M : Θ → WeCANModel r nHead Dmax dHead d'} {θ : Θ}
    (hM : DifferentiableWeCANModelAt M θ) (P : Problem V C r) :
    (∀ v c, DifferentiableAt ℝ (fun θ' ↦ (wecanForward hn hD (M θ') P).1 v c) θ) ∧
      DifferentiableAt ℝ (fun θ' ↦ (wecanForward hn hD (M θ') P).2.α) θ ∧
      DifferentiableAt ℝ (fun θ' ↦ (wecanForward hn hD (M θ') P).2.β) θ ∧
      DifferentiableAt ℝ (fun θ' ↦ (wecanForward hn hD (M θ') P).2.γ) θ := by
  let H₀ : Θ → V → Fin (nHead * dHead) → ℝ := fun θ' v ↦
    initTaskEmbed (M θ').taskMLP (rawTaskFeature P) v
  let Z₀ : Θ → C → Fin (nHead * dHead) → ℝ := fun θ' c ↦
    initPoolEmbed (M θ').poolMLP (rawPoolFeature P) c
  have hH₀ : ∀ v, DifferentiableAt ℝ (fun θ' ↦ H₀ θ' v) θ := fun v ↦
    differentiableAt_initTaskEmbed hM.1 (rawTaskFeature P) v
  have hZ₀ : ∀ c, DifferentiableAt ℝ (fun θ' ↦ Z₀ θ' c) θ := fun c ↦
    differentiableAt_initPoolEmbed hM.2.1 (rawPoolFeature P) c
  obtain ⟨hHenc, hZenc⟩ := differentiableAt_wecanEncode hn hD P.dag (compatMatrix P)
    hM.2.2.1 hH₀ hZ₀
  have hu : ∀ v c, DifferentiableAt ℝ (fun θ' ↦ (wecanForward hn hD (M θ') P).1 v c) θ :=
    fun v c ↦ differentiableAt_decoderTaskPoolScoreANN
      hM.2.2.2.1 hM.2.2.2.2.1 hHenc hZenc (compatMatrix P) v c
  obtain ⟨hα, hβ, hγ⟩ := differentiableAt_decoderSkipParamsANN hM.2.2.2.2.2 hHenc
  exact ⟨hu, hα, hβ, hγ⟩

end ModelDifferentiability

section WeCANREINFORCE

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- End-to-end REINFORCE policy gradient theorem (Section 4.4) instantiated directly on the
parameterized `WeCANModel` forward pass `wecanForward`: for any well-formed instance `P`,
differentiable model `M` at `θ`, baseline `b : ℝ`, and rollout cost function `cost`, the
Fréchet derivative of expected rollout cost equals the baseline-centered score-function
expectation. -/
theorem reinforce_gradient_wecan {V C : Type*} {r nHead Dmax dHead d' : ℕ}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (hn : 0 < nHead) (hD : 0 < Dmax)
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    (defaultPool : C) (M : Θ → WeCANModel r nHead Dmax dHead d') {θ : Θ}
    (hM : DifferentiableWeCANModelAt M θ)
    (cost : List (ExtendedAction V C) → ℝ) (b : ℝ) :
    HasFDerivAt
      (fun θ' ↦ expectedRolloutCost P defaultPool
        (wecanForward hn hD (M θ') P).1 (wecanForward hn hD (M θ') P).2 cost)
      (∑ ω ∈ alg2Rollouts P defaultPool, (cost ω - b) •
        (alg2RolloutProb P defaultPool
          (wecanForward hn hD (M θ) P).1 (wecanForward hn hD (M θ) P).2 ω •
          fderiv ℝ (fun θ' ↦ Real.log (alg2RolloutProb P defaultPool
            (wecanForward hn hD (M θ') P).1 (wecanForward hn hD (M θ') P).2 ω)) θ)) θ := by
  obtain ⟨hu, hα, hβ, hγ⟩ := differentiableAt_wecanForward hn hD hM P
  exact reinforce_gradient_alg2Rollout hP hcompat defaultPool
    (fun θ' ↦ (wecanForward hn hD (M θ') P).1)
    (fun θ' ↦ (wecanForward hn hD (M θ') P).2)
    hu hα hβ hγ (isPositive_wecanForward_skip hn hD (M θ) P) cost b

/-- Weighted multi-instance batch REINFORCE policy gradient theorem (Section 4.4) for a shared
parameterized `WeCANModel` evaluated across a finite family of heterogeneous DAG scheduling
instances `P : (i : I) → Problem (V i) (C i) r`. -/
theorem reinforce_gradient_wecan_batch {I : Type*} [Fintype I]
    {V : I → Type*} {C : I → Type*} {r nHead Dmax dHead d' : ℕ}
    [∀ i, Fintype (V i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (C i)]
    (hn : 0 < nHead) (hD : 0 < Dmax)
    (P : (i : I) → Problem (V i) (C i) r)
    (hP : ∀ i, (P i).IsWellFormed)
    (hcompat : ∀ i (v : V i), ∃ c : C i, IsActionCompatible (P i) (v, c))
    (defaultPool : (i : I) → C i)
    (M : Θ → WeCANModel r nHead Dmax dHead d') {θ : Θ}
    (hM : DifferentiableWeCANModelAt M θ)
    (cost : (i : I) → List (ExtendedAction (V i) (C i)) → ℝ)
    (weight baseline : I → ℝ) :
    HasFDerivAt
      (fun θ' ↦ ∑ i : I, weight i *
        expectedRolloutCost (P i) (defaultPool i)
          (wecanForward hn hD (M θ') (P i)).1 (wecanForward hn hD (M θ') (P i)).2 (cost i))
      (∑ i : I, weight i •
        ∑ ω ∈ alg2Rollouts (P i) (defaultPool i), (cost i ω - baseline i) •
          (alg2RolloutProb (P i) (defaultPool i)
            (wecanForward hn hD (M θ) (P i)).1 (wecanForward hn hD (M θ) (P i)).2 ω •
            fderiv ℝ (fun θ' ↦ Real.log (alg2RolloutProb (P i) (defaultPool i)
              (wecanForward hn hD (M θ') (P i)).1 (wecanForward hn hD (M θ') (P i)).2 ω)) θ))
      θ := by
  have hdiff : ∀ i,
      (∀ v c, DifferentiableAt ℝ (fun θ' ↦ (wecanForward hn hD (M θ') (P i)).1 v c) θ) ∧
      DifferentiableAt ℝ (fun θ' ↦ (wecanForward hn hD (M θ') (P i)).2.α) θ ∧
      DifferentiableAt ℝ (fun θ' ↦ (wecanForward hn hD (M θ') (P i)).2.β) θ ∧
      DifferentiableAt ℝ (fun θ' ↦ (wecanForward hn hD (M θ') (P i)).2.γ) θ :=
    fun i ↦ differentiableAt_wecanForward hn hD hM (P i)
  exact reinforce_gradient_batch P hP hcompat defaultPool
    (fun i θ' ↦ (wecanForward hn hD (M θ') (P i)).1)
    (fun i θ' ↦ (wecanForward hn hD (M θ') (P i)).2)
    (fun i ↦ (hdiff i).1)
    (fun i ↦ (hdiff i).2.1)
    (fun i ↦ (hdiff i).2.2.1)
    (fun i ↦ (hdiff i).2.2.2)
    (fun i ↦ isPositive_wecanForward_skip hn hD (M θ) (P i))
    cost weight baseline

end WeCANREINFORCE

section NonVacuityWitness

private def witnessProblem : Problem (Fin 2) (Fin 2) 1 where
  dag := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
  baseTime := ![2, 3]
  demand := ![ ![1], ![1] ]
  capacity := ![ ![2], ![3] ]
  compat := ![ ![1, 0], ![1, 1] ]

private lemma witnessProblem_transGen_spec {u v : Fin 2}
    (h : Relation.TransGen witnessProblem.dag.Adj u v) : u = 0 ∧ v = 1 := by
  induction h with
  | single hadj => exact hadj
  | tail _ hadj ih =>
    exact absurd (ih.2.symm.trans hadj.1) (by decide)

private lemma witnessProblem_isWellFormed : witnessProblem.IsWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨h0, h1⟩ := witnessProblem_transGen_spec hu
    exact absurd (h0.symm.trans h1) (by decide)
  · intro v; fin_cases v <;> simp [witnessProblem]
  · intro v l; fin_cases v <;> fin_cases l <;> simp [witnessProblem]
  · intro c l; fin_cases c <;> fin_cases l <;> simp [witnessProblem]
  · intro v c; fin_cases v <;> fin_cases c <;> simp [witnessProblem]

private lemma witnessProblem_compat :
    ∀ v : Fin 2, ∃ c : Fin 2, IsActionCompatible witnessProblem (v, c) := by
  intro v
  fin_cases v
  · exact ⟨0, by simp [isActionCompatible_iff, witnessProblem]⟩
  · exact ⟨0, by simp [isActionCompatible_iff, witnessProblem]⟩

private def witnessAffine (m n : ℕ) (θ : ℝ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun _ _ ↦ θ
  bias := fun _ ↦ 0

private lemma differentiableAffineLayerAt_witnessAffine (m n : ℕ) (θ : ℝ) :
    DifferentiableAffineLayerAt (witnessAffine m n) θ := by
  refine ⟨fun i j ↦ ?_, fun i ↦ differentiableAt_const (0 : ℝ)⟩
  simp [witnessAffine]

private def witnessHead (d_model d_k d_v : ℕ) (θ : ℝ) :
    NeuralNetwork.AttentionHead d_model d_k d_v where
  wq := witnessAffine d_model d_k θ
  wk := witnessAffine d_model d_k θ
  wv := witnessAffine d_model d_v θ

private def witnessMHA (h d_model d_k d_v : ℕ) (θ : ℝ) :
    NeuralNetwork.MultiHeadAttention h d_model d_k d_v where
  heads := fun _ ↦ witnessHead d_model d_k d_v θ
  wo := witnessAffine (h * d_v) d_model θ

private def witnessBlock (θ : ℝ) : WeCANEncoderBlock 1 2 1 where
  lddMHA := witnessMHA 1 1 1 1 θ
  biasTable := fun _ ↦ θ
  ffn := NeuralNetwork.ANNChain.single (witnessAffine 1 1 θ)
  taskWeCA := witnessMHA 1 1 1 1 θ
  poolWeCA := witnessMHA 1 1 1 1 θ

private def witnessModel (θ : ℝ) : WeCANModel 1 1 2 1 1 where
  taskMLP := NeuralNetwork.ANNChain.single (witnessAffine 2 1 θ)
  poolMLP := NeuralNetwork.ANNChain.single (witnessAffine 1 1 θ)
  blocks := [witnessBlock θ]
  wsQ := witnessAffine 1 1 θ
  wsK := witnessAffine 1 1 θ
  skipMLP := NeuralNetwork.ANNChain.single (witnessAffine 1 3 θ)

/-- Concrete non-vacuity witness: there exist a well-formed heterogeneous DAG scheduling
instance `P` (`2` tasks, `2` pools, directed arc `0 → 1`, heterogeneous compatibility `![1, 0]`
vs `![1, 1]`) and a smooth `1`-parameter `WeCANModel` `M : ℝ → WeCANModel 1 1 2 1 1` (with `1`
alternating encoder block) such that every task has a compatible pool,
`DifferentiableWeCANModelAt M 0` holds, and `wecanForward` produces strictly positive skip
parameters `(wecanForward ...).2.IsPositive`. -/
theorem exists_nontrivial_wecanModel :
    ∃ (P : Problem (Fin 2) (Fin 2) 1) (M : ℝ → WeCANModel 1 1 2 1 1),
      P.IsWellFormed ∧
      (∀ v : Fin 2, ∃ c : Fin 2, IsActionCompatible P (v, c)) ∧
      DifferentiableWeCANModelAt M 0 ∧
      (wecanForward (by decide : 0 < 1) (by decide : 0 < 2) (M 0) P).2.IsPositive := by
  refine ⟨witnessProblem, witnessModel, witnessProblem_isWellFormed, witnessProblem_compat,
    ?_, isPositive_wecanForward_skip (by decide : 0 < 1) (by decide : 0 < 2) (witnessModel 0)
      witnessProblem⟩
  have hmha : DifferentiableMultiHeadAttentionAt (witnessMHA 1 1 1 1) (0 : ℝ) :=
    ⟨fun _ ↦ ⟨differentiableAffineLayerAt_witnessAffine 1 1 0,
      differentiableAffineLayerAt_witnessAffine 1 1 0,
      differentiableAffineLayerAt_witnessAffine 1 1 0⟩,
      differentiableAffineLayerAt_witnessAffine 1 1 0⟩
  have hblock : DifferentiableWeCANEncoderBlockAt witnessBlock (0 : ℝ) :=
    ⟨hmha, fun _ ↦ differentiableAt_id (x := (0 : ℝ)),
      (differentiableANNChainAt_single_iff _ 0).mpr
        (differentiableAffineLayerAt_witnessAffine 1 1 0),
      hmha, hmha⟩
  refine ⟨(differentiableANNChainAt_single_iff _ 0).mpr
      (differentiableAffineLayerAt_witnessAffine 2 1 0),
    (differentiableANNChainAt_single_iff _ 0).mpr
      (differentiableAffineLayerAt_witnessAffine 1 1 0),
    (differentiableWeCANBlockListAt_cons_iff witnessBlock (fun _ ↦ []) 0).mpr
      ⟨hblock, differentiableWeCANBlockListAt_nil 0⟩,
    differentiableAffineLayerAt_witnessAffine 1 1 0,
    differentiableAffineLayerAt_witnessAffine 1 1 0,
    (differentiableANNChainAt_single_iff _ 0).mpr
      (differentiableAffineLayerAt_witnessAffine 1 3 0)⟩

end NonVacuityWitness

end EndToEndDifferentiabilityAndREINFORCE

end Papers.arxiv_2603_23249
