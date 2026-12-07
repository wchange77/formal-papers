/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot, Yi Liu, Olivier Rioul, Wei
   Cheng, Sylvain Guilley, "Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma
   for Min-Entropy", arXiv:2305.06276 (v1), https://arxiv.org/abs/2305.06276. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConvex.Basic
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.Entropy
public import PaperLib.InformationTheory.Renyi.MutualInformation

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Data.Fintype.BigOperators

/-!
# Definitions and Core API for Maximal Leakage of Masked Implementations

This module defines the information-theoretic quantities, majorization bridges, finite-group
convolution operators, and Mrs. Gerber's lemma bounds used throughout the formalization of
Béguinot, Liu, Rioul, Cheng, and Guilley (`arXiv:2305.06276v1`).

Canonical shared carriers from `Mathlib` (`PMF`, `Measure`, `ProbabilityTheory.Kernel`,
`Real.binEntropy`, `Real.logb`) and `PaperLib` (`InformationTheory.pmfRenyiEntropy`,
`InformationTheory.pmfMinEntropy`, `InformationTheory.pmfShannonEntropy`,
`InformationTheory.renyiDiv`, `InformationTheory.sibsonMutualInfo`, `TauCeti.MajorizedBy`,
`TauCeti.decSort`, `SchurConvex.SchurConvexOn`) are reused directly.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2305_06276

/-! ### Section 2.2: Rényi $\alpha$-Entropy, Min-Entropy, and Conditional Min-Entropy -/

section EntropyDefs

variable {X Y Z : Type*}

/-- The $\alpha$-norm $\|p\|_\alpha = (\int |p|^\alpha \, d\mu)^{1/\alpha}$ of a density `p`
with respect to a dominating measure `μ` (`main.tex:198`). -/
noncomputable def alphaNorm [MeasurableSpace X] (α : ℝ) (p : X → ℝ) (μ : Measure X) : ℝ :=
  (∫ x, |p x| ^ α ∂μ) ^ α⁻¹

theorem alphaNorm_def [MeasurableSpace X] (α : ℝ) (p : X → ℝ) (μ : Measure X) :
    alphaNorm α p μ = (∫ x, |p x| ^ α ∂μ) ^ α⁻¹ := by rw [alphaNorm]

/-- The Rényi $\alpha$-pairing $\langle p \| q \rangle_\alpha = (\int p^\alpha q^{1-\alpha}
\, d\mu)^{1/\alpha}$ (`main.tex:199`). -/
noncomputable def alphaPairing [MeasurableSpace X] (α : ℝ) (p q : X → ℝ) (μ : Measure X) : ℝ :=
  (∫ x, p x ^ α * q x ^ (1 - α) ∂μ) ^ α⁻¹

theorem alphaPairing_def [MeasurableSpace X] (α : ℝ) (p q : X → ℝ) (μ : Measure X) :
    alphaPairing α p q μ = (∫ x, p x ^ α * q x ^ (1 - α) ∂μ) ^ α⁻¹ := by rw [alphaPairing]

/-- The finite-alphabet $\alpha$-pairing restricted to the support of `q`:
$(\sum_{x : q(x) > 0} p(x)^\alpha q(x)^{1-\alpha})^{1/\alpha}$ (`appendix.tex:74`). -/
noncomputable def finAlphaPairing [Fintype X] (α : ℝ) (p q : X → ℝ) : ℝ :=
  (∑ x : X, if 0 < q x then p x ^ α * q x ^ (1 - α) else 0) ^ α⁻¹

theorem finAlphaPairing_def [Fintype X] (α : ℝ) (p q : X → ℝ) :
    finAlphaPairing α p q =
      (∑ x : X, if 0 < q x then p x ^ α * q x ^ (1 - α) else 0) ^ α⁻¹ := by rw [finAlphaPairing]

/-- Maximum probability mass $\max_{x \in X} p(x)$ of a PMF on a finite nonempty alphabet. -/
noncomputable def maxProb [Fintype X] [Nonempty X] (p : PMF X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ (p x).toReal)

theorem maxProb_def [Fintype X] [Nonempty X] (p : PMF X) :
    maxProb p = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ (p x).toReal) := by rw [maxProb]

/-- Real-valued min-entropy $H_\infty(P) = -\log(\max_x p(x))$ over a finite nonempty alphabet
(`main.tex:205-210`). -/
noncomputable def minEntropy [Fintype X] [Nonempty X] (p : PMF X) : ℝ :=
  -Real.log (maxProb p)

theorem minEntropy_def [Fintype X] [Nonempty X] (p : PMF X) :
    minEntropy p = -Real.log (maxProb p) := by rw [minEntropy]

/-- Real-valued Shannon entropy $H(P) = -\sum_x p(x) \log p(x)$ in nats. -/
noncomputable def shannonEntropy [Fintype X] (p : PMF X) : ℝ :=
  ∑ x : X, -(p x).toReal * Real.log (p x).toReal

theorem shannonEntropy_def [Fintype X] (p : PMF X) :
    shannonEntropy p = ∑ x : X, -(p x).toReal * Real.log (p x).toReal := by rw [shannonEntropy]

/-- Arimoto's conditional $\alpha$-entropy $H_\alpha(X|Y) = \frac{\alpha}{1-\alpha} \log
\mathbb{E}_Y \|p_{X|Y}\|_\alpha$ (`main.tex:214-219`). -/
noncomputable def arimotoCondEntropy [Fintype X] [MeasurableSpace Y]
    (α : ℝ) (μY : Measure Y) (post : Y → PMF X) : ℝ :=
  (α / (1 - α)) * Real.log (∫ y, (∑ x : X, (post y x).toReal ^ α) ^ α⁻¹ ∂μY)

theorem arimotoCondEntropy_def [Fintype X] [MeasurableSpace Y]
    (α : ℝ) (μY : Measure Y) (post : Y → PMF X) :
    arimotoCondEntropy α μY post =
      (α / (1 - α)) * Real.log (∫ y, (∑ x : X, (post y x).toReal ^ α) ^ α⁻¹ ∂μY) := by
  rw [arimotoCondEntropy]

/-- Maximum a posteriori (MAP) probability of success $\mathbb{P}_s(X|Y) =
\mathbb{E}_Y[\max_x p_{X|Y}(x|Y)]$ (`main.tex:224-226`). -/
noncomputable def mapSuccessProb [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (μY : Measure Y) (post : Y → PMF X) : ℝ :=
  ∫ y, maxProb (post y) ∂μY

theorem mapSuccessProb_def [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (μY : Measure Y) (post : Y → PMF X) :
    mapSuccessProb μY post = ∫ y, maxProb (post y) ∂μY := by rw [mapSuccessProb]

/-- Conditional min-entropy $H_\infty(X|Y) = -\log \mathbb{P}_s(X|Y)$ (`main.tex:222-227`). -/
noncomputable def condMinEntropy [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (μY : Measure Y) (post : Y → PMF X) : ℝ :=
  -Real.log (mapSuccessProb μY post)

theorem condMinEntropy_def [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (μY : Measure Y) (post : Y → PMF X) :
    condMinEntropy μY post = -Real.log (mapSuccessProb μY post) := by rw [condMinEntropy]

/-- Conditional Shannon entropy $H(X|Y) = \mathbb{E}_Y[H(P_{X|Y})]$ in nats. -/
noncomputable def condShannonEntropy [Fintype X] [MeasurableSpace Y]
    (μY : Measure Y) (post : Y → PMF X) : ℝ :=
  ∫ y, shannonEntropy (post y) ∂μY

theorem condShannonEntropy_def [Fintype X] [MeasurableSpace Y]
    (μY : Measure Y) (post : Y → PMF X) :
    condShannonEntropy μY post = ∫ y, shannonEntropy (post y) ∂μY := by rw [condShannonEntropy]

end EntropyDefs

/-! ### Section 2.3: Binary $\alpha$-Divergence, Max-Information, and Conditional Information -/

section InfoDefs

variable {X Y Z : Type*}

/-- Binary $\alpha$-divergence $d_\alpha(p \| q) = \frac{1}{\alpha-1} \log(p^\alpha q^{1-\alpha}
+ (1-p)^\alpha (1-q)^{1-\alpha})$ (`main.tex:270`). -/
noncomputable def binaryRenyiDiv (α p q : ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.log (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α))

theorem binaryRenyiDiv_def (α p q : ℝ) :
    binaryRenyiDiv α p q =
      (α - 1)⁻¹ * Real.log (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) := by
  rw [binaryRenyiDiv]

/-- Binary $\infty$-divergence $d_\infty(p \| q) = \log \max_{b : q(b) > 0} (p(b)/q(b))$
(`main.tex:284`). -/
noncomputable def binaryMaxDiv (p q : ℝ) : ℝ :=
  Real.log (max (if 0 < q then p / q else 0) (if 0 < 1 - q then (1 - p) / (1 - q) else 0))

theorem binaryMaxDiv_def (p q : ℝ) :
    binaryMaxDiv p q =
      Real.log (max (if 0 < q then p / q else 0)
        (if 0 < 1 - q then (1 - p) / (1 - q) else 0)) := by rw [binaryMaxDiv]

/-- Max-information (maximal leakage) $I_\infty(X; Y) = \log \int_y \max_{x : p_X(x) > 0}
p_{Y|X}(y|x) \, d\mu_Y$ for finite `X` and general measurable `Y` (`main.tex:240-245, 340`). -/
noncomputable def maxInfo [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (pX : PMF X) (pYX : X → Y → ℝ) (μY : Measure Y) : ℝ :=
  Real.log (∫ y, Finset.univ.sup' Finset.univ_nonempty
    (fun x ↦ if 0 < (pX x).toReal then pYX x y else 0) ∂μY)

theorem maxInfo_def [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (pX : PMF X) (pYX : X → Y → ℝ) (μY : Measure Y) :
    maxInfo pX pYX μY =
      Real.log (∫ y, Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ if 0 < (pX x).toReal then pYX x y else 0) ∂μY) := by rw [maxInfo]

/-- Discrete max-information $I_\infty(X; Y) = \log \sum_y \max_{x : p_X(x) > 0} p_{Y|X}(y|x)$
(`main.tex:243`). -/
noncomputable def maxInfoDiscrete [Fintype X] [Nonempty X] [Fintype Y]
    (pX : PMF X) (pYX : X → Y → ℝ) : ℝ :=
  Real.log (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty
    (fun x ↦ if 0 < (pX x).toReal then pYX x y else 0))

theorem maxInfoDiscrete_def [Fintype X] [Nonempty X] [Fintype Y]
    (pX : PMF X) (pYX : X → Y → ℝ) :
    maxInfoDiscrete pX pYX =
      Real.log (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ if 0 < (pX x).toReal then pYX x y else 0)) := by rw [maxInfoDiscrete]

/-- Closed-form Sibson $\alpha$-information $I_\alpha(X; Y) = \frac{\alpha}{\alpha-1} \log
\int_y (\sum_{x : p_X(x) > 0} p_{Y|X}(y|x)^\alpha p_X(x))^{1/\alpha} \, d\mu_Y$
(`main.tex:236`). -/
noncomputable def sibsonInfoDensity [Fintype X] [MeasurableSpace Y]
    (α : ℝ) (pX : PMF X) (pYX : X → Y → ℝ) (μY : Measure Y) : ℝ :=
  (α / (α - 1)) * Real.log
    (∫ y, (∑ x : X, if 0 < (pX x).toReal then pYX x y ^ α * (pX x).toReal else 0) ^ α⁻¹ ∂μY)

theorem sibsonInfoDensity_def [Fintype X] [MeasurableSpace Y]
    (α : ℝ) (pX : PMF X) (pYX : X → Y → ℝ) (μY : Measure Y) :
    sibsonInfoDensity α pX pYX μY =
      (α / (α - 1)) * Real.log
        (∫ y, (∑ x : X, if 0 < (pX x).toReal then
          pYX x y ^ α * (pX x).toReal else 0) ^ α⁻¹ ∂μY) := by rw [sibsonInfoDensity]

/-- Conditional $\alpha$-information (variational form):
$I_\alpha(X; Y | Z) = \inf_{Q_{YZ}} D_\alpha(P_{XYZ} \| P_{X|Z} Q_{YZ})$ (`main.tex:251`). -/
noncomputable def condSibsonInfoVar [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (α : ℝ≥0∞) (PXYZ : Measure (X × Y × Z))
    (κXZ : ProbabilityTheory.Kernel Z X) : ℝ≥0∞ :=
  sInf ((fun QYZ : Measure (Y × Z) ↦
    InformationTheory.renyiDiv α PXYZ
      ((QYZ.compProd (κXZ.comap Prod.snd measurable_snd)).map
        (fun p : (Y × Z) × X ↦ (p.2, p.1.1, p.1.2)))) ''
    {QYZ : Measure (Y × Z) | IsProbabilityMeasure QYZ})

theorem condSibsonInfoVar_def [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (α : ℝ≥0∞) (PXYZ : Measure (X × Y × Z))
    (κXZ : ProbabilityTheory.Kernel Z X) :
    condSibsonInfoVar α PXYZ κXZ =
      sInf ((fun QYZ : Measure (Y × Z) ↦
        InformationTheory.renyiDiv α PXYZ
          ((QYZ.compProd (κXZ.comap Prod.snd measurable_snd)).map
            (fun p : (Y × Z) × X ↦ (p.2, p.1.1, p.1.2)))) ''
        {QYZ : Measure (Y × Z) | IsProbabilityMeasure QYZ}) := by rw [condSibsonInfoVar]

/-- Conditional $\alpha$-information (closed form, `main.tex:252`):
$I_\alpha(X; Y | Z) = \frac{\alpha}{\alpha-1} \log \mathbb{E}_Z \int_y
(\sum_{x : p_{X|Z}(x|z) > 0} p_{Y|XZ}(y|x,z)^\alpha p_{X|Z}(x|z))^{1/\alpha} \, d\mu_Y$. -/
noncomputable def condSibsonInfoDensity [Fintype X] [MeasurableSpace Y] [MeasurableSpace Z]
    (α : ℝ) (μZ : Measure Z) (pXZ : Z → PMF X) (pYXZ : X → Z → Y → ℝ) (μY : Measure Y) : ℝ :=
  (α / (α - 1)) * Real.log
    (∫ z, ∫ y, (∑ x : X, if 0 < (pXZ z x).toReal then
      pYXZ x z y ^ α * (pXZ z x).toReal else 0) ^ α⁻¹ ∂μY ∂μZ)

theorem condSibsonInfoDensity_def [Fintype X] [MeasurableSpace Y] [MeasurableSpace Z]
    (α : ℝ) (μZ : Measure Z) (pXZ : Z → PMF X) (pYXZ : X → Z → Y → ℝ) (μY : Measure Y) :
    condSibsonInfoDensity α μZ pXZ pYXZ μY =
      (α / (α - 1)) * Real.log
        (∫ z, ∫ y, (∑ x : X, if 0 < (pXZ z x).toReal then
          pYXZ x z y ^ α * (pXZ z x).toReal else 0) ^ α⁻¹ ∂μY ∂μZ) := by
  rw [condSibsonInfoDensity]

/-- Conditional max-information (`main.tex:291`):
$I_\infty(X; Y | Z) = \log \mathbb{E}_Z \int_y \max_{x : p_{X|Z}(x|z) > 0} p_{Y|XZ}(y|x,z)
\, d\mu_Y$. -/
noncomputable def condMaxInfo [Fintype X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μZ : Measure Z) (pXZ : Z → PMF X) (pYXZ : X → Z → Y → ℝ) (μY : Measure Y) : ℝ :=
  Real.log (∫ z, ∫ y, Finset.univ.sup' Finset.univ_nonempty
    (fun x ↦ if 0 < (pXZ z x).toReal then pYXZ x z y else 0) ∂μY ∂μZ)

theorem condMaxInfo_def [Fintype X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μZ : Measure Z) (pXZ : Z → PMF X) (pYXZ : X → Z → Y → ℝ) (μY : Measure Y) :
    condMaxInfo μZ pXZ pYXZ μY =
      Real.log (∫ z, ∫ y, Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ if 0 < (pXZ z x).toReal then pYXZ x z y else 0) ∂μY ∂μZ) := by rw [condMaxInfo]

/-- Conversion of an information quantity from nats to bits: $x / \ln 2$. -/
noncomputable def toBits (x : ℝ) : ℝ := x / Real.log 2

theorem toBits_def (x : ℝ) : toBits x = x / Real.log 2 := by rw [toBits]

end InfoDefs

/-! ### Section 4: Binary Operations, Group Convolution, and Mrs. Gerber's Bounds -/

section GerberDefs

/-- Binary convolution $a \star b = a(1-b) + (1-a)b$ (`main.tex:383`). -/
def binaryConv (a b : ℝ) : ℝ := a * (1 - b) + (1 - a) * b

theorem binaryConv_def (a b : ℝ) : binaryConv a b = a * (1 - b) + (1 - a) * b := by
  rw [binaryConv]

theorem binaryConv_comm (a b : ℝ) : binaryConv a b = binaryConv b a := by
  simp only [binaryConv_def]; ring

/-- Binary min-entropy function $h_\infty(p) = -\log \max(p, 1-p)$ (`main.tex:395`). -/
noncomputable def binMinEntropy (p : ℝ) : ℝ := -Real.log (max p (1 - p))

theorem binMinEntropy_def (p : ℝ) : binMinEntropy p = -Real.log (max p (1 - p)) := by
  rw [binMinEntropy]

/-- Right-inverse of `binMinEntropy` on $[0, \log 2]$ into $[0, 1/2]$:
$h_\infty^{-1}(u) = 1 - e^{-u}$. -/
noncomputable def binMinEntropyInv (u : ℝ) : ℝ := 1 - Real.exp (-u)

theorem binMinEntropyInv_def (u : ℝ) : binMinEntropyInv u = 1 - Real.exp (-u) := by
  rw [binMinEntropyInv]

/-- The two-summand Mrs. Gerber's lemma bound $G(p, q)$ of Theorem 6 (`main.tex:402-408`):
with $k = \max(\lfloor p^{-1} \rfloor, \lfloor q^{-1} \rfloor)$, equal to
$k p q + (1 - kp)(1 - kq)$ if $\frac{1}{k+1} \le p, q \le \frac{1}{k}$ and $\min(p, q)$
otherwise. -/
noncomputable def gerberBound (p q : ℝ) : ℝ :=
  let k : ℕ := max ⌊p⁻¹⌋₊ ⌊q⁻¹⌋₊
  if ((k : ℝ) + 1)⁻¹ ≤ p ∧ p ≤ (k : ℝ)⁻¹ ∧ ((k : ℝ) + 1)⁻¹ ≤ q ∧ q ≤ (k : ℝ)⁻¹ then
    (k : ℝ) * p * q + (1 - (k : ℝ) * p) * (1 - (k : ℝ) * q)
  else
    min p q

theorem gerberBound_def (p q : ℝ) :
    gerberBound p q =
      let k : ℕ := max ⌊p⁻¹⌋₊ ⌊q⁻¹⌋₊
      if ((k : ℝ) + 1)⁻¹ ≤ p ∧ p ≤ (k : ℝ)⁻¹ ∧ ((k : ℝ) + 1)⁻¹ ≤ q ∧ q ≤ (k : ℝ)⁻¹ then
        (k : ℝ) * p * q + (1 - (k : ℝ) * p) * (1 - (k : ℝ) * q)
      else
        min p q := by rw [gerberBound]

/-- Convolution of two PMFs on an additive group: the law of $X_0 + X_1$ for independent
$X_0 \sim p$ and $X_1 \sim q$. -/
noncomputable def pmfConv {G : Type*} [AddCommGroup G] (p q : PMF G) : PMF G :=
  p.bind fun x ↦ q.map (x + ·)

theorem pmfConv_def {G : Type*} [AddCommGroup G] (p q : PMF G) :
    pmfConv p q = p.bind fun x ↦ q.map (x + ·) := by rw [pmfConv]

/-- Iterated convolution of $d + 1$ independent PMFs on an additive group: the law of
$X_0 + X_1 + \cdots + X_d$. -/
noncomputable def pmfConvFin {G : Type*} [AddCommGroup G] :
    ∀ {d : ℕ}, (Fin (d + 1) → PMF G) → PMF G
  | 0, ps => ps 0
  | _ + 1, ps => pmfConv (pmfConvFin (fun i ↦ ps i.castSucc)) (ps (Fin.last _))

@[simp] theorem pmfConvFin_zero {G : Type*} [AddCommGroup G] (ps : Fin 1 → PMF G) :
    pmfConvFin ps = ps 0 := by rw [pmfConvFin]

@[simp] theorem pmfConvFin_succ {G : Type*} [AddCommGroup G] {d : ℕ}
    (ps : Fin (d + 2) → PMF G) :
    pmfConvFin ps = pmfConv (pmfConvFin (fun i ↦ ps i.castSucc)) (ps (Fin.last _)) := by
  rw [pmfConvFin]

/-- View a PMF on a finite type `X` as a real vector `Fin (Fintype.card X) → ℝ` via an
enumeration `e`. -/
noncomputable def pmfToVec {X : Type*} [Fintype X] (e : Fin (Fintype.card X) ≃ X)
    (p : PMF X) : Fin (Fintype.card X) → ℝ :=
  fun i ↦ (p (e i)).toReal

@[simp] theorem pmfToVec_apply {X : Type*} [Fintype X] (e : Fin (Fintype.card X) ≃ X)
    (p : PMF X) (i : Fin (Fintype.card X)) :
    pmfToVec e p i = (p (e i)).toReal := by rw [pmfToVec]

/-- The extremal peaked PMF vector $(p, \ldots, p, 1 - kp, 0, \ldots, 0) \in \mathbb{R}^M$
having $k$ entries equal to $p$, one entry equal to $1 - kp$, and remaining entries $0$
(`appendix.tex:45`). -/
def extremalPmfVec (M : ℕ) (p : ℝ) (k : ℕ) : Fin M → ℝ :=
  fun i ↦ if i.val < k then p else if i.val = k then 1 - (k : ℝ) * p else 0

@[simp] theorem extremalPmfVec_apply (M : ℕ) (p : ℝ) (k : ℕ) (i : Fin M) :
    extremalPmfVec M p k i =
      if i.val < k then p else if i.val = k then 1 - (k : ℝ) * p else 0 := by rw [extremalPmfVec]

/-- The flattest PMF vector $(p, \frac{1-p}{M-1}, \ldots, \frac{1-p}{M-1}) \in \mathbb{R}^M$
with maximum entry $p$ (`appendix.tex:45`). -/
noncomputable def flatPmfVec (M : ℕ) (p : ℝ) : Fin M → ℝ :=
  fun i ↦ if i.val = 0 then p else (1 - p) / ((M - 1 : ℕ) : ℝ)

@[simp] theorem flatPmfVec_apply (M : ℕ) (p : ℝ) (i : Fin M) :
    flatPmfVec M p i = if i.val = 0 then p else (1 - p) / ((M - 1 : ℕ) : ℝ) := by
  rw [flatPmfVec]

/-- Inner expression of Theorem 7 (`main.tex:502`):
$\frac{1}{k+1} + \frac{k^r}{k+1} \prod_{i=0}^r ((k+1) p_i - 1)$. -/
noncomputable def extendedBoundVal (k r : ℕ) (p : Fin (r + 1) → ℝ) : ℝ :=
  ((k : ℝ) + 1)⁻¹ + ((k : ℝ) ^ r / ((k : ℝ) + 1)) * ∏ i : Fin (r + 1), (((k : ℝ) + 1) * p i - 1)

theorem extendedBoundVal_def (k r : ℕ) (p : Fin (r + 1) → ℝ) :
    extendedBoundVal k r p =
      ((k : ℝ) + 1)⁻¹ +
        ((k : ℝ) ^ r / ((k : ℝ) + 1)) * ∏ i : Fin (r + 1), (((k : ℝ) + 1) * p i - 1) := by
  rw [extendedBoundVal]

/-- Inner expression of Theorem 9 (`main.tex:533-535`):
$\frac{1}{k+1} + \frac{c_r}{k+1} \prod_{i=0}^r ((k+1) p_i - 1)$ with $c_r = 1$ for even $r$
and $c_r = k$ for odd $r$. -/
noncomputable def refinedBoundVal (k r : ℕ) (p : Fin (r + 1) → ℝ) : ℝ :=
  if Even r then
    ((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ * ∏ i : Fin (r + 1), (((k : ℝ) + 1) * p i - 1)
  else
    ((k : ℝ) + 1)⁻¹ + ((k : ℝ) / ((k : ℝ) + 1)) * ∏ i : Fin (r + 1), (((k : ℝ) + 1) * p i - 1)

theorem refinedBoundVal_def (k r : ℕ) (p : Fin (r + 1) → ℝ) :
    refinedBoundVal k r p =
      if Even r then
        ((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ * ∏ i : Fin (r + 1), (((k : ℝ) + 1) * p i - 1)
      else
        ((k : ℝ) + 1)⁻¹ +
          ((k : ℝ) / ((k : ℝ) + 1)) * ∏ i : Fin (r + 1), (((k : ℝ) + 1) * p i - 1) := by
  rw [refinedBoundVal]

/-- Leading constant $C_d = (M - 1)^d (\ln 2)^d$ of Theorem 8 (`main.tex:516`). -/
noncomputable def highNoiseConst (M d : ℕ) : ℝ :=
  ((M - 1 : ℕ) : ℝ) ^ d * (Real.log 2) ^ d

theorem highNoiseConst_def (M d : ℕ) :
    highNoiseConst M d = ((M - 1 : ℕ) : ℝ) ^ d * (Real.log 2) ^ d := by rw [highNoiseConst]

/-- Leading constant $C_d$ of Theorem 10 (`main.tex:558-563`): $(\ln 2)^d$ if $d$ is even and
$(M - 1) (\ln 2)^d$ if $d$ is odd. -/
noncomputable def refinedHighNoiseConst (M d : ℕ) : ℝ :=
  if Even d then (Real.log 2) ^ d else ((M - 1 : ℕ) : ℝ) * (Real.log 2) ^ d

theorem refinedHighNoiseConst_def (M d : ℕ) :
    refinedHighNoiseConst M d =
      if Even d then (Real.log 2) ^ d else ((M - 1 : ℕ) : ℝ) * (Real.log 2) ^ d := by
  rw [refinedHighNoiseConst]

/-- Constant $A_d = \sqrt{M - 1} (2 \ln 2)^{(d+1)/2} M^{-1}$ of Proposition 2 (`main.tex:586`). -/
noncomputable def cosadeConst (M d : ℕ) : ℝ :=
  Real.sqrt ((M - 1 : ℕ) : ℝ) * (2 * Real.log 2) ^ (((d + 1 : ℕ) : ℝ) / 2) / (M : ℝ)

theorem cosadeConst_def (M d : ℕ) :
    cosadeConst M d =
      Real.sqrt ((M - 1 : ℕ) : ℝ) * (2 * Real.log 2) ^ (((d + 1 : ℕ) : ℝ) / 2) / (M : ℝ) := by
  rw [cosadeConst]

end GerberDefs

/-! ### Core Properties and Bridges to Canonical `PaperLib` Carriers -/

section CoreAPI

theorem pmf_toReal_le_one {X : Type*} (p : PMF X) (x : X) : (p x).toReal ≤ 1 := by
  have h1 : p x ≤ 1 := p.coe_le_one x
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

theorem sum_pmf_toReal {X : Type*} [Fintype X] (p : PMF X) : ∑ x : X, (p x).toReal = 1 := by
  have htsum : ∑ x : X, p x = 1 := by
    have h := p.tsum_coe
    rwa [tsum_fintype] at h
  have hne : ∀ x ∈ (Finset.univ : Finset X), p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

variable {X : Type*} [Fintype X] [Nonempty X]

theorem le_maxProb (p : PMF X) (x : X) : (p x).toReal ≤ maxProb p := by
  rw [maxProb_def]
  exact Finset.le_sup' (f := fun y ↦ (p y).toReal) (Finset.mem_univ x)

theorem exists_eq_maxProb (p : PMF X) : ∃ x : X, (p x).toReal = maxProb p := by
  rw [maxProb_def]
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y ↦ (p y).toReal)
  exact ⟨x, hx.symm⟩

theorem inv_card_le_maxProb (p : PMF X) : ((Fintype.card X : ℝ))⁻¹ ≤ maxProb p := by
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀' hcard]
  calc
    (1 : ℝ) = ∑ x : X, (p x).toReal := (sum_pmf_toReal p).symm
    _ ≤ ∑ _x : X, maxProb p := Finset.sum_le_sum fun x _ ↦ le_maxProb p x
    _ = (Fintype.card X : ℝ) * maxProb p := by simp

theorem maxProb_pos (p : PMF X) : 0 < maxProb p :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (inv_card_le_maxProb p)

theorem maxProb_le_one (p : PMF X) : maxProb p ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_eq_maxProb p
  rw [← hx]
  exact pmf_toReal_le_one p x

theorem exp_neg_minEntropy (p : PMF X) : Real.exp (-minEntropy p) = maxProb p := by
  rw [minEntropy_def, neg_neg, Real.exp_log (maxProb_pos p)]

theorem minEntropy_nonneg (p : PMF X) : 0 ≤ minEntropy p := by
  rw [minEntropy_def]
  exact neg_nonneg.mpr (Real.log_nonpos (maxProb_pos p).le (maxProb_le_one p))

theorem minEntropy_le_log_card (p : PMF X) : minEntropy p ≤ Real.log (Fintype.card X) := by
  rw [minEntropy_def, neg_le]
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Real.log_inv]
  exact Real.log_le_log (inv_pos.mpr hcard) (inv_card_le_maxProb p)

/-- Bridge between real-valued `minEntropy` and the canonical `PaperLib` carrier
`InformationTheory.pmfMinEntropy`. -/
theorem minEntropy_eq_toReal_pmfMinEntropy (p : PMF X) :
    minEntropy p = (InformationTheory.pmfMinEntropy p).toReal := by
  rw [InformationTheory.pmfMinEntropy_def, minEntropy_def]
  have hsup : ⨆ x : X, p x = ENNReal.ofReal (maxProb p) := by
    apply le_antisymm
    · refine iSup_le fun x ↦ ?_
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top x)]
      exact ENNReal.ofReal_le_ofReal (le_maxProb p x)
    · obtain ⟨x, hx⟩ := exists_eq_maxProb p
      rw [← hx, ENNReal.ofReal_toReal (p.apply_ne_top x)]
      exact le_iSup (fun y ↦ p y) x
  rw [hsup]
  have hpos : (0 : ℝ) < maxProb p := maxProb_pos p
  have hle : maxProb p ≤ 1 := maxProb_le_one p
  have hlog : ENNReal.log (ENNReal.ofReal (maxProb p)) = (Real.log (maxProb p) : EReal) :=
    ENNReal.log_ofReal_of_pos hpos
  have hnonneg : 0 ≤ -Real.log (maxProb p) := neg_nonneg.mpr (Real.log_nonpos hpos.le hle)
  rw [hlog, ← EReal.coe_neg]
  simp [EReal.toENNReal, ENNReal.toReal_ofReal hnonneg]

omit [Nonempty X] in
/-- Bridge between real-valued `shannonEntropy` and the canonical `PaperLib` carrier
`InformationTheory.pmfShannonEntropy`. -/
theorem shannonEntropy_eq_toReal_pmfShannonEntropy (p : PMF X) :
    shannonEntropy p = (InformationTheory.pmfShannonEntropy p).toReal := by
  rw [InformationTheory.pmfShannonEntropy_fintype, shannonEntropy_def]
  rw [ENNReal.toReal_ofReal]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  have h0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
  have h1 : (p x).toReal ≤ 1 := pmf_toReal_le_one p x
  rcases h0.eq_or_lt with hzero | hpos
  · simp [← hzero]
  · have hlog : Real.log (p x).toReal ≤ 0 := Real.log_nonpos h0 h1
    nlinarith

theorem pmfConv_apply {G : Type*} [AddCommGroup G] [Fintype G] (p q : PMF G) (x : G) :
    pmfConv p q x = ∑ i : G, p (x + i) * q (-i) := by
  rw [pmfConv_def, PMF.bind_apply, tsum_fintype]
  have hmap : ∀ a : G, q.map (a + ·) x = q (x - a) := by
    intro a
    rw [PMF.map_apply, tsum_eq_single (x - a)]
    · simp
    · intro b hb
      rw [ite_eq_right]
      intro h
      exact (hb (eq_sub_of_add_eq' h.symm)).elim
  simp_rw [hmap]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun a ↦ ?_
  simp only [Equiv.subRight_apply]
  congr 1
  · congr 1; abel
  · congr 1; abel

theorem pmfConv_toReal {G : Type*} [AddCommGroup G] [Fintype G] (p q : PMF G) (x : G) :
    (pmfConv p q x).toReal = ∑ i : G, (p (x + i)).toReal * (q (-i)).toReal := by
  rw [pmfConv_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_mul]
  · intro i _
    exact ENNReal.mul_ne_top (p.apply_ne_top _) (q.apply_ne_top _)

end CoreAPI

end Papers.arxiv_2305_06276
