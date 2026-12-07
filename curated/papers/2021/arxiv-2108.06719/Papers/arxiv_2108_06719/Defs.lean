module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Chen, "Synchronization of Frequency
   Modulated Multi-Agent Systems", arXiv:2108.06719 (v1), https://arxiv.org/abs/2108.06719.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Problem Formulation for Frequency Modulated Multi-Agent Systems

Formalizes Section II (``) and the shared Kronecker-block and
network-topology infrastructure of Zhiyong Chen, *Synchronization of Frequency Modulated
Multi-Agent Systems*, `arXiv:2108.06719v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_06719.inner_toEuclideanLin_bounds`: Euclidean Rayleigh quotient bounds
  in terms of `Matrix.IsSymm.minEigenvalue` and `Matrix.IsSymm.maxEigenvalue`.
* `Papers.arxiv_2108_06719.stackVec`, `Papers.arxiv_2108_06719.pairVec`: Euclidean stacked
  column equivalences $\mathrm{col}(v_1, \dots, v_n)$ and $\mathrm{col}(\nu, \tilde x)$ with exact
  Pythagorean norm identities and Kronecker action formulas.
* `Papers.arxiv_2108_06719.carrierFreq`, `Papers.arxiv_2108_06719.IsFMOscillator`,
  `Papers.arxiv_2108_06719.IsFrequencyObserver`,
  `Papers.arxiv_2108_06719.IsFrequencyObserverTwoArg`: nonlinear frequency-modulated oscillator
  dynamics and distributed frequency observer dynamics.
* `Papers.arxiv_2108_06719.AchievesStateSync`, `Papers.arxiv_2108_06719.AchievesFreqSync`:
  asymptotic state and frequency synchronization targets.
* `Papers.arxiv_2108_06719.IsNetworkAdjacency`, `Papers.arxiv_2108_06719.neighborFinset`,
  `Papers.arxiv_2108_06719.HasDirectedSpanningTree`: weighted directed network topology,
  Laplacian matrix via `Matrix.outLaplacian`, and directed spanning-tree connectivity.
* `Papers.arxiv_2108_06719.idealControl`, `Papers.arxiv_2108_06719.distributedControl`,
  `Papers.arxiv_2108_06719.cumulError`, `Papers.arxiv_2108_06719.IsClosedLoopFMSystem`:
  distributed consensus control law, cumulative estimation error $\phi_i$, and closed-loop
  interconnected network trajectories.

## Source correspondence

* `FMMAS.tex`, Section II (``,
  lines 292–393):
  - `` (lines 296–299): `carrierFreq`, `IsFMOscillator`.
  - `` (lines 312–314) and `` (lines 316–318):
    `AchievesStateSync`, `AchievesFreqSync`, `AchievesStateSync.achievesFreqSync`.
  - Network graph $\mathcal{G} = (\mathcal{V}, \mathcal{E}, A)$ and Laplacian $L$
    (lines 320–325) and `` (lines 872–874): `IsNetworkAdjacency`,
    `neighborFinset`, `HasDirectedSpanningTree`.
  - `` (lines 328–330), `` (lines 334–337), and ``
    (lines 344–348): `idealControl`, `distributedControl`, `cumulError`, `IsFrequencyObserver`,
    `IsClosedLoopFMSystem`.
  - Eigenvalue condition ratio $\varpi(P)$ (line 414): canonical `Matrix.PosDef.spectralCond`
    from `PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`.

## Formalization notes

In equations `` (line 346) and `` (line 410), the observer
injection $\kappa$ is written with two arguments $(x, \hat x)$, whereas its explicit definition on
line 534 uses $\hat\omega = E \hat\sigma + \omega_c$ (hence $\hat\sigma$) to cancel
$[f(\hat x) - f(x)] \hat\omega$ and obtain `` (line 530). Accordingly,
`IsFrequencyObserver` types $\kappa$ with arguments $(x, \hat x, \hat\sigma)$ matching $\mu$, while
`IsFrequencyObserverTwoArg` records the literal two-argument variant; see `README.md`
(`## Formalization Notes`) and `ObserverDesign.lean` for the formal counterexample on Example 1's
carrier.
-/

public section

namespace Papers.arxiv_2108_06719

open Filter Matrix Set Topology
open scoped Kronecker Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Euclidean Rayleigh Quotient Bounds -/

section SpectralCond

/-- Rayleigh quotient lower and upper bounds
$\lambda_{\min}(P) \|v\|^2 \le \langle v, P v \rangle \le \lambda_{\max}(P) \|v\|^2$
in terms of `Matrix.IsSymm.minEigenvalue` and `Matrix.IsSymm.maxEigenvalue`. -/
theorem inner_toEuclideanLin_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (v : EuclideanSpace ℝ ι) :
    hP.isHermitian.isSymm.minEigenvalue * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫ ∧
      ⟪v, P.toEuclideanLin v⟫ ≤ hP.isHermitian.isSymm.maxEigenvalue * ‖v‖ ^ 2 := by
  have hnorm : dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hinner : ⟪v, P.toEuclideanLin v⟫ = dotProduct v.ofLp (P *ᵥ v.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [hinner, ← hnorm]
  exact ⟨hP.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le v.ofLp,
    hP.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul v.ofLp⟩

end SpectralCond

/-! ### 2. Stacked Column Vectors $\mathrm{col}(\cdot)$ and Kronecker Block Action -/

section StackVec

/-- Canonical linear equivalence assembling an indexed family of vectors in $\mathbb{R}^d$ into the
stacked column vector $\mathrm{col}(v_i)_{i \in \iota} \in \mathbb{R}^{\iota \times d}$. -/
noncomputable def stackVec (ι : Type*) (d : ℕ) :
    (ι → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (ι × Fin d) where
  toFun v := WithLp.toLp 2 fun ij : ι × Fin d ↦ (v ij.1).ofLp ij.2
  invFun w i := WithLp.toLp 2 fun j : Fin d ↦ w.ofLp (i, j)
  map_add' _ _ := by ext ⟨i, j⟩; rfl
  map_smul' _ _ := by ext ⟨i, j⟩; rfl
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨i, j⟩; rfl

@[simp]
theorem stackVec_apply {ι : Type*} (d : ℕ)
    (v : ι → EuclideanSpace ℝ (Fin d)) (i : ι) (j : Fin d) :
    (stackVec ι d v).ofLp (i, j) = (v i).ofLp j := by
  rfl

@[simp]
theorem stackVec_symm_apply {ι : Type*} (d : ℕ)
    (w : EuclideanSpace ℝ (ι × Fin d)) (i : ι) (j : Fin d) :
    ((stackVec ι d).symm w i).ofLp j = w.ofLp (i, j) := by
  rfl

@[simp]
theorem norm_stackVec_sq {ι : Type*} [Fintype ι] (d : ℕ)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    ‖stackVec ι d v‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem norm_le_norm_stackVec {ι : Type*} [Fintype ι] (d : ℕ)
    (v : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    ‖v i‖ ≤ ‖stackVec ι d v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_stackVec_sq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ i)

/-- Kronecker product block action $((A \otimes B) \mathrm{col}(v))_i = \sum_j A_{ij} B v_j$. -/
theorem toEuclideanLin_kronecker_stackVec {α β : Type*} [Fintype β]
    [DecidableEq β] {r c : ℕ}
    (A : Matrix α β ℝ) (B : Matrix (Fin r) (Fin c) ℝ)
    (v : β → EuclideanSpace ℝ (Fin c)) :
    (A ⊗ₖ B).toEuclideanLin (stackVec β c v) =
      stackVec α r (fun i ↦ ∑ j : β, A i j • B.toEuclideanLin (v j)) := by
  ext ⟨i, k⟩
  have hlhs : ((A ⊗ₖ B).toEuclideanLin (stackVec β c v)).ofLp (i, k) =
      ∑ x : β, ∑ y : Fin c, A i x * B k y * (v x).ofLp y := by
    change ((A ⊗ₖ B) *ᵥ (stackVec β c v).ofLp) (i, k) = _
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrhs : (stackVec α r (fun i' ↦ ∑ j : β, A i' j • B.toEuclideanLin (v j))).ofLp (i, k) =
      ∑ x : β, A i x * ∑ y : Fin c, B k y * (v x).ofLp y := by
    rw [stackVec_apply]
    change ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ))
      (∑ j : β, A i j • B.toEuclideanLin (v j))) k = _
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rfl
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _

/-- Canonical stacked pair $\mathrm{col}(\nu, \tilde x) \in \mathbb{R}^{p \oplus q}$ of two
Euclidean vectors $\nu \in \mathbb{R}^p$ and $\tilde x \in \mathbb{R}^q$. -/
noncomputable def pairVec {p q : ℕ}
    (ν : EuclideanSpace ℝ (Fin p)) (xTilde : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin p ⊕ Fin q) :=
  WithLp.toLp 2 (Sum.elim ν.ofLp xTilde.ofLp)

theorem pairVec_def {p q : ℕ}
    (ν : EuclideanSpace ℝ (Fin p)) (xTilde : EuclideanSpace ℝ (Fin q)) :
    pairVec ν xTilde = WithLp.toLp 2 (Sum.elim ν.ofLp xTilde.ofLp) := by
  rfl

@[simp]
theorem norm_pairVec_sq {p q : ℕ}
    (ν : EuclideanSpace ℝ (Fin p)) (xTilde : EuclideanSpace ℝ (Fin q)) :
    ‖pairVec ν xTilde‖ ^ 2 = ‖ν‖ ^ 2 + ‖xTilde‖ ^ 2 := by
  rw [pairVec, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rfl

theorem norm_fst_le_norm_pairVec {p q : ℕ}
    (ν : EuclideanSpace ℝ (Fin p)) (xTilde : EuclideanSpace ℝ (Fin q)) :
    ‖ν‖ ≤ ‖pairVec ν xTilde‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_pairVec_sq]
  linarith [sq_nonneg ‖xTilde‖]

theorem norm_snd_le_norm_pairVec {p q : ℕ}
    (ν : EuclideanSpace ℝ (Fin p)) (xTilde : EuclideanSpace ℝ (Fin q)) :
    ‖xTilde‖ ≤ ‖pairVec ν xTilde‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_pairVec_sq]
  linarith [sq_nonneg ‖ν‖]

end StackVec

/-! ### 3. Frequency Modulated Oscillator and Observer Dynamics -/

section OscillatorDynamics

/-- Modulated scalar carrier frequency $\omega = E \sigma + \omega_c$ associated with oscillator
state $\sigma \in \mathbb{R}^p$, output row matrix $E \in \mathbb{R}^{1 \times p}$, and base
carrier frequency $\omega_c \in \mathbb{R}$. -/
noncomputable def carrierFreq {p : ℕ} (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (σ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (E.toEuclideanLin σ).ofLp 0 + ω_c

theorem carrierFreq_def {p : ℕ} (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (σ : EuclideanSpace ℝ (Fin p)) :
    carrierFreq E ω_c σ = (E.toEuclideanLin σ).ofLp 0 + ω_c := by
  rfl

@[simp]
theorem carrierFreq_sub {p : ℕ} (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (σ₁ σ₂ : EuclideanSpace ℝ (Fin p)) :
    carrierFreq E ω_c σ₁ - carrierFreq E ω_c σ₂ = (E.toEuclideanLin (σ₁ - σ₂)).ofLp 0 := by
  simp only [carrierFreq, map_sub, PiLp.sub_apply]
  ring

theorem abs_carrierFreq_sub_le {p : ℕ} (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (σ₁ σ₂ : EuclideanSpace ℝ (Fin p)) :
    |carrierFreq E ω_c σ₁ - carrierFreq E ω_c σ₂| ≤ ‖E‖ * ‖σ₁ - σ₂‖ := by
  rw [carrierFreq_sub]
  have h1 : |(E.toEuclideanLin (σ₁ - σ₂)).ofLp 0| = ‖E.toEuclideanLin (σ₁ - σ₂)‖ := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [h1, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm
    ((toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin p)).trans
      LinearMap.toContinuousLinearMap E) (σ₁ - σ₂)

/-- Trajectory predicate for a frequency-modulated oscillator on $[0, \infty)$:
$\dot\sigma = S \sigma + B \chi$, $\omega = E \sigma + \omega_c$, and
$\dot x = \omega f(x) + f_o(x)$. -/
def IsFMOscillator {p m q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (σ : ℝ → EuclideanSpace ℝ (Fin p)) (χ : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  (∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt σ (S.toEuclideanLin (σ t) + B.toEuclideanLin (χ t)) (Ici 0) t) ∧
  (∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt x (carrierFreq E ω_c (σ t) • f (x t) + f_o (x t)) (Ici 0) t)

theorem isFMOscillator_def {p m q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (σ : ℝ → EuclideanSpace ℝ (Fin p)) (χ : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin q)) :
    IsFMOscillator S B E ω_c f f_o σ χ x =
      ((∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt σ (S.toEuclideanLin (σ t) + B.toEuclideanLin (χ t)) (Ici 0) t) ∧
       (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt x (carrierFreq E ω_c (σ t) • f (x t) + f_o (x t)) (Ici 0) t)) := by
  rfl

@[simp]
theorem isFMOscillator_iff {p m q : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {E : Matrix (Fin 1) (Fin p) ℝ} {ω_c : ℝ}
    {f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {σ : ℝ → EuclideanSpace ℝ (Fin p)} {χ : ℝ → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin q)} :
    IsFMOscillator S B E ω_c f f_o σ χ x ↔
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt σ (S.toEuclideanLin (σ t) + B.toEuclideanLin (χ t)) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt x (carrierFreq E ω_c (σ t) • f (x t) + f_o (x t)) (Ici 0) t) := by
  rfl

/-- Trajectory predicate for the nonlinear frequency observer on $[0, \infty)$:
$\hat x(0) = x(0)$, $\dot{\hat\sigma} = S \hat\sigma + \mu(x, \hat x, \hat\sigma)$,
$\hat\omega = E \hat\sigma + \omega_c$, and
$\dot{\hat x} = \hat\omega f(\hat x) + f_o(x) + \kappa(x, \hat x, \hat\sigma)$. -/
def IsFrequencyObserver {p q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (x : ℝ → EuclideanSpace ℝ (Fin q))
    (hat_σ : ℝ → EuclideanSpace ℝ (Fin p))
    (hat_x : ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  hat_x 0 = x 0 ∧
  (∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt hat_σ (S.toEuclideanLin (hat_σ t) + μ (x t) (hat_x t) (hat_σ t)) (Ici 0) t) ∧
  (∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt hat_x
      (carrierFreq E ω_c (hat_σ t) • f (hat_x t) + f_o (x t) + κ (x t) (hat_x t) (hat_σ t))
      (Ici 0) t)

theorem isFrequencyObserver_def {p q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (x : ℝ → EuclideanSpace ℝ (Fin q))
    (hat_σ : ℝ → EuclideanSpace ℝ (Fin p))
    (hat_x : ℝ → EuclideanSpace ℝ (Fin q)) :
    IsFrequencyObserver S E ω_c f f_o μ κ x hat_σ hat_x =
      (hat_x 0 = x 0 ∧
       (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt hat_σ
            (S.toEuclideanLin (hat_σ t) + μ (x t) (hat_x t) (hat_σ t)) (Ici 0) t) ∧
       (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt hat_x
            (carrierFreq E ω_c (hat_σ t) • f (hat_x t) + f_o (x t) + κ (x t) (hat_x t) (hat_σ t))
            (Ici 0) t)) := by
  rfl

@[simp]
theorem isFrequencyObserver_iff {p q : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {E : Matrix (Fin 1) (Fin p) ℝ} {ω_c : ℝ}
    {f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {x : ℝ → EuclideanSpace ℝ (Fin q)}
    {hat_σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {hat_x : ℝ → EuclideanSpace ℝ (Fin q)} :
    IsFrequencyObserver S E ω_c f f_o μ κ x hat_σ hat_x ↔
      hat_x 0 = x 0 ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt hat_σ
          (S.toEuclideanLin (hat_σ t) + μ (x t) (hat_x t) (hat_σ t)) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt hat_x
          (carrierFreq E ω_c (hat_σ t) • f (hat_x t) + f_o (x t) + κ (x t) (hat_x t) (hat_σ t))
          (Ici 0) t) := by
  rfl

/-- Two-argument observer variant where $\kappa$ depends only on $(x, \hat x)$ without $\hat\sigma$,
recorded for the two-argument comparison and the measured-carrier $f(x)\hat\omega$ formulation. -/
def IsFrequencyObserverTwoArg {p q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (x : ℝ → EuclideanSpace ℝ (Fin q))
    (hat_σ : ℝ → EuclideanSpace ℝ (Fin p))
    (hat_x : ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  IsFrequencyObserver S E ω_c f f_o μ (fun xVal xHat _ ↦ κ xVal xHat) x hat_σ hat_x

theorem isFrequencyObserverTwoArg_def {p q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (x : ℝ → EuclideanSpace ℝ (Fin q))
    (hat_σ : ℝ → EuclideanSpace ℝ (Fin p))
    (hat_x : ℝ → EuclideanSpace ℝ (Fin q)) :
    IsFrequencyObserverTwoArg S E ω_c f f_o μ κ x hat_σ hat_x =
      IsFrequencyObserver S E ω_c f f_o μ (fun xVal xHat _ ↦ κ xVal xHat) x hat_σ hat_x := by
  rfl

end OscillatorDynamics

/-! ### 4. Synchronization Targets, Network Graph, and Distributed Control Law -/

section NetworkFormulation

/-- Pairwise asymptotic state synchronization
$\lim_{t \to \infty} \|\sigma_i(t) - \sigma_j(t)\| = 0$ for all $i, j \in \{1, \dots, n\}$. -/
def AchievesStateSync {n p : ℕ} (σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ i j : Fin n, Tendsto (fun t ↦ ‖σ i t - σ j t‖) atTop (𝓝 0)

theorem achievesStateSync_def {n p : ℕ} (σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)) :
    AchievesStateSync σ =
      ∀ i j : Fin n, Tendsto (fun t ↦ ‖σ i t - σ j t‖) atTop (𝓝 0) := by
  rfl

@[simp]
theorem achievesStateSync_iff {n p : ℕ} {σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)} :
    AchievesStateSync σ ↔
      ∀ i j : Fin n, Tendsto (fun t ↦ ‖σ i t - σ j t‖) atTop (𝓝 0) := by
  rfl

/-- Pairwise asymptotic frequency synchronization
$\lim_{t \to \infty} |\omega_i(t) - \omega_j(t)| = 0$ for all $i, j \in \{1, \dots, n\}$. -/
def AchievesFreqSync {n p : ℕ} (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ i j : Fin n,
    Tendsto (fun t ↦ |carrierFreq E ω_c (σ i t) - carrierFreq E ω_c (σ j t)|) atTop (𝓝 0)

theorem achievesFreqSync_def {n p : ℕ} (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)) :
    AchievesFreqSync E ω_c σ =
      ∀ i j : Fin n,
        Tendsto (fun t ↦ |carrierFreq E ω_c (σ i t) - carrierFreq E ω_c (σ j t)|) atTop (𝓝 0) := by
  rfl

@[simp]
theorem achievesFreqSync_iff {n p : ℕ} {E : Matrix (Fin 1) (Fin p) ℝ} {ω_c : ℝ}
    {σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)} :
    AchievesFreqSync E ω_c σ ↔
      ∀ i j : Fin n,
        Tendsto (fun t ↦ |carrierFreq E ω_c (σ i t) - carrierFreq E ω_c (σ j t)|) atTop (𝓝 0) := by
  rfl

/-- State synchronization $\lim_{t \to \infty} \|\sigma_i(t) - \sigma_j(t)\| = 0$ implies frequency
synchronization $\lim_{t \to \infty} |\omega_i(t) - \omega_j(t)| = 0$. -/
theorem AchievesStateSync.achievesFreqSync {n p : ℕ} {E : Matrix (Fin 1) (Fin p) ℝ} {ω_c : ℝ}
    {σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)} (h : AchievesStateSync σ) :
    AchievesFreqSync E ω_c σ := by
  intro i j
  refine squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun t ↦ abs_carrierFreq_sub_le E ω_c (σ i t) (σ j t)) ?_
  simpa using (h i j).const_mul ‖E‖

/-- Adjacency-matrix predicate for a loopless nonnegative weighted directed communication graph
$\mathcal{G} = (\mathcal{V}, \mathcal{E}, A)$: $a_{ij} \ge 0$ for all $i, j$ and $a_{ii} = 0$. -/
def IsNetworkAdjacency {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsNonnegWeightMatrix ∧ A.supportDigraph.IsLoopless

theorem isNetworkAdjacency_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsNetworkAdjacency A = (A.IsNonnegWeightMatrix ∧ A.supportDigraph.IsLoopless) := by
  rfl

@[simp]
theorem isNetworkAdjacency_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsNetworkAdjacency A ↔ (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) := by
  rw [IsNetworkAdjacency, Matrix.isNonnegWeightMatrix_iff, Digraph.isLoopless_iff]
  refine and_congr_right fun hnn ↦ forall_congr' fun i ↦ ?_
  rw [Matrix.supportDigraph_adj]
  exact ⟨fun h ↦ le_antisymm (not_lt.mp h) (hnn i i), fun h ↦ by simp [h]⟩

/-- Set of neighbors $\mathcal{N}_i = \{j \in \mathcal{V} \mid a_{ij} > 0\}$ of agent $i$. -/
noncomputable def neighborFinset {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ 0 < A i j) (Classical.decPred _) Finset.univ

theorem neighborFinset_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    neighborFinset A i =
      @Finset.filter (Fin n) (fun j ↦ 0 < A i j) (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_neighborFinset_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} :
    j ∈ neighborFinset A i ↔ 0 < A i j := by
  simp [neighborFinset]

theorem sum_neighborFinset_smul_eq_sum_univ {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsNonnegWeightMatrix) (i : Fin n) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ neighborFinset A i, A i j • g j = ∑ j : Fin n, A i j • g j := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_neighborFinset_iff, not_lt] at hj
  have h0 : A i j = 0 := le_antisymm hj (hA.apply_nonneg i j)
  simp [h0]

theorem outLaplacian_diag_of_isNetworkAdjacency {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (i : Fin n) :
    A.outLaplacian i i = ∑ j : Fin n, A i j := by
  rw [Matrix.outLaplacian_diag, Matrix.outWeight_def, (isNetworkAdjacency_iff.mp hA).2 i, sub_zero]

/-- Directed spanning-tree connectivity condition on the network graph $\mathcal{G}$: the support
digraph of $A$ contains a spanning rooted in-tree (equivalently, in the reversed information-flow
orientation, a rooted spanning arborescence reaching all agents). -/
def HasDirectedSpanningTree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ T : Digraph (Fin n), T ≤ A.supportDigraph ∧ T.IsInTree

theorem hasDirectedSpanningTree_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDirectedSpanningTree A = ∃ T : Digraph (Fin n), T ≤ A.supportDigraph ∧ T.IsInTree := by
  rfl

@[simp]
theorem hasDirectedSpanningTree_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    HasDirectedSpanningTree A ↔ ∃ T : Digraph (Fin n), T ≤ A.supportDigraph ∧ T.IsInTree := by
  rfl

/-- Ideal unmodulated consensus control input
$\chi_i = -M \sum_{j \in \mathcal{N}_i} a_{ij} (\sigma_i - \sigma_j)$. -/
noncomputable def idealControl {n p m : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) : EuclideanSpace ℝ (Fin m) :=
  -M.toEuclideanLin (∑ j ∈ neighborFinset A i, A i j • (σ i - σ j))

theorem idealControl_def {n p m : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    idealControl M A σ i =
      -M.toEuclideanLin (∑ j ∈ neighborFinset A i, A i j • (σ i - σ j)) := by
  rfl

/-- Distributed observer-based control input
$\chi_i = -M \sum_{j \in \mathcal{N}_i} a_{ij} (\sigma_i - \hat\sigma_j^i)$. -/
noncomputable def distributedControl {n p m : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → EuclideanSpace ℝ (Fin p))
    (hat_σ : Fin n → Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) : EuclideanSpace ℝ (Fin m) :=
  -M.toEuclideanLin (∑ j ∈ neighborFinset A i, A i j • (σ i - hat_σ i j))

theorem distributedControl_def {n p m : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → EuclideanSpace ℝ (Fin p))
    (hat_σ : Fin n → Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    distributedControl M A σ hat_σ i =
      -M.toEuclideanLin (∑ j ∈ neighborFinset A i, A i j • (σ i - hat_σ i j)) := by
  rfl

/-- Cumulative neighbor estimation error
$\phi_i = \sum_{j \in \mathcal{N}_i} a_{ij} (\hat\sigma_j^i - \sigma_j)$ at agent $i$. -/
noncomputable def cumulError {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → EuclideanSpace ℝ (Fin p))
    (hat_σ : Fin n → Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) : EuclideanSpace ℝ (Fin p) :=
  ∑ j ∈ neighborFinset A i, A i j • (hat_σ i j - σ j)

theorem cumulError_def {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → EuclideanSpace ℝ (Fin p))
    (hat_σ : Fin n → Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    cumulError A σ hat_σ i = ∑ j ∈ neighborFinset A i, A i j • (hat_σ i j - σ j) := by
  rfl

/-- Perturbed-consensus decomposition of the distributed control law:
$\chi_i = -M \sum_{j \in \mathcal{N}_i} a_{ij} (\sigma_i - \sigma_j) + M \phi_i$. -/
theorem distributedControl_eq_ideal_add_perturbation {n p m : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → EuclideanSpace ℝ (Fin p))
    (hat_σ : Fin n → Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    distributedControl M A σ hat_σ i =
      idealControl M A σ i + M.toEuclideanLin (cumulError A σ hat_σ i) := by
  simp only [distributedControl, idealControl, cumulError, ← map_neg, ← map_add]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_neg, ← smul_neg, ← smul_add]
  congr 1
  abel

/-- Trajectory predicate for the full closed-loop frequency-modulated multi-agent system composed of
the $n$ oscillators, the distributed controller, and the neighbor frequency observers on
$[0, \infty)$. -/
def IsClosedLoopFMSystem {n p m q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (A : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin m) (Fin p) ℝ)
    (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p))
    (x : Fin n → ℝ → EuclideanSpace ℝ (Fin q))
    (hat_σ : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin p))
    (hat_x : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  (∀ i : Fin n, IsFMOscillator S B E ω_c f f_o (σ i)
    (fun t ↦ distributedControl M A (fun k ↦ σ k t) (fun i' j' ↦ hat_σ i' j' t) i) (x i)) ∧
  (∀ i : Fin n, ∀ j ∈ neighborFinset A i,
    IsFrequencyObserver S E ω_c f f_o μ κ (x j) (hat_σ i j) (hat_x i j))

theorem isClosedLoopFMSystem_def {n p m q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (A : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin m) (Fin p) ℝ)
    (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p))
    (x : Fin n → ℝ → EuclideanSpace ℝ (Fin q))
    (hat_σ : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin p))
    (hat_x : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin q)) :
    IsClosedLoopFMSystem S B E ω_c f f_o A M μ κ σ x hat_σ hat_x =
      ((∀ i : Fin n, IsFMOscillator S B E ω_c f f_o (σ i)
          (fun t ↦ distributedControl M A (fun k ↦ σ k t) (fun i' j' ↦ hat_σ i' j' t) i) (x i)) ∧
       (∀ i : Fin n, ∀ j ∈ neighborFinset A i,
          IsFrequencyObserver S E ω_c f f_o μ κ (x j) (hat_σ i j) (hat_x i j))) := by
  rfl

end NetworkFormulation

end Papers.arxiv_2108_06719
