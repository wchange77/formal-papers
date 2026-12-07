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
public import «Papers».arxiv_2407_00294.SymplecticPreliminaries
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Real NVP Coupling Blocks, Statement Repair, and Non-Symplecticity

This module formalizes the Real NVP (Real-valued Non-Volume Preserving) coupling blocks,
stretching/shearing decomposition, volume-preserving mean subtraction ("Real VP"), and
non-symplecticity results on $\mathbb{R}^N = \mathbb{R}^n \times \mathbb{R}^m$ ($m = N - n$) and
phase space $\mathbb{R}^{2n}$ ($m = n$):

1. **Lower-part Real NVP coupling block and closed-form inverse**: the forward map
   $(z_A, z_B) \mapsto (z_A, \mathrm{e}^{s(z_A)} \odot z_B + b(z_A))$ (`realNVPForward`)
   and its explicit inverse $(x_A, x_B) \mapsto (x_A, \mathrm{e}^{-s(x_A)} \odot (x_B - b(x_A)))$
   (`realNVPInverse`), packaged as equivalences (`realNVPEquiv`),
   homeomorphisms (`realNVPHomeomorph`), diffeomorphisms (`realNVPDiffeomorph`),
   and feedforward neural network specializations (`realNVPForwardANN`,
   `realNVPInverseANN`, `realNVPDiffeomorphANN`).
2. **Complementary Real NVP block and sharp repair**: the literal written formula
   `realNVPUpperLiteral` on $\mathbb{R}^n \times \mathbb{R}^n$, non-injectivity
   counterexamples including `HasPosDims` `Real.tanh`-activated `NeuralNetwork.ANN` networks
   (`not_injective_realNVPUpperLiteral_of_zero_shift`,
   `exists_ann_realNVPUpperLiteral_not_bijective`), the repaired complementary block
   `realNVPUpper` with closed-form inverse `realNVPUpperInverse`, and the
   two-block composition `realNVPTwoBlock` with an explicit inverse and a witness
   modifying every coordinate (`exists_realNVPTwoBlock_ne_coords`).
3. **Stretching/shearing decomposition and non-symplecticity**: decomposition
   `realNVPShear b ∘ Dynamics.realNVPStretch s = Dynamics.realNVPForward s b`,
   non-symplecticity witnesses for stretching (`exists_not_isSymplecticMap_realNVPStretch`,
   $n > 0$) and shearing (`exists_not_isSymplecticMap_realNVPShear`, $n > 1$), and the
   exact derivative symmetry criterion `isSymplecticAt_realNVPShear_iff`.
4. **Volume-preserving mean subtraction ("Real VP") and non-symplecticity**: mean-centering map
   `subtractMean`, Jacobian determinant identities
   `det_phaseJacobian_realNVPForward_eq_exp_sum` and
   `det_phaseJacobian_realVP_eq_one`, and `Real.tanh`-activated `NeuralNetwork.ANN`
   witnesses showing that volume preservation ($\det J = 1$ everywhere) does not imply
   symplecticity for any $n > 1$ (`exists_realVP_det_eq_one_and_not_isSymplecticMap`).

## Main declarations

- `realNVPForward`, `realNVPInverse`, `realNVPInverse_realNVPForward`,
  `realNVPForward_realNVPInverse`, `realNVPEquiv`,
  `realNVPHomeomorph`, `realNVPDiffeomorph`, `realNVPForwardANN`,
  `realNVPInverseANN`, `realNVPDiffeomorphANN`.
- `realNVPUpperLiteral`, `not_injective_realNVPUpperLiteral_of_zero_shift`,
  `exists_ann_realNVPUpperLiteral_not_bijective`.
- `realNVPUpper`, `realNVPUpperInverse`, `realNVPUpperEquiv`,
  `realNVPUpperHomeomorph`, `realNVPUpperDiffeomorph`,
  `realNVPTwoBlock`, `realNVPTwoBlockEquiv`,
  `realNVPTwoBlockHomeomorph`, `realNVPTwoBlockDiffeomorph`,
  `exists_realNVPTwoBlock_ne_coords`.
- `realNVPStretch`, `realNVPShear`,
  `realNVPShear_comp_realNVPStretch`,
  `exists_not_isSymplecticMap_realNVPStretch`,
  `exists_not_isSymplecticMap_realNVPShear`,
  `isSymplecticAt_realNVPShear_iff`.
- `subtractMean`, `sum_subtractMean_eq_zero`,
  `det_phaseJacobian_realNVPForward_eq_exp_sum`,
  `det_phaseJacobian_realVP_eq_one`,
  `exists_realVP_det_eq_one_and_not_isSymplecticMap`.

## Source correspondence

- `main.tex` (`arXiv:2407.00294v1`):
  - Section 2.2, Eqs. (16) & (17)
    (lines 167–193): `realNVPForward`, `realNVPInverse`,
    `realNVPEquiv`, `realNVPHomeomorph`, `realNVPDiffeomorph`, and
    `realNVPForwardANN` / `realNVPInverseANN`.
  - Section 2.2, Eq. (18) (lines 202–210):
    `realNVPUpperLiteral`, `not_injective_realNVPUpperLiteral_of_zero_shift`,
    `exists_ann_realNVPUpperLiteral_not_bijective`, `realNVPUpper`,
    `realNVPUpperInverse`, `realNVPTwoBlock`, and
    `exists_realNVPTwoBlock_ne_coords`.
  - Section 3.1, Eqs. (19) & (20)
    (lines 232–265): `realNVPStretch`, `realNVPShear`,
    `realNVPShear_comp_realNVPStretch`,
    `exists_not_isSymplecticMap_realNVPStretch`,
    `exists_not_isSymplecticMap_realNVPShear`, and
    `isSymplecticAt_realNVPShear_iff`.
  - Section 3.1 (lines 224–228): `subtractMean`, `sum_subtractMean_eq_zero`,
    `det_phaseJacobian_realNVPForward_eq_exp_sum`,
    `det_phaseJacobian_realVP_eq_one`, and
    `exists_realVP_det_eq_one_and_not_isSymplecticMap`.

## Formalization Notes

- **Transposed $x_A$/$x_B$ in the complementary Real NVP block** (`arXiv:2407.00294v1`,
  `main.tex`, Section 2.2,
  lines 203–209): The complementary Real NVP block intended to keep $x_B$ unchanged is written as
  $y_A \leftarrow \mathrm{e}^{\tilde{s}(x_A)} \odot x_B + \tilde{b}(x_A)$, $y_B \leftarrow x_B$
  with $\tilde{s}, \tilde{b} : \mathbb{R}^{N-n} \to \mathbb{R}^n$. First, when $n \neq N - n$,
  evaluating $\tilde{s}, \tilde{b}$ at $x_A \in \mathbb{R}^n$ and forming the Hadamard product with
  $x_B \in \mathbb{R}^{N-n}$ does not match the stated domain $\mathbb{R}^{N-n}$ and codomain
  $\mathbb{R}^n$. Second, even when $N = 2n$ ($N - n = n$), swapping $x_A$ and $x_B$ in the
  update for $y_A$ produces a non-injective map (for instance, when $\tilde{b} = 0$, every
  $(x_A, 0)$ maps to $(0, 0)$). Replacing $x_A$ and $x_B$ in the first equation to obtain
  $y_A = \mathrm{e}^{\tilde{s}(x_B)} \odot x_A + \tilde{b}(x_B)$, $y_B = x_B$
  (`realNVPUpper`) restores exact invertibility on $\mathbb{R}^n \times \mathbb{R}^{N-n}$.
-/

public section

open scoped ContDiff InnerProductSpace Manifold Matrix

namespace Papers.arxiv_2407_00294

/-! ### Lower-Part Real NVP Coupling Block and Closed-Form Inverse -/

section LowerRealNVP

/-- Forward lower-part Real NVP coupling block on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$, mapping $(z_A, z_B)$ to
$(z_A, \mathrm{e}^{s(z_A)} \odot z_B + b(z_A))$. -/
@[expose]
noncomputable def realNVPForward {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (z.1, hadamardProd (hadamardExp (s z.1)) z.2 + b z.1)

/-- Definitional equation for `realNVPForward`. -/
lemma realNVPForward_def {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPForward s b z = (z.1, hadamardProd (hadamardExp (s z.1)) z.2 + b z.1) := rfl

/-- First component of `realNVPForward`. -/
@[simp, grind =]
lemma realNVPForward_fst {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPForward s b z).1 = z.1 := rfl

/-- Second component of `realNVPForward`. -/
@[simp, grind =]
lemma realNVPForward_snd {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPForward s b z).2 = hadamardProd (hadamardExp (s z.1)) z.2 + b z.1 := rfl

/-- Closed-form inverse of the lower-part Real NVP coupling block, mapping $(x_A, x_B)$ to
$(x_A, \mathrm{e}^{-s(x_A)} \odot (x_B - b(x_A)))$. -/
@[expose]
noncomputable def realNVPInverse {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (x.1, hadamardProd (hadamardExp (-s x.1)) (x.2 - b x.1))

/-- Definitional equation for `realNVPInverse`. -/
lemma realNVPInverse_def {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPInverse s b x = (x.1, hadamardProd (hadamardExp (-s x.1)) (x.2 - b x.1)) := rfl

/-- First component of `realNVPInverse`. -/
@[simp, grind =]
lemma realNVPInverse_fst {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPInverse s b x).1 = x.1 := rfl

/-- Second component of `realNVPInverse`. -/
@[simp, grind =]
lemma realNVPInverse_snd {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPInverse s b x).2 = hadamardProd (hadamardExp (-s x.1)) (x.2 - b x.1) := rfl

/-- Left inverse identity: `realNVPInverse s b` cancels `realNVPForward s b`. -/
@[simp, grind =]
theorem realNVPInverse_realNVPForward {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPInverse s b (realNVPForward s b z) = z := by
  ext i <;> simp [realNVPInverse_def, realNVPForward_def]

/-- Right inverse identity: `realNVPForward s b` cancels `realNVPInverse s b`. -/
@[simp, grind =]
theorem realNVPForward_realNVPInverse {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPForward s b (realNVPInverse s b x) = x := by
  ext i <;> simp [realNVPForward_def, realNVPInverse_def]

/-- Bundled equivalence of `realNVPForward s b` and `realNVPInverse s b`. -/
@[expose]
noncomputable def realNVPEquiv {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  toFun := realNVPForward s b
  invFun := realNVPInverse s b
  left_inv := realNVPInverse_realNVPForward s b
  right_inv := realNVPForward_realNVPInverse s b

/-- Forward evaluation of `realNVPEquiv`. -/
@[simp, grind =]
lemma realNVPEquiv_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPEquiv s b z = realNVPForward s b z := rfl

/-- Inverse evaluation of `realNVPEquiv`. -/
@[simp, grind =]
lemma realNVPEquiv_symm_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPEquiv s b).symm x = realNVPInverse s b x := rfl

/-- Continuity of `realNVPForward s b` when `s` and `b` are continuous. -/
theorem continuous_realNVPForward {n m : ℕ}
    {s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hs : Continuous s) (hb : Continuous b) :
    Continuous (realNVPForward s b) := by
  have hexp : Continuous (hadamardExp (n := m)) := differentiable_hadamardExp.continuous
  have hprod : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      hadamardProd p.1 p.2) :=
    (hadamardProdCLM m).isBoundedBilinearMap.continuous
  refine continuous_fst.prodMk ?_
  exact (hprod.comp ((hexp.comp (hs.comp continuous_fst)).prodMk continuous_snd)).add
    (hb.comp continuous_fst)

/-- Continuity of `realNVPInverse s b` when `s` and `b` are continuous. -/
theorem continuous_realNVPInverse {n m : ℕ}
    {s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hs : Continuous s) (hb : Continuous b) :
    Continuous (realNVPInverse s b) := by
  have hexp : Continuous (hadamardExp (n := m)) := differentiable_hadamardExp.continuous
  have hprod : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      hadamardProd p.1 p.2) :=
    (hadamardProdCLM m).isBoundedBilinearMap.continuous
  refine continuous_fst.prodMk ?_
  exact hprod.comp
    ((hexp.comp (hs.comp continuous_fst).neg).prodMk (continuous_snd.sub (hb.comp continuous_fst)))

/-- Homeomorphism packaging of the lower-part Real NVP coupling block for continuous `s, b`. -/
@[expose]
noncomputable def realNVPHomeomorph {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hs : Continuous s) (hb : Continuous b) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  toEquiv := realNVPEquiv s b
  continuous_toFun := continuous_realNVPForward hs hb
  continuous_invFun := continuous_realNVPInverse hs hb

/-- Forward evaluation of `realNVPHomeomorph`. -/
@[simp, grind =]
lemma realNVPHomeomorph_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hs : Continuous s) (hb : Continuous b)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPHomeomorph s b hs hb z = realNVPForward s b z := rfl

/-- Inverse evaluation of `realNVPHomeomorph`. -/
@[simp, grind =]
lemma realNVPHomeomorph_symm_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hs : Continuous s) (hb : Continuous b)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPHomeomorph s b hs hb).symm x = realNVPInverse s b x := rfl

/-- $C^k$ smoothness ($k \in \mathbb{N} \cup \{\infty, \omega\}$) of
`realNVPForward s b` whenever `s` and `b` are $C^k$. -/
theorem contDiff_realNVPForward {n m : ℕ} {k : WithTop ℕ∞}
    {s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hs : ContDiff ℝ k s) (hb : ContDiff ℝ k b) :
    ContDiff ℝ k (realNVPForward s b) := by
  refine contDiff_fst.prodMk ?_
  refine (contDiff_hadamardProd (contDiff_hadamardExp.comp (hs.comp contDiff_fst))
    contDiff_snd).add (hb.comp contDiff_fst)

/-- $C^k$ smoothness ($k \in \mathbb{N} \cup \{\infty, \omega\}$) of
`realNVPInverse s b` whenever `s` and `b` are $C^k$. -/
theorem contDiff_realNVPInverse {n m : ℕ} {k : WithTop ℕ∞}
    {s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hs : ContDiff ℝ k s) (hb : ContDiff ℝ k b) :
    ContDiff ℝ k (realNVPInverse s b) := by
  refine contDiff_fst.prodMk ?_
  exact contDiff_hadamardProd (contDiff_hadamardExp.comp (hs.comp contDiff_fst).neg)
    (contDiff_snd.sub (hb.comp contDiff_fst))

/-- Analytic ($C^\omega$) diffeomorphism packaging of the lower-part Real NVP coupling block for
$C^\omega$ maps `s, b`. -/
@[expose]
noncomputable def realNVPDiffeomorph {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ ⊤ s) (hb : ContDiff ℝ ⊤ b) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  toEquiv := realNVPEquiv s b
  contMDiff_toFun := ((contDiff_realNVPForward hs hb).of_le le_top).contMDiff
  contMDiff_invFun := ((contDiff_realNVPInverse hs hb).of_le le_top).contMDiff

/-- Forward evaluation of `realNVPDiffeomorph`. -/
@[simp, grind =]
lemma realNVPDiffeomorph_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ ⊤ s) (hb : ContDiff ℝ ⊤ b)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPDiffeomorph s b hs hb z = realNVPForward s b z := rfl

/-- Inverse evaluation of `realNVPDiffeomorph`. -/
@[simp, grind =]
lemma realNVPDiffeomorph_symm_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ ⊤ s) (hb : ContDiff ℝ ⊤ b)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPDiffeomorph s b hs hb).symm x = realNVPInverse s b x := rfl

/-! #### Feedforward Neural Network Specialization -/

/-- Smoothness ($C^k$) of the Euclidean realization `q ↦ WithLp.toLp 2 (Φ.realizeAt a hin hout
q.ofLp)` for any $C^k$ scalar activation `a`. -/
theorem contDiff_toLp_realizeAt (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) {n m : ℕ} (hin : Φ.inDim = n) (hout : Φ.outDim = m) :
    ContDiff ℝ k (fun q : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (Φ.realizeAt a hin hout q.ofLp)) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp (PiLp.contDiff_ofLp (p := 2)))

/-- Forward lower-part Real NVP coupling block whose scale and shift maps are realized by
feedforward artificial neural networks `sNet, bNet : NeuralNetwork.ANN` with activation `a`. -/
@[expose]
noncomputable def realNVPForwardANN {n m : ℕ}
    (sNet bNet : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = m)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = m)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  realNVPForward
    (fun q ↦ WithLp.toLp 2 (sNet.realizeAt a hs_in hs_out q.ofLp))
    (fun q ↦ WithLp.toLp 2 (bNet.realizeAt a hb_in hb_out q.ofLp)) z

/-- Definitional equation for `realNVPForwardANN`. -/
lemma realNVPForwardANN_def {n m : ℕ}
    (sNet bNet : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = m)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = m)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPForwardANN sNet bNet a hs_in hs_out hb_in hb_out z =
      realNVPForward
        (fun q ↦ WithLp.toLp 2 (sNet.realizeAt a hs_in hs_out q.ofLp))
        (fun q ↦ WithLp.toLp 2 (bNet.realizeAt a hb_in hb_out q.ofLp)) z := rfl

/-- Closed-form inverse of `realNVPForwardANN`. -/
@[expose]
noncomputable def realNVPInverseANN {n m : ℕ}
    (sNet bNet : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = m)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = m)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  realNVPInverse
    (fun q ↦ WithLp.toLp 2 (sNet.realizeAt a hs_in hs_out q.ofLp))
    (fun q ↦ WithLp.toLp 2 (bNet.realizeAt a hb_in hb_out q.ofLp)) x

/-- Definitional equation for `realNVPInverseANN`. -/
lemma realNVPInverseANN_def {n m : ℕ}
    (sNet bNet : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = m)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = m)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPInverseANN sNet bNet a hs_in hs_out hb_in hb_out x =
      realNVPInverse
        (fun q ↦ WithLp.toLp 2 (sNet.realizeAt a hs_in hs_out q.ofLp))
        (fun q ↦ WithLp.toLp 2 (bNet.realizeAt a hb_in hb_out q.ofLp)) x := rfl

/-- Agreement of `realNVPForwardANN` on phase space ($m = n$) with
`NeuralNetwork.ANN.realizeEuclidVec`. -/
theorem realNVPForwardANN_eq_realizeEuclidVec {n : ℕ}
    (sNet bNet : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = n)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    realNVPForwardANN sNet bNet a hs_in hs_out hb_in hb_out z =
      realNVPForward (sNet.realizeEuclidVec a hs_in hs_out)
        (bNet.realizeEuclidVec a hb_in hb_out) z := rfl

/-- Left inverse identity for `realNVPInverseANN` and `realNVPForwardANN`. -/
@[simp, grind =]
theorem realNVPInverseANN_realNVPForwardANN {n m : ℕ}
    (sNet bNet : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = m)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = m)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPInverseANN sNet bNet a hs_in hs_out hb_in hb_out
      (realNVPForwardANN sNet bNet a hs_in hs_out hb_in hb_out z) = z :=
  realNVPInverse_realNVPForward _ _ z

/-- Right inverse identity for `realNVPForwardANN` and `realNVPInverseANN`. -/
@[simp, grind =]
theorem realNVPForwardANN_realNVPInverseANN {n m : ℕ}
    (sNet bNet : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = m)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = m)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPForwardANN sNet bNet a hs_in hs_out hb_in hb_out
      (realNVPInverseANN sNet bNet a hs_in hs_out hb_in hb_out x) = x :=
  realNVPForward_realNVPInverse _ _ x

/-- Smooth ($C^\infty$) diffeomorphism packaging of a `Real.tanh`-activated Real NVP coupling block
realized by feedforward neural networks `sNet, bNet` (since `Real.tanh` is real-analytic). -/
@[expose]
noncomputable def realNVPDiffeomorphANN {n m : ℕ}
    (sNet bNet : NeuralNetwork.ANN)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = m)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = m) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  realNVPDiffeomorph
    (fun q ↦ WithLp.toLp 2 (sNet.realizeAt Real.tanh hs_in hs_out q.ofLp))
    (fun q ↦ WithLp.toLp 2 (bNet.realizeAt Real.tanh hb_in hb_out q.ofLp))
    (contDiff_toLp_realizeAt sNet (by
      have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [hfun]
      exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne')
      hs_in hs_out)
    (contDiff_toLp_realizeAt bNet (by
      have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [hfun]
      exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne')
      hb_in hb_out)

/-- Forward evaluation of `realNVPDiffeomorphANN`. -/
@[simp, grind =]
lemma realNVPDiffeomorphANN_apply {n m : ℕ}
    (sNet bNet : NeuralNetwork.ANN)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = m)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = m)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPDiffeomorphANN sNet bNet hs_in hs_out hb_in hb_out z =
      realNVPForwardANN sNet bNet Real.tanh hs_in hs_out hb_in hb_out z := rfl

/-- Inverse evaluation of `realNVPDiffeomorphANN`. -/
@[simp, grind =]
lemma realNVPDiffeomorphANN_symm_apply {n m : ℕ}
    (sNet bNet : NeuralNetwork.ANN)
    (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = m)
    (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = m)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPDiffeomorphANN sNet bNet hs_in hs_out hb_in hb_out).symm x =
      realNVPInverseANN sNet bNet Real.tanh hs_in hs_out hb_in hb_out x := rfl

end LowerRealNVP

/-! ### Complementary Real NVP Block: Discrepancy Counterexamples and Sharp Repair -/

section ComplementaryRealNVP

/-- Literal written formula for the complementary Real NVP block on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$, mapping $(x_A, x_B)$ to
$(\mathrm{e}^{\tilde{s}(x_A)} \odot x_B + \tilde{b}(x_A), x_B)$. -/
@[expose]
noncomputable def realNVPUpperLiteral {n : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (hadamardProd (hadamardExp (sTilde x.1)) x.2 + bTilde x.1, x.2)

/-- Definitional equation for `realNVPUpperLiteral`. -/
lemma realNVPUpperLiteral_def {n : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    realNVPUpperLiteral sTilde bTilde x =
      (hadamardProd (hadamardExp (sTilde x.1)) x.2 + bTilde x.1, x.2) := rfl

/-- First component of `realNVPUpperLiteral`. -/
@[simp, grind =]
lemma realNVPUpperLiteral_fst {n : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (realNVPUpperLiteral sTilde bTilde x).1 =
      hadamardProd (hadamardExp (sTilde x.1)) x.2 + bTilde x.1 := rfl

/-- Second component of `realNVPUpperLiteral`. -/
@[simp, grind =]
lemma realNVPUpperLiteral_snd {n : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (realNVPUpperLiteral sTilde bTilde x).2 = x.2 := rfl

/-- Non-injectivity of `realNVPUpperLiteral` when the shift vanishes: for every `0 < n`
and every scale map `sTilde`, all pairs `(x_A, 0)` collapse to `(0, 0)`. -/
theorem not_injective_realNVPUpperLiteral_of_zero_shift {n : ℕ} (hn : 0 < n)
    (sTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ¬ Function.Injective (realNVPUpperLiteral sTilde 0) := by
  intro hinj
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have hzero : realNVPUpperLiteral sTilde 0 (0, 0) = realNVPUpperLiteral sTilde 0 (e₀, 0) := by
    simp [realNVPUpperLiteral_def]
  have heq := congrArg Prod.fst (hinj hzero)
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i₀) heq
  simp [e₀] at hcoord

/-- Non-bijectivity of `realNVPUpperLiteral` when the shift vanishes (`0 < n`). -/
theorem not_bijective_realNVPUpperLiteral_of_zero_shift {n : ℕ} (hn : 0 < n)
    (sTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ¬ Function.Bijective (realNVPUpperLiteral sTilde 0) :=
  fun hbij ↦ not_injective_realNVPUpperLiteral_of_zero_shift hn sTilde hbij.1

/-- Concrete `HasPosDims` `Real.tanh`-activated `NeuralNetwork.ANN` counterexample on
$\mathbb{R}^n \times \mathbb{R}^n$ (`0 < n`): both `realNVPUpperLiteral` and its
composition with `realNVPForward` fail injectivity and bijectivity. -/
theorem exists_ann_realNVPUpperLiteral_not_bijective {n : ℕ} (hn : 0 < n) :
    ∃ sNet bNet sTildeNet bTildeNet : NeuralNetwork.ANN,
      sNet.HasPosDims ∧ bNet.HasPosDims ∧ sTildeNet.HasPosDims ∧ bTildeNet.HasPosDims ∧
      ∃ (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = n)
        (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = n)
        (hst_in : sTildeNet.inDim = n) (hst_out : sTildeNet.outDim = n)
        (hbt_in : bTildeNet.inDim = n) (hbt_out : bTildeNet.outDim = n),
        let s := sNet.realizeEuclidVec Real.tanh hs_in hs_out
        let b := bNet.realizeEuclidVec Real.tanh hb_in hb_out
        let sTilde := sTildeNet.realizeEuclidVec Real.tanh hst_in hst_out
        let bTilde := bTildeNet.realizeEuclidVec Real.tanh hbt_in hbt_out
        ¬ Function.Injective (realNVPUpperLiteral sTilde bTilde) ∧
        ¬ Function.Bijective (realNVPUpperLiteral sTilde bTilde) ∧
        ¬ Function.Injective (realNVPUpperLiteral sTilde bTilde ∘ realNVPForward s b) ∧
        ¬ Function.Bijective (realNVPUpperLiteral sTilde bTilde ∘ realNVPForward s b) := by
  let idLayer : NeuralNetwork.AffineLayer n n := ⟨1, 0⟩
  let zeroLayer : NeuralNetwork.AffineLayer n n := ⟨0, 0⟩
  let unitBias : Fin n → ℝ := fun _ ↦ 1
  let shiftLayer : NeuralNetwork.AffineLayer n n := ⟨1, unitBias⟩
  let netId : NeuralNetwork.ANN :=
    ⟨n, n, NeuralNetwork.ANNChain.cons idLayer (NeuralNetwork.ANNChain.single idLayer)⟩
  let netShift : NeuralNetwork.ANN :=
    ⟨n, n, NeuralNetwork.ANNChain.cons idLayer (NeuralNetwork.ANNChain.single shiftLayer)⟩
  let netZero : NeuralNetwork.ANN :=
    ⟨n, n, NeuralNetwork.ANNChain.cons idLayer (NeuralNetwork.ANNChain.single zeroLayer)⟩
  have hposId : netId.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn, hn, hn⟩
  have hposShift : netShift.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn, hn, hn⟩
  have hposZero : netZero.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn, hn, hn⟩
  refine ⟨netId, netShift, netId, netZero, hposId, hposShift, hposId, hposZero,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hbTilde_zero : netZero.realizeEuclidVec Real.tanh rfl rfl = 0 := by
    ext x i
    rw [NeuralNetwork.ANN.ofLp_realizeEuclidVec, NeuralNetwork.ANN.realizeAt_rfl]
    simp [netZero, zeroLayer, NeuralNetwork.AffineLayer.eval_apply]
  rw [hbTilde_zero]
  have hcomp_not_inj :
      ¬ Function.Injective (realNVPUpperLiteral (netId.realizeEuclidVec Real.tanh rfl rfl) 0 ∘
        realNVPForward (netId.realizeEuclidVec Real.tanh rfl rfl)
          (netShift.realizeEuclidVec Real.tanh rfl rfl)) := by
    intro hinj
    let i₀ : Fin n := ⟨0, hn⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    let s := netId.realizeEuclidVec Real.tanh rfl rfl
    let b := netShift.realizeEuclidVec Real.tanh rfl rfl
    let sTilde := netId.realizeEuclidVec Real.tanh rfl rfl
    let z₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      (0, -hadamardProd (hadamardExp (-s 0)) (b 0))
    let z₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      (e₀, -hadamardProd (hadamardExp (-s e₀)) (b e₀))
    have hf₁ : (realNVPForward s b z₁).2 = 0 := by simp [z₁]
    have hf₂ : (realNVPForward s b z₂).2 = 0 := by simp [z₂]
    have hcomp : (realNVPUpperLiteral sTilde 0 ∘ realNVPForward s b) z₁ =
        (realNVPUpperLiteral sTilde 0 ∘ realNVPForward s b) z₂ := by
      simp only [Function.comp_apply, realNVPUpperLiteral_def]
      rw [hf₁, hf₂]
      simp
    have heq := congrArg Prod.fst (hinj hcomp)
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i₀) heq
    simp [z₁, z₂, e₀] at hcoord
  refine ⟨not_injective_realNVPUpperLiteral_of_zero_shift hn _,
    not_bijective_realNVPUpperLiteral_of_zero_shift hn _, hcomp_not_inj,
    fun hbij ↦ hcomp_not_inj hbij.1⟩

/-- Repaired complementary Real NVP coupling block keeping the second component unchanged:
$(x_A, x_B) \mapsto (\mathrm{e}^{\tilde{s}(x_B)} \odot x_A + \tilde{b}(x_B), x_B)$. -/
@[expose]
noncomputable def realNVPUpper {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (hadamardProd (hadamardExp (sTilde x.2)) x.1 + bTilde x.2, x.2)

/-- Definitional equation for `realNVPUpper`. -/
lemma realNVPUpper_def {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPUpper sTilde bTilde x =
      (hadamardProd (hadamardExp (sTilde x.2)) x.1 + bTilde x.2, x.2) := rfl

/-- First component of `realNVPUpper`. -/
@[simp, grind =]
lemma realNVPUpper_fst {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPUpper sTilde bTilde x).1 =
      hadamardProd (hadamardExp (sTilde x.2)) x.1 + bTilde x.2 := rfl

/-- Second component of `realNVPUpper`. -/
@[simp, grind =]
lemma realNVPUpper_snd {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPUpper sTilde bTilde x).2 = x.2 := rfl

/-- Closed-form inverse of `realNVPUpper`, mapping $(y_A, y_B)$ to
$(\mathrm{e}^{-\tilde{s}(y_B)} \odot (y_A - \tilde{b}(y_B)), y_B)$. -/
@[expose]
noncomputable def realNVPUpperInverse {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (hadamardProd (hadamardExp (-sTilde y.2)) (y.1 - bTilde y.2), y.2)

/-- Definitional equation for `realNVPUpperInverse`. -/
lemma realNVPUpperInverse_def {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPUpperInverse sTilde bTilde y =
      (hadamardProd (hadamardExp (-sTilde y.2)) (y.1 - bTilde y.2), y.2) := rfl

/-- First component of `realNVPUpperInverse`. -/
@[simp, grind =]
lemma realNVPUpperInverse_fst {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPUpperInverse sTilde bTilde y).1 =
      hadamardProd (hadamardExp (-sTilde y.2)) (y.1 - bTilde y.2) := rfl

/-- Second component of `realNVPUpperInverse`. -/
@[simp, grind =]
lemma realNVPUpperInverse_snd {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPUpperInverse sTilde bTilde y).2 = y.2 := rfl

/-- Left inverse identity: `realNVPUpperInverse` cancels `realNVPUpper`. -/
@[simp, grind =]
theorem realNVPUpperInverse_realNVPUpper {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPUpperInverse sTilde bTilde (realNVPUpper sTilde bTilde x) = x := by
  ext i <;> simp [realNVPUpperInverse_def, realNVPUpper_def]

/-- Right inverse identity: `realNVPUpper` cancels `realNVPUpperInverse`. -/
@[simp, grind =]
theorem realNVPUpper_realNVPUpperInverse {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPUpper sTilde bTilde (realNVPUpperInverse sTilde bTilde y) = y := by
  ext i <;> simp [realNVPUpper_def, realNVPUpperInverse_def]

/-- Bundled equivalence of `realNVPUpper` and `realNVPUpperInverse`. -/
@[expose]
noncomputable def realNVPUpperEquiv {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  toFun := realNVPUpper sTilde bTilde
  invFun := realNVPUpperInverse sTilde bTilde
  left_inv := realNVPUpperInverse_realNVPUpper sTilde bTilde
  right_inv := realNVPUpper_realNVPUpperInverse sTilde bTilde

/-- Forward evaluation of `realNVPUpperEquiv`. -/
@[simp, grind =]
lemma realNVPUpperEquiv_apply {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPUpperEquiv sTilde bTilde x = realNVPUpper sTilde bTilde x := rfl

/-- Inverse evaluation of `realNVPUpperEquiv`. -/
@[simp, grind =]
lemma realNVPUpperEquiv_symm_apply {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPUpperEquiv sTilde bTilde).symm y = realNVPUpperInverse sTilde bTilde y := rfl

/-- Continuity of `realNVPUpper` when `sTilde` and `bTilde` are continuous. -/
theorem continuous_realNVPUpper {n m : ℕ}
    {sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hs : Continuous sTilde) (hb : Continuous bTilde) :
    Continuous (realNVPUpper sTilde bTilde) := by
  have hexp : Continuous (hadamardExp (n := n)) := differentiable_hadamardExp.continuous
  have hprod : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hadamardProd p.1 p.2) :=
    (hadamardProdCLM n).isBoundedBilinearMap.continuous
  refine Continuous.prodMk ?_ continuous_snd
  exact (hprod.comp ((hexp.comp (hs.comp continuous_snd)).prodMk continuous_fst)).add
    (hb.comp continuous_snd)

/-- Continuity of `realNVPUpperInverse` when `sTilde` and `bTilde` are continuous. -/
theorem continuous_realNVPUpperInverse {n m : ℕ}
    {sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hs : Continuous sTilde) (hb : Continuous bTilde) :
    Continuous (realNVPUpperInverse sTilde bTilde) := by
  have hexp : Continuous (hadamardExp (n := n)) := differentiable_hadamardExp.continuous
  have hprod : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hadamardProd p.1 p.2) :=
    (hadamardProdCLM n).isBoundedBilinearMap.continuous
  refine Continuous.prodMk ?_ continuous_snd
  exact hprod.comp
    ((hexp.comp (hs.comp continuous_snd).neg).prodMk (continuous_fst.sub (hb.comp continuous_snd)))

/-- Homeomorphism packaging of `realNVPUpper` for continuous `sTilde, bTilde`. -/
@[expose]
noncomputable def realNVPUpperHomeomorph {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : Continuous sTilde) (hb : Continuous bTilde) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  toEquiv := realNVPUpperEquiv sTilde bTilde
  continuous_toFun := continuous_realNVPUpper hs hb
  continuous_invFun := continuous_realNVPUpperInverse hs hb

/-- Forward evaluation of `realNVPUpperHomeomorph`. -/
@[simp, grind =]
lemma realNVPUpperHomeomorph_apply {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : Continuous sTilde) (hb : Continuous bTilde)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPUpperHomeomorph sTilde bTilde hs hb x = realNVPUpper sTilde bTilde x := rfl

/-- Inverse evaluation of `realNVPUpperHomeomorph`. -/
@[simp, grind =]
lemma realNVPUpperHomeomorph_symm_apply {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : Continuous sTilde) (hb : Continuous bTilde)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPUpperHomeomorph sTilde bTilde hs hb).symm y =
      realNVPUpperInverse sTilde bTilde y := rfl

/-- $C^k$ smoothness ($k \in \mathbb{N} \cup \{\infty, \omega\}$) of `realNVPUpper`
whenever `sTilde` and `bTilde` are $C^k$. -/
theorem contDiff_realNVPUpper {n m : ℕ} {k : WithTop ℕ∞}
    {sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hs : ContDiff ℝ k sTilde) (hb : ContDiff ℝ k bTilde) :
    ContDiff ℝ k (realNVPUpper sTilde bTilde) := by
  refine ContDiff.prodMk ?_ contDiff_snd
  refine (contDiff_hadamardProd (contDiff_hadamardExp.comp (hs.comp contDiff_snd))
    contDiff_fst).add (hb.comp contDiff_snd)

/-- $C^k$ smoothness ($k \in \mathbb{N} \cup \{\infty, \omega\}$) of `realNVPUpperInverse`
whenever `sTilde` and `bTilde` are $C^k$. -/
theorem contDiff_realNVPUpperInverse {n m : ℕ} {k : WithTop ℕ∞}
    {sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hs : ContDiff ℝ k sTilde) (hb : ContDiff ℝ k bTilde) :
    ContDiff ℝ k (realNVPUpperInverse sTilde bTilde) := by
  refine ContDiff.prodMk ?_ contDiff_snd
  exact contDiff_hadamardProd (contDiff_hadamardExp.comp (hs.comp contDiff_snd).neg)
    (contDiff_fst.sub (hb.comp contDiff_snd))

/-- Analytic ($C^\omega$) diffeomorphism packaging of `realNVPUpper` for $C^\omega$ maps
`sTilde, bTilde`. -/
@[expose]
noncomputable def realNVPUpperDiffeomorph {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : ContDiff ℝ ⊤ sTilde) (hb : ContDiff ℝ ⊤ bTilde) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  toEquiv := realNVPUpperEquiv sTilde bTilde
  contMDiff_toFun := ((contDiff_realNVPUpper hs hb).of_le le_top).contMDiff
  contMDiff_invFun := ((contDiff_realNVPUpperInverse hs hb).of_le le_top).contMDiff

/-- Forward evaluation of `realNVPUpperDiffeomorph`. -/
@[simp, grind =]
lemma realNVPUpperDiffeomorph_apply {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : ContDiff ℝ ⊤ sTilde) (hb : ContDiff ℝ ⊤ bTilde)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPUpperDiffeomorph sTilde bTilde hs hb x = realNVPUpper sTilde bTilde x := rfl

/-- Inverse evaluation of `realNVPUpperDiffeomorph`. -/
@[simp, grind =]
lemma realNVPUpperDiffeomorph_symm_apply {n m : ℕ}
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : ContDiff ℝ ⊤ sTilde) (hb : ContDiff ℝ ⊤ bTilde)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPUpperDiffeomorph sTilde bTilde hs hb).symm y =
      realNVPUpperInverse sTilde bTilde y := rfl

/-- Two-block Real NVP composition `realNVPUpper sTilde bTilde ∘ realNVPForward s b` on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$. -/
@[expose]
noncomputable def realNVPTwoBlock {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  realNVPUpper sTilde bTilde (realNVPForward s b z)

/-- Definitional equation for `realNVPTwoBlock`. -/
lemma realNVPTwoBlock_def {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPTwoBlock s b sTilde bTilde z = realNVPUpper sTilde bTilde (realNVPForward s b z) := rfl

/-- Closed-form inverse `realNVPInverse s b ∘ realNVPUpperInverse sTilde bTilde` of
`realNVPTwoBlock`. -/
@[expose]
noncomputable def realNVPTwoBlockInverse {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  realNVPInverse s b (realNVPUpperInverse sTilde bTilde y)

/-- Definitional equation for `realNVPTwoBlockInverse`. -/
lemma realNVPTwoBlockInverse_def {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPTwoBlockInverse s b sTilde bTilde y =
      realNVPInverse s b (realNVPUpperInverse sTilde bTilde y) := rfl

/-- Left inverse identity for `realNVPTwoBlockInverse` and `realNVPTwoBlock`. -/
@[simp, grind =]
theorem realNVPTwoBlockInverse_realNVPTwoBlock {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPTwoBlockInverse s b sTilde bTilde (realNVPTwoBlock s b sTilde bTilde z) = z := by
  simp [realNVPTwoBlockInverse_def, realNVPTwoBlock_def]

/-- Right inverse identity for `realNVPTwoBlock` and `realNVPTwoBlockInverse`. -/
@[simp, grind =]
theorem realNVPTwoBlock_realNVPTwoBlockInverse {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPTwoBlock s b sTilde bTilde (realNVPTwoBlockInverse s b sTilde bTilde y) = y := by
  simp [realNVPTwoBlock_def, realNVPTwoBlockInverse_def]

/-- Bundled equivalence of `realNVPTwoBlock` and `realNVPTwoBlockInverse`. -/
@[expose]
noncomputable def realNVPTwoBlockEquiv {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (realNVPEquiv s b).trans (realNVPUpperEquiv sTilde bTilde)

/-- Forward evaluation of `realNVPTwoBlockEquiv`. -/
@[simp, grind =]
lemma realNVPTwoBlockEquiv_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPTwoBlockEquiv s b sTilde bTilde z = realNVPTwoBlock s b sTilde bTilde z := rfl

/-- Inverse evaluation of `realNVPTwoBlockEquiv`. -/
@[simp, grind =]
lemma realNVPTwoBlockEquiv_symm_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPTwoBlockEquiv s b sTilde bTilde).symm y =
      realNVPTwoBlockInverse s b sTilde bTilde y := rfl

/-- Homeomorphism packaging of `realNVPTwoBlock` for continuous maps. -/
@[expose]
noncomputable def realNVPTwoBlockHomeomorph {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : Continuous s) (hb : Continuous b)
    (hst : Continuous sTilde) (hbt : Continuous bTilde) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (realNVPHomeomorph s b hs hb).trans (realNVPUpperHomeomorph sTilde bTilde hst hbt)

/-- Forward evaluation of `realNVPTwoBlockHomeomorph`. -/
@[simp, grind =]
lemma realNVPTwoBlockHomeomorph_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : Continuous s) (hb : Continuous b)
    (hst : Continuous sTilde) (hbt : Continuous bTilde)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPTwoBlockHomeomorph s b sTilde bTilde hs hb hst hbt z =
      realNVPTwoBlock s b sTilde bTilde z := rfl

/-- Inverse evaluation of `realNVPTwoBlockHomeomorph`. -/
@[simp, grind =]
lemma realNVPTwoBlockHomeomorph_symm_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : Continuous s) (hb : Continuous b)
    (hst : Continuous sTilde) (hbt : Continuous bTilde)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPTwoBlockHomeomorph s b sTilde bTilde hs hb hst hbt).symm y =
      realNVPTwoBlockInverse s b sTilde bTilde y := rfl

/-- Analytic ($C^\omega$) diffeomorphism packaging of `realNVPTwoBlock` for $C^\omega$
maps. -/
@[expose]
noncomputable def realNVPTwoBlockDiffeomorph {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : ContDiff ℝ ⊤ s) (hb : ContDiff ℝ ⊤ b)
    (hst : ContDiff ℝ ⊤ sTilde) (hbt : ContDiff ℝ ⊤ bTilde) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (realNVPDiffeomorph s b hs hb).trans (realNVPUpperDiffeomorph sTilde bTilde hst hbt)

/-- Forward evaluation of `realNVPTwoBlockDiffeomorph`. -/
@[simp, grind =]
lemma realNVPTwoBlockDiffeomorph_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : ContDiff ℝ ⊤ s) (hb : ContDiff ℝ ⊤ b)
    (hst : ContDiff ℝ ⊤ sTilde) (hbt : ContDiff ℝ ⊤ bTilde)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPTwoBlockDiffeomorph s b sTilde bTilde hs hb hst hbt z =
      realNVPTwoBlock s b sTilde bTilde z := rfl

/-- Inverse evaluation of `realNVPTwoBlockDiffeomorph`. -/
@[simp, grind =]
lemma realNVPTwoBlockDiffeomorph_symm_apply {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hs : ContDiff ℝ ⊤ s) (hb : ContDiff ℝ ⊤ b)
    (hst : ContDiff ℝ ⊤ sTilde) (hbt : ContDiff ℝ ⊤ bTilde)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPTwoBlockDiffeomorph s b sTilde bTilde hs hb hst hbt).symm y =
      realNVPTwoBlockInverse s b sTilde bTilde y := rfl

/-- Witness showing that the two-block composition `realNVPTwoBlock` modifies every
coordinate on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$ simultaneously. -/
theorem exists_realNVPTwoBlock_ne_coords (n m : ℕ) :
    ∃ (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (sTilde bTilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ⊤ s ∧ ContDiff ℝ ⊤ b ∧ ContDiff ℝ ⊤ sTilde ∧ ContDiff ℝ ⊤ bTilde ∧
      ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        (∀ i : Fin n, (realNVPTwoBlock s b sTilde bTilde z).1.ofLp i ≠ z.1.ofLp i) ∧
        (∀ j : Fin m, (realNVPTwoBlock s b sTilde bTilde z).2.ofLp j ≠ z.2.ofLp j) := by
  let onesM : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ 1)
  let onesN : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)
  refine ⟨fun _ ↦ 0, fun _ ↦ onesM, fun _ ↦ 0, fun _ ↦ onesN,
    contDiff_const, contDiff_const, contDiff_const, contDiff_const, fun z ↦ ?_⟩
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [realNVPTwoBlock_def, onesN]
  · simp [realNVPTwoBlock_def, onesM]

end ComplementaryRealNVP

/-! ### Stretching/Shearing Decomposition and Non-Symplecticity -/

section StretchingAndShearing

/-- Real NVP stretching layer $\xi_A = z_A$, $\xi_B = \mathrm{e}^{s(z_A)} \odot z_B$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$. -/
@[expose]
noncomputable def realNVPStretch {n m : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (z.1, hadamardProd (hadamardExp (s z.1)) z.2)

/-- Definitional equation for `realNVPStretch`. -/
lemma realNVPStretch_def {n m : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPStretch s z = (z.1, hadamardProd (hadamardExp (s z.1)) z.2) := rfl

/-- First component of `realNVPStretch`. -/
@[simp, grind =]
lemma realNVPStretch_fst {n m : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPStretch s z).1 = z.1 := rfl

/-- Second component of `realNVPStretch`. -/
@[simp, grind =]
lemma realNVPStretch_snd {n m : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPStretch s z).2 = hadamardProd (hadamardExp (s z.1)) z.2 := rfl

/-- Real NVP shearing layer $x_A = \xi_A$, $x_B = \xi_B + b(\xi_A)$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$. -/
@[expose]
def realNVPShear {n m : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (ξ.1, ξ.2 + b ξ.1)

/-- Definitional equation for `realNVPShear`. -/
lemma realNVPShear_def {n m : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    realNVPShear b ξ = (ξ.1, ξ.2 + b ξ.1) := rfl

/-- First component of `realNVPShear`. -/
@[simp, grind =]
lemma realNVPShear_fst {n m : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPShear b ξ).1 = ξ.1 := rfl

/-- Second component of `realNVPShear`. -/
@[simp, grind =]
lemma realNVPShear_snd {n m : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (realNVPShear b ξ).2 = ξ.2 + b ξ.1 := rfl

/-- Exact decomposition of the lower-part Real NVP coupling block into a stretching layer
followed by a shearing layer: `realNVPShear b ∘ realNVPStretch s = realNVPForward s b`. -/
@[simp, grind =]
theorem realNVPShear_comp_realNVPStretch {n m : ℕ}
    (s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    realNVPShear b ∘ realNVPStretch s = realNVPForward s b := by
  ext z i <;> rfl

private lemma hasFDerivAt_realNVPStretch_const {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (realNVPStretch (fun _ ↦ c))
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))).prod
        ((hadamardProdCLM n (hadamardExp c)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n))))) z := by
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).prod
      ((hadamardProdCLM n (hadamardExp c)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))))
  have hfun : realNVPStretch (fun _ ↦ c) = L := by
    ext w i <;> simp [L, realNVPStretch_def]
  rw [hfun]
  exact L.hasFDerivAt

/-- Non-symplecticity of the Real NVP stretching layer for every $n > 0$: a constant nonzero
scale $s$ yields a smooth stretching map that is not symplectic. -/
theorem exists_not_isSymplecticMap_realNVPStretch {n : ℕ} (hn : 0 < n) :
    ∃ s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ⊤ s ∧ ¬ IsSymplecticMap (realNVPStretch s) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  refine ⟨fun _ ↦ e₀, contDiff_const, fun hsymp ↦ ?_⟩
  have h0 := (hsymp 0).2 (e₀, 0) (0, e₀)
  have hf := (hasFDerivAt_realNVPStretch_const e₀ 0).fderiv
  rw [hf] at h0
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    hadamardProdCLM_apply, hadamardProd_zero_right, TauCeti.stdSymplecticForm_apply,
    inner_zero_right, sub_zero] at h0
  have hlhs : ⟪e₀, hadamardProd (hadamardExp e₀) e₀⟫_ℝ = Real.exp 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₀]
  have hrhs : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₀]
  rw [hlhs, hrhs] at h0
  have hne : Real.exp 1 ≠ 1 := by
    have hgt : 1 < Real.exp 1 := by simp
    exact hgt.ne'
  exact hne h0

private lemma hasFDerivAt_realNVPShear {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hb : DifferentiableAt ℝ b z.1) :
    HasFDerivAt (realNVPShear b)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) +
          (fderiv ℝ b z.1).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin n))))) z := by
  have hfun : realNVPShear b = fun w ↦ (w.1, w.2 + b w.1) := funext fun w ↦ rfl
  rw [hfun]
  exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hb.hasFDerivAt.comp z hasFDerivAt_fst))

/-- Exact pointwise symplecticity criterion for the Real NVP shearing layer on $\mathbb{R}^{2n}$:
when `b` is differentiable at `z.1`, `realNVPShear b` is symplectic at `z` if and only if
`fderiv ℝ b z.1` is self-adjoint (symmetric) with respect to the Euclidean inner product. -/
theorem isSymplecticAt_realNVPShear_iff {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hb : DifferentiableAt ℝ b z.1) :
    IsSymplecticAt (realNVPShear b) z ↔
      ∀ u v, ⟪fderiv ℝ b z.1 u, v⟫_ℝ = ⟪u, fderiv ℝ b z.1 v⟫_ℝ := by
  have hdiff : DifferentiableAt ℝ (realNVPShear b) z :=
    (hasFDerivAt_realNVPShear hb).differentiableAt
  rw [isSymplecticAt_iff, and_iff_right hdiff, (hasFDerivAt_realNVPShear hb).fderiv]
  constructor
  · intro h u v
    have huv := h (u, 0) (v, 0)
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      add_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.comp_apply, TauCeti.stdSymplecticForm_apply, zero_add,
      inner_zero_left, inner_zero_right, sub_zero] at huv
    exact (sub_eq_zero.mp huv).symm
  · intro hsymm u v
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      add_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.comp_apply, TauCeti.stdSymplecticForm_apply,
      inner_add_left, inner_add_right]
    have hbv := hsymm u.1 v.1
    linarith

/-- Non-symplecticity of the Real NVP shearing layer for every $n > 1$: a linear map with
non-symmetric Jacobian yields a smooth shearing layer that is not symplectic. -/
theorem exists_not_isSymplecticMap_realNVPShear {n : ℕ} (hn : 1 < n) :
    ∃ b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ⊤ b ∧ ¬ IsSymplecticMap (realNVPShear b) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₁).smulRight (EuclideanSpace.single i₀ 1)
  refine ⟨B, B.contDiff, fun hsymp ↦ ?_⟩
  have h0 := (isSymplecticAt_realNVPShear_iff (z := (0 : EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n))) B.differentiableAt).mp (hsymp 0)
      (EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₁ 1)
  rw [B.fderiv] at h0
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hlhs : ⟪B (EuclideanSpace.single i₀ 1), EuclideanSpace.single i₁ 1⟫_ℝ = 0 := by
    simp [B, hne]
  have hrhs : ⟪EuclideanSpace.single i₀ 1, B (EuclideanSpace.single i₁ 1)⟫_ℝ = 1 := by
    simp [B]
  rw [hlhs, hrhs] at h0
  exact zero_ne_one h0

end StretchingAndShearing

/-! ### Volume-Preserving "Real VP" Mean Subtraction and Non-Symplecticity -/

section RealVP

/-- Mean-subtraction layer mapping $v \in \mathbb{R}^m$ to
$v - \overline{v} (1, \dots, 1)$ where $\overline{v} = \frac{1}{m} \sum_{j=1}^m v_j$. -/
@[expose]
noncomputable def subtractMean {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ v.ofLp i - (∑ j : Fin m, v.ofLp j) / (m : ℝ))

/-- Definitional equation for `subtractMean`. -/
lemma subtractMean_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    subtractMean v = WithLp.toLp 2 (fun i ↦ v.ofLp i - (∑ j : Fin m, v.ofLp j) / (m : ℝ)) :=
  rfl

/-- Coordinatewise evaluation of `subtractMean`. -/
@[simp, grind =]
lemma subtractMean_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (subtractMean v).ofLp i = v.ofLp i - (∑ j : Fin m, v.ofLp j) / (m : ℝ) := rfl

/-- Zero-sum property of mean subtraction: for `0 < m`, the coordinates of
`subtractMean v` sum to `0`. -/
@[grind =]
theorem sum_subtractMean_eq_zero {m : ℕ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, (subtractMean v).ofLp i = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [subtractMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hm0, sub_self]

/-- Smoothness ($C^k$) of `subtractMean` on $\mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,m)$. -/
theorem contDiff_subtractMean {m : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (subtractMean (m := m)) := by
  change ContDiff ℝ k (fun v : EuclideanSpace ℝ (Fin m) ↦
    WithLp.toLp 2 (fun i ↦ v.ofLp i - (∑ j : Fin m, v.ofLp j) / (m : ℝ)))
  refine (PiLp.contDiff_toLp (p := 2)).comp ?_
  refine contDiff_pi.mpr fun i ↦ ?_
  have hv : ContDiff ℝ k (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hsum : ContDiff ℝ k (fun v : EuclideanSpace ℝ (Fin m) ↦
      (∑ j : Fin m, v.ofLp j) / (m : ℝ)) :=
    (ContDiff.sum fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).div_const (m : ℝ)
  exact hv.sub hsum

/-- Differentiability of `subtractMean`. -/
theorem differentiable_subtractMean {m : ℕ} :
    Differentiable ℝ (subtractMean (m := m)) :=
  (contDiff_subtractMean (k := 1)).differentiable one_ne_zero

private lemma differentiableAt_realNVPForward {n m : ℕ}
    {s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hs : DifferentiableAt ℝ s z.1) (hb : DifferentiableAt ℝ b z.1) :
    DifferentiableAt ℝ (realNVPForward s b) z := by
  have hfun : realNVPForward s b =
      fun w ↦ (w.1, hadamardProdCLM m (hadamardExp (s w.1)) w.2 + b w.1) := rfl
  rw [hfun]
  have hexp_s : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      hadamardExp (s w.1)) z :=
    DifferentiableAt.comp (g := hadamardExp) z (differentiable_hadamardExp (s z.1))
      (hs.comp z differentiableAt_fst)
  have hprod : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      hadamardProdCLM m (hadamardExp (s w.1)) w.2) z :=
    ((hadamardProdCLM m).differentiableAt.comp z hexp_s).clm_apply differentiableAt_snd
  exact differentiableAt_fst.prodMk (hprod.add (hb.comp z differentiableAt_fst))

/-- Exact Jacobian determinant of the lower-part Real NVP coupling block on phase space
$\mathbb{R}^{2n}$: $\det J_{\varphi}(z) = \exp\bigl(\sum_{i=1}^n s_i(z_1)\bigr)$ whenever $s$
and $b$ are differentiable at $z_1$. -/
theorem det_phaseJacobian_realNVPForward_eq_exp_sum {n : ℕ}
    {s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hs : DifferentiableAt ℝ s z.1) (hb : DifferentiableAt ℝ b z.1) :
    (phaseJacobian (realNVPForward s b) z).det = Real.exp (∑ i : Fin n, (s z.1).ofLp i) := by
  have hφ : DifferentiableAt ℝ (realNVPForward s b) z :=
    differentiableAt_realNVPForward hs hb
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i ↦ Real.exp ((s z.1).ofLp i))
  have h11 : (phaseJacobian (realNVPForward s b) z).toBlocks₁₁ = 1 := by
    ext i j
    rw [Matrix.toBlocks₁₁, Matrix.of_apply, phaseJacobian_inl_inl hφ i j]
    let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hf : (fun q : EuclideanSpace ℝ (Fin n) ↦ (realNVPForward s b (q, z.2)).1.ofLp i) =
        P := rfl
    rw [hf, P.fderiv]
    simp [P, Matrix.one_apply, PiLp.single_apply]
  have h12 : (phaseJacobian (realNVPForward s b) z).toBlocks₁₂ = 0 := by
    ext i j
    rw [Matrix.toBlocks₁₂, Matrix.of_apply, phaseJacobian_inl_inr hφ i j]
    have hf : (fun p : EuclideanSpace ℝ (Fin n) ↦ (realNVPForward s b (z.1, p)).1.ofLp i) =
        fun _ ↦ z.1.ofLp i := rfl
    rw [hf]
    simp [Matrix.zero_apply]
  have h22 : (phaseJacobian (realNVPForward s b) z).toBlocks₂₂ = D := by
    ext i j
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, phaseJacobian_inr_inr hφ i j]
    let c : ℝ := Real.exp ((s z.1).ofLp i)
    let d : ℝ := (b z.1).ofLp i
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      c • (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hf : (fun p : EuclideanSpace ℝ (Fin n) ↦ (realNVPForward s b (z.1, p)).2.ofLp i) =
        fun p ↦ L p + d := by
      ext p
      simp [L, c, d, realNVPForward_snd]
    rw [hf, (L.hasFDerivAt.add_const d).fderiv]
    simp [D, L, c, Matrix.diagonal_apply, PiLp.single_apply]
  have hblk : phaseJacobian (realNVPForward s b) z =
      Matrix.fromBlocks 1 0 (phaseJacobian (realNVPForward s b) z).toBlocks₂₁ D := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (phaseJacobian (realNVPForward s b) z)]
    rw [h11, h12, h22]
  rw [hblk, Matrix.det_fromBlocks_one₁₁, Matrix.mul_zero, sub_zero, Matrix.det_diagonal,
    ← Real.exp_sum]

/-- Exact volume preservation of "Real VP" (Real NVP with mean subtraction on the scale map):
for `0 < n` and differentiable `s, b` at `z.1`, the phase-space Jacobian determinant of
`realNVPForward (subtractMean ∘ s) b` equals `1`. -/
theorem det_phaseJacobian_realVP_eq_one {n : ℕ} (hn : 0 < n)
    {s b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hs : DifferentiableAt ℝ s z.1) (hb : DifferentiableAt ℝ b z.1) :
    (phaseJacobian (realNVPForward (subtractMean ∘ s) b) z).det = 1 := by
  have hs' : DifferentiableAt ℝ (subtractMean ∘ s) z.1 :=
    (differentiable_subtractMean (s z.1)).comp z.1 hs
  rw [det_phaseJacobian_realNVPForward_eq_exp_sum hs' hb, Function.comp_apply,
    sum_subtractMean_eq_zero hn, Real.exp_zero]

/-- Volume preservation does not guarantee symplecticity: for every `1 < n`, there exist
`HasPosDims`, `Real.tanh`-activated `NeuralNetwork.ANN` networks `sNet, bNet` whose Real VP
coupling block `realNVPForward (subtractMean ∘ s) b` is smooth, has Jacobian determinant `1`
everywhere, and fails to be symplectic. -/
theorem exists_realVP_det_eq_one_and_not_isSymplecticMap {n : ℕ} (hn : 1 < n) :
    ∃ sNet bNet : NeuralNetwork.ANN,
      sNet.HasPosDims ∧ bNet.HasPosDims ∧
      ∃ (hs_in : sNet.inDim = n) (hs_out : sNet.outDim = n)
        (hb_in : bNet.inDim = n) (hb_out : bNet.outDim = n),
        let s := sNet.realizeEuclidVec Real.tanh hs_in hs_out
        let b := bNet.realizeEuclidVec Real.tanh hb_in hb_out
        (ContDiff ℝ ⊤ s ∧ ContDiff ℝ ⊤ b) ∧
        (∀ z, (phaseJacobian (realNVPForward (subtractMean ∘ s) b) z).det = 1) ∧
        ¬ IsSymplecticMap (realNVPForward (subtractMean ∘ s) b) := by
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩
  let i₁ : Fin n := ⟨1, hn⟩
  let cBias : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 0
  let sLayer₁ : NeuralNetwork.AffineLayer n n := ⟨0, 0⟩
  let sLayer₂ : NeuralNetwork.AffineLayer n n := ⟨0, cBias⟩
  let sNet : NeuralNetwork.ANN :=
    ⟨n, n, NeuralNetwork.ANNChain.cons sLayer₁ (NeuralNetwork.ANNChain.single sLayer₂)⟩
  let Wb : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = i₁ then 1 else 0
  let bLayer₁ : NeuralNetwork.AffineLayer n n := ⟨1, 0⟩
  let bLayer₂ : NeuralNetwork.AffineLayer n n := ⟨Wb, 0⟩
  let bNet : NeuralNetwork.ANN :=
    ⟨n, n, NeuralNetwork.ANNChain.cons bLayer₁ (NeuralNetwork.ANNChain.single bLayer₂)⟩
  have hpos_s : sNet.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn0, hn0, hn0⟩
  have hpos_b : bNet.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_single]
    exact ⟨hn0, hn0, hn0⟩
  refine ⟨sNet, bNet, hpos_s, hpos_b, rfl, rfl, rfl, rfl, ?_⟩
  have htanh : ContDiff ℝ ⊤ Real.tanh := by
    have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
  have hs_smooth : ContDiff ℝ ⊤ (sNet.realizeEuclidVec Real.tanh rfl rfl) :=
    sNet.contDiff_realizeEuclidVec htanh rfl rfl
  have hb_smooth : ContDiff ℝ ⊤ (bNet.realizeEuclidVec Real.tanh rfl rfl) :=
    bNet.contDiff_realizeEuclidVec htanh rfl rfl
  have hs_diff : Differentiable ℝ (sNet.realizeEuclidVec Real.tanh rfl rfl) :=
    hs_smooth.differentiable (by simp)
  have hb_diff : Differentiable ℝ (bNet.realizeEuclidVec Real.tanh rfl rfl) :=
    hb_smooth.differentiable (by simp)
  refine ⟨⟨hs_smooth, hb_smooth⟩,
    fun z ↦ det_phaseJacobian_realVP_eq_one hn0 (hs_diff z.1) (hb_diff z.1), ?_⟩
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 cBias
  have hs_const : sNet.realizeEuclidVec Real.tanh rfl rfl = fun _ ↦ c := by
    ext q i
    rw [NeuralNetwork.ANN.ofLp_realizeEuclidVec, NeuralNetwork.ANN.realizeAt_rfl]
    simp [sNet, sLayer₂, c, NeuralNetwork.AffineLayer.eval_apply]
  rw [hs_const]
  intro hsymp
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have h0 := (hsymp 0).2 (e₀, 0) (0, e₀)
  let b := bNet.realizeEuclidVec Real.tanh rfl rfl
  let c' := subtractMean c
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).prod
      ((hadamardProdCLM n (hadamardExp c')).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) +
        (fderiv ℝ b 0).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
  have hf_fderiv : HasFDerivAt (realNVPForward (subtractMean ∘ fun _ ↦ c) b) L 0 := by
    have hfun : realNVPForward (subtractMean ∘ fun _ ↦ c) b =
        fun w ↦ (w.1, hadamardProdCLM n (hadamardExp c') w.2 + b w.1) := rfl
    rw [hfun]
    have hb0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ b w.1)
        ((fderiv ℝ b (0 : EuclideanSpace ℝ (Fin n))).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
        (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      HasFDerivAt.comp (g := b) (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (hb_diff 0).hasFDerivAt hasFDerivAt_fst
    exact hasFDerivAt_fst.prodMk
      (((hadamardProdCLM n (hadamardExp c')).hasFDerivAt.comp 0 hasFDerivAt_snd).add hb0)
  rw [hf_fderiv.fderiv] at h0
  simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    hadamardProdCLM_apply, zero_add, add_zero,
    ContinuousLinearMap.map_zero, TauCeti.stdSymplecticForm_apply,
    inner_zero_right, sub_zero] at h0
  have hlhs : ⟪e₀, hadamardProd (hadamardExp c') e₀⟫_ℝ = Real.exp (c'.ofLp i₀) := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₀]
  have hrhs : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₀]
  rw [hlhs, hrhs] at h0
  have hc'_val : c'.ofLp i₀ = 1 - 1 / (n : ℝ) := by
    have hsum : ∑ j : Fin n, c.ofLp j = 1 := by
      simp [c, cBias]
    simp [c', subtractMean_apply, hsum, c, cBias]
  have hpos : (0 : ℝ) < c'.ofLp i₀ := by
    rw [hc'_val]
    have hn1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
    have hdiv : 1 / (n : ℝ) < 1 := (div_lt_one (by positivity)).mpr hn1
    linarith
  have hne : Real.exp (c'.ofLp i₀) ≠ 1 := (Real.one_lt_exp_iff.mpr hpos).ne'
  exact hne h0

end RealVP

end Papers.arxiv_2407_00294
end
