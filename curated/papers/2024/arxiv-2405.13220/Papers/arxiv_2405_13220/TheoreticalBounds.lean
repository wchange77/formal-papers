module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Emma Hart, Julianne Chung,
   Bas Peters, Eldad Haber, "Paired Autoencoders for Likelihood-free Estimation in Inverse
   Problems", arXiv:2405.13220 (v1), https://arxiv.org/abs/2405.13220v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2405_13220.TrainingAndInference

/-!
# Theoretical Residual and Model Error Bounds for Paired Autoencoders

This module formalizes the theoretical residual and reconstruction error bounds from Appendix 7.1
of Matthias Chung, Emma Hart, Julianne Chung, Bas Peters, and Eldad Haber, *Paired Autoencoders
for Likelihood-free Estimation in Inverse Problems* (`arXiv:2405.13220v1`), in Lean with standard
axioms.

## Main declarations

- `PairedAutoencoder.norm_forwardResidual_le_of_lipschitz`,
  `PairedAutoencoder.norm_forwardResidual_le_surrogate_add_reconstructed`,
  `PairedAutoencoder.prop_residual_i`, `PairedAutoencoder.prop_residual_i_uniform`,
  `PairedAutoencoder.prop_residual_i_lipschitzWith`,
  `PairedAutoencoder.norm_forwardResidual_le_surrogate_add_rre`: forward residual norm bounds under
  Lipschitz continuity of $F$ and surrogate reconstruction bounds via $\mathrm{RRE}$.
- `PairedAutoencoder.norm_surrogateInverse_sub_le_add_contract`, `PairedAutoencoder.prop_error1`,
  `PairedAutoencoder.prop_error1_nnreal`, `PairedAutoencoder.prop_error1_contractingWith`,
  `PairedAutoencoder.prop_error1_rma`, `PairedAutoencoder.nonneg_of_contractive`,
  `PairedAutoencoder.prop_error1_of_nontrivial`: model error bounds for contractive model
  autoencoders $D_q \circ E_q$ and their expression via $\mathrm{RMA}$.
- `PairedAutoencoder.norm_encodeData_sub_latentForward_le`,
  `PairedAutoencoder.norm_latentInverse_sub_encodeModel_le`,
  `PairedAutoencoder.thm_error_pointwise`, `PairedAutoencoder.thm_error`,
  `PairedAutoencoder.thm_error_lipschitzWith`, `PairedAutoencoder.thm_error_of_left_inverse`,
  `PairedAutoencoder.thm_error_ofSharedLatent`,
  `PairedAutoencoder.norm_forwardResidual_le_of_thm_error`: full paired autoencoder model error
  bound via Lipschitz constants, $\|\mathbf{M}^\dagger\|$, and $\delta, \xi_b, \xi_M, \xi_q$.
- `contractiveEuclideanPAE`, `contractiveEuclideanPAE_joint_nonvacuity`,
  `globallyBoundedEuclideanPAE`, `globallyBoundedEuclideanPAE_joint_nonvacuity`: concrete
  non-degenerate Euclidean instantiations on `EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace ℝ (Fin 4)`,
  and `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `\label{theory}`, `\label{eq:boundqq}`
  (Appendix 7.1, Proposition 1): `PairedAutoencoder.norm_forwardResidual_le_of_lipschitz`,
  `PairedAutoencoder.norm_forwardResidual_le_surrogate_add_reconstructed`,
  `PairedAutoencoder.prop_residual_i`, `PairedAutoencoder.prop_residual_i_uniform`,
  `PairedAutoencoder.prop_residual_i_lipschitzWith`,
  `PairedAutoencoder.norm_forwardResidual_le_surrogate_add_rre`.
- `\label{prop:error1}` (Appendix 7.1, Proposition 2):
  `PairedAutoencoder.norm_surrogateInverse_sub_le_add_contract`,
  `PairedAutoencoder.prop_error1_nnreal`, `PairedAutoencoder.prop_error1`,
  `PairedAutoencoder.prop_error1_contractingWith`, `PairedAutoencoder.prop_error1_rma`,
  `PairedAutoencoder.prop_error1_rma_of_ae_bound`, `PairedAutoencoder.nonneg_of_contractive`,
  `PairedAutoencoder.prop_error1_of_nontrivial`.
- `\label{thm:error}` (Appendix 7.1, Theorem 3):
  `PairedAutoencoder.norm_encodeData_sub_latentForward_le`,
  `PairedAutoencoder.norm_latentInverse_sub_encodeModel_le`,
  `PairedAutoencoder.thm_error_pointwise`, `PairedAutoencoder.thm_error`,
  `PairedAutoencoder.thm_error_uniform`, `PairedAutoencoder.thm_error_lipschitzWith`,
  `PairedAutoencoder.thm_error_of_left_inverse`, `PairedAutoencoder.thm_error_ofSharedLatent`,
  `PairedAutoencoder.norm_surrogateForward_sub_obs_le`,
  `PairedAutoencoder.thm_error_with_surrogate_and_noise`,
  `PairedAutoencoder.norm_forwardResidual_le_of_thm_error`.

## Formalization Notes

None.
-/
public section
namespace Papers.arxiv_2405_13220
namespace PairedAutoencoder
/-! ## Section 1: Forward Residual Error Bounds -/
section ResidualBounds
variable {Q B Z_q Z_b : Type*} [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
  [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q] [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (P : PairedAutoencoder Q B Z_q Z_b)
omit [SeminormedAddCommGroup B] in
/-- Any upper bound $\varepsilon_q$ on the model estimation error $\|\widehat{\mathbf{q}} -
\mathbf{q}\|$ is necessarily non-negative. -/
theorem eps_q_nonneg_of_bound {q : Q} {b : B} {ε_q : ℝ}
    (hq_hat : ‖P.surrogateInverse b - q‖ ≤ ε_q) : 0 ≤ ε_q := le_trans (norm_nonneg _) hq_hat
/-- Under Lipschitz continuity of the forward operator $F : \mathcal{Q} \to \mathcal{B}$ with
constant $L \ge 0$ and model error bound $\|\widehat{\mathbf{q}} - \mathbf{q}\| \le \varepsilon_q$,
the forward discrepancy satisfies $\|F(\widehat{\mathbf{q}}) - F(\mathbf{q})\| \le L \varepsilon_q$.
-/
theorem norm_forward_surrogateInverse_sub_le (F : Q → B) (q : Q) (b : B) (L ε_q : ℝ)
    (hL : 0 ≤ L) (hF : ∀ q₁ q₂ : Q, ‖F q₁ - F q₂‖ ≤ L * ‖q₁ - q₂‖)
    (hq_hat : ‖P.surrogateInverse b - q‖ ≤ ε_q) : ‖F (P.surrogateInverse b) - F q‖ ≤ L * ε_q :=
  le_trans (hF (P.surrogateInverse b) q) (mul_le_mul_of_nonneg_left hq_hat hL)
/-- First residual bound: for $\mathbf{b} = F(\mathbf{q}) + \boldsymbol{\varepsilon}$, if $F :
\mathcal{Q} \to \mathcal{B}$ is $L$-Lipschitz with $L \ge 0$ and $\|\widehat{\mathbf{q}} -
\mathbf{q}\| \le \varepsilon_q$, then $\|F(\widehat{\mathbf{q}}) - \mathbf{b}\| \le L \varepsilon_q
+ \|\boldsymbol{\varepsilon}\|$. -/
theorem norm_forwardResidual_le_of_lipschitz (F : Q → B) (q : Q) (b ε : B) (L ε_q : ℝ)
    (hb : b = F q + ε) (hL : 0 ≤ L) (hF : ∀ q₁ q₂ : Q, ‖F q₁ - F q₂‖ ≤ L * ‖q₁ - q₂‖)
    (hq_hat : ‖P.surrogateInverse b - q‖ ≤ ε_q) :
    ‖F (P.surrogateInverse b) - b‖ ≤ L * ε_q + ‖ε‖ := by
  have hdecomp : F (P.surrogateInverse b) - b =
      (F (P.surrogateInverse b) - F q) + (F q - b) := by abel
  have hmis : F q - b = -ε := by rw [hb, sub_add_cancel_left]
  calc
    ‖F (P.surrogateInverse b) - b‖ =
        ‖(F (P.surrogateInverse b) - F q) + (F q - b)‖ := by rw [hdecomp]
    _ ≤ ‖F (P.surrogateInverse b) - F q‖ + ‖F q - b‖ := norm_add_le _ _
    _ ≤ L * ‖P.surrogateInverse b - q‖ + ‖F q - b‖ :=
        add_le_add (hF (P.surrogateInverse b) q) le_rfl
    _ ≤ L * ε_q + ‖F q - b‖ := add_le_add (mul_le_mul_of_nonneg_left hq_hat hL) le_rfl
    _ = L * ε_q + ‖ε‖ := by rw [hmis, norm_neg]
/-- Formulation of the first residual bound directly in terms of `forwardResidual` and
`forwardObservation`. -/
theorem norm_forwardResidual_eq_le_of_lipschitz (F : Q → B) (q : Q) (b ε : B) (L ε_q : ℝ)
    (hb : b = forwardObservation F q ε) (hL : 0 ≤ L)
    (hF : ∀ q₁ q₂ : Q, ‖F q₁ - F q₂‖ ≤ L * ‖q₁ - q₂‖) (hq_hat : ‖P.surrogateInverse b - q‖ ≤ ε_q) :
    ‖P.forwardResidual F b‖ ≤ L * ε_q + ‖ε‖ := by
  rw [P.forwardResidual_apply]; rw [forwardObservation_apply] at hb
  exact P.norm_forwardResidual_le_of_lipschitz F q b ε L ε_q hb hL hF hq_hat
omit [SeminormedAddCommGroup Q] in
/-- Second residual bound: for any observation $\mathbf{b} \in \mathcal{B}$, the forward residual
norm is bounded by the surrogate forward approximation error at $\widehat{\mathbf{q}}$ plus the data
reconstruction discrepancy $\|\widehat{\mathbf{b}} - \mathbf{b}\|$. -/
theorem norm_forwardResidual_le_surrogate_add_reconstructed (F : Q → B) (b : B) :
    ‖F (P.surrogateInverse b) - b‖ ≤
      ‖F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ +
        ‖P.reconstructedObs b - b‖ := by
  rw [P.reconstructedObs_apply]
  have hdecomp : F (P.surrogateInverse b) - b =
      (F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))) +
        (P.D_b (P.M (P.E_q (P.surrogateInverse b))) - b) := by abel
  calc
    ‖F (P.surrogateInverse b) - b‖ =
        ‖(F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))) +
          (P.D_b (P.M (P.E_q (P.surrogateInverse b))) - b)‖ := by rw [hdecomp]
    _ ≤ ‖F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ +
          ‖P.D_b (P.M (P.E_q (P.surrogateInverse b))) - b‖ := norm_add_le _ _
omit [SeminormedAddCommGroup Q] in
/-- Equivalent formulation of the second residual bound using `forwardResidual` and
`surrogateForward`. -/
theorem norm_forwardResidual_le_surrogateForward_add_reconstructed (F : Q → B) (b : B) :
    ‖P.forwardResidual F b‖ ≤
      ‖F (P.surrogateInverse b) - P.surrogateForward (P.surrogateInverse b)‖ +
        ‖P.reconstructedObs b - b‖ := by
  rw [P.forwardResidual_apply, P.surrogateForward_apply]
  exact P.norm_forwardResidual_le_surrogate_add_reconstructed F b
/-- Combined residual norm bounds: if $F : \mathcal{Q} \to \mathcal{B}$ is $L$-Lipschitz with $L \ge
0$, $\mathbf{b} = F(\mathbf{q}) + \boldsymbol{\varepsilon}$, and $\|\widehat{\mathbf{q}} -
\mathbf{q}\| \le \varepsilon_q$, then both $\|F(\widehat{\mathbf{q}}) - \mathbf{b}\| \le L
\varepsilon_q + \|\boldsymbol{\varepsilon}\|$ and $\|F(\widehat{\mathbf{q}}) - \mathbf{b}\| \le
\|F(\widehat{\mathbf{q}}) - D_b(\mathbf{M} E_q(\widehat{\mathbf{q}}))\| + \|\widehat{\mathbf{b}} -
\mathbf{b}\|$ hold. -/
theorem prop_residual_i (F : Q → B) (q : Q) (b ε : B) (L ε_q : ℝ)
    (hb : b = F q + ε) (hL : 0 ≤ L) (hF : ∀ q₁ q₂ : Q, ‖F q₁ - F q₂‖ ≤ L * ‖q₁ - q₂‖)
    (hq_hat : ‖P.surrogateInverse b - q‖ ≤ ε_q) : ‖F (P.surrogateInverse b) - b‖ ≤ L * ε_q + ‖ε‖ ∧
      ‖F (P.surrogateInverse b) - b‖ ≤
        ‖F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ +
          ‖P.reconstructedObs b - b‖ :=
  ⟨P.norm_forwardResidual_le_of_lipschitz F q b ε L ε_q hb hL hF hq_hat,
    P.norm_forwardResidual_le_surrogate_add_reconstructed F b⟩
/-- Uniform-over-$\mathcal{Q}$ formulation of the combined residual bounds when the inversion error
bound $\|\widehat{\mathbf{q}}(\mathbf{q}') - \mathbf{q}'\| \le \varepsilon_q$ holds for all
$\mathbf{q}' \in \mathcal{Q}$. -/
theorem prop_residual_i_uniform (F : Q → B) (q : Q) (b ε : B) (L ε_q : ℝ)
    (hb : b = F q + ε) (hL : 0 ≤ L) (hF : ∀ q₁ q₂ : Q, ‖F q₁ - F q₂‖ ≤ L * ‖q₁ - q₂‖)
    (hq_hat : ∀ q' : Q, ‖P.surrogateInverse (F q' + ε) - q'‖ ≤ ε_q) :
    ‖F (P.surrogateInverse b) - b‖ ≤ L * ε_q + ‖ε‖ ∧ ‖F (P.surrogateInverse b) - b‖ ≤
        ‖F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ +
          ‖P.reconstructedObs b - b‖ := by
  have hq : ‖P.surrogateInverse b - q‖ ≤ ε_q := by rw [hb]; exact hq_hat q
  exact P.prop_residual_i F q b ε L ε_q hb hL hF hq
/-- Formulation of the combined residual bounds using Mathlib's `LipschitzWith` predicate and
`NNReal` constants. -/
theorem prop_residual_i_lipschitzWith (F : Q → B) (q : Q) (b ε : B) (L ε_q : NNReal)
    (hb : b = F q + ε) (hF : LipschitzWith L F) (hq_hat : ‖P.surrogateInverse b - q‖ ≤ (ε_q : ℝ)) :
    ‖F (P.surrogateInverse b) - b‖ ≤ (L : ℝ) * (ε_q : ℝ) + ‖ε‖ ∧ ‖F (P.surrogateInverse b) - b‖ ≤
        ‖F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ +
          ‖P.reconstructedObs b - b‖ := by
  refine P.prop_residual_i F q b ε (L : ℝ) (ε_q : ℝ) hb L.coe_nonneg (fun q₁ q₂ ↦ ?_) hq_hat
  simpa [dist_eq_norm] using hF.dist_le_mul q₁ q₂
omit [SeminormedAddCommGroup Q] in
/-- When $\widehat{\mathbf{q}} = \mathbf{q}$ (zero model recovery error), the forward residual norm
for $\mathbf{b} = F(\mathbf{q}) + \boldsymbol{\varepsilon}$ equals the noise norm
$\|\boldsymbol{\varepsilon}\|$. -/
theorem norm_forwardResidual_eq_norm_noise_of_exact_inverse (F : Q → B) (q : Q) (b ε : B)
    (hb : b = F q + ε) (hq_hat : P.surrogateInverse b = q) :
    ‖F (P.surrogateInverse b) - b‖ = ‖ε‖ := by
  rw [hq_hat, hb, sub_add_cancel_left, norm_neg]
end ResidualBounds
section ResidualRREBounds
variable {Q B Z_q Z_b : Type*} [NormedAddCommGroup B] [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
  [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (P : PairedAutoencoder Q B Z_q Z_b)
/-- For any non-zero observation $\mathbf{b} \neq 0$, the second residual bound is expressed in
terms of the computable relative residual estimate $\mathrm{RRE}(\mathbf{b})$ as
$\|F(\widehat{\mathbf{q}}) - \mathbf{b}\| \le \|F(\widehat{\mathbf{q}}) - D_b(\mathbf{M}
E_q(\widehat{\mathbf{q}}))\| + \mathrm{RRE}(\mathbf{b}) \|\mathbf{b}\|$. -/
theorem norm_forwardResidual_le_surrogate_add_rre (F : Q → B) {b : B} (hb : b ≠ 0) :
    ‖F (P.surrogateInverse b) - b‖ ≤
      ‖F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ + P.rre b * ‖b‖ := by
  rw [← P.norm_reconstructedObs_sub_eq_rre_mul_norm hb]
  have hdecomp : F (P.surrogateInverse b) - b =
      (F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))) +
        (P.reconstructedObs b - b) := by rw [P.reconstructedObs_apply]; abel
  calc
    ‖F (P.surrogateInverse b) - b‖ =
        ‖(F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))) +
          (P.reconstructedObs b - b)‖ := by rw [hdecomp]
    _ ≤ ‖F (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ +
          ‖P.reconstructedObs b - b‖ := norm_add_le _ _
/-- When the surrogate forward operator agrees with $F$ at $\widehat{\mathbf{q}}$ and $\mathbf{b}
\neq 0$, the forward residual norm equals $\mathrm{RRE}(\mathbf{b}) \|\mathbf{b}\|$. -/
theorem norm_forwardResidual_eq_rre_mul_norm_of_exact_surrogate (F : Q → B) {b : B} (hb : b ≠ 0)
    (h_surr : P.D_b (P.M (P.E_q (P.surrogateInverse b))) = F (P.surrogateInverse b)) :
    ‖F (P.surrogateInverse b) - b‖ = P.rre b * ‖b‖ := by
  rw [← P.norm_reconstructedObs_sub_eq_rre_mul_norm hb, P.reconstructedObs_apply, h_surr]
end ResidualRREBounds
/-! ## Section 2: Contractive Model Autoencoder Error Bound -/
section ContractiveAutoencoderBounds
variable {Q B Z_q Z_b : Type*} [SeminormedAddCommGroup Q]
  [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q] [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (P : PairedAutoencoder Q B Z_q Z_b)
/-- Intermediate three-term triangle inequality decomposition for the model estimation error
$\|\widehat{\mathbf{q}} - \mathbf{q}\|$ when $D_q \circ E_q$ is $L$-Lipschitz. -/
theorem norm_surrogateInverse_sub_le_add_contract (q : Q) (b : B) (L : ℝ)
    (hContract : ∀ q₁ q₂ : Q, ‖P.D_q (P.E_q q₁) - P.D_q (P.E_q q₂)‖ ≤ L * ‖q₁ - q₂‖) :
    ‖P.surrogateInverse b - q‖ ≤ ‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
        L * ‖P.surrogateInverse b - q‖ + ‖P.D_q (P.E_q q) - q‖ := by
  have hdecomp : P.surrogateInverse b - q =
      (P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))) +
        (P.D_q (P.E_q (P.surrogateInverse b)) - P.D_q (P.E_q q)) + (P.D_q (P.E_q q) - q) := by abel
  calc
    ‖P.surrogateInverse b - q‖ = ‖(P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))) +
          (P.D_q (P.E_q (P.surrogateInverse b)) - P.D_q (P.E_q q)) +
            (P.D_q (P.E_q q) - q)‖ := by rw [hdecomp]
    _ ≤ ‖(P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))) +
          (P.D_q (P.E_q (P.surrogateInverse b)) - P.D_q (P.E_q q))‖ +
            ‖P.D_q (P.E_q q) - q‖ := norm_add_le _ _
    _ ≤ ‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
          ‖P.D_q (P.E_q (P.surrogateInverse b)) - P.D_q (P.E_q q)‖ +
            ‖P.D_q (P.E_q q) - q‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
          L * ‖P.surrogateInverse b - q‖ + ‖P.D_q (P.E_q q) - q‖ := by
        gcongr; exact hContract (P.surrogateInverse b) q
/-- Formulation of the contractive model autoencoder error bound with non-negative contraction
constant `L : NNReal` satisfying `(L : ℝ) < 1`. -/
theorem prop_error1_nnreal (q : Q) (b : B) (L : NNReal) (hL : (L : ℝ) < 1)
    (hContract : ∀ q₁ q₂ : Q, ‖P.D_q (P.E_q q₁) - P.D_q (P.E_q q₂)‖ ≤ (L : ℝ) * ‖q₁ - q₂‖) :
    ‖P.surrogateInverse b - q‖ ≤ 1 / (1 - (L : ℝ)) *
        (‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
          ‖P.D_q (P.E_q q) - q‖) := by
  have hstep := P.norm_surrogateInverse_sub_le_add_contract q b (L : ℝ) hContract
  have h1L : 0 < 1 - (L : ℝ) := sub_pos.mpr hL
  have hmul : (1 - (L : ℝ)) * ‖P.surrogateInverse b - q‖ ≤
      ‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
        ‖P.D_q (P.E_q q) - q‖ := by linarith
  rw [one_div_mul_eq_div, le_div_iff₀' h1L]; exact hmul
/-- Contractive model autoencoder error bound: if $D_q \circ E_q : \mathcal{Q} \to \mathcal{Q}$
satisfies $\|D_q(E_q(\mathbf{q}_1)) - D_q(E_q(\mathbf{q}_2))\| \le L \|\mathbf{q}_1 -
\mathbf{q}_2\|$ with $0 \le L < 1$, then $\|\widehat{\mathbf{q}} - \mathbf{q}\| \le \frac{1}{1 -
L} (\|\widehat{\mathbf{q}} - D_q(E_q(\widehat{\mathbf{q}}))\| + \|D_q(E_q(\mathbf{q})) -
\mathbf{q}\|)$. -/
theorem prop_error1 (q : Q) (b : B) (L : ℝ) (hL0 : 0 ≤ L) (hL : L < 1)
    (hContract : ∀ q₁ q₂ : Q, ‖P.D_q (P.E_q q₁) - P.D_q (P.E_q q₂)‖ ≤ L * ‖q₁ - q₂‖) :
    ‖P.surrogateInverse b - q‖ ≤ 1 / (1 - L) *
        (‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
          ‖P.D_q (P.E_q q) - q‖) := by
  let Lnn : NNReal := ⟨L, hL0⟩
  exact P.prop_error1_nnreal q b Lnn hL hContract
/-- Combining the contractive model autoencoder bound with the first forward residual bound under
Lipschitz continuity of $F$. -/
theorem norm_forwardResidual_le_of_prop_error1 [SeminormedAddCommGroup B]
    (F : Q → B) (q : Q) (b ε : B) (L_F L_ae : ℝ) (hb : b = F q + ε) (hL_F : 0 ≤ L_F)
    (hF : ∀ q₁ q₂ : Q, ‖F q₁ - F q₂‖ ≤ L_F * ‖q₁ - q₂‖) (hL_ae0 : 0 ≤ L_ae) (hL_ae : L_ae < 1)
    (hContract : ∀ q₁ q₂ : Q, ‖P.D_q (P.E_q q₁) - P.D_q (P.E_q q₂)‖ ≤ L_ae * ‖q₁ - q₂‖) :
    ‖F (P.surrogateInverse b) - b‖ ≤ L_F * (1 / (1 - L_ae) *
        (‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
          ‖P.D_q (P.E_q q) - q‖)) + ‖ε‖ := P.norm_forwardResidual_le_of_lipschitz F q b ε L_F
    (1 / (1 - L_ae) * (‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
        ‖P.D_q (P.E_q q) - q‖)) hb hL_F hF (P.prop_error1 q b L_ae hL_ae0 hL_ae hContract)
end ContractiveAutoencoderBounds
section ContractiveRMABounds
variable {Q B Z_q Z_b : Type*} [NormedAddCommGroup Q] [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
  [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (P : PairedAutoencoder Q B Z_q Z_b)
/-- Formulation of the contractive model autoencoder error bound using Mathlib's `ContractingWith`
predicate on `fun q' ↦ P.D_q (P.E_q q')`. -/
theorem prop_error1_contractingWith (q : Q) (b : B) (L : NNReal)
    (hContract : ContractingWith L (fun q' : Q ↦ P.D_q (P.E_q q'))) : ‖P.surrogateInverse b - q‖ ≤
      1 / (1 - (L : ℝ)) * (‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
          ‖P.D_q (P.E_q q) - q‖) := by
  have hL : (L : ℝ) < 1 := by exact_mod_cast hContract.1
  refine P.prop_error1_nnreal q b L hL (fun q₁ q₂ ↦ ?_)
  simpa [dist_eq_norm] using hContract.2.dist_le_mul q₁ q₂
/-- For $\widehat{\mathbf{q}} \neq 0$, the contractive model autoencoder error bound is expressed in
terms of the computable recovered model autoencoder metric $\mathrm{RMA}(\widehat{\mathbf{q}})$ as
$\|\widehat{\mathbf{q}} - \mathbf{q}\| \le \frac{1}{1 - L} (\mathrm{RMA}(\widehat{\mathbf{q}})
\|\widehat{\mathbf{q}}\| + \|D_q(E_q(\mathbf{q})) - \mathbf{q}\|)$. -/
theorem prop_error1_rma (q : Q) (b : B) (L : ℝ) (hL0 : 0 ≤ L) (hL : L < 1)
    (hContract : ∀ q₁ q₂ : Q, ‖P.D_q (P.E_q q₁) - P.D_q (P.E_q q₂)‖ ≤ L * ‖q₁ - q₂‖)
    (hq_hat : P.surrogateInverse b ≠ 0) : ‖P.surrogateInverse b - q‖ ≤ 1 / (1 - L) *
        (P.rma (P.surrogateInverse b) * ‖P.surrogateInverse b‖ + ‖P.D_q (P.E_q q) - q‖) := by
  rw [P.rma_mul_norm hq_hat]; exact P.prop_error1 q b L hL0 hL hContract
/-- When $\widehat{\mathbf{q}} \neq 0$ and the model autoencoder reconstruction error at the true
model $\mathbf{q}$ is bounded by $\xi_q$, the contractive error bound reduces to $\frac{1}{1 - L}
(\mathrm{RMA}(\widehat{\mathbf{q}}) \|\widehat{\mathbf{q}}\| + \xi_q)$. -/
theorem prop_error1_rma_of_ae_bound (q : Q) (b : B) (L ξ_q : ℝ) (hL0 : 0 ≤ L) (hL : L < 1)
    (hContract : ∀ q₁ q₂ : Q, ‖P.D_q (P.E_q q₁) - P.D_q (P.E_q q₂)‖ ≤ L * ‖q₁ - q₂‖)
    (hq_hat : P.surrogateInverse b ≠ 0) (h_ae_q : ‖P.D_q (P.E_q q) - q‖ ≤ ξ_q) :
    ‖P.surrogateInverse b - q‖ ≤ 1 / (1 - L) *
        (P.rma (P.surrogateInverse b) * ‖P.surrogateInverse b‖ + ξ_q) := by
  have h1 := P.prop_error1_rma q b L hL0 hL hContract hq_hat
  have hpos : 0 ≤ 1 / (1 - L) := one_div_nonneg.mpr (sub_nonneg.mpr (le_of_lt hL))
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hpos); linarith
/-- On any nontrivial normed space $\mathcal{Q}$, any Lipschitz constant $L$ for
$D_q \circ E_q$ automatically satisfies $0 \le L$. -/
theorem nonneg_of_contractive [Nontrivial Q] (L : ℝ)
    (hContract : ∀ q₁ q₂ : Q, ‖P.D_q (P.E_q q₁) - P.D_q (P.E_q q₂)‖ ≤ L * ‖q₁ - q₂‖) :
    0 ≤ L := by
  obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne Q
  have hpos : 0 < ‖q₁ - q₂‖ := norm_sub_pos_iff.mpr hne
  have hle : 0 ≤ L * ‖q₁ - q₂‖ := le_trans (norm_nonneg _) (hContract q₁ q₂)
  exact nonneg_of_mul_nonneg_left hle hpos
/-- On any nontrivial normed space $\mathcal{Q}$, the non-negativity hypothesis $0 \le L$ in
`prop_error1` is discharged automatically from the contraction inequality. -/
theorem prop_error1_of_nontrivial [Nontrivial Q] (q : Q) (b : B) (L : ℝ) (hL : L < 1)
    (hContract : ∀ q₁ q₂ : Q, ‖P.D_q (P.E_q q₁) - P.D_q (P.E_q q₂)‖ ≤ L * ‖q₁ - q₂‖) :
    ‖P.surrogateInverse b - q‖ ≤ 1 / (1 - L) *
        (‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ +
          ‖P.D_q (P.E_q q) - q‖) :=
  P.prop_error1 q b L (P.nonneg_of_contractive L hContract) hL hContract
end ContractiveRMABounds
/-! ## Section 3: Full Paired Autoencoder Model Error Bound -/
section FullModelErrorBound
variable {Q B Z_q Z_b : Type*} [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
  [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q] [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (P : PairedAutoencoder Q B Z_q Z_b)
omit [SeminormedAddCommGroup Q] in
/-- Any upper bound $\delta$ on the surrogate forward data error $\|\bar{\mathbf{b}} - \mathbf{b}\|$
is non-negative. -/
theorem delta_nonneg_of_bound {q : Q} {b : B} {δ : ℝ}
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ) : 0 ≤ δ := le_trans (norm_nonneg _) h_bbar
omit [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B] in
/-- Any uniform upper bound $\xi_b$ on the latent data autoencoder error $\|E_b(D_b(\mathbf{z}_b)) -
\mathbf{z}_b\|$ is non-negative. -/
theorem xi_b_nonneg_of_bound {ξ_b : ℝ}
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ ξ_b) : 0 ≤ ξ_b :=
  le_trans (norm_nonneg _) (h_ae_b 0)
omit [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B] in
/-- Any uniform upper bound $\xi_M$ on the latent inverse defect $\|\mathbf{M}^\dagger \mathbf{M}
\mathbf{z}_q - \mathbf{z}_q\|$ is non-negative. -/
theorem xi_M_nonneg_of_bound {ξ_M : ℝ}
    (h_M : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ ξ_M) : 0 ≤ ξ_M :=
  le_trans (norm_nonneg _) (h_M 0)
omit [SeminormedAddCommGroup B] in
/-- Any uniform upper bound $\xi_q$ on the model autoencoder error $\|D_q(E_q(\mathbf{q}')) -
\mathbf{q}'\|$ at a model $\mathbf{q} \in \mathcal{Q}$ is non-negative. -/
theorem xi_q_nonneg_of_bound (q : Q) {ξ_q : ℝ}
    (h_ae_q : ∀ q' : Q, ‖P.D_q (P.E_q q') - q'‖ ≤ ξ_q) : 0 ≤ ξ_q :=
  le_trans (norm_nonneg _) (h_ae_q q)
omit [SeminormedAddCommGroup Q] in
/-- Pointwise latent data-space error bound: if $E_b$ is $L_b$-Lipschitz with $L_b \ge 0$,
$\|\bar{\mathbf{b}} - \mathbf{b}\| \le \delta$, and $\|E_b(D_b(\mathbf{M} E_q(\mathbf{q}))) -
\mathbf{M} E_q(\mathbf{q})\| \le \xi_b$, then $\|E_b(\mathbf{b}) - \mathbf{M} E_q(\mathbf{q})\| \le
L_b \delta + \xi_b$. -/
theorem norm_encodeData_sub_latentForward_le_pointwise (q : Q) (b : B) (L_b δ ξ_b : ℝ)
    (hL_b : 0 ≤ L_b) (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ‖P.E_b (P.D_b (P.M (P.E_q q))) - P.M (P.E_q q)‖ ≤ ξ_b) :
    ‖P.E_b b - P.M (P.E_q q)‖ ≤ L_b * δ + ξ_b := by
  have hdecomp : P.E_b b - P.M (P.E_q q) = (P.E_b b - P.E_b (P.surrogateForward q)) +
        (P.E_b (P.surrogateForward q) - P.M (P.E_q q)) := by abel
  have h_bbar_rev : ‖b - P.surrogateForward q‖ ≤ δ := by rw [norm_sub_rev]; exact h_bbar
  have h_eb_bbar : ‖P.E_b b - P.E_b (P.surrogateForward q)‖ ≤ L_b * δ :=
    le_trans (hLip_b b (P.surrogateForward q)) (mul_le_mul_of_nonneg_left h_bbar_rev hL_b)
  have h_eb_ae : ‖P.E_b (P.surrogateForward q) - P.M (P.E_q q)‖ ≤ ξ_b := by
    rw [P.surrogateForward_apply]; exact h_ae_b
  calc
    ‖P.E_b b - P.M (P.E_q q)‖ = ‖(P.E_b b - P.E_b (P.surrogateForward q)) +
          (P.E_b (P.surrogateForward q) - P.M (P.E_q q))‖ := by rw [hdecomp]
    _ ≤ ‖P.E_b b - P.E_b (P.surrogateForward q)‖ +
          ‖P.E_b (P.surrogateForward q) - P.M (P.E_q q)‖ := norm_add_le _ _
    _ ≤ L_b * δ + ξ_b := add_le_add h_eb_bbar h_eb_ae
omit [SeminormedAddCommGroup Q] in
/-- Latent data-space error bound: if $E_b$ is $L_b$-Lipschitz with $L_b \ge 0$, $\|\bar{\mathbf{b}}
- \mathbf{b}\| \le \delta$, and $\|E_b(D_b(\mathbf{z}_b)) - \mathbf{z}_b\| \le \xi_b$ for all
$\mathbf{z}_b \in \mathcal{Z}_b$, then $\|E_b(\mathbf{b}) - \mathbf{M} E_q(\mathbf{q})\| \le L_b
\delta + \xi_b$. -/
theorem norm_encodeData_sub_latentForward_le (q : Q) (b : B) (L_b δ ξ_b : ℝ)
    (hL_b : 0 ≤ L_b) (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ ξ_b) :
    ‖P.E_b b - P.M (P.E_q q)‖ ≤ L_b * δ + ξ_b :=
  P.norm_encodeData_sub_latentForward_le_pointwise q b L_b δ ξ_b hL_b hLip_b h_bbar
    (h_ae_b (P.M (P.E_q q)))
omit [SeminormedAddCommGroup Q] in
/-- Pointwise latent model-space error bound: under the latent data-space hypotheses and
$\|\mathbf{M}^\dagger \mathbf{M} E_q(\mathbf{q}) - E_q(\mathbf{q})\| \le \xi_M$, the latent inverse
estimate satisfies $\|\mathbf{M}^\dagger E_b(\mathbf{b}) - E_q(\mathbf{q})\| \le
\|\mathbf{M}^\dagger\| (L_b \delta + \xi_b) + \xi_M$. -/
theorem norm_latentInverse_sub_encodeModel_le_pointwise (q : Q) (b : B) (L_b δ ξ_b ξ_M : ℝ)
    (hL_b : 0 ≤ L_b) (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ‖P.E_b (P.D_b (P.M (P.E_q q))) - P.M (P.E_q q)‖ ≤ ξ_b)
    (h_M : ‖P.M_dag (P.M (P.E_q q)) - P.E_q q‖ ≤ ξ_M) :
    ‖P.M_dag (P.E_b b) - P.E_q q‖ ≤ ‖P.M_dag‖ * (L_b * δ + ξ_b) + ξ_M := by
  have hdecomp : P.M_dag (P.E_b b) - P.E_q q =
      P.M_dag (P.E_b b - P.M (P.E_q q)) + (P.M_dag (P.M (P.E_q q)) - P.E_q q) := by
    rw [map_sub]; abel
  have hdata :=
    P.norm_encodeData_sub_latentForward_le_pointwise q b L_b δ ξ_b hL_b hLip_b h_bbar h_ae_b
  have hM_dag : ‖P.M_dag (P.E_b b - P.M (P.E_q q))‖ ≤ ‖P.M_dag‖ * (L_b * δ + ξ_b) :=
    le_trans (P.M_dag.le_opNorm _) (mul_le_mul_of_nonneg_left hdata (norm_nonneg P.M_dag))
  calc
    ‖P.M_dag (P.E_b b) - P.E_q q‖ =
        ‖P.M_dag (P.E_b b - P.M (P.E_q q)) + (P.M_dag (P.M (P.E_q q)) - P.E_q q)‖ := by
        rw [hdecomp]
    _ ≤ ‖P.M_dag (P.E_b b - P.M (P.E_q q))‖ + ‖P.M_dag (P.M (P.E_q q)) - P.E_q q‖ :=
        norm_add_le _ _
    _ ≤ ‖P.M_dag‖ * (L_b * δ + ξ_b) + ξ_M := add_le_add hM_dag h_M
omit [SeminormedAddCommGroup Q] in
/-- Latent model-space error bound: under the latent data-space hypotheses and $\|\mathbf{M}^\dagger
\mathbf{M} \mathbf{z}_q - \mathbf{z}_q\| \le \xi_M$ for all $\mathbf{z}_q \in \mathcal{Z}_q$, the
latent inverse estimate satisfies $\|\mathbf{M}^\dagger E_b(\mathbf{b}) - E_q(\mathbf{q})\| \le
\|\mathbf{M}^\dagger\| (L_b \delta + \xi_b) + \xi_M$. -/
theorem norm_latentInverse_sub_encodeModel_le (q : Q) (b : B) (L_b δ ξ_b ξ_M : ℝ)
    (hL_b : 0 ≤ L_b) (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ ξ_b)
    (h_M : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ ξ_M) :
    ‖P.M_dag (P.E_b b) - P.E_q q‖ ≤ ‖P.M_dag‖ * (L_b * δ + ξ_b) + ξ_M :=
  P.norm_latentInverse_sub_encodeModel_le_pointwise q b L_b δ ξ_b ξ_M hL_b hLip_b h_bbar
    (h_ae_b (P.M (P.E_q q))) (h_M (P.E_q q))
omit [SeminormedAddCommGroup B] in
/-- Decoder stage of the model error proof: if $D_q$ is $L_q$-Lipschitz and $\|D_q(E_q(\mathbf{q}))
- \mathbf{q}\| \le \xi_q$, then $\|\widehat{\mathbf{q}} - \mathbf{q}\| \le L_q \|\mathbf{M}^\dagger
E_b(\mathbf{b}) - E_q(\mathbf{q})\| + \xi_q$. -/
theorem norm_surrogateInverse_sub_le_of_latent_bound (q : Q) (b : B) (L_q ξ_q : ℝ)
    (hLip_q : ∀ z₁ z₂ : Z_q, ‖P.D_q z₁ - P.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_ae_q : ‖P.D_q (P.E_q q) - q‖ ≤ ξ_q) :
    ‖P.surrogateInverse b - q‖ ≤ L_q * ‖P.M_dag (P.E_b b) - P.E_q q‖ + ξ_q := by
  rw [P.surrogateInverse_apply]
  have hdecomp : P.D_q (P.M_dag (P.E_b b)) - q =
      (P.D_q (P.M_dag (P.E_b b)) - P.D_q (P.E_q q)) + (P.D_q (P.E_q q) - q) := by abel
  calc
    ‖P.D_q (P.M_dag (P.E_b b)) - q‖ =
        ‖(P.D_q (P.M_dag (P.E_b b)) - P.D_q (P.E_q q)) + (P.D_q (P.E_q q) - q)‖ := by rw [hdecomp]
    _ ≤ ‖P.D_q (P.M_dag (P.E_b b)) - P.D_q (P.E_q q)‖ + ‖P.D_q (P.E_q q) - q‖ := norm_add_le _ _
    _ ≤ L_q * ‖P.M_dag (P.E_b b) - P.E_q q‖ + ξ_q :=
        add_le_add (hLip_q (P.M_dag (P.E_b b)) (P.E_q q)) h_ae_q
/-- Pointwise paired autoencoder model error bound: if $E_b$ is $L_b$-Lipschitz ($L_b \ge 0$), $D_q$
is $L_q$-Lipschitz ($L_q \ge 0$), $\|\bar{\mathbf{b}} - \mathbf{b}\| \le \delta$, and the
latent/model reconstruction defects at $\mathbf{q}$ are bounded by $\xi_b, \xi_M, \xi_q$, then
$\|\widehat{\mathbf{q}} - \mathbf{q}\| \le L_q (\|\mathbf{M}^\dagger\| (L_b \delta + \xi_b) + \xi_M)
+ \xi_q$. -/
theorem thm_error_pointwise (q : Q) (b : B) (L_b L_q δ ξ_b ξ_M ξ_q : ℝ)
    (hL_b : 0 ≤ L_b) (hL_q : 0 ≤ L_q)
    (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (hLip_q : ∀ z₁ z₂ : Z_q, ‖P.D_q z₁ - P.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ‖P.E_b (P.D_b (P.M (P.E_q q))) - P.M (P.E_q q)‖ ≤ ξ_b)
    (h_M : ‖P.M_dag (P.M (P.E_q q)) - P.E_q q‖ ≤ ξ_M) (h_ae_q : ‖P.D_q (P.E_q q) - q‖ ≤ ξ_q) :
    ‖P.surrogateInverse b - q‖ ≤ L_q * (‖P.M_dag‖ * (L_b * δ + ξ_b) + ξ_M) + ξ_q := by
  have hdec := P.norm_surrogateInverse_sub_le_of_latent_bound q b L_q ξ_q hLip_q h_ae_q
  have hlat :=
    P.norm_latentInverse_sub_encodeModel_le_pointwise q b L_b δ ξ_b ξ_M hL_b hLip_b h_bbar h_ae_b
      h_M
  exact le_trans hdec (add_le_add (mul_le_mul_of_nonneg_left hlat hL_q) le_rfl)
/-- Full paired autoencoder model error bound: if $E_b : \mathcal{B} \to \mathcal{Z}_b$ and $D_q :
\mathcal{Z}_q \to \mathcal{Q}$ are Lipschitz continuous with constants $L_b, L_q \ge 0$,
$\|\bar{\mathbf{b}} - \mathbf{b}\| \le \delta$, and for all $\mathbf{z}_b \in \mathcal{Z}_b$,
$\mathbf{z}_q \in \mathcal{Z}_q$, and $\mathbf{q}' \in \mathcal{Q}$, $\|E_b(D_b(\mathbf{z}_b)) -
\mathbf{z}_b\| \le \xi_b$, $\|\mathbf{M}^\dagger \mathbf{M} \mathbf{z}_q - \mathbf{z}_q\| \le
\xi_M$, and $\|D_q(E_q(\mathbf{q}')) - \mathbf{q}'\| \le \xi_q$, then $\|\widehat{\mathbf{q}} -
\mathbf{q}\| \le L_q (\|\mathbf{M}^\dagger\| (L_b \delta + \xi_b) + \xi_M) + \xi_q$. -/
theorem thm_error (q : Q) (b : B) (L_b L_q δ ξ_b ξ_M ξ_q : ℝ) (hL_b : 0 ≤ L_b) (hL_q : 0 ≤ L_q)
    (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (hLip_q : ∀ z₁ z₂ : Z_q, ‖P.D_q z₁ - P.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ ξ_b)
    (h_M : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ ξ_M)
    (h_ae_q : ∀ q' : Q, ‖P.D_q (P.E_q q') - q'‖ ≤ ξ_q) :
    ‖P.surrogateInverse b - q‖ ≤ L_q * (‖P.M_dag‖ * (L_b * δ + ξ_b) + ξ_M) + ξ_q :=
  P.thm_error_pointwise q b L_b L_q δ ξ_b ξ_M ξ_q hL_b hL_q hLip_b hLip_q h_bbar
    (h_ae_b (P.M (P.E_q q))) (h_M (P.E_q q)) (h_ae_q q)
/-- Uniform-over-$\mathcal{Q}$ formulation of the full paired autoencoder model error bound. -/
theorem thm_error_uniform (b : Q → B) (L_b L_q δ ξ_b ξ_M ξ_q : ℝ) (hL_b : 0 ≤ L_b) (hL_q : 0 ≤ L_q)
    (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (hLip_q : ∀ z₁ z₂ : Z_q, ‖P.D_q z₁ - P.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_bbar : ∀ q : Q, ‖P.surrogateForward q - b q‖ ≤ δ)
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ ξ_b)
    (h_M : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ ξ_M)
    (h_ae_q : ∀ q' : Q, ‖P.D_q (P.E_q q') - q'‖ ≤ ξ_q) (q : Q) :
    ‖P.surrogateInverse (b q) - q‖ ≤ L_q * (‖P.M_dag‖ * (L_b * δ + ξ_b) + ξ_M) + ξ_q :=
  P.thm_error q (b q) L_b L_q δ ξ_b ξ_M ξ_q hL_b hL_q hLip_b hLip_q (h_bbar q) h_ae_b h_M h_ae_q
/-- Formulation of the full paired autoencoder model error bound using Mathlib's `LipschitzWith` and
`NNReal` error constants. -/
theorem thm_error_lipschitzWith (q : Q) (b : B) (L_b L_q δ ξ_b ξ_M ξ_q : NNReal)
    (hLip_b : LipschitzWith L_b P.E_b) (hLip_q : LipschitzWith L_q P.D_q)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ (δ : ℝ))
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ (ξ_b : ℝ))
    (h_M : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ (ξ_M : ℝ))
    (h_ae_q : ∀ q' : Q, ‖P.D_q (P.E_q q') - q'‖ ≤ (ξ_q : ℝ)) : ‖P.surrogateInverse b - q‖ ≤
      (L_q : ℝ) * (‖P.M_dag‖ * ((L_b : ℝ) * (δ : ℝ) + (ξ_b : ℝ)) + (ξ_M : ℝ)) + (ξ_q : ℝ) := by
  refine P.thm_error q b (L_b : ℝ) (L_q : ℝ) (δ : ℝ) (ξ_b : ℝ) (ξ_M : ℝ) (ξ_q : ℝ)
    L_b.coe_nonneg L_q.coe_nonneg (fun b₁ b₂ ↦ ?_) (fun z₁ z₂ ↦ ?_) h_bbar h_ae_b h_M h_ae_q
  · simpa [dist_eq_norm] using hLip_b.dist_le_mul b₁ b₂
  · simpa [dist_eq_norm] using hLip_q.dist_le_mul z₁ z₂
/-- Special case of the model error bound when $\mathbf{M}^\dagger \mathbf{M} = \mathbf{I}$ (so
$\xi_M = 0$ vanishes). -/
theorem thm_error_of_left_inverse (q : Q) (b : B) (L_b L_q δ ξ_b ξ_q : ℝ)
    (hL_b : 0 ≤ L_b) (hL_q : 0 ≤ L_q)
    (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (hLip_q : ∀ z₁ z₂ : Z_q, ‖P.D_q z₁ - P.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ ξ_b)
    (h_M_id : ∀ z_q : Z_q, P.M_dag (P.M z_q) = z_q)
    (h_ae_q : ∀ q' : Q, ‖P.D_q (P.E_q q') - q'‖ ≤ ξ_q) :
    ‖P.surrogateInverse b - q‖ ≤ L_q * (‖P.M_dag‖ * (L_b * δ + ξ_b)) + ξ_q := by
  have hM0 : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ 0 := fun z_q ↦ by
    rw [h_M_id z_q, sub_self, norm_zero]
  simpa only [add_zero] using
    P.thm_error q b L_b L_q δ ξ_b 0 ξ_q hL_b hL_q hLip_b hLip_q h_bbar h_ae_b hM0 h_ae_q
/-- Special case of the model error bound when both autoencoders and the latent inverse are exact
($\xi_b = \xi_M = \xi_q = 0$). -/
theorem thm_error_of_exact_autoencoders (q : Q) (b : B) (L_b L_q δ : ℝ)
    (hL_b : 0 ≤ L_b) (hL_q : 0 ≤ L_q)
    (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (hLip_q : ∀ z₁ z₂ : Z_q, ‖P.D_q z₁ - P.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ) (h_ae_b : ∀ z_b : Z_b, P.E_b (P.D_b z_b) = z_b)
    (h_M_id : ∀ z_q : Z_q, P.M_dag (P.M z_q) = z_q) (h_ae_q : ∀ q' : Q, P.D_q (P.E_q q') = q') :
    ‖P.surrogateInverse b - q‖ ≤ L_q * (‖P.M_dag‖ * (L_b * δ)) := by
  have h_b0 : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ 0 := fun z_b ↦ by
    rw [h_ae_b z_b, sub_self, norm_zero]
  have h_M0 : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ 0 := fun z_q ↦ by
    rw [h_M_id z_q, sub_self, norm_zero]
  have h_q0 : ∀ q' : Q, ‖P.D_q (P.E_q q') - q'‖ ≤ 0 := fun q' ↦ by
    rw [h_ae_q q', sub_self, norm_zero]
  simpa only [add_zero] using
    P.thm_error q b L_b L_q δ 0 0 0 hL_b hL_q hLip_b hLip_q h_bbar h_b0 h_M0 h_q0
omit [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q] [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b] in
/-- Special case of the model error bound for a shared-latent paired autoencoder
(`PairedAutoencoder.ofSharedLatent` with $\mathbf{M} = \mathbf{M}^\dagger = \mathbf{I}$), where
$\xi_M = 0$ and $\|\mathbf{M}^\dagger\| \le 1$. -/
theorem thm_error_ofSharedLatent {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z) (D_b : Z → B) (q : Q) (b : B) (L_b L_q δ ξ_b ξ_q : ℝ)
    (hL_b : 0 ≤ L_b) (hL_q : 0 ≤ L_q) (hLip_b : ∀ b₁ b₂ : B, ‖E_b b₁ - E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (hLip_q : ∀ z₁ z₂ : Z, ‖D_q z₁ - D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_bbar : ‖(ofSharedLatent E_q D_q E_b D_b).surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ∀ z : Z, ‖E_b (D_b z) - z‖ ≤ ξ_b) (h_ae_q : ∀ q' : Q, ‖D_q (E_q q') - q'‖ ≤ ξ_q) :
    ‖(ofSharedLatent E_q D_q E_b D_b).surrogateInverse b - q‖ ≤ L_q * (L_b * δ + ξ_b) + ξ_q := by
  let P_shared := ofSharedLatent E_q D_q E_b D_b
  have hLip_b' : ∀ b₁ b₂ : B, ‖P_shared.E_b b₁ - P_shared.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖ := by
    simpa [P_shared, ofSharedLatent_E_b] using hLip_b
  have h_ae_b' : ∀ z : Z, ‖P_shared.E_b (P_shared.D_b z) - z‖ ≤ ξ_b := by
    simpa [P_shared, ofSharedLatent_E_b, ofSharedLatent_D_b] using h_ae_b
  have hLip_q' : ∀ z₁ z₂ : Z, ‖P_shared.D_q z₁ - P_shared.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖ := by
    simpa [P_shared, ofSharedLatent_D_q] using hLip_q
  have h_ae_q' : ‖P_shared.D_q (P_shared.E_q q) - q‖ ≤ ξ_q := by
    simpa [P_shared, ofSharedLatent_D_q, ofSharedLatent_E_q] using h_ae_q q
  have h_lat : ‖E_b b - E_q q‖ ≤ L_b * δ + ξ_b := by
    simpa [P_shared, ofSharedLatent_E_b, ofSharedLatent_M, ofSharedLatent_E_q] using
      P_shared.norm_encodeData_sub_latentForward_le q b L_b δ ξ_b hL_b hLip_b' h_bbar h_ae_b'
  have h_dec : ‖P_shared.surrogateInverse b - q‖ ≤ L_q * ‖E_b b - E_q q‖ + ξ_q := by
    simpa [P_shared, ofSharedLatent_M_dag, ofSharedLatent_E_b, ofSharedLatent_E_q] using
      P_shared.norm_surrogateInverse_sub_le_of_latent_bound q b L_q ξ_q hLip_q' h_ae_q'
  exact le_trans h_dec (add_le_add (mul_le_mul_of_nonneg_left h_lat hL_q) le_rfl)
omit [SeminormedAddCommGroup Q] in
/-- Decomposition of the surrogate data discrepancy $\delta$: for $\mathbf{b} = F(\mathbf{q}) +
\boldsymbol{\varepsilon}$, if the surrogate forward error satisfies $\|\bar{\mathbf{b}} -
F(\mathbf{q})\| \le \delta_F$, then $\|\bar{\mathbf{b}} - \mathbf{b}\| \le \delta_F +
\|\boldsymbol{\varepsilon}\|$. -/
theorem norm_surrogateForward_sub_obs_le (F : Q → B) (q : Q) (b ε : B) (δ_F : ℝ)
    (hb : b = F q + ε) (h_surr : ‖P.surrogateForward q - F q‖ ≤ δ_F) :
    ‖P.surrogateForward q - b‖ ≤ δ_F + ‖ε‖ := by
  have hdecomp : P.surrogateForward q - b = (P.surrogateForward q - F q) + (F q - b) := by abel
  have hmis : F q - b = -ε := by rw [hb, sub_add_cancel_left]
  calc
    ‖P.surrogateForward q - b‖ = ‖(P.surrogateForward q - F q) + (F q - b)‖ := by rw [hdecomp]
    _ ≤ ‖P.surrogateForward q - F q‖ + ‖F q - b‖ := norm_add_le _ _
    _ ≤ δ_F + ‖F q - b‖ := add_le_add h_surr le_rfl
    _ = δ_F + ‖ε‖ := by rw [hmis, norm_neg]
/-- Model error bound decomposing $\delta = \delta_F + \|\boldsymbol{\varepsilon}\|$ into forward
surrogate accuracy $\delta_F$ and observation noise $\|\boldsymbol{\varepsilon}\|$. -/
theorem thm_error_with_surrogate_and_noise (F : Q → B) (q : Q) (b ε : B)
    (L_b L_q δ_F ξ_b ξ_M ξ_q : ℝ) (hb : b = F q + ε) (hL_b : 0 ≤ L_b) (hL_q : 0 ≤ L_q)
    (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (hLip_q : ∀ z₁ z₂ : Z_q, ‖P.D_q z₁ - P.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_surr : ‖P.surrogateForward q - F q‖ ≤ δ_F)
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ ξ_b)
    (h_M : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ ξ_M)
    (h_ae_q : ∀ q' : Q, ‖P.D_q (P.E_q q') - q'‖ ≤ ξ_q) : ‖P.surrogateInverse b - q‖ ≤
      L_q * (‖P.M_dag‖ * (L_b * (δ_F + ‖ε‖) + ξ_b) + ξ_M) + ξ_q :=
  P.thm_error q b L_b L_q (δ_F + ‖ε‖) ξ_b ξ_M ξ_q hL_b hL_q hLip_b hLip_q
    (P.norm_surrogateForward_sub_obs_le F q b ε δ_F hb h_surr) h_ae_b h_M h_ae_q
/-- End-to-end forward residual bound obtained by combining the full paired autoencoder model error
bound with the Lipschitz forward residual bound. -/
theorem norm_forwardResidual_le_of_thm_error (F : Q → B) (q : Q) (b ε : B)
    (L L_b L_q δ ξ_b ξ_M ξ_q : ℝ) (hb : b = F q + ε) (hL : 0 ≤ L) (hL_b : 0 ≤ L_b) (hL_q : 0 ≤ L_q)
    (hF : ∀ q₁ q₂ : Q, ‖F q₁ - F q₂‖ ≤ L * ‖q₁ - q₂‖)
    (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (hLip_q : ∀ z₁ z₂ : Z_q, ‖P.D_q z₁ - P.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ ξ_b)
    (h_M : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ ξ_M)
    (h_ae_q : ∀ q' : Q, ‖P.D_q (P.E_q q') - q'‖ ≤ ξ_q) : ‖F (P.surrogateInverse b) - b‖ ≤
      L * (L_q * (‖P.M_dag‖ * (L_b * δ + ξ_b) + ξ_M) + ξ_q) + ‖ε‖ :=
  P.norm_forwardResidual_le_of_lipschitz F q b ε L
    (L_q * (‖P.M_dag‖ * (L_b * δ + ξ_b) + ξ_M) + ξ_q) hb hL hF
    (P.thm_error q b L_b L_q δ ξ_b ξ_M ξ_q hL_b hL_q hLip_b hLip_q h_bbar h_ae_b h_M h_ae_q)
/-- For $\alpha \ge 0$, any latent-space inversion (LSI) minimizer $\mathbf{z}_{\mathrm{lsi}}$
achieves a data misfit bounded by the end-to-end paired autoencoder forward residual bound. -/
theorem IsLsiMinimizer.norm_misfit_le_of_thm_error
    {P : PairedAutoencoder Q B Z_q Z_b} {F : Q → B} {α : ℝ} (hα : 0 ≤ α)
    {q : Q} {b ε : B} {z_lsi : Z_q}
    (hmin : P.IsLsiMinimizer F α b z_lsi) (L L_b L_q δ ξ_b ξ_M ξ_q : ℝ)
    (hb : b = F q + ε) (hL : 0 ≤ L) (hL_b : 0 ≤ L_b) (hL_q : 0 ≤ L_q)
    (hF : ∀ q₁ q₂ : Q, ‖F q₁ - F q₂‖ ≤ L * ‖q₁ - q₂‖)
    (hLip_b : ∀ b₁ b₂ : B, ‖P.E_b b₁ - P.E_b b₂‖ ≤ L_b * ‖b₁ - b₂‖)
    (hLip_q : ∀ z₁ z₂ : Z_q, ‖P.D_q z₁ - P.D_q z₂‖ ≤ L_q * ‖z₁ - z₂‖)
    (h_bbar : ‖P.surrogateForward q - b‖ ≤ δ)
    (h_ae_b : ∀ z_b : Z_b, ‖P.E_b (P.D_b z_b) - z_b‖ ≤ ξ_b)
    (h_M : ∀ z_q : Z_q, ‖P.M_dag (P.M z_q) - z_q‖ ≤ ξ_M)
    (h_ae_q : ∀ q' : Q, ‖P.D_q (P.E_q q') - q'‖ ≤ ξ_q) : ‖F (P.lsiModel z_lsi) - b‖ ≤
      L * (L_q * (‖P.M_dag‖ * (L_b * δ + ξ_b) + ξ_M) + ξ_q) + ‖ε‖ := by
  have hlsi := hmin.norm_misfit_le_norm_forwardResidual hα
  rw [P.forwardResidual_apply] at hlsi
  exact le_trans hlsi
    (P.norm_forwardResidual_le_of_thm_error F q b ε L L_b L_q δ ξ_b ξ_M ξ_q hb hL hL_b hL_q hF
      hLip_b hLip_q h_bbar h_ae_b h_M h_ae_q)
end FullModelErrorBound
end PairedAutoencoder
/-! ## Section 4: Concrete Non-Degenerate Euclidean Instantiations and Joint Non-Vacuity -/
section ConcreteEuclideanInstantiation
/-- Concrete 3D Euclidean model parameter space $\mathcal{Q} = \mathbb{R}^3$. -/
abbrev EuclideanModel3 := EuclideanSpace ℝ (Fin 3)
/-- Concrete 4D Euclidean observation data space $\mathcal{B} = \mathbb{R}^4$. -/
abbrev EuclideanData4 := EuclideanSpace ℝ (Fin 4)
/-- Concrete 2D Euclidean latent space $\mathcal{Z} = \mathbb{R}^2$. -/
abbrev EuclideanLatent2 := EuclideanSpace ℝ (Fin 2)
/-- Coordinate projection $\pi_{3 \to 2} : \mathbb{R}^3 \to \mathbb{R}^2$ extracting the first two
components. -/
noncomputable def proj3To2 (q : EuclideanModel3) : EuclideanLatent2 :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm fun i ↦ if i = 0 then q 0 else q 1
/-- Coordinate embedding $\iota_{2 \to 3} : \mathbb{R}^2 \to \mathbb{R}^3$ padding the third
component with zero. -/
noncomputable def embed2To3 (z : EuclideanLatent2) : EuclideanModel3 :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm fun i ↦ if i = 0 then z 0 else if i = 1 then z 1 else 0
/-- Coordinate projection $\pi_{4 \to 2} : \mathbb{R}^4 \to \mathbb{R}^2$ extracting the first two
components. -/
noncomputable def proj4To2 (b : EuclideanData4) : EuclideanLatent2 :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm fun i ↦ if i = 0 then b 0 else b 1
/-- Coordinate embedding $\iota_{2 \to 4} : \mathbb{R}^2 \to \mathbb{R}^4$ padding the remaining two
components with zero. -/
noncomputable def embed2To4 (z : EuclideanLatent2) : EuclideanData4 :=
  WithLp.equiv 2 (Fin 4 → ℝ) |>.symm fun i ↦ if i = 0 then z 0 else if i = 1 then z 1 else 0
/-- Concrete forward operator $F_{3 \to 4} : \mathbb{R}^3 \to \mathbb{R}^4$ embedding $\mathbb{R}^3$
isometrically into the first three coordinates of $\mathbb{R}^4$. -/
noncomputable def forward3To4 (q : EuclideanModel3) : EuclideanData4 :=
  WithLp.equiv 2 (Fin 4 → ℝ) |>.symm fun i ↦
    if i = 0 then q 0 else if i = 1 then q 1 else if i = 2 then q 2 else 0
/-- The projection $\pi_{3 \to 2}$ is non-expansive: $\|\pi_{3 \to 2}(q_1) - \pi_{3 \to 2}(q_2)\|
\le \|q_1 - q_2\|$. -/
theorem norm_proj3To2_sub_le (q₁ q₂ : EuclideanModel3) :
    ‖proj3To2 q₁ - proj3To2 q₂‖ ≤ ‖q₁ - q₂‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (proj3To2 q₁ - proj3To2 q₂)),
    ← Real.sqrt_sq (norm_nonneg (q₁ - q₂))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  dsimp [proj3To2]
  have h2 : 0 ≤ |q₁.ofLp 2 - q₂.ofLp 2| ^ 2 := sq_nonneg _
  linarith
/-- The embedding $\iota_{2 \to 3}$ is an isometry ($\|\iota_{2 \to 3}(z_1) - \iota_{2 \to 3}(z_2)\|
= \|z_1 - z_2\|$). -/
theorem norm_embed2To3_sub_eq (z₁ z₂ : EuclideanLatent2) :
    ‖embed2To3 z₁ - embed2To3 z₂‖ = ‖z₁ - z₂‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (embed2To3 z₁ - embed2To3 z₂)),
    ← Real.sqrt_sq (norm_nonneg (z₁ - z₂))]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  dsimp [embed2To3]; simp
/-- The projection $\pi_{4 \to 2}$ is non-expansive: $\|\pi_{4 \to 2}(b_1) - \pi_{4 \to 2}(b_2)\|
\le \|b_1 - b_2\|$. -/
theorem norm_proj4To2_sub_le (b₁ b₂ : EuclideanData4) :
    ‖proj4To2 b₁ - proj4To2 b₂‖ ≤ ‖b₁ - b₂‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (proj4To2 b₁ - proj4To2 b₂)),
    ← Real.sqrt_sq (norm_nonneg (b₁ - b₂))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
  dsimp [proj4To2]
  have h2 : 0 ≤ |b₁.ofLp 2 - b₂.ofLp 2| ^ 2 := sq_nonneg _
  have h3 : 0 ≤ |b₁.ofLp 3 - b₂.ofLp 3| ^ 2 := sq_nonneg _
  linarith
/-- The forward operator $F_{3 \to 4}$ is 1-Lipschitz ($\|F_{3 \to 4}(q_1) - F_{3 \to 4}(q_2)\| \le
1 \cdot \|q_1 - q_2\|$). -/
theorem norm_forward3To4_sub_le (q₁ q₂ : EuclideanModel3) :
    ‖forward3To4 q₁ - forward3To4 q₂‖ ≤ 1 * ‖q₁ - q₂‖ := by
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg (forward3To4 q₁ - forward3To4 q₂)),
    ← Real.sqrt_sq (norm_nonneg (q₁ - q₂))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  dsimp [forward3To4]; simp
/-- Left-inverse property $\pi_{4 \to 2}(\iota_{2 \to 4}(z)) = z$ for all $z \in \mathbb{R}^2$. -/
theorem proj4To2_embed2To4 (z : EuclideanLatent2) : proj4To2 (embed2To4 z) = z := by
  ext i; fin_cases i <;> rfl
/-- Concrete contractive Euclidean paired autoencoder connecting $\mathcal{Q} = \mathbb{R}^3$ and
$\mathcal{B} = \mathbb{R}^4$ through $\mathcal{Z}_q = \mathcal{Z}_b = \mathbb{R}^2$, where
$E_q(\mathbf{q}) = \frac{1}{2} \pi_{3 \to 2}(\mathbf{q})$ and $D_q = \iota_{2 \to 3}$ give a
strictly contractive model autoencoder $D_q \circ E_q$ with contraction factor $L = \frac{1}{2} \in
(0, 1)$. -/
noncomputable def contractiveEuclideanPAE :
    PairedAutoencoder EuclideanModel3 EuclideanData4 EuclideanLatent2 EuclideanLatent2 where
  E_q := fun q ↦ (1 / 2 : ℝ) • proj3To2 q; D_q := embed2To3; E_b := proj4To2; D_b := embed2To4
  M := ContinuousLinearMap.id ℝ EuclideanLatent2; M_dag := ContinuousLinearMap.id ℝ EuclideanLatent2
/-- The model autoencoder $D_q \circ E_q$ of `contractiveEuclideanPAE` is a strict contraction with
Lipschitz constant $L = \frac{1}{2} \in (0, 1)$. -/
theorem contractiveEuclideanPAE_contract (q₁ q₂ : EuclideanModel3) :
    ‖contractiveEuclideanPAE.D_q (contractiveEuclideanPAE.E_q q₁) -
      contractiveEuclideanPAE.D_q (contractiveEuclideanPAE.E_q q₂)‖ ≤ (1 / 2 : ℝ) * ‖q₁ - q₂‖ := by
  change ‖embed2To3 ((1 / 2 : ℝ) • proj3To2 q₁) - embed2To3 ((1 / 2 : ℝ) • proj3To2 q₂)‖ ≤
    (1 / 2 : ℝ) * ‖q₁ - q₂‖
  rw [norm_embed2To3_sub_eq, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left (norm_proj3To2_sub_le q₁ q₂) (by norm_num)
/-- Concrete non-zero true model $\mathbf{q}^\star = (2, 0, 0) \in \mathbb{R}^3$. -/
noncomputable def concreteTrueModel3 : EuclideanModel3 :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm fun i ↦ if i = 0 then 2 else 0
/-- Concrete non-zero measurement noise $\boldsymbol{\varepsilon}^\star = (0, 2, 0, 0) \in
\mathbb{R}^4$. -/
noncomputable def concreteNoise4 : EuclideanData4 :=
  WithLp.equiv 2 (Fin 4 → ℝ) |>.symm fun i ↦ if i = 1 then 2 else 0
/-- Concrete noisy observation $\mathbf{b}^\star = F_{3 \to 4}(\mathbf{q}^\star) +
\boldsymbol{\varepsilon}^\star \in \mathbb{R}^4$. -/
noncomputable def concreteObs4 : EuclideanData4 := forward3To4 concreteTrueModel3 + concreteNoise4
theorem concreteTrueModel3_ne_zero : concreteTrueModel3 ≠ 0 := by
  intro h; have h0 : concreteTrueModel3 0 = 0 := by rw [h]; rfl
  change (2 : ℝ) = 0 at h0; norm_num at h0
theorem concreteNoise4_ne_zero : concreteNoise4 ≠ 0 := by
  intro h; have h1 : concreteNoise4 1 = 0 := by rw [h]; rfl
  change (2 : ℝ) = 0 at h1; norm_num at h1
theorem concreteObs4_ne_zero : concreteObs4 ≠ 0 := by
  intro h; have h0 : concreteObs4 0 = 0 := by rw [h]; rfl
  change (2 : ℝ) + 0 = 0 at h0; norm_num at h0
theorem contractiveEuclideanPAE_surrogateInverse_ne_zero :
    contractiveEuclideanPAE.surrogateInverse concreteObs4 ≠ 0 := by
  rw [PairedAutoencoder.surrogateInverse_apply]
  intro h; have h0 := congrArg (fun x : EuclideanModel3 ↦ x 0) h
  change (2 : ℝ) + 0 = 0 at h0; norm_num at h0
/-- Joint non-vacuity theorem for `contractiveEuclideanPAE`: on $\mathcal{Q} = \mathbb{R}^3$,
$\mathcal{B} = \mathbb{R}^4$, $\mathcal{Z}_q = \mathcal{Z}_b = \mathbb{R}^2$, with non-zero true
model $\mathbf{q}^\star \neq 0$, non-zero noise $\boldsymbol{\varepsilon}^\star \neq 0$, non-zero
observation $\mathbf{b}^\star = F(\mathbf{q}^\star) + \boldsymbol{\varepsilon}^\star \neq 0$, non-
zero surrogate inverse $\widehat{\mathbf{q}}^\star \neq 0$, and strict contraction factor $L =
\frac{1}{2} \in (0, 1)$, all hypotheses and conclusions of `prop_residual_i`,
`norm_forwardResidual_le_surrogate_add_rre`, `prop_error1`, `prop_error1_rma`, and
`thm_error_pointwise` hold simultaneously. -/
theorem contractiveEuclideanPAE_joint_nonvacuity :
    let P := contractiveEuclideanPAE; let q := concreteTrueModel3
    let ε := concreteNoise4; let b := concreteObs4; let ε_q := ‖P.surrogateInverse b - q‖
    let δ := ‖P.surrogateForward q - b‖; let ξ_q := ‖P.D_q (P.E_q q) - q‖
    q ≠ 0 ∧ ε ≠ 0 ∧ b ≠ 0 ∧ P.surrogateInverse b ≠ 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (‖forward3To4 (P.surrogateInverse b) - b‖ ≤ 1 * ε_q + ‖ε‖ ∧
        ‖forward3To4 (P.surrogateInverse b) - b‖ ≤
          ‖forward3To4 (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ +
            ‖P.reconstructedObs b - b‖) ∧ ‖forward3To4 (P.surrogateInverse b) - b‖ ≤
        ‖forward3To4 (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ +
          P.rre b * ‖b‖ ∧ ‖P.surrogateInverse b - q‖ ≤ 1 / (1 - (1 / 2 : ℝ)) *
          (‖P.surrogateInverse b - P.D_q (P.E_q (P.surrogateInverse b))‖ + ‖P.D_q (P.E_q q) - q‖) ∧
      ‖P.surrogateInverse b - q‖ ≤ 1 / (1 - (1 / 2 : ℝ)) *
          (P.rma (P.surrogateInverse b) * ‖P.surrogateInverse b‖ + ‖P.D_q (P.E_q q) - q‖) ∧
      ‖P.surrogateInverse b - q‖ ≤ 1 * (‖P.M_dag‖ * (1 * δ + 0) + 0) + ξ_q := by
  dsimp only
  refine ⟨concreteTrueModel3_ne_zero, concreteNoise4_ne_zero, concreteObs4_ne_zero,
    contractiveEuclideanPAE_surrogateInverse_ne_zero, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact contractiveEuclideanPAE.prop_residual_i forward3To4 concreteTrueModel3 concreteObs4
      concreteNoise4 1 ‖contractiveEuclideanPAE.surrogateInverse concreteObs4 - concreteTrueModel3‖
      rfl (by norm_num) norm_forward3To4_sub_le le_rfl
  · exact contractiveEuclideanPAE.norm_forwardResidual_le_surrogate_add_rre forward3To4
      concreteObs4_ne_zero
  · exact contractiveEuclideanPAE.prop_error1 concreteTrueModel3 concreteObs4 (1 / 2) (by norm_num)
      (by norm_num) contractiveEuclideanPAE_contract
  · exact contractiveEuclideanPAE.prop_error1_rma concreteTrueModel3 concreteObs4 (1 / 2)
      (by norm_num) (by norm_num) contractiveEuclideanPAE_contract
      contractiveEuclideanPAE_surrogateInverse_ne_zero
  · refine contractiveEuclideanPAE.thm_error_pointwise concreteTrueModel3 concreteObs4 1 1
      ‖contractiveEuclideanPAE.surrogateForward concreteTrueModel3 - concreteObs4‖ 0 0
      ‖contractiveEuclideanPAE.D_q (contractiveEuclideanPAE.E_q concreteTrueModel3) -
        concreteTrueModel3‖
      (by norm_num) (by norm_num) (fun b₁ b₂ ↦ ?_) (fun z₁ z₂ ↦ ?_) le_rfl ?_ ?_ le_rfl
    · change ‖proj4To2 b₁ - proj4To2 b₂‖ ≤ 1 * ‖b₁ - b₂‖
      rw [one_mul]; exact norm_proj4To2_sub_le b₁ b₂
    · change ‖embed2To3 z₁ - embed2To3 z₂‖ ≤ 1 * ‖z₁ - z₂‖; rw [one_mul, norm_embed2To3_sub_eq]
    · change ‖proj4To2 (embed2To4 _) - _‖ ≤ 0; rw [proj4To2_embed2To4, sub_self, norm_zero]
    · change ‖contractiveEuclideanPAE.E_q concreteTrueModel3 -
        contractiveEuclideanPAE.E_q concreteTrueModel3‖ ≤ 0; rw [sub_self, norm_zero]
/-- Concrete Euclidean paired autoencoder on $\mathcal{Q} = \mathbb{R}^2$, $\mathcal{B} =
\mathbb{R}^4$, $\mathcal{Z}_q = \mathcal{Z}_b = \mathbb{R}^2$ with globally bounded autoencoder
defects $\xi_b, \xi_M, \xi_q$ across the entire domain. -/
noncomputable def globallyBoundedEuclideanPAE :
    PairedAutoencoder EuclideanLatent2 EuclideanData4 EuclideanLatent2 EuclideanLatent2 where
  E_q := id; D_q := id; E_b := proj4To2; D_b := embed2To4
  M := ContinuousLinearMap.id ℝ EuclideanLatent2; M_dag := ContinuousLinearMap.id ℝ EuclideanLatent2
/-- Non-zero true model $\mathbf{q}_2^\star = (2, 1) \in \mathbb{R}^2$. -/
noncomputable def concreteTrueModel2 : EuclideanLatent2 :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm fun i ↦ if i = 0 then 2 else 1
/-- Concrete observation $\mathbf{b}_2^\star = \iota_{2 \to 4}(\mathbf{q}_2^\star) +
\boldsymbol{\varepsilon}^\star \in \mathbb{R}^4$. -/
noncomputable def concreteObs2 : EuclideanData4 := embed2To4 concreteTrueModel2 + concreteNoise4
theorem concreteTrueModel2_ne_zero : concreteTrueModel2 ≠ 0 := by
  intro h; have h0 : concreteTrueModel2 0 = 0 := by rw [h]; rfl
  change (2 : ℝ) = 0 at h0; norm_num at h0
theorem concreteObs2_ne_zero : concreteObs2 ≠ 0 := by
  intro h; have h0 : concreteObs2 0 = 0 := by rw [h]; rfl
  change (2 : ℝ) + 0 = 0 at h0; norm_num at h0
theorem globallyBoundedEuclideanPAE_surrogateInverse_ne_zero :
    globallyBoundedEuclideanPAE.surrogateInverse concreteObs2 ≠ 0 := by
  rw [PairedAutoencoder.surrogateInverse_apply]
  intro h; have h0 := congrArg (fun x : EuclideanLatent2 ↦ x 0) h
  change (2 : ℝ) + 0 = 0 at h0; norm_num at h0
/-- The embedding $\iota_{2 \to 4} : \mathbb{R}^2 \to \mathbb{R}^4$ is 1-Lipschitz. -/
theorem norm_embed2To4_sub_le (z₁ z₂ : EuclideanLatent2) :
    ‖embed2To4 z₁ - embed2To4 z₂‖ ≤ 1 * ‖z₁ - z₂‖ := by
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg (embed2To4 z₁ - embed2To4 z₂)),
    ← Real.sqrt_sq (norm_nonneg (z₁ - z₂))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
  dsimp [embed2To4]; simp
/-- Joint non-vacuity theorem for the universally quantified `thm_error` and `prop_residual_i` on
`globallyBoundedEuclideanPAE` with non-zero true model $\mathbf{q}_2^\star \neq 0$, non-zero noise
$\boldsymbol{\varepsilon}^\star \neq 0$, non-zero observation $\mathbf{b}_2^\star \neq 0$, and non-
zero surrogate inverse $\widehat{\mathbf{q}}_2^\star \neq 0$. -/
theorem globallyBoundedEuclideanPAE_joint_nonvacuity :
    let P := globallyBoundedEuclideanPAE; let q := concreteTrueModel2
    let ε := concreteNoise4; let b := concreteObs2; let δ := ‖P.surrogateForward q - b‖
    q ≠ 0 ∧ ε ≠ 0 ∧ b ≠ 0 ∧ P.surrogateInverse b ≠ 0 ∧
      ‖P.surrogateInverse b - q‖ ≤ 1 * (‖P.M_dag‖ * (1 * δ + 0) + 0) + 0 ∧
      ‖embed2To4 (P.surrogateInverse b) - b‖ ≤ 1 * (1 * (‖P.M_dag‖ * (1 * δ + 0) + 0) + 0) + ‖ε‖ ∧
      ‖embed2To4 (P.surrogateInverse b) - b‖ ≤
        ‖embed2To4 (P.surrogateInverse b) - P.D_b (P.M (P.E_q (P.surrogateInverse b)))‖ +
          P.rre b * ‖b‖ := by
  dsimp only
  have hLip_b : ∀ b₁ b₂ : EuclideanData4,
      ‖globallyBoundedEuclideanPAE.E_b b₁ - globallyBoundedEuclideanPAE.E_b b₂‖ ≤ 1 * ‖b₁ - b₂‖ :=
    fun b₁ b₂ ↦ by
      change ‖proj4To2 b₁ - proj4To2 b₂‖ ≤ 1 * ‖b₁ - b₂‖
      rw [one_mul]; exact norm_proj4To2_sub_le b₁ b₂
  have hLip_q : ∀ z₁ z₂ : EuclideanLatent2,
      ‖globallyBoundedEuclideanPAE.D_q z₁ - globallyBoundedEuclideanPAE.D_q z₂‖ ≤ 1 * ‖z₁ - z₂‖ :=
    fun z₁ z₂ ↦ by change ‖z₁ - z₂‖ ≤ 1 * ‖z₁ - z₂‖; rw [one_mul]
  have h_ae_b : ∀ z_b : EuclideanLatent2,
      ‖globallyBoundedEuclideanPAE.E_b (globallyBoundedEuclideanPAE.D_b z_b) - z_b‖ ≤ 0 :=
    fun z_b ↦ by
      change ‖proj4To2 (embed2To4 z_b) - z_b‖ ≤ 0; rw [proj4To2_embed2To4, sub_self, norm_zero]
  have h_M : ∀ z_q : EuclideanLatent2,
      ‖globallyBoundedEuclideanPAE.M_dag (globallyBoundedEuclideanPAE.M z_q) - z_q‖ ≤ 0 :=
    fun z_q ↦ by change ‖z_q - z_q‖ ≤ 0; rw [sub_self, norm_zero]
  have h_ae_q : ∀ q' : EuclideanLatent2,
      ‖globallyBoundedEuclideanPAE.D_q (globallyBoundedEuclideanPAE.E_q q') - q'‖ ≤ 0 :=
    fun q' ↦ by change ‖q' - q'‖ ≤ 0; rw [sub_self, norm_zero]
  refine ⟨concreteTrueModel2_ne_zero, concreteNoise4_ne_zero, concreteObs2_ne_zero,
    globallyBoundedEuclideanPAE_surrogateInverse_ne_zero, ?_, ?_, ?_⟩
  · exact globallyBoundedEuclideanPAE.thm_error concreteTrueModel2 concreteObs2 1 1
      ‖globallyBoundedEuclideanPAE.surrogateForward concreteTrueModel2 - concreteObs2‖ 0 0 0
      (by norm_num) (by norm_num) hLip_b hLip_q le_rfl h_ae_b h_M h_ae_q
  · exact globallyBoundedEuclideanPAE.norm_forwardResidual_le_of_thm_error embed2To4
      concreteTrueModel2 concreteObs2 concreteNoise4 1 1 1
      ‖globallyBoundedEuclideanPAE.surrogateForward concreteTrueModel2 - concreteObs2‖ 0 0 0
      rfl (by norm_num) (by norm_num) (by norm_num) norm_embed2To4_sub_le hLip_b hLip_q le_rfl
      h_ae_b h_M h_ae_q
  · exact globallyBoundedEuclideanPAE.norm_forwardResidual_le_surrogate_add_rre embed2To4
      concreteObs2_ne_zero
end ConcreteEuclideanInstantiation
end Papers.arxiv_2405_13220
