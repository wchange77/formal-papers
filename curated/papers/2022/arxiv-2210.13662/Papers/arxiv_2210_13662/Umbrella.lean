module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan Guo, Alexandre Sablayrolles, Maziar
   Sanjabi, "Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A
   Lesson From Fano", arXiv:2210.13662 (v2), https://arxiv.org/abs/2210.13662. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13662.ArimotoLimits
public import Papers.arxiv_2210_13662.Bounds
public import Papers.arxiv_2210_13662.DataReconstruction
public import Papers.arxiv_2210_13662.Errata
public import Papers.arxiv_2210_13662.Fano
public import Papers.arxiv_2210_13662.GaussianMechanism
public import Papers.arxiv_2210_13662.GeneralizedFano
public import Papers.arxiv_2210_13662.RandomizedResponse

/-!
# Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A Lesson From Fano

Formalization of Chuan Guo, Alexandre Sablayrolles, and Maziar Sanjabi, *"Analyzing Privacy Leakage
in Machine Learning via Multiple Hypothesis Testing: A Lesson From Fano"* (`arXiv:2210.13662v2`,
https://arxiv.org/abs/2210.13662), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Scope and Module Overview

This formalization covers all compiled mathematical definitions, theorems, propositions, algorithms,
and analytic mechanism bounds of `arXiv:2210.13662v2` across eight leaf modules re-exported here
together with end-to-end combined advantage bounds:

1. **`Papers.arxiv_2210_13662.DataReconstruction`** (Sections 2, 3, 4, Figure 1, and Appendix A.1
   information measures):
   - Dataset-adjoining private learning mechanisms `datasetKernel`
     ($k \mapsto \mathcal{M}(\mathcal{D} \cup \{\mathbf{z}_k\})$) and attribute-splitting records
     `attrRecord` ($\mathbf{z}_k = (\mathbf{x}, \mathbf{u}_k)$).
   - Pure $\epsilon$-differential privacy (`IsPureDPKernel`), $(\alpha, \epsilon)$-Rényi
     differential privacy (`IsRenyiDPKernel`) with order monotonicity, and $\epsilon$-mutual
     information differential privacy (`IsMutualInfoDP`, `sections/fano.tex:45-56`) with
     post-processing invariance.
   - Mixture KL and double-sum representations of mutual information (`mutualInfoReal_eq_sum_klDiv`,
     `mutualInfoReal_eq_double_sum`, Eq. 18 & Eq. 9), Rényi entropy (`renyiEntropyReal`, Eq. 14),
     the $\alpha$-scaled escort distribution (`escortPMF`), Arimoto–Rényi conditional entropy
     (`arimotoCondEntropy`, Eq. 15), and Arimoto mutual information (`arimotoMutualInfo`, Eq. 16)
     bridged to `InformationTheory.sibsonMutualInfo`.
   - The discrete data reconstruction game (Section 3 & Figure 1 ):
     baseline prior success probability $p^* = \max_m \mathbf{p}_m$ (`baselineSuccessProb`) and its
     Bayes optimality, deterministic and randomized adversary success, error, and advantage
     (`attackSuccessProb`, `attackErrorProb`, `attackAdvantage`, `randAttackSuccessProb`,
     `randAttackErrorProb`, `randAttackAdvantage`, Eq. 1), suboptimal constant guesses, delta-prior
     behavior, and $(\eta, \gamma)$-Reconstruction Robustness (`IsReRo`, Eq. 2) with its repaired
     equivalence to $0$-$1$ error reconstruction advantage bounds
     (`isReRo_zeroOneLoss_iff_attackSuccessProb_le`, `attackAdvantage_le_of_isReRo`,
     `randAttackAdvantage_le_of_isReRo`).

2. **`Papers.arxiv_2210_13662.ArimotoLimits`** (Appendix A.1 posterior representation and
   $\alpha \to 1$ limits):
   - Exact equivalence of `arimotoCondEntropy` with the posterior exponential representation
     (`arimotoCondEntropy_eq_marginal_posterior`, `arimotoCondEntropy_eq_paper_eq18`, Eq. 15 with
     the outer sum over $y$ restored).
   - Convergence and right-continuity at $\alpha = 1$ of $H_\alpha(X) \to H(X)$,
     $H_\alpha(X \mid Y) \to H(X \mid Y)$, and $I_\alpha(X; Y) \to I(X; Y)$.

3. **`Papers.arxiv_2210_13662.Fano`** (Sections 4, 5.1, and 6.1):
   - Finite-output MAP estimator optimality (`mapEstimator`, `attackSuccessProb_le_mapEstimator`,
     `attackAdvantage_mapEstimator_nonneg`).
   - Fano's inequality for discrete and general measurable output spaces
     (`condEntropy_le_binEntropy_add_error_mul_log`, `shannonEntropy_sub_mutualInfoReal_le_fano`,
     `shannonEntropy_sub_mutualInfoReal_le_fano_rand`, Eq. 3), Fano constraint functions
     (`fanoFunc`, Eq. 4; `fanoEpsFunc`, Eq. 6), derivative and monotonicity on $[0, 1 - 1/M]$ and
     $[1 - 1/M, 1]$ (Eq. 7), minimum feasible error (`condFanoMinError`, Eq. 5; `fanoMinError`,
     repaired comparison `fanoMinError_le_condFanoMinError`), Algorithm 1 binary search convergence
     (`fanoBisect`, `fanoBisect_invariant`, `abs_fanoBisect_mid_sub_fanoMinError_le`),
     `fanoAdvantageBound`, comparison with Salamatian et al. (2020)
     (`fanoAdvantageBound_uniform_le_closedForm`, `fanoAdvantageBound_uniform_lt_closedForm`),
     monotonicity in $\mu$ and anti-monotonicity in $M$, and uniform-prior $O(\log M)$ scaling
     (`uniform_log_scaling_attackErrorProb_ge`, `uniform_log_scaling_attackAdvantage_le`,
     `tendsto_fanoAdvantageBound_uniform_mul_log`,
     `fanoAdvantageBound_uniform_fin4_lt_fin2_at_half_log`,
     `fanoAdvantageBound_uniform_fin2_ne_fin4_at_half_log`).

4. **`Papers.arxiv_2210_13662.GeneralizedFano`** (Appendix A.1 Eq. 17 & Algorithm 2):
   - Binary Rényi divergence for all $\alpha \ge 1$ (`binaryRenyiDiv`) coupled to canonical
     `InformationTheory.renyiDiv` on `ProbabilityTheory.bernoulliMeasure`
     (`binaryRenyiDiv_eq_toReal_renyiDiv_bernoulli`).
   - Sason–Verdú generalized Fano inequality (`arimotoCondEntropy_le_log_card_sub_binaryRenyiDiv`,
     `arimotoCondEntropy_le_log_card_sub_renyiDiv_bernoulli`, Eq. 17) for all $\alpha \ge 1$, data
     processing inequality for Sibson and Arimoto mutual information
     (`sibsonMutualInfo_escort_comp_le`, `arimotoMutualInfo_comp_le`, deduced from
     `InformationTheory.sibsonMutualInfo_comp_right_le`), and Algorithm 2 (`genFanoEpsFunc`,
     `genFanoMinError`, `genFanoBisect`, `genFanoAdvantageBound`,
     `genFanoAdvantageBound_one_eq_fanoAdvantageBound`, `attackAdvantage_le_genFanoAdvantageBound`,
     `randAttackAdvantage_le_genFanoAdvantageBound`,
     `attackAdvantage_le_genFanoAdvantageBound_of_sibson`,
     `randAttackAdvantage_le_genFanoAdvantageBound_of_sibson`).

5. **`Papers.arxiv_2210_13662.RandomizedResponse`** (Section 5.2 & Appendix A.2):
   - Generalized randomized response (`randomizedResponseKernel`, Eq. 8), auxiliary pure
     $\epsilon$-DP (`isPureDPKernel_randomizedResponseKernel`), Bayes posterior
     (`posterior_randomizedResponse_uniform`), exact mutual information
     (`mutualInfoReal_randomizedResponse_uniform`, Eq. 9), and MAP equality attainment in Fano's
     inequality (`condEntropy_randomizedResponse_uniform_eq_fano`,
     `fanoAdvantageBound_randomizedResponse_uniform`).

6. **`Papers.arxiv_2210_13662.Bounds`** (Sections 2, 4, 5.1, 6.1 & Appendix B):
   - Parallel and adaptive sequential composition of MI-DP (`IsMutualInfoDP.prodMk`,
     `IsMutualInfoDP.pi`, `IsMutualInfoDP.adaptiveCompose`, `adaptiveCompose_nontrivial_witness`),
     canonical bridges from `PaperLib` DP and RDP carriers (`vecDatasetKernel`), the
     $\alpha \to \infty$ coincidence of $(\alpha, \epsilon)$-RDP with pure $\epsilon$-DP
     (`isPureDPKernel_iff_forall_isRenyiDPKernel`), Theorem 1 for all
     $\alpha \ge 1$ (`IsRenyiDPKernel.isMutualInfoDP`, `IsRenyiDPKernel.mutualInfoReal_le`,
     `IsRenyiDPKernel.sibsonMutualInfo_escort_le`, `IsRenyiDPKernel.arimotoMutualInfo_le`), and
     the Balle et al. (2022) RDP reconstruction baseline bound and $\inf_{\alpha > 1}$ envelope
     (`attackSuccessProb_le_rdp_baseline`, `randAttackAdvantage_le_rdp_baseline`,
     `attackAdvantage_le_iInf_rdp_baseline`, `randAttackAdvantage_le_iInf_rdp_baseline`).

7. **`Papers.arxiv_2210_13662.GaussianMechanism`** (Sections 5.2, 6.2, 6.3, Appendix A.3 & B):
   - General pairwise KL mixture bound (`mutualInfoReal_le_neg_sum_log_sum_exp`), the multivariate
     Gaussian mechanism (`gaussianMechanismKernel`, Eq. 10) with $L_2$-sensitivity `l2Sensitivity`,
     its $(\alpha, \alpha \Delta^2 / (2\sigma^2))$-RDP guarantee, Theorem 2
     (`mutualInfoReal_gaussianMechanismKernel_le`, , Eq. 19),
     strict dominance over $\Delta^2 / (2\sigma^2)$ (`gaussianMIBound_le_rdpBound`,
     `gaussianMIBound_lt_rdpBound`), $\sigma \to \infty$ asymptotics
     (`tendsto_gaussianMIBound_atTop`, `tendsto_gaussianMechanism_advantage_bound_atTop`),
     white-box Gaussian MAP log-posterior bridge (`gaussianMAPScore`,
     `log_prior_mul_prod_gaussianPDFReal_eq_gaussianMAPScore`), IWPC witnesses
     (`iwpc_pharmacogenetics_gaussian_witness`, `iwpc_uniform_guess_neg_advantage`), and $T$-step
     product and adaptive Gaussian DP-SGD RDP composition (`gaussianMechanismPiKernel`,
     `isRenyiDPKernel_dpsgd_gaussian_pi`, `attackAdvantage_dpsgd_gaussian_pi_le_fanoAdvantageBound`,
     `adaptiveGaussianDPSGDKernel`, `isRenyiDPKernel_adaptiveGaussianDPSGDKernel`,
     `attackAdvantage_adaptiveGaussianDPSGDKernel_le_fanoAdvantageBound`,
     `dpsgd_gaussian_pi_witness`).

8. **`Papers.arxiv_2210_13662.Errata`** (Minor repairable source notes & counterexamples):
   - Zero-`sorry` standard-Lean-axioms counterexamples for minor repairable source statements in
     `arXiv:2210.13662v2` (see `Papers/arxiv_2210_13662/README.md`, `## Formalization Notes`).

## Main declarations (End-to-End Combined Advantage Bounds)

- `attackAdvantage_le_fanoAdvantageBound_of_isRenyiDPKernel`,
  `randAttackAdvantage_le_fanoAdvantageBound_of_isRenyiDPKernel`: end-to-end Algorithm 1 Fano
  reconstruction advantage bounds for any $(\alpha, \epsilon)$-RDP mechanism ($\alpha \ge 1$) on an
  arbitrary measurable output space.
- `attackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel`,
  `randAttackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel`: end-to-end Algorithm 2
  generalized Fano reconstruction advantage bounds for any $(\alpha, \epsilon)$-RDP mechanism
  ($\alpha \ge 1$) on an arbitrary measurable output space (discrete or continuous).
- `attackAdvantage_gaussianMechanismKernel_le_fanoAdvantageBound`,
  `attackAdvantage_gaussianMechanismKernel_le_genFanoAdvantageBound`,
  `randAttackAdvantage_gaussianMechanismKernel_le_genFanoAdvantageBound`: end-to-end Algorithm 1
  and Algorithm 2 advantage bounds for the multivariate Gaussian mechanism.
- `dpsgd_rdp_budget_fanoAdvantageBound`,
  `attackAdvantage_dpsgd_gaussian_pi_le_genFanoAdvantageBound`,
  `attackAdvantage_adaptiveGaussianDPSGDKernel_le_genFanoAdvantageBound`: end-to-end Algorithm 1
  and Algorithm 2 advantage bounds for $T$-step DP-SGD.
- `genFanoAdvantageBound_gaussian_alpha_two_witness`: non-degenerate $\alpha = 2$
  continuous-output witness for Algorithm 2 applied to the Gaussian mechanism.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2210_13662

variable {ι Y : Type*}

/-- **End-to-end Fano advantage bound from Rényi Differential Privacy**: for any candidate space
$\iota$ with $|\iota| \ge 2$, any prior $p : \mathrm{PMF}\,\iota$ with $p^* < 1$, any measurable
output space $Y$ (discrete or continuous), and any $(\alpha, \epsilon)$-RDP mechanism kernel
$\kappa : \iota \leadsto Y$ with $\alpha \ge 1$, every measurable adversary estimator
$\hat{g} : Y \to \iota$ satisfies
$\mathrm{Adv}(p, \kappa, \hat{g}) \le \mathrm{fanoAdvantageBound}(p, \epsilon)$. -/
theorem attackAdvantage_le_fanoAdvantageBound_of_isRenyiDPKernel
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    {κ : Kernel ι Y} [IsMarkovKernel κ] {α ε : ℝ} (hα : 1 ≤ α)
    (hRDP : IsRenyiDPKernel κ α ε) {gHat : Y → ι} (hg : Measurable gHat) :
    attackAdvantage p κ gHat ≤ fanoAdvantageBound p ε :=
  attackAdvantage_le_fanoAdvantageBound hcard hp κ (hRDP.isMutualInfoDP hα p) hg

/-- **End-to-end Fano advantage bound from Rényi Differential Privacy for randomized adversaries**:
for any candidate space $\iota$ with $|\iota| \ge 2$, any prior $p : \mathrm{PMF}\,\iota$ with
$p^* < 1$, any measurable output space $Y$, and any $(\alpha, \epsilon)$-RDP mechanism kernel
$\kappa : \iota \leadsto Y$ with $\alpha \ge 1$, every Markov decision kernel
$\mathrm{adv} : Y \leadsto \iota$ satisfies
$\mathrm{Adv}(p, \kappa, \mathrm{adv}) \le \mathrm{fanoAdvantageBound}(p, \epsilon)$. -/
theorem randAttackAdvantage_le_fanoAdvantageBound_of_isRenyiDPKernel
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    {κ : Kernel ι Y} [IsMarkovKernel κ] {α ε : ℝ} (hα : 1 ≤ α)
    (hRDP : IsRenyiDPKernel κ α ε) (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackAdvantage p κ adv ≤ fanoAdvantageBound p ε :=
  randAttackAdvantage_le_fanoAdvantageBound hcard hp κ (hRDP.isMutualInfoDP hα p) adv

/-- **End-to-end generalized Fano advantage bound from Rényi Differential Privacy (Algorithm 2)**:
for any candidate space $\iota$ with $|\iota| \ge 2$, any measurable output space $Y$ (discrete or
continuous), $\alpha \ge 1$, prior $p : \mathrm{PMF}\,\iota$ with $p^* < 1$, and any
$(\alpha, \epsilon)$-RDP mechanism kernel $\kappa : \iota \leadsto Y$, every measurable adversary
estimator $\hat{g} : Y \to \iota$ satisfies
$\mathrm{Adv}(p, \kappa, \hat{g}) \le \mathrm{genFanoAdvantageBound}(\alpha, p, \epsilon)$. -/
theorem attackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {α ε : ℝ} (hα : 1 ≤ α)
    {p : PMF ι} (hp : baselineSuccessProb p < 1)
    {κ : Kernel ι Y} [IsMarkovKernel κ] (hRDP : IsRenyiDPKernel κ α ε)
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackAdvantage p κ gHat ≤ genFanoAdvantageBound α p ε :=
  attackAdvantage_le_genFanoAdvantageBound_of_sibson hcard hα hRDP.nonneg hp κ
    (hRDP.sibsonMutualInfo_escort_le hα p) hg

/-- **End-to-end generalized Fano advantage bound from Rényi Differential Privacy for randomized
adversaries (Algorithm 2)**: for any candidate space $\iota$ with $|\iota| \ge 2$, any measurable
output space $Y$ (discrete or continuous), $\alpha \ge 1$, prior $p : \mathrm{PMF}\,\iota$ with
$p^* < 1$, and any $(\alpha, \epsilon)$-RDP mechanism kernel $\kappa : \iota \leadsto Y$, every
Markov decision kernel $\mathrm{adv} : Y \leadsto \iota$ satisfies
$\mathrm{Adv}(p, \kappa, \mathrm{adv}) \le \mathrm{genFanoAdvantageBound}(\alpha, p, \epsilon)$.
-/
theorem randAttackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {α ε : ℝ} (hα : 1 ≤ α)
    {p : PMF ι} (hp : baselineSuccessProb p < 1)
    {κ : Kernel ι Y} [IsMarkovKernel κ] (hRDP : IsRenyiDPKernel κ α ε)
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackAdvantage p κ adv ≤ genFanoAdvantageBound α p ε :=
  randAttackAdvantage_le_genFanoAdvantageBound_of_sibson hcard hα hRDP.nonneg hp κ
    (hRDP.sibsonMutualInfo_escort_le hα p) adv

/-- **End-to-end Fano advantage bound for the multivariate Gaussian mechanism**: for any candidate
space $\iota$ with $|\iota| \ge 2$, any prior $p : \mathrm{PMF}\,\iota$ with $p^* < 1$, any
encodings $\mathbf{e} : \iota \to \mathbb{R}^d$ with $L_2$-sensitivity
$\Delta = \mathrm{l2Sensitivity}\,e$, any noise standard deviation $\sigma \ne 0$, and any
measurable adversary $\hat{g} : \mathbb{R}^d \to \iota$, the adversary's reconstruction advantage
against the Gaussian mechanism is bounded by the specialized Gaussian Fano bound, which in turn is
at most the $\alpha = 1$ RDP Fano bound:
$\mathrm{Adv}(p, \kappa_{\mathrm{Gauss}}, \hat{g}) \le
\mathrm{fanoAdvantageBound}(p, B_{\mathrm{Gauss}}(p, \Delta, \sigma)) \le
\mathrm{fanoAdvantageBound}(p, \Delta^2 / (2\sigma^2))$. -/
theorem attackAdvantage_gaussianMechanismKernel_le_fanoAdvantageBound {d : ℕ}
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0)
    {gHat : EuclideanSpace ℝ (Fin d) → ι} (hg : Measurable gHat) :
    attackAdvantage p (gaussianMechanismKernel e σ) gHat ≤
        fanoAdvantageBound p (gaussianMIBound p (l2Sensitivity e) σ) ∧
      fanoAdvantageBound p (gaussianMIBound p (l2Sensitivity e) σ) ≤
        fanoAdvantageBound p ((l2Sensitivity e) ^ 2 / (2 * σ ^ 2)) :=
  ⟨attackAdvantage_le_fanoAdvantageBound hcard hp (gaussianMechanismKernel e σ)
      (isMutualInfoDP_gaussianMechanismKernel p e hσ) hg,
    fanoAdvantageBound_mono_eps hcard hp (gaussianMIBound_nonneg p (l2Sensitivity e) σ)
      (gaussianMIBound_le_rdpBound p (l2Sensitivity e) σ)⟩

/-- **End-to-end Algorithm 2 generalized Fano advantage bound for the multivariate Gaussian
mechanism**: for $|\iota| \ge 2$, prior $p$ with $p^* < 1$, encodings $\mathbf{e} : \iota \to
\mathbb{R}^d$ with $L_2$-sensitivity $\Delta$, noise scale $\sigma \ne 0$, order $\alpha \ge 1$,
and any measurable adversary $\hat{g} : \mathbb{R}^d \to \iota$,
$\mathrm{Adv}(p, \kappa_{\mathrm{Gauss}}, \hat{g}) \le
\mathrm{genFanoAdvantageBound}(\alpha, p, \alpha \Delta^2 / (2\sigma^2))$. -/
theorem attackAdvantage_gaussianMechanismKernel_le_genFanoAdvantageBound {d : ℕ}
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ α : ℝ} (hσ : σ ≠ 0) (hα : 1 ≤ α)
    {gHat : EuclideanSpace ℝ (Fin d) → ι} (hg : Measurable gHat) :
    attackAdvantage p (gaussianMechanismKernel e σ) gHat ≤
      genFanoAdvantageBound α p (α * (l2Sensitivity e) ^ 2 / (2 * σ ^ 2)) :=
  attackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel hcard hα hp
    (isRenyiDPKernel_gaussianMechanismKernel e hσ (zero_lt_one.trans_le hα)) hg

/-- **End-to-end Algorithm 2 generalized Fano advantage bound for randomized adversaries against
the multivariate Gaussian mechanism**. -/
theorem randAttackAdvantage_gaussianMechanismKernel_le_genFanoAdvantageBound {d : ℕ}
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ α : ℝ} (hσ : σ ≠ 0) (hα : 1 ≤ α)
    (adv : Kernel (EuclideanSpace ℝ (Fin d)) ι) [IsMarkovKernel adv] :
    randAttackAdvantage p (gaussianMechanismKernel e σ) adv ≤
      genFanoAdvantageBound α p (α * (l2Sensitivity e) ^ 2 / (2 * σ ^ 2)) :=
  randAttackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel hcard hα hp
    (isRenyiDPKernel_gaussianMechanismKernel e hσ (zero_lt_one.trans_le hα)) adv

/-- **End-to-end Fano advantage bound for $T$-step unit-clipping DP-SGD accounting**: if a
learning mechanism $\kappa : \iota \leadsto Y$ satisfies $(1, T / (2\sigma^2))$-RDP for step count
$T : \mathbb{N}$ and noise multiplier $\sigma$, then for any prior $p : \mathrm{PMF}\,\iota$
with $|\iota| \ge 2$ and $p^* < 1$, every measurable adversary $\hat{g} : Y \to \iota$ satisfies
$\mathrm{Adv}(p, \kappa, \hat{g}) \le \mathrm{fanoAdvantageBound}(p, T / (2\sigma^2))$.
For the concrete $T$-fold product and adaptive Gaussian mechanisms with per-step sensitivity at most
$1$ and $\sigma \ne 0$, the $(\alpha, \alpha T / (2\sigma^2))$-RDP composition laws are proved
directly in `isRenyiDPKernel_dpsgd_gaussian_pi` and `isRenyiDPKernel_adaptiveGaussianDPSGDKernel`.
-/
theorem dpsgd_rdp_budget_fanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    {κ : Kernel ι Y} [IsMarkovKernel κ] {T : ℕ} {σ : ℝ}
    (hRDP : IsRenyiDPKernel κ 1 ((T : ℝ) / (2 * σ ^ 2)))
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackAdvantage p κ gHat ≤ fanoAdvantageBound p ((T : ℝ) / (2 * σ ^ 2)) :=
  attackAdvantage_le_fanoAdvantageBound_of_isRenyiDPKernel hcard hp le_rfl hRDP hg

/-- **End-to-end Algorithm 2 generalized Fano advantage bound for $T$-step unit-clipping DP-SGD**:
for $|\iota| \ge 2$, prior $p$ with $p^* < 1$, step encodings with $L_2$-sensitivity $\le 1$,
noise scale $\sigma \ne 0$, order $\alpha \ge 1$, and measurable estimator $\hat{g}$,
$\mathrm{Adv}(p, \kappa_{\mathrm{DP-SGD}}, \hat{g}) \le
\mathrm{genFanoAdvantageBound}(\alpha, p, \alpha T / (2\sigma^2))$. -/
theorem attackAdvantage_dpsgd_gaussian_pi_le_genFanoAdvantageBound {T d : ℕ}
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (e : Fin T → ι → EuclideanSpace ℝ (Fin d)) {σ α : ℝ} (hσ : σ ≠ 0) (hα : 1 ≤ α)
    (hsens : ∀ t : Fin T, l2Sensitivity (e t) ≤ 1)
    {gHat : (Fin T → EuclideanSpace ℝ (Fin d)) → ι} (hg : Measurable gHat) :
    attackAdvantage p (gaussianMechanismPiKernel e σ) gHat ≤
      genFanoAdvantageBound α p (α * (T : ℝ) / (2 * σ ^ 2)) :=
  attackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel hcard hα hp
    (isRenyiDPKernel_dpsgd_gaussian_pi e hσ (zero_lt_one.trans_le hα) hsens) hg

/-- **End-to-end Algorithm 2 generalized Fano advantage bound for $T$-step adaptive DP-SGD**:
for $|\iota| \ge 2$, prior $p$ with $p^* < 1$, adaptive step encodings with sensitivity $\le C$,
noise scale $\sigma \ne 0$, order $\alpha \ge 1$, and measurable estimator $\hat{g}$,
$\mathrm{Adv}(p, \kappa_{\mathrm{DP-SGD}}^{\mathrm{adapt}}, \hat{g}) \le
\mathrm{genFanoAdvantageBound}(\alpha, p, \alpha T C^2 / (2\sigma^2))$. -/
theorem attackAdvantage_adaptiveGaussianDPSGDKernel_le_genFanoAdvantageBound {d : ℕ}
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1) (T : ℕ)
    (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < T, ∀ m : ι, Measurable (e t m)) {C σ α : ℝ}
    (hC : 0 ≤ C) (hσ : σ ≠ 0) (hα : 1 ≤ α)
    (hsens : ∀ t < T, ∀ (m l : ι) (hist : Fin t → EuclideanSpace ℝ (Fin d)),
      ‖e t m hist - e t l hist‖ ≤ C)
    {gHat : (Fin T → EuclideanSpace ℝ (Fin d)) → ι} (hg : Measurable gHat) :
    attackAdvantage p (adaptiveGaussianDPSGDKernel T e he σ) gHat ≤
      genFanoAdvantageBound α p (α * (T : ℝ) * C ^ 2 / (2 * σ ^ 2)) :=
  attackAdvantage_le_genFanoAdvantageBound_of_isRenyiDPKernel hcard hα hp
    (isRenyiDPKernel_adaptiveGaussianDPSGDKernel T e he hC hσ (zero_lt_one.trans_le hα) hsens) hg

/-- **Non-degenerate continuous-output witness for Algorithm 2 generalized Fano at $\alpha = 2$**:
on `ι = Fin 3` with uniform prior $p = \mathrm{Unif}(\mathrm{Fin}\,3)$ ($p^* = 1/3 < 1$),
$1$-dimensional Gaussian mechanism $\kappa = \mathrm{gaussianMechanismKernel}\,e\,1$ with
$e_m = (m / 2) \in \mathbb{R}^1$ ($L_2$-sensitivity $\Delta = 1$), order $\alpha = 2$, and threshold
estimator $\hat{g}(y) = \mathbf{1}_{y_0 \ge 1/4}$, all hypotheses hold with
$0 < \varepsilon = 1 < H_2(p) = \log 3$,
$\mathrm{Adv}(p, \kappa, \hat{g}) \le \mathrm{genFanoAdvantageBound}(2, p, 1) < 1$. -/
theorem genFanoAdvantageBound_gaussian_alpha_two_witness :
    let p : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
    let e : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun m ↦ EuclideanSpace.single 0 ((m.1 : ℝ) / 2)
    let gHat : EuclideanSpace ℝ (Fin 1) → Fin 3 :=
      fun y ↦ if (1 / 4 : ℝ) ≤ y 0 then 1 else 0
    let ε : ℝ := 2 * (l2Sensitivity e) ^ 2 / (2 * (1 : ℝ) ^ 2)
    2 ≤ Fintype.card (Fin 3) ∧
      baselineSuccessProb p < 1 ∧
      l2Sensitivity e = 1 ∧
      0 < ε ∧
      ε < renyiEntropyReal 2 p ∧
      Measurable gHat ∧
      IsRenyiDPKernel (gaussianMechanismKernel e 1) 2 ε ∧
      attackAdvantage p (gaussianMechanismKernel e 1) gHat ≤ genFanoAdvantageBound 2 p ε ∧
      genFanoAdvantageBound 2 p ε < 1 := by
  intro p e gHat ε
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hbase : baselineSuccessProb p = (3 : ℝ)⁻¹ := by simp [p]
  have hp : baselineSuccessProb p < 1 := by rw [hbase]; norm_num
  have hsens_le : l2Sensitivity e ≤ 1 := by
    rw [l2Sensitivity_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨m, l⟩ _ ↦ ?_
    have hdiff : e m - e l = EuclideanSpace.single 0 ((m.1 : ℝ) / 2 - (l.1 : ℝ) / 2) := by
      ext i; fin_cases i; simp [e]
    rw [hdiff, PiLp.norm_single, Real.norm_eq_abs]
    fin_cases m <;> fin_cases l <;> norm_num
  have hsens_ge : 1 ≤ l2Sensitivity e := by
    have hdiff : e 2 - e 0 = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i; simp [e]
    have hnorm : ‖e 2 - e 0‖ = 1 := by rw [hdiff, PiLp.norm_single, Real.norm_eq_abs]; norm_num
    exact hnorm ▸ norm_sub_le_l2Sensitivity e 2 0
  have hsens_eq : l2Sensitivity e = 1 := le_antisymm hsens_le hsens_ge
  have hε_eq : ε = 1 := by dsimp [ε]; rw [hsens_eq]; norm_num
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := by
    have h6 := pow_lt_pow_left₀ (Real.exp_bound_div_one_sub_of_interval' (x := 1 / 6)
      (by norm_num) (by norm_num)) (Real.exp_pos _).le (by norm_num : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at h6
    have hexp : Real.exp 1 < 3 := by norm_num at h6; linarith
    exact (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) hexp
  have hH2 : renyiEntropyReal 2 p = Real.log 3 := by
    simpa [p] using renyiEntropyReal_uniformFintype (ι := Fin 3) zero_lt_two
  have hε_pos : 0 < ε := by rw [hε_eq]; exact zero_lt_one
  have hε_lt : ε < renyiEntropyReal 2 p := by rw [hε_eq, hH2]; exact h1_lt_log3
  have hg : Measurable gHat :=
    Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const
  have hRDP : IsRenyiDPKernel (gaussianMechanismKernel e 1) 2 ε :=
    isRenyiDPKernel_gaussianMechanismKernel e one_ne_zero zero_lt_two
  have hadv : attackAdvantage p (gaussianMechanismKernel e 1) gHat ≤
      genFanoAdvantageBound 2 p ε :=
    attackAdvantage_gaussianMechanismKernel_le_genFanoAdvantageBound hcard hp e one_ne_zero
      one_le_two hg
  have hbound : renyiEntropyReal 2 p - ε ≤ Real.log (Fintype.card (Fin 3)) := by
    rw [hH2, hε_eq, Fintype.card_fin]; norm_num
  have ht_pos : 0 < genFanoMinError 2 (renyiEntropyReal 2 p) ε (Fintype.card (Fin 3)) :=
    genFanoMinError_pos one_le_two hcard hε_lt hbound
  have hgen_lt : genFanoAdvantageBound 2 p ε < 1 := by
    rw [genFanoAdvantageBound_of_lt hε_lt, advantageFromError_def, div_lt_one (sub_pos.2 hp)]
    linarith
  exact ⟨hcard, hp, hsens_eq, hε_pos, hε_lt, hg, hRDP, hadv, hgen_lt⟩

end Papers.arxiv_2210_13662
end
