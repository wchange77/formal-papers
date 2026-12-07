# LoFT: Low-Rank Adaptation That Behaves Like Full Fine-Tuning (`arXiv:2505.21289v1`)

Lean 4 formalization of the mathematical foundations, optimizer moment calibration laws, full-rank
and subspace recovery guarantees, matrix factorization results, and low-rank Newton–Schulz
algorithms of Tastan et al., *"LoFT: Low-Rank Adaptation That Behaves Like Full Fine-Tuning"*
(`arXiv:2505.21289v1`). All declarations live inside `namespace Papers.arxiv_2505_21289` and are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom
axioms and no external megatheorems.

**Scope**: Formalizes every mathematical definition, derivation, optimizer update law, recovery
theorem, smoothness bound, matrix factorization lemma, and algorithmic equivalence in Section 2
(including Figure 1 and Remarks 1–6), Appendix B (Lemmas 1–2 and smoothness analysis), and
Appendix D (Algorithm 1 and Appendix D.1 Algorithms 2–5) from
`iclr2026_conference.tex`. Six compiled-source discrepancies
identified during formalization (missing `rank A ≤ r`, iterate full-rank hypotheses, and nonzero
momentum 1-step exactness in Appendix B Lemma 1; un-transposed Khatri–Rao factors and `p_k^U` shape
notation in Section 2.3 / Algorithm 1; pretrained base `W₀` weight-decay mismatch in Section 2.4 /
Algorithm 1; and the omitted step-size multiplier in Algorithm 5) are documented with Lean
counterexamples and amended theorems in `## Formalization Notes`. Non-mathematical prose,
limitations, and empirical evaluations (Section 2.5, Sections 3–5, Appendix A, Appendix C, and
Appendices E–H) are outside the mathematical scope.

## Formalization Notes

The items below document mathematical discrepancies between the compiled LaTeX source
(`iclr2026_conference.tex`, `arXiv:2505.21289v1`) and the
corresponding Lean statements. Each entry cites the exact compiled location, supplies a compiling
Lean counterexample on genuine matrix carriers in [`Errata.lean`](Papers/arxiv_2505_21289/Errata.lean), and points to the
amended theorem proved under standard Lean axioms.

### 1. Appendix B, Lemma 1 (`iclr2026_conference.tex:572–591`): Missing Rank Bound `rank A ≤ r`

- **Compiled statement**: Lemma 1 considers $\min_{U \in \mathbb{R}^{m \times r},\, V \in
  \mathbb{R}^{n \times r}} \frac{1}{2}\|U V^\top - A\|_F^2$, lets $\tilde{U}_r, \Sigma_r,
  \tilde{V}_r$ denote the first $r$ singular vectors and values from the SVD $A = \tilde{U} \Sigma
  \tilde{V}^\top$, and assumes $U_0 = \tilde{U}_r X_0$ and $V_0 = \tilde{V}_r Y_0$ with $X_0, Y_0$
  full rank, concluding that LoFT-GD with momentum recovers full-space GD with momentum on
  $\frac{1}{2}\|W - A\|_F^2$.
- **Note**: The proof writes $\nabla_W f(W_0) = W_0 - A = \tilde{U}_r (X_0 Y_0^\top -
  \Sigma_r)\tilde{V}_r^\top$ (`line 579`), which requires the truncated rank-$r$ SVD to equal $A$
  exactly ($\mathrm{rank}(A) \le r$). When $\mathrm{rank}(A) > r$, the residual $W_0 - A$ does not
  lie in $\mathrm{col}(\tilde{U}_r) \times \mathrm{col}(\tilde{V}_r)$ and full GD can exit rank $r$.
- **Counterexample**: [`erratum_lemma1_missing_rank_le_r`](Papers/arxiv_2505_21289/Errata.lean) constructs $A = I_2$ with
  full SVD `F` and its leading rank-$1$ slice `D` (`r = 1`), invertible $X_0 = Y_0 = I_1$, and
  shows both $U_0 V_0^\top - A \ne \tilde{U}_1(X_0 Y_0^\top - \Sigma_1)\tilde{V}_1^\top$ and that
  for $\beta_1 = 0, \eta = 1$, no rank-$1$ factorization $U_1 V_1^\top$ equals the rank-$2$ full-GD
  iterate $W_1 = I_2$.
- **Formalized statement**: [`lemma1_compactSVD_recovery`](Papers/arxiv_2505_21289/MatrixFactorization.lean) (and
  [`lemma1_subspace_recovery`](Papers/arxiv_2505_21289/MatrixFactorization.lean)) assumes `D.IsCompactSVD A` (enforcing
  $A = \tilde{U}_r \Sigma_r \tilde{V}_r^\top$, hence $\mathrm{rank}(A) \le r$).

### 2. Appendix B, Lemma 1 (`iclr2026_conference.tex:572–591`): Missing Iterate Full-Rank Preservation

- **Compiled statement**: Lemma 1 assumes invertibility only for the initial factors $X_0, Y_0$ at
  step $k = 0$ and deduces by induction (`line 586`) that the scaled gradients match $\nabla_W
  f(W_k)$ for all $k \ge 0$.
- **Note**: Even when $m = n = r = 1$ and $\mathrm{rank}(A) = 1 \le r$ with $D.\mathrm{IsCompactSVD}\, A$,
  a single step with large step size $\eta$ can send $X_1 = 0$ or $Y_1 = 0$, collapsing $(U_1, V_1)$
  to rank $0$. Thereafter the alternating projection annihilates the opposite block update while
  full-space GD continues moving.
- **Counterexamples**: [`erratum_lemma1_rank_collapse_no_mom`](Papers/arxiv_2505_21289/Errata.lean) ($\beta_1 = 0, \eta = 2$)
  and [`erratum_lemma1_rank_collapse_with_mom`](Papers/arxiv_2505_21289/Errata.lean) ($\beta_1 = \frac{1}{2} \in [0, 1),
  \eta = 4$) exhibit $1 \times 1$ instances with $A = I_1$, $X_0 = [[2]]$, $Y_0 = [[1]]$ where step
  $1$ matches full GD yet yields $U_1 = 0$, causing divergence at step $2$.
- **Formalized statement**: [`lemma1_compactSVD_recovery`](Papers/arxiv_2505_21289/MatrixFactorization.lean) additionally requires
  full column rank along visited iterates `j < k` (`Function.Injective (st j).U.mulVec` and
  `Function.Injective (st j).V.mulVec`), matching the full-rank trajectory caveat stated in
  Section 2.4 (`line 305`).

### 3. Appendix B, Lemma 1 Proof and 1-Step Optimality Remark (`iclr2026_conference.tex:584, 589, 593`): Nonzero Momentum Factor

- **Compiled statements**: Following Lemma 1 (*"LoFT-GD with momentum"*), line `593` states
  that *"if we apply LoFT with step size $1$ with the initialization in the correct space, LoFT
  finds the optimal solution in a single step."* Earlier in Lemma 1's proof, line `584` writes
  $\tilde{m}_0^V = \tilde{m}_0^U = m_0 = \nabla_W f(W_0)$, whereas `eq:mom_ft` (`line 228`) and
  line `589` define $m_k = (1 - \beta_1)\sum_{i=0}^k \beta_1^{k-i} \nabla_W f(W_i)$ (so $m_0 =
  (1 - \beta_1)\nabla_W f(W_0)$).
- **Note**: Under the consistent EMA momentum definition (`eq:mom_ft`, line `589`), taking
  one step of size $\eta = 1$ yields $W_1 = W_0 - (1 - \beta_1)(W_0 - A)$, which reaches $A$ in a
  single step if and only if $(1 - \beta_1)\eta = 1$ (e.g., $\beta_1 = 0$ when $\eta = 1$, or
  $\eta = (1 - \beta_1)^{-1}$ when $\beta_1 \in [0, 1)$). For $\beta_1 \ne 0$ and $\eta = 1$,
  one-step exactness does not hold.
- **Counterexample**: [`erratum_lemma1_one_step_nonzero_momentum`](Papers/arxiv_2505_21289/Errata.lean) exhibits the
  rank-$1$ compact-SVD target $A = \mathrm{diag}(3, 0) \in \mathbb{R}^{2 \times 2}$ with
  invertible $X_0 = [[2]]$, $Y_0 = [[1]]$, and $\beta_1 = \frac{1}{2} \in [0, 1)$, proving
  $m_1 \ne W_0 - A$ and $(U_1 V_1^\top)_{0,0} = \frac{5}{2} \ne 3 = A_{0,0}$ (with nonzero loss).
- **Amended theorems**: [`loft_gd_one_step_optimal_of_mul_eq_one`](Papers/arxiv_2505_21289/MatrixFactorization.lean)
  proves one-step exact convergence under the general condition $(1 - \beta_1)\eta = 1$, with
  [`loft_gd_one_step_optimal`](Papers/arxiv_2505_21289/MatrixFactorization.lean) recording the $\beta_1 = 0, \eta = 1$
  specialization.

### 4. Section 2.3 and Algorithm 1 (`iclr2026_conference.tex:275, 287, 293–294, 754, 761`): Khatri–Rao Transposition and Second-Moment Shape

- **Compiled statements**: Line `275` describes $p_k^U$ as a matrix of size $nr \times r$. Lines
  `287`, `293–294`, and Algorithm 1 lines `754` and `761` write the second-moment reconstructions as
  $\tilde{v}_k^U = p_k^U (V_k \ast V_k)$ and $\tilde{v}_k^V = p_k^V (U_k \ast U_k)$.
- **Note**:
  1. For $\tilde{\nabla}_U f(W_k) \in \mathbb{R}^{m \times r}$, the face-splitting product
     $\tilde{\nabla}_U f(W_k) \bullet \tilde{\nabla}_U f(W_k)$ produces $p_k^U \in \mathbb{R}^{m
     \times r^2}$ (consistent with the $2(m + n)r^2$ total accumulator count in Appendix
     `memory-eff`, line `978`), rather than $nr \times r$.
  2. By Slyusar's identity (`eq:kronecker`, line `269`), $(A \bullet A)(V^\top \ast V^\top) = (A
     V^\top) \odot (A V^\top)$, so the reconstruction of $\tilde{v}_k^U \in \mathbb{R}^{m \times
     n}$ requires the transposed column-wise Khatri–Rao factor $V_k^\top \ast V_k^\top \in
     \mathbb{R}^{r^2 \times n}$ (and $U_k^\top \ast U_k^\top \in \mathbb{R}^{r^2 \times m}$ for
     $p_k^V$). Even in the $2 \times 2$ invertible case where $p_k^U (V_k \ast V_k)$ is dimensionally
     well-typed, it differs from $(g \odot g)$ whenever $V_k$ is non-symmetric or off-diagonal.
- **Counterexamples**: [`khatriRao_transpose_ne_khatriRao_fin_two`](Papers/arxiv_2505_21289/KhatriRao.lean),
  [`erratum_secondMoment_khatriRao_transpose`](Papers/arxiv_2505_21289/Errata.lean) (full LoFT-AdamW step $1$ with
  invertible $U_0, V_0$), and [`erratum_secondMoment_shape_mismatch`](Papers/arxiv_2505_21289/Errata.lean) ($m = 2, n = 3,
  r = 1$).
- **Amended theorems**: [`hadamard_mul_transpose_self`](Papers/arxiv_2505_21289/KhatriRao.lean),
  [`loftSecondMom_mul_khatriRao_transpose`](Papers/arxiv_2505_21289/LoFTAdamW.lean), and
  [`loftAdamWRollout_recovers_fullAdamWRollout`](Papers/arxiv_2505_21289/LoFTAdamW.lean).

### 5. Section 2.4 and Algorithm 1 (`iclr2026_conference.tex:126, 304–305, 515, 740, 758, 765`): Weight Decay on Pretrained Base `W_0`

- **Compiled statements**: Lines `126`, `305`, and `515` state that LoFT-AdamW reduces to full
  fine-tuning / AdamW when $r = \max\{m, n\}$ and $U_k, V_k$ are full rank, while Algorithm 1
  takes arbitrary pretrained weights $W_0$ (`line 740`) and applies decoupled weight decay only to
  the active low-rank factor (`lines 758, 765`: $U_{k+1} \gets (1 - \lambda \eta_k) U_k - \Delta U$,
  $V_{k+1} \gets (1 - \lambda \eta_k) V_k - \Delta V$), leaving $W_0$ untouched (`line 304`:
  $UV^\top \to (1 - \lambda\eta)UV^\top$).
- **Note**: Standard decoupled AdamW decays the full weight $W_k = W_0 + U_k V_k^\top$,
  updating $W_{k+1} = (1 - \lambda \eta_k) W_k - \eta_k \,\mathrm{dir}_k$. Whenever $W_0 \ne 0$,
  $\lambda \ne 0$, and $\eta_k \ne 0$, Algorithm 1 leaves $W_0$ undecayed and therefore differs
  from full-weight AdamW even when $U_k, V_k$ are invertible; it recovers full-weight AdamW under
  $W_0 = 0 \lor \lambda = 0$, and recovers offset-decayed AdamW (`W₀ + (1 - λ η_k)(W_k - W_0) -
  η_k dir_k`) unconditionally.
- **Counterexample**: [`erratum_alg1_weightDecay_pretrained`](Papers/arxiv_2505_21289/Errata.lean) sets $W_0 = U_0 = V_0 =
  I_2$ ($r = \max\{2, 2\} = 2$), $\lambda = \frac{1}{100}$, $\eta_k = \frac{1}{10}$, and zero
  gradients under `Optimization.adamDefaultParams`, showing $(W_0 + U_1 V_1^\top)_{0,0} =
  \frac{1999}{1000} \ne \frac{1998}{1000} = (W_1^{\mathrm{AdamW}})_{0,0}$.
- **Amended theorems**: [`loftAdamWRolloutWith_recovers_fullAdamWDeltaRolloutWith`](Papers/arxiv_2505_21289/LoFTAdamW.lean)
  (unconditional recovery against offset-decayed AdamW for all $W_0, \lambda$) and
  [`loftAdamWRollout_recovers_fullAdamWRollout`](Papers/arxiv_2505_21289/LoFTAdamW.lean) (exact recovery of standard
  full-weight AdamW under $W_0 = 0 \lor \lambda = 0$).

### 6. Appendix D.1, Algorithm 5 (`iclr2026_conference.tex:847, 868, 872`): Omitted Step-Size Multiplier on Orthogonalized Updates

- **Compiled statement**: Algorithm 5 (`LoFT-Muon`) lists learning rates $\eta_k$ in `\Require`
  (`line 847`) and scales weight decay by $\lambda \eta_k$, whereas lines `868` and `872` write
  $U_{k+1} \gets (1 - \lambda \eta_k) U_k - \Delta_U$ and $V_{k+1} \gets (1 - \lambda \eta_k)
  V_k - \Delta_V$ without $\eta_k$ multiplying $\Delta_U$ or $\Delta_V$ (contrast Algorithm 2
  `Muon`, line `788`: $W_{k+1} \gets W_k - \eta_k o_k$).
- **Note**: Without the step-size multiplier $\eta_k$ on $\Delta_U$ and $\Delta_V$, the
  full-rank LoFT-Muon update takes unit step size rather than matching Muon's $\eta_k$-scaled
  step when $\eta_k \ne 1$.
- **Counterexample**: [`erratum_alg5_missing_stepsize_fin_two`](Papers/arxiv_2505_21289/Errata.lean) verifies on $2 \times 2$
  full-rank factors with $\eta_k = \frac{1}{10}$ that unscaled `scaleUpdate = 1` disagrees with
  [`muonRollout`](Papers/arxiv_2505_21289/LoFTMuon.lean) at step $1$ for every `nSteps : ℕ`.
- **Formalized statement**: [`loftMuonRollout_eq_muonRollout_of_vecMul_injective`](Papers/arxiv_2505_21289/LoFTMuon.lean)
  proves exact trajectory equivalence when `scaleUpdate = η`.

## Source & Attribution

- **Title**: *LoFT: Low-Rank Adaptation That Behaves Like Full Fine-Tuning*
- **Author(s)**: Nurbek Tastan, Stefanos Laskaridis, Martin Takac, Karthik Nandakumar, Samuel Horvath
- **Copyright**: Copyright © 2026 Nurbek Tastan, Stefanos Laskaridis, Martin Takac, Karthik Nandakumar, Samuel Horvath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21289 (`arXiv:2505.21289v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

| Module | Source Section(s) | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv-2505.21289.lean`](Papers/arxiv_2505_21289/) | Full mathematical scope | Public umbrella re-exporting all six formalization modules |
| [`KhatriRao.lean`](Papers/arxiv_2505_21289/KhatriRao.lean) | Sec. 2.3 (`eq:kronecker`), Remarks 4–5 | Face-splitting product `faceSplit`, Slyusar (1999) mixed-product identities, second-moment sum laws, `Fin 2` witnesses |
| [`ProjectionAndGradient.lean`](Papers/arxiv_2505_21289/ProjectionAndGradient.lean) | Sec. 2, Sec. 2.1 (`eq:gd_lora_1`–`4`), Remarks 1–2 | `projCol` & `Matrix.colProj` bridge, LoRA chain rules, simultaneous vs. alternating GD, `scaledGradU`/`scaledGradV`, scale/basis invariance, global Frobenius optimality, `Matrix.IsLeastSquaresSol` bridge |
| [`LoFTAdamW.lean`](Papers/arxiv_2505_21289/LoFTAdamW.lean) | Sec. 2.2–2.4, Remarks 3–6, Fig. 1, App. D Alg. 1 | `calibMat` & `seqProj`, calibrated first/second moments & nonnegativity, weight decay & clipping contraction, alternating LoFT-AdamW full-rank recovery of offset-decayed and standard AdamW (`√(v̂ + ε)` and `√v̂ + ε`), `Fin 2` witness |
| [`LoFTMuon.lean`](Papers/arxiv_2505_21289/LoFTMuon.lean) | Appendix D.1, Algs. 2–5 | Low-rank Frobenius trace identity, dense `NewtonSchulz5` transpose exactness, `NewtonSchulz5_LowRank` equivalence (`m ≤ n` and `m > n`), LoFT-Muon momentum recurrence & Muon recovery, rectangular witnesses |
| [`MatrixFactorization.lean`](Papers/arxiv_2505_21289/MatrixFactorization.lean) | Appendix B (`eq:matrix_factorization`), Lemmas 1–2 | `mfObj` Frobenius gradients, unbounded unscaled smoothness vs. `1`-smoothness of scaled gradients, amended Lemma 1 on `Matrix.CompactSVD` & 1-step optimality (`(1 - β₁) η = 1`), Lemma 2 ALS correspondence & monotonicity |
| [`Errata.lean`](Papers/arxiv_2505_21289/Errata.lean) | Sec. 2.3–2.4, App. B Lemma 1, App. D Alg. 1 & 5 | Compiling counterexamples on canonical matrix carriers for all six compiled-source discrepancies |

## Main Formalized Results

- **LoRA Chain Rule, Scaled Gradients & Optimality** (`ProjectionAndGradient.lean`):
  `hasGradientAt_loraLeft`, `hasGradientAt_loraRight`, `simultaneous_lora_gd_expand`,
  `alternating_scaled_lora_gd`, `scaledGradU_mul_transpose_smul`,
  `scaledGradU_mul_transpose_of_isUnit`, `scaledGradU_minimizes_frobenius`,
  `scaledGradU_isMin_iff_of_mulVec_injective`, `isLeastSquaresSol_scaledGradU_row`.
- **Face-Splitting & Slyusar Identities** (`KhatriRao.lean`):
  `faceSplit_mul_kronecker`, `hadamard_mul_eq_faceSplit_mul_khatriRao`,
  `hadamard_mul_transpose_self`, `sum_smul_faceSplit_mul_khatriRao`.
- **Moment Calibration & Full-Rank AdamW Recovery** (`LoFTAdamW.lean`):
  `calibMat_mul_transpose`, `loftFirstMomZero_mul_transpose`, `loftFirstMom_mul_transpose`,
  `loftFirstMomStep_minimizes_frobenius`, `loftSecondMom_mul_khatriRao_transpose`,
  `loftSecondMom_mul_khatriRao_transpose_nonneg`, `weightDecay_lora_step_U`,
  `gradient_clipping_norm_le`, `loftAdamWRolloutWith_recovers_fullAdamWDeltaRolloutWith`,
  `loftAdamWRollout_recovers_fullAdamWRollout`,
  `loftAdamWRolloutSqrtAdd_recovers_fullAdamWRolloutSqrtAdd`, `loftAdamW_fullRank_fin_two_witness`.
- **Low-Rank Newton–Schulz5 & LoFT-Muon** (`LoFTMuon.lean`):
  `frobenius_norm_mul_transpose_eq_sqrt_trace`, `newtonSchulz5_eq_iter`,
  `mul_newtonSchulzCoreIter_mul_transpose`, `newtonSchulz5LowRank_mul_transpose`,
  `loftMuonMom_mul_transpose`, `loftMuonRollout_eq_muonRollout_of_vecMul_injective`
  (specializing `lam = 0` in Algorithm 5 `LoFT-Muon` to match weight-decay-free Algorithm 2
  `Muon`),
  `newtonSchulz5LowRank_fin_three_two_witness`, `newtonSchulz5LowRank_fin_two_three_witness`.
- **Matrix Factorization Smoothness, Lemma 1 & Lemma 2** (`MatrixFactorization.lean`):
  `hasGradientAt_mfFullObj`, `unscaledGrad_mfObj_left_lip_unbounded`,
  `scaledGrad_mfObj_left_smooth_eq_of_mulVec_injective`, `scaledGrad_mfObj_left_smooth_le`,
  `lemma1_subspace_recovery`, `lemma1_compactSVD_recovery`,
  `loft_gd_one_step_optimal_of_mul_eq_one`, `loft_gd_one_step_optimal`,
  `lemma2_als_U_optimal`, `lemma2_als_V_optimal`, `lemma2_loft_gd_eta_one_monotone`.

## Canonical Carriers Reused

- `Matrix.khatriRao`, `Matrix.kronecker_mul_khatriRao`, `Matrix.transpose_khatriRao_mul_khatriRao_of`
  (`PaperLib.LinearAlgebra.Matrix.CrossApproximation`)
- `Matrix.kroneckerMap` (`Mathlib.LinearAlgebra.Matrix.Kronecker`) and `Matrix.hadamard`
  (`Mathlib.LinearAlgebra.Matrix.Hadamard`)
- `Matrix.frobeniusInnerCLM`, `Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM`,
  `Matrix.hasGradientAt_of_differentiableAt` (`PaperLib.Analysis.Matrix.KroneckerGradient`)
- `Matrix.colProj`, `Matrix.matrixFrobNorm`, `Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul`
  (`PaperLib.Analysis.Matrix.LowRankTangent`)
- `Matrix.pinv`, `Matrix.pinv_eq_iff_isMoorePenroseInverse`,
  `Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective`,
  `Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective`
  (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`)
- `Matrix.pinv_transpose_mul_self_mul_transpose`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm`)
- `Matrix.IsLeastSquaresSol` (`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`)
- `Matrix.CompactSVD`, `Matrix.CompactSVD.IsCompactSVD`, `Matrix.FullSVD`
  (`PaperLib.Analysis.Matrix.CompactSVD`)
- `Matrix.frobeniusInnerProductSpace` (`TauCeti.Analysis.Matrix.Frobenius`)
- `Optimization.AdamParams`, `Optimization.adamDefaultParams`, `Optimization.adamStep`
  (`PaperLib.Optimization.FirstOrder.Adam`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2505_21289'
```
