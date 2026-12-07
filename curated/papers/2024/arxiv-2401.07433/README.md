# Fast Successive-Cancellation Decoding of $2 \times 2$ Kernel Non-Binary Polar Codes

Lean 4 formalization of `arXiv:2401.07433v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement and notation discrepancies encountered while formalizing
Ali Farsiabi, Hamid Ebrahimzad, Masoud Ardakani, and Chuandong Li, *"Fast Successive-Cancellation
Decoding of 2 x 2 Kernel Non-Binary Polar Codes: Identification, Decoding and Simplification"*
(`arXiv:2401.07433v1`, `NBPC_fastSCDec.tex`). All counterexamples
and sharp amended theorems are proved in `Papers/arxiv_2401_07433/` under standard Lean axioms.

---

### 1. Characteristic-2 Sign Cancellation vs. Footnote 1 (`NBPC_fastSCDec.tex`, Lines 84, 292–299, 330–336)

- **Source location**: Section II.B, Line 84, Footnote 1 (*"The choice of $q$ as a power of $2$ may
  be of practical interest for hardware implementation. Nevertheless, our proposed method in this
  paper is applicable to any non-binary field"*), together with Section IV, Lemma 1
  (Eq. (18), Lines 292–299) and Lemma 2 (Eq. (19), Lines 330–336).
- **Note**: In Section II.B, the paper restricts attention to extension fields
  $\mathbb{GF}(q)$ with $q = 2^p$, where $-1 = 1$. Over a field $F$ of characteristic different
  from $2$, the inverse of the $2 \times 2$ kernel
  $\mathbf{G}_2 = \begin{bmatrix} \mu & 0 \\ \gamma & \delta \end{bmatrix}$ is
  $\mathbf{G}_2^{-1} = \begin{bmatrix} \mu^{-1} & 0 \\ -\gamma/(\mu\delta) & \delta^{-1} \end{bmatrix}$,
  whose $(1, 0)$ entry carries a minus sign. Consequently, at odd-popcount column indices,
  $\mathrm{diag}(\mathbf{g}_0^{(k)^{-1}})\mathbf{r}_{2^k-1}^{(k)}$ alternates in sign as
  $(-1)^{\mathrm{wt}(j)} (\gamma/\mu)^k$ rather than equaling $(\gamma/\mu)^k \mathbf{1}$ literally,
  and the nonzero entries of row $i$ of $\overline{\mathbf{G}}_2^{\otimes k}$ carry alternating
  signs $(-1)^{\mathrm{wt}(j)}$ rather than equaling $\mathsf{f}_{0,i}^{(k)}$ (though row sums of
  rows $i \ge 1$ in Theorem 1 still cancel in pairs over arbitrary fields). In addition, Algorithm 1
  (Lines 468, 480) and the parity cancellations in Theorems 4, 5, and 8 (Lines 568, 588, 671) use
  $x + x = 0$ and parity restoration $\psi_i = \sum_{j \neq i} \chi_j$ rather than
  $-\sum_{j \neq i} \chi_j$.
- **Lean counterexample**: `Papers.arxiv_2401_07433.errata_footnote1_zmod3_counterexample`
  (`SimplifiedStructure.lean`) instantiates $F = \mathrm{ZMod}\ 3$ with $\mu = \gamma = \delta = 1$
  at $k = 1$, proving entry $1$ of $\mathrm{diag}(\mathbf{g}_0^{(1)^{-1}})\mathbf{r}_1^{(1)}$ is
  $2 \neq 1 = (\gamma/\mu)^1$ and $\overline{\mathbf{G}}_2^{\otimes 1}(1, 1) = 2 \neq 1 =
  \mathsf{f}_{0, 1}^{(1)}$.
- **Amended statements**:
  - Over arbitrary fields: `Papers.arxiv_2401_07433.normPolarGen_entry` and
    `Papers.arxiv_2401_07433.diagonal_polarInvFirstCol_mulVec_polarLastRow_signed` include the
    $(-1)^{\mathrm{popcount}(j)}$ sign factor, and Theorem 1
    (`Papers.arxiv_2401_07433.normNodeCodeword_mem_singleParityCheckCode`) holds over any field.
  - Over characteristic-$2$ fields (`[CharP F 2]`, matching the paper's standing assumption
    $q = 2^p$): `Papers.arxiv_2401_07433.normPolarGen_eq_facilitatorGen_col0` and
    `Papers.arxiv_2401_07433.diagonal_polarInvFirstCol_mulVec_polarLastRow` establish Lemmas 1
    and 2 verbatim.

---

### 2. Multiplicative LLR Permutation Indexing in Example 1 (`NBPC_fastSCDec.tex`, Lines 165–193 vs. Lines 210, 220, 234, 396)

- **Source location**: Section III, Example 1 (Lines 165–193), compared with Eqs. (6), (8), (10),
  (11), (27), (35), (43), and (47).
- **Note**: For a symbol $c$ with LLR vector $\boldsymbol{\ell}$ ($\ell_\theta =
  \ln \frac{p(c = \hat{\theta} \mid \mathbf{y})}{p(c = \theta \mid \mathbf{y})}$), the event
  $\gamma c = \theta$ is equivalent to $c = \gamma^{-1} \theta$, so the LLR vector of $\gamma c$ at
  coordinate $\theta$ is $\ell_{\gamma^{-1}\theta}$. All decoding equations in Sections III and IV
  — including Eq. (6) ($\boldsymbol{\Pi}^\times_\gamma \boldsymbol{\Pi}^\times_{1/\delta}$ mapping
  $\delta u_1$ to $\gamma u_1$), Eq. (8) ($\boldsymbol{\Pi}^\times_{1/\mu}$ mapping $\mu u_0$ to
  $u_0$), Eq. (10) ($\boldsymbol{\Pi}^\times_{1/\gamma}$), Eq. (11)
  ($\boldsymbol{\Pi}^\times_{1/\delta}$), and Eq. (27)
  ($\boldsymbol{\Pi}^\times_{g_{0,i}^{(s)^{-1}}}$) — rely on this convention
  $(\boldsymbol{\Pi}^\times_\gamma \boldsymbol{\ell})_\theta = \ell_{\gamma^{-1}\theta}$. In
  Example 1 over $\mathbb{GF}(4) = \{0, 1, \alpha, \alpha^2\}$ ($\alpha^2 + \alpha + 1 = 0$),
  however, Line 175 writes $[\ell_0, \ell_2, \ell_3, \ell_1]^T = [\ell_0, \ell_\alpha,
  \ell_{\alpha^2}, \ell_1]^T$, which evaluates $\ell_{\alpha \theta}$ rather than
  $\ell_{\alpha^{-1}\theta} = [\ell_0, \ell_{\alpha^2}, \ell_1, \ell_\alpha]^T =
  [\ell_0, \ell_3, \ell_1, \ell_2]^T$ (recording $\boldsymbol{\Pi}^\times_{\alpha^{-1}}$ instead
  of $\boldsymbol{\Pi}^\times_\alpha$).
- **Lean counterexample**: `Papers.arxiv_2401_07433.errata_example1_permMulMatrix_mismatch`
  (`SimplifiedStructure.lean`) proves over any field of cardinality $4$ with $\alpha^2 + \alpha + 1
  = 0$ that `permMulMatrix α` has matrix representation
  `[[1, 0, 0, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]]`, whereas the matrix printed in
  Example 1 equals `permMulMatrix α⁻¹`, and the two matrices are distinct.
- **Formalized statement**: `Papers.arxiv_2401_07433.gf4_example_permMul` (`KroneckerLemmas.lean`)
  proves both the active convention for `permMul α` and the inverse-element identity for
  `permMul α⁻¹`, while `Papers.arxiv_2401_07433.permMul_min_at` (`BasicSpecialNodes.lean`)
  confirms consistent argmin covariance across all decoding equations.

---

### 3. Weight-Vector Block Length in Type-IV Node Theorem (`NBPC_fastSCDec.tex`, Lines 575–584)

- **Source location**: Section IV.H, Theorem 5 (Eq. (40), Line 576).
- **Note**: Line 576 defines the diagonalizing vector of a length-$N_s$ ($N_s = 2^s$)
  Type-IV node as
  $\overline{\mathbf{g}} = [g_{0,0}^{(s-2)^{-1}}\mathbf{1}_{N_s/4 \times 1}^T, \dots,
  g_{0,N_s/4-1}^{(s-2)^{-1}}\mathbf{1}_{N_s/4 \times 1}^T]^T$. Since $\mathbf{g}_0^{(s-2)^{-1}}$ has
  $2^{s-2} = N_s/4$ entries, repeating each entry $N_s/4$ times produces a vector of length
  $(N_s/4)^2 = 2^{2s-4}$, which matches the codeword length $N_s = 2^s$ only when $s = 4$. As shown
  by the proof on Lines 586–589 (which partitions $\mathbf{c}^{(\nu,s)}$ into $4$ stride-$4$
  subvectors of length $N_s/4$ and scales the $i$-th block of $4$ consecutive symbols by
  $g_{0,i}^{(s-2)^{-1}}$), each entry of $\mathbf{g}_0^{(s-2)^{-1}}$ is intended to be repeated $4$
  times ($\mathbf{1}_{4 \times 1}^T$), giving length $(N_s/4) \cdot 4 = N_s$ for all $s \ge 2$.
- **Lean counterexample**: `Papers.arxiv_2401_07433.errata_typeIV_block_length_mismatch`
  (`SimplifiedStructure.lean`) proves that at $s = 3$ ($N_s = 8$), $2^{3-2} \cdot (2^3 / 4) = 4
  \neq 8$, and that for $s \ge 2$, $2^{s-2} \cdot (2^s / 4) = 2^s \iff s = 4$.
- **Formalized statement**: `Papers.arxiv_2401_07433.typeIVWeights` and Theorem 5 in
  `ParityCheckSpecialNodes.lean` assign entry $\lfloor m / 4 \rfloor$ of
  $\mathbf{g}_0^{(s-2)^{-1}}$ to coordinate $m \in \{0, \dots, 2^s - 1\}$ for every $s \ge 2$.

---

### 4. Minimum Tree Level $s \ge 3$ for Type-V Nodes (`NBPC_fastSCDec.tex`, Lines 594–602)

- **Source location**: Section IV.I, Type-V Node definition and Theorem 6 (Eq. (42),
  Lines 594–602).
- **Note**: Line 594 writes *"A node $(\nu, s)$, $s \ge 2$, is identified as a Type-V node if
  $\mathcal{A}_{(\nu,s)} = \{N_s - 5, N_s - 3, N_s - 2, N_s - 1\}$"*. At $s = 2$ ($N_s = 4$),
  $N_s - 5 = -1 \notin \{0, 1, 2, 3\}$, and Theorem 6 explicitly references $\mathbf{G}_2^{\otimes s-3}$,
  $N_s / 8 - 1$, and a length-$8$ source codeword $\mathbf{c}^{(r)} = [c_0^{(r)}, \dots, c_7^{(r)}]^T$,
  all of which require $s \ge 3$ ($N_s \ge 8$).
- **Lean counterexample**: `Papers.arxiv_2401_07433.errata_typeV_level2_underflow`
  (`SimplifiedStructure.lean`) proves $(2 : \mathbb{Z})^2 - 5 = -1 < 0$ and
  $0 \le (2 : \mathbb{Z})^s - 5 \iff 3 \le s$.
- **Formalized statement**: `Papers.arxiv_2401_07433.IsTypeVNode` and Theorem 6 in
  `CompositeSpecialNodes.lean` state the sharp level condition $3 \le s$.

---

### 5. Weight-Vector Block Length in GM-PC Node Theorem (`NBPC_fastSCDec.tex`, Lines 660–674)

- **Source location**: Section IV.K, Theorem 8 (Eq. (50), Line 661).
- **Note**: Line 661 defines
  $\overline{\overline{\mathbf{g}}} = [g_{0,0}^{(s-s')^{-1}}\mathbf{1}_{2^{s-s'} \times 1}^T, \dots,
  g_{0,2^{s-s'}-1}^{(s-s')^{-1}}\mathbf{1}_{2^{s-s'} \times 1}^T]^T$. Repeating each of the
  $2^{s-s'}$ entries of $\mathbf{g}_0^{(s-s')^{-1}}$ along $\mathbf{1}_{2^{s-s'} \times 1}^T$ gives
  total length $2^{2(s-s')}$, which equals $N_s = 2^s$ only when $2s' = s$. In Eq. (50)
  and its proof on Lines 669–672, coordinate $i N_{s'} + j$ ($0 \le i < 2^{s-s'}$,
  $0 \le j < N_{s'} = 2^{s'}$) is scaled by $g_{0,i}^{(s-s')^{-1}}$, so each entry of
  $\mathbf{g}_0^{(s-s')^{-1}}$ is repeated $N_{s'} = 2^{s'}$ times ($\mathbf{1}_{2^{s'} \times 1}^T$),
  yielding total length $2^{s-s'} \cdot 2^{s'} = 2^s$ for all $s' < s$.
- **Lean counterexample**: `Papers.arxiv_2401_07433.errata_gmpc_block_length_mismatch`
  (`SimplifiedStructure.lean`) proves that at $(s, s') = (3, 1)$, $2^{3-1} \cdot 2^{3-1} = 16 \neq
  8 = 2^3$, and that for $s' \le s$, $2^{s-s'} \cdot 2^{s-s'} = 2^s \iff 2s' = s$.
- **Formalized statement**: `Papers.arxiv_2401_07433.gmpcWeights` and Theorem 8 in
  `ParityCheckSpecialNodes.lean` assign entry $\lfloor m / 2^{s'} \rfloor$ of
  $\mathbf{g}_0^{(s-s')^{-1}}$ to coordinate $m \in \{0, \dots, 2^s - 1\}$ for all $s' \le s$.

## Source & Attribution

- **Title**: *Fast Successive-Cancellation Decoding of 2 x 2 Kernel Non-Binary Polar Codes: Identification, Decoding and Simplification*
- **Author(s)**: Ali Farsiabi, Hamid Ebrahimzad, Masoud Ardakani, Chuandong Li
- **Copyright**: Copyright © 2024 Ali Farsiabi, Hamid Ebrahimzad, Masoud Ardakani, Chuandong Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07433 (`arXiv:2401.07433v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, remarks,
examples, decoding algorithms, variable-kernel constructions, and latency formulas in Sections I–VI
of `arXiv:2401.07433v1`, together with the concrete $\mathbb{GF}(4)$ and $\mathbb{GF}(16)$
(`GaloisField 2 2` and `GaloisField 2 4`) algebraic setups and Figure 2 / Section VII code
parameters, inside `namespace Papers.arxiv_2401_07433` under standard Lean axioms (zero
megatheorems or conditional hypotheses). Monte-Carlo frame-error-rate and bit-error-rate simulation
plots in Section VII are numerical experiments rather than mathematical theorems.

Canonical upstream carriers reused include `TauCeti.LinearCode`, `TauCeti.repetitionCode`,
`TauCeti.singleParityCheckCode`, `Matrix.kroneckerPower`, `TauCeti.finFourEquiv`,
`Mathlib`'s `GaloisField`, `InformationTheory.bigEndianDigitEquiv`, and `Nat.popcount`.

## Section-to-Module Mapping

| Paper Section (`NBPC_fastSCDec.tex`) | Module | Highlighted Lean Declarations |
|:--- |:--- |:--- |
| Section II.B (Eqs. 1–2): $2 \times 2$ non-binary Arıkan kernel & encoding | `Defs.lean`, `KroneckerLemmas.lean` | `arikanKernel`, `kronPowFin`, `polarGen`, `kronPowFin_eq_kroneckerPower`, `IsPolarInput`, `polarEncode` |
| Section III (Eqs. 3–16, Def. 1, Examples 1–2): LLR-domain SC decoding (LNBSC), SPA/EMS updates, LLR permutations | `Defs.lean`, `KroneckerLemmas.lean`, `BasicSpecialNodes.lean` | `channelSymbolLLR`, `bitToSymbolLLR_eq_log_prod_ratio`, `confSet`, `permMul`, `permAdd`, `cnUpdateSPA`, `cnUpdateEMS`, `vnUpdate`, `upwardCombine`, `lnbscDecode`, `gf4_example_permMul`, `gf4_example_permAdd` |
| Section IV Preamble (Def. 2–3, Lemmas 1–4, Examples 2–3): active/frozen sets, facilitator matrix, normalized generator matrix | `Defs.lean`, `KroneckerLemmas.lean`, `SimplifiedStructure.lean` | `activeNodeSet`, `frozenNodeSet`, `facilitatorGen`, `normPolarGen`, `normPolarGen_eq_facilitatorGen_col0` (Lemma 1), `diagonal_polarInvFirstCol_mulVec_polarLastRow` (Lemma 2), `even_card_filter_polarGen_ne_zero` & `even_card_filter_normPolarGen_ne_zero` (Lemma 3), `normNodeCodeword_eq_diagonal_mulVec` & `nodeCodeword_eq_smul_diagonal_normNodeCodeword` (Lemma 4), `example2_normPolarGen_two`, `example3_fig2_node_sets` |
| Sections IV.A–E (Lemma 5, Theorems 1–2, Algorithm 1, Example 4): Rate-0, Rate-1, M-REP, M-SPC, and Type-I special nodes | `Defs.lean`, `BasicSpecialNodes.lean` | `IsRate0Node`, `lnbscDecode_left_rate0_eq_vnUpdate`, `IsRate1Node`, `rate1_hardDecisionCols_optimal`, `IsMRepNode`, `normNodeCodeword_eq_const_of_isMRepNode` (Lemma 5), `mRepDecode_optimal`, `IsMSPCNode`, `normNodeCodeword_mem_singleParityCheckCode` (Theorem 1), `improvedNBSPCDecode_mem_singleParityCheckCode` (Algorithm 1), `mSpcDecode`, `example4_improvedNBSPC`, `IsTypeINode`, `typeI_evenSlice_eq` & `typeI_oddSlice_eq` (Theorem 2), `typeIDecode_optimal` |
| Sections IV.F–K (Theorems 3–8, Remarks 4 & 6): Type-II, Type-III, Type-IV, Type-V, GM-REP, and GM-PC special nodes | `CompositeSpecialNodes.lean`, `ParityCheckSpecialNodes.lean` | `IsTypeIINode`, `typeII_nodeCodeword_eq` (Theorem 3), `typeIIDecode`, `IsTypeIIINode`, `typeIII_even_mem_spc` & `typeIII_odd_mem_spc` (Theorem 4), `typeIIIDecode`, `IsTypeIVNode`, `typeIVWeights`, `typeIV_weighted_sum_eq` (Theorem 5), `typeIVDecode`, `IsTypeVNode`, `typeV_nodeCodeword_eq` (Theorem 6), `typeVDecode`, `IsGMRepNode`, `gmRep_nodeCodeword_eq` (Theorem 7), `gmRepDecode`, `IsGMPCNode`, `gmpcWeights`, `gmPc_weighted_sum_eq` (Theorem 8), `gmPcDecode` |
| Section V (Eqs. 52–55, Fig. 4): Generalized variable-kernel NBPCs (G-NBPCs) and simplified structure below $s_0$ | `SimplifiedStructure.lean` | `NodeKernel`, `genNBPCMatrix`, `genNBPCEncode`, `genNBPCMatrix_const_eq_polarGen`, `IsSimplifiedNBPC`, `genNBPCMatrix_eq_binaryArikan_below_threshold`, `perm_elimination_below_threshold`, `fig4SimplifiedKernel_properties` |
| Sections VI–VII (Fig. 2, $\mathbb{GF}(4)$ & $\mathbb{GF}(16)$): Latency model, $4N - 4$ baseline, subtree pruning savings, and concrete field instantiations | `Defs.lean`, `SimplifiedStructure.lean` | `standardLNBSCLatency`, `specialNodeLatency`, `FastDecTree`, `fastTreeLatency_fullLNBSCFastTree`, `fastTreeLatency_plug_sub`, `specialNodeLatency_lt_standard`, `fig2_latency_comparison`, `gf4_intended_domain_witness`, `gf16_sectionVII_witness` |

See `## Formalization Notes` for five minor notation and index-bound discrepancies documented with
compiling Lean counterexamples and amended statements.
