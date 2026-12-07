# Runtime Verification for LTL in Stochastic Systems (`arXiv:2508.07963`)

Lean 4 formalization of *Runtime Verification for LTL in Stochastic Systems* by Javier Esparza and
Vincent Fischer (`arXiv:2508.07963`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

**Scope summary:** Every sound theoretical definition, lemma, proposition, theorem, and example in
the compiled paper is formalized and proved unconditionally (Theorem 1 via full Vardi–Wolper and
Safra determinization, Lemma 1, Theorem 3, Theorem 4, Proposition 1, Proposition 2 Part (1), and
Examples 1–4). Two source discrepancies were identified and verified in Lean:
1. **Theorem 2 (`thm:mlk`, `main.tex:643-645`)** is repaired to quantify over all finite-state
   Markov chains on the state space (matching the paper's proof), accompanied by compiling
   counterexamples to the literal `pmin`-bounded product-chain restriction.
2. **Proposition 2, Part (2) (`main.tex:962`)** is refuted as irreparably false under all standing
   hypotheses of the paper (no downstream result depends on it), alongside the true upper bound
   `size(scc) ≤ |S|`.

## Source & Attribution

- **Title**: *Runtime Verification for LTL in Stochastic Systems*
- **Author(s)**: Javier Esparza, Vincent Fischer
- **Copyright**: Copyright © 2025 Javier Esparza, Vincent Fischer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07963 (`arXiv:2508.07963`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Proposition 2, Part (2) (`main.tex:962`, `arXiv:2508.07963`)**: Disproved unconditionally under
  standard Lean axioms by `Papers.arxiv_2508_07963.prop_memSaving_size_refutation`,
  `Papers.arxiv_2508_07963.prop_memSaving_size_refutation_emptyInit`, and
  `Papers.arxiv_2508_07963.prop_memSaving_size_unbounded` (with true upper bound
  `Papers.arxiv_2508_07963.memSaving_size_le_card_states`: `(memSavingRun π).size ≤ M.states.card`).
  The paper claims that the size of `scc` in the memory-saving monitor is bounded at all times by
  the largest SCC size `M.maxSccSize` of the product chain `M`. Under all standing hypotheses of
  the paper (genuine LTL formula `F P`, recognizing 2-state DRA `eventuallyDRA`, finite-state
  product chain `M = (pathChain n).product eventuallyDRA interp` satisfying `HasMinProb pmin` for
  every `pmin ≤ 1`, and a probability-`1` product trace `π`), `M.maxSccSize = 1` while `size(scc)`
  reaches `2` on a 4-state chain (under both `r₀`-initialization and literal empty initialization)
  and reaches `K + 1 > K` for arbitrary `K : ℕ` on a `(2K + 2)`-state chain.
  Downstream results not formalized (depend on refuted Proposition 2, Part (2)): None.

## Formalization Notes

1. **Theorem 2 (`thm:mlk`, `main.tex:643-645`, `arXiv:2508.07963`) — quantifier domain of maximum
   likelihood:** In Section 2 (`main.tex:414-418`), the candidate class `ℳ` is introduced as
   product chains `A ⊗ M_base` whose base chain `M_base` has all positive transitions at least
   `pmin > 0`. Taken literally over `ℳ`, the characterization `M` maximizes `L(M | π)` iff
   `M|_{r₀} = M_π` does not hold in general for two independent reasons:
   - *Minimum transition probability (`pmin`) obstruction*: empirical transition frequencies of
     `M_π` can be strictly smaller than `pmin`, so `M_π ∉ ℳ` even when some chain in `ℳ` generates
     `π` with positive likelihood. Witnessed in
     `Papers.arxiv_2508_07963.mlk_counterexample_pmin` (`pmin = 2/5`, `P_π(0, 1) = 1/3 < 2/5`).
   - *Product-chain transition tying obstruction*: in a product chain `A ⊗ M_base`, transitions
     from `(q₁, s)` and `(q₂, s)` share the same underlying distribution `M_base.trans s ·`,
     whereas `M_π` computes empirical transition frequencies independently at `(q₁, s)` and
     `(q₂, s)`. Witnessed in `Papers.arxiv_2508_07963.mlk_counterexample_product` using the
     paper's own 2-state DRA for `F G P` (`P_π((◦, 0), (•, 0)) = 1/2 ≠ 2/3 = P_π((•, 0), (•, 0))`).
   - *Repair matching the paper's proof*: The Gibbs-inequality argument in `main.tex:646-707`
     optimizes over all finite-state Markov chains on the product state space `Q × S` without the
     `pmin` or product-tying constraints. We formalize this exact statement as
     `Papers.arxiv_2508_07963.thm_mlk` (along with the universal upper bound
     `Papers.arxiv_2508_07963.likelihood_product_le_inducedChain` for all product chains), which
     suffices for both Theorem 3 (`thm_vermax`) and Theorem 4 (`thm_lwb`, `thm_lwb_confidenceScore`).
     In particular, the second clause of Theorem 3 (`Papers.arxiv_2508_07963.thm_vermax_eq_of_max_likelihood`,
     establishing `condSatProb M_π φ π = condSatProb M φ π` for every maximum-likelihood chain `M`)
     also inherits this widened finite-Markov-chain MLE quantifier domain from repaired Theorem 2.

2. **Proposition 2 (`main.tex:941-975`, `arXiv:2508.07963`) — memory-saving monitor initialization
   and size bound:**
   - *Initialization for Part (1)*: In `main.tex:942`, the algorithm initializes `bd := 0`,
     `scc := []`, `vi := 0`, and on each sampled transition `(r, r')` increments `vi(r)` and
     inserts `{r'}` while discarding `S₁` when `size = bd`. Starting from `bd = 0, scc = []`, on a
     single-state self-loop `(r₀, r₀)` the first transition sees `vi₁(r₀) = 1 > 0` and attempts to
     merge `r₀` in the empty list `[]`, leaving `scc = []` permanently. Initializing with the
     initial state already observed (`memSavingInit r₀ = ⟨1, [{r₀}], 0⟩`, matching the standard
     trace convention `π = r₀ r₁ ⋯ rₙ`) restores the invariant `r ∈ last(scc)` and yields
     **Proposition 2, Part (1)** (`Papers.arxiv_2508_07963.prop_memSaving_limit`).
   - *Refutation of Part (2)*: Even along a simple directed path `0 → 1 → ⋯ → n → n` where every
     SCC has cardinality `1` (`maxSccSize = 1`), the third branch (`main.tex:949`) deletes one
     singleton block, appends one singleton block, and increments `bd := bd + 1`, so the next
     fresh state enters the second branch (`size < bd`) and increases `size(scc)` by `1`. Thus
     after `2K` distinct states `size(scc) = K + 1` despite `maxSccSize = 1`. This refutes
     Proposition 2 Part (2) under both initializations
     (`Papers.arxiv_2508_07963.prop_memSaving_size_refutation`,
     `Papers.arxiv_2508_07963.prop_memSaving_size_refutation_emptyInit`,
     `Papers.arxiv_2508_07963.prop_memSaving_size_unbounded`). The true universal upper bound is
     `size(scc) ≤ |S|` (`Papers.arxiv_2508_07963.memSaving_size_le_card_states`).

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2508_07963.LTL` | LTL syntax/semantics (`LTLFormula`), `DRA` extending `Cslib.Automata.DA` & `ωAcceptor`, empty/universal states |
| `Papers.arxiv_2508_07963.LTLToNBA` | Vardi–Wolper construction `vwNBA` and exponential state bound |
| `Papers.arxiv_2508_07963.SafraTree` | Safra trees, transition dynamics, validity invariants, and cardinality bound |
| `Papers.arxiv_2508_07963.SafraDeterminization` | Safra determinization correctness and **Theorem 1** (`thm_ltl_to_dra`) |
| `Papers.arxiv_2508_07963.DigraphTrace` | Digraph reachability, SCCs/BSCCs, SCC partial order `≼`, `FinTrace`, trace graphs `G_π`, **Lemma 1** |
| `Papers.arxiv_2508_07963.MarkovChain` | `FinMarkovChain`, likelihood, `pathMeasure`/`pathMeasureFrom` via `TauCeti`, cone Markov property, a.s. BSCC absorption |
| `Papers.arxiv_2508_07963.ProductChain` | Product chain `A ⊗ M`, product traces, good/bad BSCCs, DRA acceptance probability |
| `Papers.arxiv_2508_07963.MaxLikelihood` | `inducedChain`, `restrictReachable`, Gibbs inequality, repaired **Theorem 2** (`thm_mlk`), counterexamples |
| `Papers.arxiv_2508_07963.Verdict` | `condSatProb`, **Theorem 3** (`thm_vermax`), `Verdict`/`verdict`, finiteness of `inconclusive` verdicts |
| `Papers.arxiv_2508_07963.Confidence` | `chainsProbOne`/`chainsProbLtOne`, `confidenceScore`, `minBSCCLeaves`, `confidenceLowerBound`, **Theorem 4**, **Proposition 1** |
| `Papers.arxiv_2508_07963.MemorySaving` | `sccSeq`, `sccSeqBound`, `MemSavingState`/`memSavingRun`, **Proposition 2 Part (1)**, **Part (2) refutations**, true size bound |
| `Papers.arxiv_2508_07963.Examples` | Running example (Examples 1–4) and joint non-vacuity witness (`nonvacuity_running_example`) |

## Upstream Dependencies Reused

- `Cslib.Automata.DA`, `Cslib.Automata.ωAcceptor`, `Cslib.Automata.NA`, `Cslib.Automata.Buchi`,
  `Cslib.Foundations.Data.OmegaSequence` (`Cslib`) for deterministic/nondeterministic ω-automata
  and infinite word semantics.
- `TauCeti.Probability.Process.MarkovChain` (`TauCeti`) for canonical Markov chain path measures
  and prefix cylinder laws (imported privately inside `MarkovChain.lean`).
- `Mathlib.Combinatorics.Digraph.Basic` (`Mathlib`) for directed graphs `Digraph`.

## Paper-to-Lean Mapping

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 2, Theorem 1 (`main.tex:397-399`) | `Papers.arxiv_2508_07963.thm_ltl_to_dra`, `ltlToDRA`, `card_ltlState_le`, `ltlToDRA_wordLanguage_eq` | Finite proposition type `[DecidableEq AP]`, formula `φ : LTLFormula AP`, interpretation `interp : AP → Set S`; matches source with explicit `2^(2^(10*n))` constant | Effective DRA `ltlToDRA φ` with `≤ 2^(2^(10*φ.length))` states and `traceLanguage interp = φ.language interp` | `LTLFormula`, `DRA` extending `Cslib.Automata.DA` & `ωAcceptor`, `vwNBA`, `safraDRA` | Unconditional proof via Vardi–Wolper + Safra determinization under standard Lean axioms; non-vacuously instantiated on `exFormula` in `nonvacuity_running_example` | `FAITHFUL` |
| Section 2, Example 1 (`main.tex:420-524`) | `ExState`, `exFormula`, `exInterp`, `exDRA`, `exDRA_traceLanguage_eq`, `exBaseChain`, `exProductChain` | 7-state chain on `{a,..,g}`, `P = {b,d,e,f}`, `φ = F G P`, 2-state DRA, product chain | Proves `exDRA.traceLanguage interp = exFormula.language interp` and realizes the Figure 1 product chain | `FinMarkovChain.product`, `DRA`, `LTLFormula` | Genuine 7-state chain with `HasMinProb (1/2)`; non-empty/non-universal DRA states verified | `FAITHFUL` |
| Section 3, Definitions 1–4 (`main.tex:534-641`) | `FinMarkovChain.likelihood`, `FinTrace.IsClosed`, `inducedChain`, `FinMarkovChain.restrictReachable` | Finite Markov chain `M`, finite trace `π`, `hclosed : π.IsClosed`, `hinit : M.init r₀ = 1` | Exact likelihood product, closed/open trace predicate, empirical transition chain `M_π`, reachable restriction `M|_{r₀}` | `FinMarkovChain`, `FinTrace`, `DigraphReaches` | Denominators guarded by `hclosed` (`leaveCount > 0`); `pathMeasure_cone_eq_likelihood` proved from `TauCeti` | `FAITHFUL` |
| Section 3.1, Theorem 2 (`main.tex:643-645`) | `Papers.arxiv_2508_07963.thm_mlk`, `likelihood_le_inducedChain`, `likelihood_product_le_inducedChain`, `mlk_counterexample_pmin`, `mlk_counterexample_product` | Closed finite trace `π`, finite-state Markov chain `M` over `S` (quantification widened from `ℳ` to all finite-state chains on `S` matching proof in `main.tex:646-707`) | `M` maximizes `likelihood π` iff `M.init π.first = 1` and `M.restrictReachable π.first _ = inducedChain π hclosed`; plus two counterexamples for literal `ℳ` | `FinMarkovChain`, `inducedChain`, `restrictReachable`, `HasMinProb`, `product` | Both `pmin` and product-tying obstructions proved unconditionally under standard Lean axioms; repaired characterization matches Gibbs-inequality proof | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 3.2, Definition 6 & Lemma 1 (`main.tex:721-738`) | `DigraphSccLE`, `FinTrace.lem_onebscc_total`, `FinTrace.lem_onebscc_unique`, `FinTrace.uniqueBSCC` | Any finite trace `π` (open or closed) over any state type `S` | `DigraphSccLE` is a total order on SCCs of `G_π` and `π.uniqueBSCC` (SCC of `π.last`) is the unique BSCC of `G_π` | `Digraph`, `DigraphReaches`, `DigraphIsSCC`, `DigraphIsBSCC`, `FinTrace.traceDigraph` | Universe-polymorphic on canonical `Mathlib` `Digraph`; zero extra hypotheses | `FAITHFUL` |
| Section 3.2, Definition 5 & Theorem 3 (`main.tex:714-716, 741-752`) | `Papers.arxiv_2508_07963.thm_vermax`, `thm_vermax_induced`, `thm_vermax_eq_of_max_likelihood` | `[Finite Q]`, recognizing DRA `A`, closed valid product trace `π` | `condSatProb M_π φ π ∈ {0, 1}` (`1` iff `π.uniqueBSCC` is good) and equals `condSatProb M φ π` for every maximum-likelihood chain `M` (over all finite-state Markov chains, inheriting Theorem 2's widened MLE domain) | `condSatProb`, `inducedChain`, `DRA.IsGoodSCC`, `pathMeasureFrom` | Uses `condProb_eq_pathMeasureFrom` and a.s. BSCC absorption on `TauCeti` path measures; non-vacuously instantiated on `exTrace2` | `FAITHFUL` |
| Section 3.2, Definition 7 & Examples 2–3 (`main.tex:561-564, 761-785`) | `Verdict`, `verdict`, `eventually_verdict_ne_inconclusive`, `exTrace1_verdict`, `exTrace2_verdict`, `exTrace3_verdict`, `exTraceOpen_verdict` | DRA `A`, formula `φ`, interpretation `interp`, finite trace `π`; for finiteness, infinite run `ρ` in finite set `F` | Three-valued monitor verdict `{tt, ff, inconclusive}`, eventually non-inconclusive along every bounded run; verifies `π₁ ↦ ff`, `π₂ ↦ tt`, `π₃ ↦ ff`, `ab ↦ inconclusive` | `DRA.IsUniversalState`, `DRA.IsEmptyState`, `FinTrace.IsClosed`, `condSatProb` | Guarded against universal/empty overlap (`not_isUniversalState_and_isEmptyState`); all 4 example verdicts verified | `FAITHFUL` |
| Section 4, Definitions 8–11 & Theorem 4 (`main.tex:803-879`) | `chainsProbOne`, `chainsProbLtOne`, `confidenceScore`, `minBSCCLeaves`, `confidenceLowerBound`, `thm_lwb`, `thm_lwb_real`, `thm_lwb_confidenceScore`, `thm_lwb_false`, `thm_lwb_of_compatible` | `[Fintype Q]`, recognizing DRA `A`, closed valid product trace `π` with `condSatProb M_π φ π = 1`, `0 < pmin`, `M ∈ chainsProbLtOne` | `γ(π) · L(M \| π) ≤ L(M_π \| π)` in `ℝ≥0∞` (and in `ℝ` for `pmin < 1`), `γ(π) ≤ Γ(π)`, plus symmetric `condSatProb = 0` case | `confidenceLowerBound`, `confidenceScore`, `minBSCCLeaves`, `FinMarkovChain.likelihood` | Handles `pmin = 1` cleanly in `ℝ≥0∞`; rescaling proof matches `eq:Pm'-def`; jointly inhabited on `exTrace2` with `exEscapeBaseChain` (`γ = 8`) in `nonvacuity_running_example` | `GENERALIZES` |
| Section 4, Example 4 & Proposition 1 (`main.tex:903-921`) | `exTrace1_minBSCCLeaves`, `exTrace2_minBSCCLeaves`, `exTrace3_minBSCCLeaves`, `prop_limit`, `tendsto_minBSCCLeaves_of_bscc_inf_visits` | Any `M : FinMarkovChain S`, `0 < pmin ≤ 1` | Verifies `m_{π₁} = 1`, `m_{π₂} = 3`, `m_{π₃} = 2`; proves `M.pathMeasure {ρ \| liminf γ(prefixOf ρ i) = ⊤} = 1` | `FinMarkovChain.pathMeasure`, `confidenceLowerBound`, `Filter.liminf` | Note `main.tex:913` writes `run^{≥ i}` where `main.tex:918-920` proves the prefix statement `ρ^{≤ i}`; formalized faithfully on `prefixOf ρ i` for all `pmin ∈ (0, 1]` | `FAITHFUL` |
| Section 5, Definition 12 & Proposition 2 Part (1) (`main.tex:932-961, 967-975`) | `sccSeq`, `sccSeqBound`, `MemSavingState`, `memSavingInit`, `memSavingStep`, `memSavingRun`, `memSavingConfidence`, `prop_memSaving_limit` | `[DecidableEq S]`, `M : FinMarkovChain S`, `0 < pmin ≤ 1` (with `r₀`-initialization `memSavingInit`) | `M.pathMeasure {ρ \| liminf γ'(prefixOf ρ i) = ⊤} = 1` | `MemSavingState`, `memSavingRun`, `memSavingConfidence`, `FinMarkovChain.pathMeasure` | Proves structural invariants (`MemSavingInv`), boundedness/stabilization of `bd`, and a.s. divergence of `minLastLeaves` | `FAITHFUL` |
| Section 5, Proposition 2 Part (2) (`main.tex:962`) | `prop_memSaving_size_refutation`, `prop_memSaving_size_refutation_emptyInit`, `prop_memSaving_size_unbounded`, `memSaving_size_le_card_states` | Genuine LTL formula `F P`, recognizing DRA `eventuallyDRA`, product chain `M = (pathChain n).product eventuallyDRA interp` with `HasMinProb pmin` for all `pmin ≤ 1`, probability-`1` product trace `π` | Disproves `size(scc) ≤ M.maxSccSize` under both initializations (`size = 2 > 1` on 4 states; `size = K + 1 > K` for arbitrary `K` while `maxSccSize = 1`); proves true bound `size(scc) ≤ M.states.card` | `eventuallyDRA`, `pathChain`, `FinMarkovChain.maxSccSize`, `memSavingRun`, `memSavingRunEmpty` | Standard Lean axioms only; all standing and local paper hypotheses satisfied unconditionally; zero dependent claims omitted | `SOURCE_REFUTED (disproved by Papers.arxiv_2508_07963.prop_memSaving_size_refutation; logged in README.md ## Formalization Notes)` |
