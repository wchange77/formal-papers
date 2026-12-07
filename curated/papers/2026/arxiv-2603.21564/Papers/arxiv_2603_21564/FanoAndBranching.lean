module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashar Talebirad, Ali Parsaee, Csongor Y.
   Szepesvari, Amirhossein Nadiri, Osmar Zaiane, "Toward a Theory of Hierarchical Memory for
   Language Agents", arXiv:2603.21564 (v1), https://arxiv.org/abs/2603.21564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Fano Routing Bound, Branching Factor Optimization, and Depth Bound

Formalizes the information-theoretic routing capacity and tree geometry bounds:

1. **Fano routing error lower bound**: For a group index $Z \in \{1, \ldots, n_k\}$ ($n_k \ge 2$)
   and observable routing evidence $O$, any estimator $\hat{Z} = g(O)$ with error probability
   $p_e = P[\hat{Z} \neq Z]$ satisfies the general bound
   $p_e \ge (H_{P,2}(Z) - I_{P,2}(Z; O) - 1) / \log_2 n_k$, which specializes under a uniform
   prior on $Z$ to $p_e \ge 1 - (I_{P,2}(Z; O) + 1) / \log_2 n_k$.
2. **Branching factor capacity corollary**: If $I_{P,2}(Z; O) \le B$ bits and $p_e \le \varepsilon
   < 1$ under a uniform prior on $Z$, then $n_k \le 2^{(B + 1)/(1 - \varepsilon)}$.
3. **Multi-level routing union bound**: Across $L$ routing levels with per-level error
   probabilities bounded by $\varepsilon_\ell$, the total error probability is at most
   $\sum_{\ell < L} \varepsilon_\ell$.
4. **Optimal branching factor**: For $b > 1$, the traversal cost ratio $b / \ln b \ge e$ with
   equality iff $b = e$, and $b \mapsto b / \ln b$ is strictly decreasing on $(1, e]$ so any Fano
   capacity cap $b_{\max} \le e$ binds at $b^* = b_{\max}$.
5. **Hierarchy depth bound**: With $N$ total tokens, context budget $C$, and per-level
   compression factor $r > 1$, the top layer satisfies $N / r^L \le C$ iff
   $L \ge \lceil \log_r(N / C) \rceil$.

## Main declarations

- `log2`, `shannonEntropyRVBits`, `mutualInfoRVBits`: base-2 logarithmic and information measures.
- `fano_general_lower_bound`: Fano lower bound for arbitrary group priors.
- `fano_routing_lower_bound`: uniform-prior Fano routing error lower bound.
- `fano_nonuniform_counterexample`: counterexample showing uniformity of $Z$ is necessary for the
  $1 - (I_2(Z; O) + 1)/\log_2 n_k$ specialization.
- `xmemory_branching_cap`: branching factor capacity bound $n_k \le 2^{(B+1)/(1-\varepsilon)}$.
- `multi_level_routing_union_bound`: union bound $\sum_\ell \varepsilon_\ell$ across levels.
- `branchingCostRatio`, `treeTraversalCost`, `treeTraversalCost_pow`,
  `optimal_branching_ge_exp_one`, `optimal_branching_eq_iff`, `treeTraversalCost_min_at_exp_one`,
  `optimal_branching_strictAntiOn`, `optimal_branching_strictMonoOn`,
  `optimal_branching_constrained_min`, and `fano_constrained_optimal_branching`: optimality of
  branching factor $e$ and active Fano cap $\min(e, b_{\max})$.
- `depth_bound_iff` and `nat_depth_bound_iff`: minimum depth $L \ge \lceil \log_r(N/C) \rceil$
  to fit within budget $C$.

## Source correspondence

- `workshop_paper.tex` Appendix B (Fano Bound and Branching Factor, lines 176–193)

## Formalization Notes

- `workshop_paper.tex` lines 181–186 state $p_e \ge 1 - (I(Z; O) + 1)/\log_2 n_k$ and
  $n_k \le 2^{(B + 1)/(1 - \varepsilon)}$ without explicitly assuming $Z$ is uniformly distributed
  on $\{1, \ldots, n_k\}$ (nor $n_k \ge 2$ in the Fano theorem, or $\varepsilon < 1$ in the
  branching cap corollary). `fano_nonuniform_counterexample` and
  `xmemory_branching_cap_nonuniform_counterexample` exhibit deterministic $Z$ on `Fin 4` violating
  both unguarded inequalities, while `fano_general_lower_bound`, `fano_routing_lower_bound`, and
  `xmemory_branching_cap` provide the general and repaired uniform-prior forms.
- `workshop_paper.tex` line 192 omits the implicit positivity/compression domain assumptions
  $N > 0$, $C > 0$, and $r > 1$ in the depth bound `depth_bound_iff` / `nat_depth_bound_iff`.
-/

public section

namespace Papers.arxiv_2603_21564

open MeasureTheory InformationTheory
open scoped ENNReal

section BaseTwoInformation

/-- Base-2 logarithm $\log_2 x = \ln x / \ln 2$. -/
@[expose] noncomputable def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

/-- Definitional unfolding of `log2`. -/
lemma log2_def (x : ℝ) : log2 x = Real.log x / Real.log 2 := rfl

/-- Base-2 Shannon entropy $H_{P,2}(Z) = H_{P,\mathbb{R}}(Z) / \ln 2$ in bits. -/
@[expose] noncomputable def shannonEntropyRVBits {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (Z : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal Z P / Real.log 2

/-- Definitional unfolding of `shannonEntropyRVBits`. -/
lemma shannonEntropyRVBits_def {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (Z : Ω → X) (P : Measure Ω) :
    shannonEntropyRVBits Z P = shannonEntropyRVReal Z P / Real.log 2 := rfl

/-- Base-2 mutual information $I_{P,2}(Z; O) = (I_P(Z; O))_{\mathbb{R}} / \ln 2$ in bits. -/
@[expose] noncomputable def mutualInfoRVBits {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (Z : Ω → X) (O : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Z O P).toReal / Real.log 2

/-- Definitional unfolding of `mutualInfoRVBits`. -/
lemma mutualInfoRVBits_def {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (Z : Ω → X) (O : Ω → Y) (P : Measure Ω) :
    mutualInfoRVBits Z O P = (mutualInfoRV Z O P).toReal / Real.log 2 := rfl

/-- Positivity of $\ln 2$. -/
private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

end BaseTwoInformation

section FanoBounds

variable {Ω ι 𝒪 : Type*} [MeasurableSpace Ω]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Finite 𝒪] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]

/-- **General Fano routing lower bound**: for any group index $Z : \Omega \to \iota$ with
$2 \le |\iota|$, observable evidence $O : \Omega \to \mathcal{O}$, and estimator
$g : \mathcal{O} \to \iota$,
$p_e \ge (H_{P,2}(Z) - I_{P,2}(Z; O) - 1) / \log_2 |\iota|$. -/
theorem fano_general_lower_bound (hcard : 2 ≤ Fintype.card ι) {Z : Ω → ι} {O : Ω → 𝒪}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hO : AEMeasurable O P)
    {g : 𝒪 → ι} (hg : Measurable g) :
    (shannonEntropyRVBits Z P - mutualInfoRVBits Z O P - 1) / log2 (Fintype.card ι) ≤
      P.real {ω | g (O ω) ≠ Z ω} := by
  let _ : Fintype 𝒪 := Fintype.ofFinite 𝒪
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hc2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hlogN_pos : 0 < Real.log (Fintype.card ι) := Real.log_pos (by linarith)
  have hlog2N_pos : 0 < log2 (Fintype.card ι) := div_pos hlogN_pos hlog2
  have hfano := condEntropyRVReal_sub_log_two_le_mul_error hcard hZ hO hg
  have hlog_sub_le : Real.log ((Fintype.card ι : ℝ) - 1) ≤ Real.log (Fintype.card ι) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmul_le :
      P.real {ω | g (O ω) ≠ Z ω} * Real.log ((Fintype.card ι : ℝ) - 1) ≤
        P.real {ω | g (O ω) ≠ Z ω} * Real.log (Fintype.card ι) :=
    mul_le_mul_of_nonneg_left hlog_sub_le measureReal_nonneg
  have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hO
  have hnats :
      shannonEntropyRVReal Z P - (mutualInfoRV Z O P).toReal - Real.log 2 ≤
        P.real {ω | g (O ω) ≠ Z ω} * Real.log (Fintype.card ι) := by
    linarith
  rw [div_le_iff₀ hlog2N_pos, shannonEntropyRVBits_def, mutualInfoRVBits_def, log2_def]
  have hdiv :
      (shannonEntropyRVReal Z P - (mutualInfoRV Z O P).toReal - Real.log 2) / Real.log 2 ≤
        (P.real {ω | g (O ω) ≠ Z ω} * Real.log (Fintype.card ι)) / Real.log 2 :=
    div_le_div_of_nonneg_right hnats hlog2.le
  calc
    shannonEntropyRVReal Z P / Real.log 2 - (mutualInfoRV Z O P).toReal / Real.log 2 - 1
      = (shannonEntropyRVReal Z P - (mutualInfoRV Z O P).toReal - Real.log 2) / Real.log 2 := by
          field_simp [hlog2.ne']
    _ ≤ (P.real {ω | g (O ω) ≠ Z ω} * Real.log (Fintype.card ι)) / Real.log 2 := hdiv
    _ = P.real {ω | g (O ω) ≠ Z ω} * (Real.log (Fintype.card ι) / Real.log 2) := by ring

/-- **Fano routing error lower bound (uniform prior)** (Appendix B): when the true group index
$Z$ is uniformly distributed on $\iota$ ($2 \le |\iota|$), any estimator $g(O)$ satisfies
$p_e \ge 1 - (I_{P,2}(Z; O) + 1) / \log_2 |\iota|$. -/
theorem fano_routing_lower_bound (hcard : 2 ≤ Fintype.card ι) {Z : Ω → ι} {O : Ω → 𝒪}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hO : AEMeasurable O P)
    (hunif : ∀ z : ι, (P.map Z) {z} = ((Fintype.card ι : ℝ≥0∞))⁻¹)
    {g : 𝒪 → ι} (hg : Measurable g) :
    1 - (mutualInfoRVBits Z O P + 1) / log2 (Fintype.card ι) ≤
      P.real {ω | g (O ω) ≠ Z ω} := by
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hc2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hlog2N_ne : log2 (Fintype.card ι) ≠ 0 :=
    (div_pos (Real.log_pos (by linarith)) hlog2).ne'
  have hH : shannonEntropyRVBits Z P = log2 (Fintype.card ι) := by
    rw [shannonEntropyRVBits_def, shannonEntropyRVReal_def,
      (shannonEntropyReal_eq_log_card_iff (P.map Z)).2 hunif, log2_def]
  have hgen := fano_general_lower_bound hcard hZ hO hg
  rw [hH] at hgen
  have halg :
      (log2 (Fintype.card ι) - mutualInfoRVBits Z O P - 1) / log2 (Fintype.card ι) =
        1 - (mutualInfoRVBits Z O P + 1) / log2 (Fintype.card ι) := by
    field_simp [hlog2N_ne]
    ring
  rwa [halg] at hgen

/-- **Counterexample to Fano's bound without uniformity of $Z$**: on `Fin 4` ($n_k = 4$), if
$Z \equiv 0$ deterministically and $O \equiv ()$, the constant estimator $g \equiv 0$ achieves
$p_e = 0$, whereas $1 - (I_{P,2}(Z; O) + 1)/\log_2 4 = 1/2 > 0$. -/
theorem fano_nonuniform_counterexample :
    ∃ (Z : Unit → Fin 4) (O : Unit → Unit) (P : Measure Unit) (g : Unit → Fin 4),
      IsProbabilityMeasure P ∧ Measurable Z ∧ Measurable O ∧ Measurable g ∧
      P.real {ω | g (O ω) ≠ Z ω} <
        1 - (mutualInfoRVBits Z O P + 1) / log2 (Fintype.card (Fin 4)) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ (), Measure.dirac (), fun _ ↦ 0,
    inferInstance, measurable_const, measurable_const, measurable_const, ?_⟩
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have herr : (Measure.dirac ()).real {ω : Unit | (0 : Fin 4) ≠ 0} = 0 := by simp
  have hmi : mutualInfoRVBits (fun _ : Unit ↦ (0 : Fin 4)) (fun _ : Unit ↦ ())
      (Measure.dirac ()) = 0 := by
    have h0 : mutualInfoRV (fun _ : Unit ↦ (0 : Fin 4)) (fun _ : Unit ↦ ())
        (Measure.dirac ()) = 0 := by
      rw [mutualInfoRV_eq_zero_iff_indepFun aemeasurable_const aemeasurable_const,
        ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      by_cases ht : () ∈ t
      · have hpre : (fun _ : Unit ↦ ()) ⁻¹' t = Set.univ := by ext; simp [ht]
        simp [hpre]
      · have hpre : (fun _ : Unit ↦ ()) ⁻¹' t = ∅ := by ext; simp [ht]
        simp [hpre]
    simp [mutualInfoRVBits_def, h0]
  have hlog4 : log2 (Fintype.card (Fin 4) : ℝ) = 2 := by
    rw [log2_def, Fintype.card_fin]
    have h4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h4]
    field_simp [hlog2.ne']
  rw [herr, hmi, hlog4]
  norm_num

/-- **xMemory branching factor capacity corollary** (Appendix B): if $Z$ is uniform on $\iota$,
$I_{P,2}(Z; O) \le B$ bits, and $p_e \le \varepsilon < 1$, then
$|\iota| \le 2^{(B + 1)/(1 - \varepsilon)}$. -/
theorem xmemory_branching_cap {Z : Ω → ι} {O : Ω → 𝒪}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hO : AEMeasurable O P)
    (hunif : ∀ z : ι, (P.map Z) {z} = ((Fintype.card ι : ℝ≥0∞))⁻¹)
    {g : 𝒪 → ι} (hg : Measurable g) {B ε : ℝ}
    (hB : mutualInfoRVBits Z O P ≤ B)
    (herr : P.real {ω | g (O ω) ≠ Z ω} ≤ ε) (hε : ε < 1) :
    (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ ((B + 1) / (1 - ε)) := by
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have h1ε : 0 < 1 - ε := sub_pos.2 hε
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hc2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    have hc_pos : (0 : ℝ) < Fintype.card ι := by linarith
    have hlog2N_pos : 0 < log2 (Fintype.card ι) := div_pos (Real.log_pos (by linarith)) hlog2
    have hfano := (fano_routing_lower_bound hcard hZ hO hunif hg).trans herr
    have hB1 : 1 - ε ≤ (B + 1) / log2 (Fintype.card ι) := by
      have hnum : (mutualInfoRVBits Z O P + 1) / log2 (Fintype.card ι) ≤
          (B + 1) / log2 (Fintype.card ι) :=
        div_le_div_of_nonneg_right (by linarith) hlog2N_pos.le
      linarith
    have hlog2_le : log2 (Fintype.card ι) ≤ (B + 1) / (1 - ε) := by
      rw [le_div_iff₀ h1ε]
      rw [le_div_iff₀ hlog2N_pos] at hB1
      linarith
    have hlog_le : Real.log (Fintype.card ι) ≤ ((B + 1) / (1 - ε)) * Real.log 2 := by
      rw [log2_def, div_le_iff₀ hlog2] at hlog2_le
      exact hlog2_le
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact (Real.log_le_iff_le_exp hc_pos).1 hlog_le
  · have hc_le1 : Fintype.card ι ≤ 1 := by omega
    have hmi_nn : 0 ≤ mutualInfoRVBits Z O P :=
      div_nonneg ENNReal.toReal_nonneg hlog2.le
    have hB_nn : 0 ≤ B := hmi_nn.trans hB
    have hexp_pos : 0 ≤ (B + 1) / (1 - ε) := div_nonneg (by linarith) h1ε.le
    have hc_real : (Fintype.card ι : ℝ) ≤ 1 := by exact_mod_cast hc_le1
    exact hc_real.trans (Real.one_le_rpow (by norm_num) hexp_pos)

/-- **Counterexample to xMemory branching cap without uniformity of $Z$**: on `Fin 4`
($n_k = 4$), if $Z \equiv 0$ deterministically and $O \equiv ()$, then $g \equiv 0$ satisfies
$I_{P,2}(Z; O) \le 0$ and $p_e \le 0 < 1$, yet $n_k = 4 > 2 = 2^{(0 + 1)/(1 - 0)}$. -/
theorem xmemory_branching_cap_nonuniform_counterexample :
    ∃ (Z : Unit → Fin 4) (O : Unit → Unit) (P : Measure Unit) (g : Unit → Fin 4)
      (B ε : ℝ),
      IsProbabilityMeasure P ∧ Measurable Z ∧ Measurable O ∧ Measurable g ∧
      mutualInfoRVBits Z O P ≤ B ∧ P.real {ω | g (O ω) ≠ Z ω} ≤ ε ∧ ε < 1 ∧
      (2 : ℝ) ^ ((B + 1) / (1 - ε)) < (Fintype.card (Fin 4) : ℝ) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ (), Measure.dirac (), fun _ ↦ 0, 0, 0,
    inferInstance, measurable_const, measurable_const, measurable_const, ?_, ?_, by norm_num, ?_⟩
  · have h0 : mutualInfoRV (fun _ : Unit ↦ (0 : Fin 4)) (fun _ : Unit ↦ ())
        (Measure.dirac ()) = 0 := by
      rw [mutualInfoRV_eq_zero_iff_indepFun aemeasurable_const aemeasurable_const,
        ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      by_cases ht : () ∈ t
      · have hpre : (fun _ : Unit ↦ ()) ⁻¹' t = Set.univ := by ext; simp [ht]
        simp [hpre]
      · have hpre : (fun _ : Unit ↦ ()) ⁻¹' t = ∅ := by ext; simp [ht]
        simp [hpre]
    simp [mutualInfoRVBits_def, h0]
  · simp
  · norm_num

/-- **Multi-level routing union bound** (Appendix B): across $L$ levels with per-level routing
error events $E_\ell$ of probability at most $\varepsilon_\ell$, the probability of any routing
error is at most $\sum_{\ell < L} \varepsilon_\ell$. -/
theorem multi_level_routing_union_bound {L : ℕ} {P : Measure Ω}
    (E : Fin L → Set Ω) (ε : Fin L → ℝ) (hE : ∀ ℓ : Fin L, P.real (E ℓ) ≤ ε ℓ) :
    P.real (⋃ ℓ : Fin L, E ℓ) ≤ ∑ ℓ : Fin L, ε ℓ :=
  (measureReal_iUnion_fintype_le E).trans (Finset.sum_le_sum fun ℓ _ ↦ hE ℓ)

end FanoBounds

section OptimalBranchingAndDepth

/-- Traversal branching cost ratio $b / \ln b$ appearing in $L \cdot k \cdot b =
k (\ln n) (b / \ln b)$. -/
@[expose] noncomputable def branchingCostRatio (b : ℝ) : ℝ :=
  b / Real.log b

/-- Definitional unfolding of `branchingCostRatio`. -/
lemma branchingCostRatio_def (b : ℝ) : branchingCostRatio b = b / Real.log b := rfl

/-- Value of `branchingCostRatio` at Euler's number $e$. -/
@[simp]
theorem branchingCostRatio_exp_one : branchingCostRatio (Real.exp 1) = Real.exp 1 := by
  rw [branchingCostRatio_def, Real.log_exp, div_one]

/-- Balanced-tree top-down traversal cost $(\ln n / \ln b) \cdot k \cdot b$. -/
@[expose] noncomputable def treeTraversalCost (n k b : ℝ) : ℝ :=
  (Real.log n / Real.log b) * k * b

/-- Definitional unfolding of `treeTraversalCost`. -/
lemma treeTraversalCost_def (n k b : ℝ) :
    treeTraversalCost n k b = (Real.log n / Real.log b) * k * b := rfl

/-- Factorization of top-down tree traversal cost as $k (\ln n) (b / \ln b)$. -/
theorem treeTraversalCost_eq_mul_branchingCostRatio (n k b : ℝ) :
    treeTraversalCost n k b = k * Real.log n * branchingCostRatio b := by
  rw [treeTraversalCost_def, branchingCostRatio_def]
  ring

/-- When $n = b^L$ in a balanced tree of depth $L$ with branching factor $b > 1$,
`treeTraversalCost` equals $L \cdot k \cdot b$. -/
theorem treeTraversalCost_pow {b : ℝ} (hb : 1 < b) (k : ℝ) (L : ℕ) :
    treeTraversalCost (b ^ L) k b = (L : ℝ) * k * b := by
  have hlogb : (Real.log b) ≠ 0 := (Real.log_pos hb).ne'
  rw [treeTraversalCost_def, Real.log_pow, mul_div_cancel_right₀ _ hlogb]

/-- **Optimal branching lower bound** (Appendix B): for every $b > 1$,
$b / \ln b \ge e$. -/
theorem optimal_branching_ge_exp_one {b : ℝ} (hb : 1 < b) :
    Real.exp 1 ≤ branchingCostRatio b := by
  have hlog_pos : 0 < Real.log b := Real.log_pos hb
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsub := Real.log_le_sub_one_of_pos (div_pos (zero_lt_one.trans hb) hexp_pos)
  rw [Real.log_div (zero_lt_one.trans hb).ne' hexp_pos.ne', Real.log_exp] at hsub
  have hlog_le : Real.log b ≤ b / Real.exp 1 := by linarith
  rw [branchingCostRatio_def, le_div_iff₀ hlog_pos]
  have hmul := mul_le_mul_of_nonneg_left hlog_le hexp_pos.le
  have hcancel : Real.exp 1 * (b / Real.exp 1) = b := mul_div_cancel₀ b hexp_pos.ne'
  linarith

/-- **Unique optimum at $b = e$** (Appendix B): for $b > 1$, $b / \ln b = e$ if and only if
$b = e$. -/
theorem optimal_branching_eq_iff {b : ℝ} (hb : 1 < b) :
    branchingCostRatio b = Real.exp 1 ↔ b = Real.exp 1 := by
  have hlog_pos : 0 < Real.log b := Real.log_pos hb
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [branchingCostRatio_def, div_eq_iff hlog_pos.ne']
  constructor
  · intro heq
    by_contra hne
    have hdiv_ne : b / Real.exp 1 ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hexp_pos.ne').1 h1)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (zero_lt_one.trans hb) hexp_pos) hdiv_ne
    rw [Real.log_div (zero_lt_one.trans hb).ne' hexp_pos.ne', Real.log_exp] at hlt
    have hdiv : b / Real.exp 1 = Real.log b := by
      rw [div_eq_iff hexp_pos.ne', mul_comm]
      exact heq
    linarith
  · rintro rfl
    rw [Real.log_exp, mul_one]

/-- **Unconstrained traversal cost optimum at $b = e$** (Appendix B): for $n > 1$, beam width
$k > 0$, and $b > 1$, `treeTraversalCost n k b` is uniquely minimized at $b = e$. -/
theorem treeTraversalCost_min_at_exp_one {n k b : ℝ} (hn : 1 < n) (hk : 0 < k) (hb : 1 < b) :
    treeTraversalCost n k (Real.exp 1) ≤ treeTraversalCost n k b ∧
      (treeTraversalCost n k b = treeTraversalCost n k (Real.exp 1) ↔ b = Real.exp 1) := by
  have hcoeff_pos : 0 < k * Real.log n := mul_pos hk (Real.log_pos hn)
  rw [treeTraversalCost_eq_mul_branchingCostRatio, treeTraversalCost_eq_mul_branchingCostRatio,
    branchingCostRatio_exp_one]
  refine ⟨mul_le_mul_of_nonneg_left (optimal_branching_ge_exp_one hb) hcoeff_pos.le, ?_⟩
  rw [mul_right_inj' hcoeff_pos.ne']
  exact optimal_branching_eq_iff hb

/-- **Strict decrease on $(1, e]$** (Appendix B): $b \mapsto b / \ln b$ is strictly antitone on
$(1, e]$, so whenever the Fano branching cap $b_{\max} \le e$, the optimal constrained branching
factor binds at $b^* = b_{\max}$. -/
theorem optimal_branching_strictAntiOn :
    StrictAntiOn branchingCostRatio (Set.Ioc 1 (Real.exp 1)) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have hlog1 : 0 < Real.log b₁ := Real.log_pos hb₁.1
  have hlog2 : 0 < Real.log b₂ := Real.log_pos hb₂.1
  have hb1_pos : 0 < b₁ := zero_lt_one.trans hb₁.1
  have hb2_pos : 0 < b₂ := zero_lt_one.trans hb₂.1
  rw [branchingCostRatio_def, branchingCostRatio_def, div_lt_div_iff₀ hlog2 hlog1]
  set t : ℝ := b₂ / b₁
  have ht1 : 1 < t := (one_lt_div hb1_pos).2 hlt
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have hb2_eq : b₂ = b₁ * t := (mul_div_cancel₀ b₂ hb1_pos.ne').symm
  have hlog_b2 : Real.log b₂ = Real.log b₁ + Real.log t := by
    rw [hb2_eq, Real.log_mul hb1_pos.ne' ht_pos.ne']
  have hlog_inv : Real.log t⁻¹ < t⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.2 ht_pos) (inv_ne_one.2 ht1.ne')
  rw [Real.log_inv] at hlog_inv
  have hlogt_gt : (t - 1) / t < Real.log t := by
    have : 1 - t⁻¹ = (t - 1) / t := by
      field_simp [ht_pos.ne']
    linarith
  have hlog_b1_le : Real.log b₁ ≤ 1 - Real.log t := by
    have hle_e : Real.log b₂ ≤ 1 := by
      simpa [Real.log_exp] using Real.log_le_log hb2_pos hb₂.2
    linarith
  have hlog_b1_lt : Real.log b₁ < 1 / t := by
    have : 1 - (t - 1) / t = 1 / t := by
      field_simp [ht_pos.ne']
      ring
    linarith
  have hkey : (t - 1) * Real.log b₁ < Real.log t := by
    have hmul : (t - 1) * Real.log b₁ < (t - 1) * (1 / t) :=
      mul_lt_mul_of_pos_left hlog_b1_lt (sub_pos.2 ht1)
    have : (t - 1) * (1 / t) = (t - 1) / t := by ring
    linarith
  rw [hlog_b2, hb2_eq]
  nlinarith

/-- **Strict increase on $[e, \infty)$** (Appendix B): $b \mapsto b / \ln b$ is strictly monotone
on $[e, \infty)$. -/
theorem optimal_branching_strictMonoOn :
    StrictMonoOn branchingCostRatio (Set.Ici (Real.exp 1)) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have hexp_gt_one : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
  have hb1_gt_one : 1 < b₁ := hexp_gt_one.trans_le hb₁
  have hb2_gt_one : 1 < b₂ := hb1_gt_one.trans hlt
  have hb1_pos : 0 < b₁ := zero_lt_one.trans hb1_gt_one
  have hlog1 : 0 < Real.log b₁ := Real.log_pos hb1_gt_one
  have hlog2 : 0 < Real.log b₂ := Real.log_pos hb2_gt_one
  have hlog1_ge : 1 ≤ Real.log b₁ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hb₁
  rw [branchingCostRatio_def, branchingCostRatio_def, div_lt_div_iff₀ hlog1 hlog2]
  set t : ℝ := b₂ / b₁
  have ht1 : 1 < t := (one_lt_div hb1_pos).2 hlt
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have hb2_eq : b₂ = b₁ * t := (mul_div_cancel₀ b₂ hb1_pos.ne').symm
  have hlog_b2 : Real.log b₂ = Real.log b₁ + Real.log t := by
    rw [hb2_eq, Real.log_mul hb1_pos.ne' ht_pos.ne']
  have hlog_t : Real.log t < t - 1 := Real.log_lt_sub_one_of_pos ht_pos ht1.ne'
  have hkey : Real.log t < (t - 1) * Real.log b₁ :=
    hlog_t.trans_le (le_mul_of_one_le_right (sub_nonneg.2 ht1.le) hlog1_ge)
  rw [hlog_b2, hb2_eq]
  nlinarith

/-- **Constrained optimal branching** (Appendix B): under a Fano capacity cap $b \le b_{\max}$,
the optimal branching factor is $b^* = \min(e, b_{\max})$; when $b_{\max} \le e$ the Fano cap
binds strictly at $b^* = b_{\max}$. -/
theorem optimal_branching_constrained_min {b bMax : ℝ} (hb : 1 < b) (hble : b ≤ bMax) :
    branchingCostRatio (min (Real.exp 1) bMax) ≤ branchingCostRatio b ∧
      (branchingCostRatio b = branchingCostRatio (min (Real.exp 1) bMax) ↔
        b = min (Real.exp 1) bMax) := by
  by_cases hcap : bMax ≤ Real.exp 1
  · rw [min_eq_right hcap]
    rcases eq_or_lt_of_le hble with rfl | hlt
    · exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    · have hlt_cost := optimal_branching_strictAntiOn ⟨hb, hble.trans hcap⟩
        ⟨hb.trans hlt, hcap⟩ hlt
      exact ⟨hlt_cost.le, ⟨fun heq ↦ absurd heq hlt_cost.ne', fun h ↦ by rw [h]⟩⟩
  · push Not at hcap
    rw [min_eq_left hcap.le, branchingCostRatio_exp_one]
    exact ⟨optimal_branching_ge_exp_one hb, optimal_branching_eq_iff hb⟩

/-- **Fano-constrained optimal branching** (Appendix B): if a uniform-prior routing layer on
$\iota$ has evidence mutual information $I_{P,2}(Z; O) \le B$ bits and error
$p_e \le \varepsilon < 1$, then $b^* = \min(e, 2^{(B+1)/(1-\varepsilon)})$ minimizes
`branchingCostRatio` among all feasible branching factors $b \in (1, |\iota|]$. -/
theorem fano_constrained_optimal_branching {Ω ι 𝒪 : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Finite 𝒪] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    {Z : Ω → ι} {O : Ω → 𝒪}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hO : AEMeasurable O P)
    (hunif : ∀ z : ι, (P.map Z) {z} = ((Fintype.card ι : ℝ≥0∞))⁻¹)
    {g : 𝒪 → ι} (hg : Measurable g) {B ε b : ℝ}
    (hB : mutualInfoRVBits Z O P ≤ B)
    (herr : P.real {ω | g (O ω) ≠ Z ω} ≤ ε) (hε : ε < 1)
    (hb : 1 < b) (hble : b ≤ (Fintype.card ι : ℝ)) :
    branchingCostRatio (min (Real.exp 1) ((2 : ℝ) ^ ((B + 1) / (1 - ε)))) ≤
      branchingCostRatio b := by
  have hcap := xmemory_branching_cap hZ hO hunif hg hB herr hε
  exact (optimal_branching_constrained_min hb (hble.trans hcap)).1

/-- **Hierarchy depth bound** (Appendix B): given $N > 0$ total tokens, context budget $C > 0$,
and per-level compression factor $r > 1$, the top layer fits in budget ($N / r^L \le C$) if and
only if $L \ge \lceil \log_r(N / C) \rceil$. -/
theorem depth_bound_iff {N C r : ℝ} (hN : 0 < N) (hC : 0 < C) (hr : 1 < r) (L : ℕ) :
    N / r ^ L ≤ C ↔ Int.ceil (Real.log (N / C) / Real.log r) ≤ (L : ℤ) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hrL_pos : 0 < r ^ L := pow_pos hr_pos L
  have hNC_pos : 0 < N / C := div_pos hN hC
  rw [Int.ceil_le, div_le_iff₀ hlogr_pos, Real.log_le_iff_le_exp hNC_pos,
    mul_comm, ← Real.rpow_def_of_pos hr_pos, Real.rpow_intCast, zpow_natCast,
    div_le_iff₀ hC, div_le_iff₀ hrL_pos, mul_comm C (r ^ L)]

/-- **Natural-number hierarchy depth bound** (Appendix B): for $N > 0$, $C > 0$, $r > 1$,
$N / r^L \le C$ holds if and only if $L \ge \lceil \log_r(N / C) \rceil_+$, establishing
$L^* = \lceil \log_r(N / C) \rceil_+$ as the minimum budget-compliant hierarchy depth. -/
theorem nat_depth_bound_iff {N C r : ℝ} (hN : 0 < N) (hC : 0 < C) (hr : 1 < r) (L : ℕ) :
    N / r ^ L ≤ C ↔ Nat.ceil (Real.log (N / C) / Real.log r) ≤ L := by
  rw [depth_bound_iff hN hC hr L, Int.ceil_le, Nat.ceil_le, Int.cast_natCast]

end OptimalBranchingAndDepth

end Papers.arxiv_2603_21564
