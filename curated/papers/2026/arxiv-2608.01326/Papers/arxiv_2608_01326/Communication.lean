module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayder Tirmazi, Sam Markelon, Allison
   Bishop, Michael Mitzenmacher, "Context Compaction Theory", arXiv:2608.01326,
   https://arxiv.org/abs/2608.01326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import Papers.arxiv_2608_01326.Defs
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Context Compaction and One-Way Communication (`arXiv:2608.01326`, Section 4.1–4.2)

This module formalizes the equivalence between context compaction and one-way communication
complexity from Tirmazi, Markelon, Bishop, and Mitzenmacher, *"Context Compaction Theory"*
(`arXiv:2608.01326`, Section 4):

- **Definition 4 (`def:induced-comm`)**: `OneWayProblem`, `ContextGenerationGame.inducedProblem`
  (`Π_𝒢`), `OneWayProtocol`, `PublicCoinOneWayProtocol`, `OneWayProblem.distributionalComplexity`
  (`R^→_{μ,ε}(Π)`), and `OneWayProblem.complexity` (`R^→_ε(Π)`).
- **Theorem 1 (`thm:gen-equiv`)**: `genAlgorithmEquivOneWayProtocol`,
  `randGenAlgorithmEquivPublicCoin`, `gen_equiv_oneWay_stochastic` (Property 1),
  `gen_equiv_oneWay_oblivious` (Property 2), and the combined bit-budget equivalence
  `gen_equiv_oneWay`, together with `OneWayProblem.distributionalComplexity_eq_det` and the
  alphabet-to-bit budget scaling theorem (`minGenBudgetOblivious_bool_le_mul`).
- **Corollary 2 (`cor:select-restricted`)**: `SubsetEncodingProtocol`,
  `PublicCoinSubsetEncodingProtocol`, `select_equiv_subsetEncoding_stochastic`,
  `select_equiv_subsetEncoding_oblivious`, the gap transfer identities
  `select_gen_gap_stochastic` and `select_gen_gap_oblivious`, and the fixed-size indexed
  universe counterpart (`IndexedSelectAlgorithm` ↔ `IndexedSubsetEncodingProtocol` for
  `S ⊆ [N]` and `{x_i : i ∈ S}`).
- **Upstream `CslibFrontier` bridge**: `OneWayProtocol.toCslibProtocol` and
  `cslib_protocol_ecomplexityFun_le_minGenBudgetOblivious`, linking zero-error Boolean context
  generation to `Cslib.Communication.Protocol.ecomplexityFun`.
-/

public section

namespace Papers.arxiv_2608_01326

open scoped BigOperators ENNReal

universe u v w r

/-! ### Induced one-way communication problem (Definition 4, `def:induced-comm`) -/

/-- A one-way communication problem with `[0, 1]`-valued score `val x q a` (and error
`1 - val x q a`) when Alice holds `x : X`, Bob holds `q : Q`, and Bob outputs `a : Out`
(Definition 4, `def:induced-comm`). -/
@[ext]
structure OneWayProblem (X : Type u) (Q : Type v) (Out : Type w) where
  /-- Value function `v_q(a) ∈ [0, 1]` on Alice's input `x`, Bob's query `q`, and output `a`. -/
  val : X → Q → Out → ℝ
  /-- Nonnegativity of `val`. -/
  val_nonneg : ∀ x q a, 0 ≤ val x q a
  /-- Upper bound `val ≤ 1`. -/
  val_le_one : ∀ x q a, val x q a ≤ 1

/-- The one-way communication problem `Π_𝒢` induced by a Context Generation Game `𝒢`
(Definition 4, `def:induced-comm`). -/
def ContextGenerationGame.inducedProblem {Ctx : Type u} {Query : Type v} {Out : Type w}
    (G : ContextGenerationGame Ctx Query Out) : OneWayProblem Ctx Query Out where
  val := G.val
  val_nonneg := G.val_nonneg
  val_le_one := G.val_le_one

@[simp] theorem ContextGenerationGame.inducedProblem_val {Ctx : Type u} {Query : Type v}
    {Out : Type w} (G : ContextGenerationGame Ctx Query Out) (X : Ctx) (q : Query) (a : Out) :
    G.inducedProblem.val X q a = G.val X q a := by rfl

/-- A deterministic one-way communication protocol of message length at most `B` over alphabet
`α`: Alice sends `alice x ∈ α^{\le B}` and Bob outputs `bob m q ∈ Out` (Definition 4). -/
@[ext]
structure OneWayProtocol (X : Type u) (Q : Type v) (Out : Type w) (α : Type r) (B : ℕ) where
  /-- Alice's message function `X → α^{\le B}`. -/
  alice : X → BoundedWord α B
  /-- Bob's output function `α^{\le B} → Q → Out`. -/
  bob : BoundedWord α B → Q → Out

namespace OneWayProtocol

variable {X : Type u} {Q : Type v} {Out : Type w} {α : Type r} {B : ℕ}

/-- Output `bob (alice x) q` of a deterministic one-way communication protocol on `(x, q)`. -/
def run (p : OneWayProtocol X Q Out α B) (x : X) (q : Q) : Out :=
  p.bob (p.alice x) q

theorem run_eq (p : OneWayProtocol X Q Out α B) (x : X) (q : Q) :
    p.run x q = p.bob (p.alice x) q := by rfl

@[simp] theorem run_mk (alice : X → BoundedWord α B) (bob : BoundedWord α B → Q → Out)
    (x : X) (q : Q) : (OneWayProtocol.mk alice bob).run x q = bob (alice x) q := by rfl

/-- Embed a deterministic one-way protocol of message length `B₁` into `B₂ ≥ B₁`. -/
def weaken {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) (p : OneWayProtocol X Q Out α B₁) :
    OneWayProtocol X Q Out α B₂ where
  alice x := (p.alice x).weaken h
  bob m q :=
    if hm : m.toList.length ≤ B₁ then p.bob ⟨m.toList, hm⟩ q
    else p.bob BoundedWord.nil q

@[simp] theorem run_weaken {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) (p : OneWayProtocol X Q Out α B₁)
    (x : X) (q : Q) : (p.weaken h).run x q = p.run x q := by
  simp only [run_eq, weaken, BoundedWord.toList_weaken, (p.alice x).length_le, ↓reduceDIte]

end OneWayProtocol

/-- A public-coin randomized one-way communication protocol of message length at most `B` over
alphabet `α`: a probability distribution over deterministic one-way protocols (Section 4.1). -/
abbrev PublicCoinOneWayProtocol (X : Type u) (Q : Type v) (Out : Type w)
    (α : Type r) (B : ℕ) : Type (max u v w r) :=
  PMF (OneWayProtocol X Q Out α B)

namespace OneWayProblem

variable {X : Type u} {Q : Type v} {Out : Type w} {α : Type r} {B : ℕ}

/-- Error `1 - v_q(a)` incurred on input `(x, q)` with output `a`. -/
def err (P : OneWayProblem X Q Out) (x : X) (q : Q) (a : Out) : ℝ :=
  1 - P.val x q a

theorem err_eq (P : OneWayProblem X Q Out) (x : X) (q : Q) (a : Out) :
    P.err x q a = 1 - P.val x q a := by rfl

theorem err_nonneg (P : OneWayProblem X Q Out) (x : X) (q : Q) (a : Out) :
    0 ≤ P.err x q a := by
  rw [err_eq]
  linarith [P.val_le_one x q a]

theorem err_le_one (P : OneWayProblem X Q Out) (x : X) (q : Q) (a : Out) :
    P.err x q a ≤ 1 := by
  rw [err_eq]
  linarith [P.val_nonneg x q a]

/-- Error of a deterministic one-way protocol `p` on input `(x, q)`. -/
def detError (P : OneWayProblem X Q Out) (p : OneWayProtocol X Q Out α B) (x : X) (q : Q) : ℝ :=
  P.err x q (p.run x q)

theorem detError_eq (P : OneWayProblem X Q Out) (p : OneWayProtocol X Q Out α B)
    (x : X) (q : Q) : P.detError p x q = P.err x q (p.run x q) := by rfl

theorem detError_nonneg (P : OneWayProblem X Q Out) (p : OneWayProtocol X Q Out α B)
    (x : X) (q : Q) : 0 ≤ P.detError p x q :=
  P.err_nonneg x q (p.run x q)

theorem detError_le_one (P : OneWayProblem X Q Out) (p : OneWayProtocol X Q Out α B)
    (x : X) (q : Q) : P.detError p x q ≤ 1 :=
  P.err_le_one x q (p.run x q)

/-- Expected error of a public-coin one-way protocol `π` on a fixed input `(x, q)`, averaged over
its shared public coins. -/
noncomputable def expectedErrorAt (P : OneWayProblem X Q Out)
    (π : PublicCoinOneWayProtocol X Q Out α B) (x : X) (q : Q) : ℝ :=
  ∑' p, (π p).toReal * P.detError p x q

theorem expectedErrorAt_eq (P : OneWayProblem X Q Out)
    (π : PublicCoinOneWayProtocol X Q Out α B) (x : X) (q : Q) :
    P.expectedErrorAt π x q = ∑' p, (π p).toReal * P.detError p x q := by rfl

theorem expectedErrorAt_nonneg (P : OneWayProblem X Q Out)
    (π : PublicCoinOneWayProtocol X Q Out α B) (x : X) (q : Q) :
    0 ≤ P.expectedErrorAt π x q :=
  pmf_tsum_mul_nonneg π fun p => P.detError_nonneg p x q

theorem expectedErrorAt_le_one (P : OneWayProblem X Q Out)
    (π : PublicCoinOneWayProtocol X Q Out α B) (x : X) (q : Q) :
    P.expectedErrorAt π x q ≤ 1 :=
  pmf_tsum_mul_le_one π (fun p => P.detError_nonneg p x q) (fun p => P.detError_le_one p x q)

@[simp] theorem expectedErrorAt_pure (P : OneWayProblem X Q Out)
    (p : OneWayProtocol X Q Out α B) (x : X) (q : Q) :
    P.expectedErrorAt (PMF.pure p) x q = P.detError p x q :=
  pmf_tsum_mul_pure p fun p' => P.detError p' x q

/-- Expected error of a public-coin one-way protocol `π` under an input distribution `μ` on
`X × Q`, averaged over both `(x, q) ~ μ` and the public coins. -/
noncomputable def expectedErrorStochastic (P : OneWayProblem X Q Out)
    (μ : PMF (X × Q)) (π : PublicCoinOneWayProtocol X Q Out α B) : ℝ :=
  ∑' pq : X × Q, (μ pq).toReal * P.expectedErrorAt π pq.1 pq.2

theorem expectedErrorStochastic_eq (P : OneWayProblem X Q Out)
    (μ : PMF (X × Q)) (π : PublicCoinOneWayProtocol X Q Out α B) :
    P.expectedErrorStochastic μ π =
      ∑' pq : X × Q, (μ pq).toReal * P.expectedErrorAt π pq.1 pq.2 := by rfl

/-- The `μ`-distributional one-way public-coin randomized communication complexity
`R^→_{μ,ε}(Π)` over alphabet `α` (Section 4.1). -/
noncomputable def distributionalComplexity (P : OneWayProblem X Q Out) (α : Type r)
    (μ : PMF (X × Q)) (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ π : PublicCoinOneWayProtocol X Q Out α B,
      P.expectedErrorStochastic μ π ≤ ε), (B : ℕ∞)

/-- The `μ`-distributional one-way deterministic communication complexity `D^→_{μ,ε}(Π)` over
alphabet `α`. -/
noncomputable def detDistributionalComplexity (P : OneWayProblem X Q Out) (α : Type r)
    (μ : PMF (X × Q)) (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ p : OneWayProtocol X Q Out α B,
      P.expectedErrorStochastic μ (PMF.pure p) ≤ ε), (B : ℕ∞)

/-- The worst-case one-way public-coin randomized communication complexity `R^→_ε(Π)` over
alphabet `α` (Section 4.1): minimum message length of a public-coin protocol achieving expected
error `≤ ε` on every input `(x, q)`. -/
noncomputable def complexity (P : OneWayProblem X Q Out) (α : Type r) (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ π : PublicCoinOneWayProtocol X Q Out α B,
      ∀ x q, P.expectedErrorAt π x q ≤ ε), (B : ℕ∞)

/-- The worst-case one-way deterministic communication complexity `D^→_ε(Π)` over alphabet `α`. -/
noncomputable def detComplexity (P : OneWayProblem X Q Out) (α : Type r) (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ p : OneWayProtocol X Q Out α B, ∀ x q, P.detError p x q ≤ ε), (B : ℕ∞)

theorem distributionalComplexity_le_of_exists (P : OneWayProblem X Q Out)
    {μ : PMF (X × Q)} {ε : ℝ} {B : ℕ}
    (h : ∃ π : PublicCoinOneWayProtocol X Q Out α B, P.expectedErrorStochastic μ π ≤ ε) :
    P.distributionalComplexity α μ ε ≤ B :=
  iInf₂_le B h

theorem complexity_le_of_exists (P : OneWayProblem X Q Out) {ε : ℝ} {B : ℕ}
    (h : ∃ π : PublicCoinOneWayProtocol X Q Out α B, ∀ x q, P.expectedErrorAt π x q ≤ ε) :
    P.complexity α ε ≤ B :=
  iInf₂_le B h

theorem le_distributionalComplexity_iff {P : OneWayProblem X Q Out}
    {μ : PMF (X × Q)} {ε : ℝ} {k : ℕ∞} :
    k ≤ P.distributionalComplexity α μ ε ↔
      ∀ (B : ℕ) (π : PublicCoinOneWayProtocol X Q Out α B),
        P.expectedErrorStochastic μ π ≤ ε → k ≤ B := by
  simp only [distributionalComplexity, le_iInf_iff, exists_imp]

theorem le_complexity_iff {P : OneWayProblem X Q Out} {ε : ℝ} {k : ℕ∞} :
    k ≤ P.complexity α ε ↔
      ∀ (B : ℕ) (π : PublicCoinOneWayProtocol X Q Out α B),
        (∀ x q, P.expectedErrorAt π x q ≤ ε) → k ≤ B := by
  simp only [complexity, le_iInf_iff, exists_imp]

theorem complexity_le_natCast_iff {P : OneWayProblem X Q Out} {ε : ℝ} {B : ℕ} :
    P.complexity α ε ≤ B ↔
      ∃ π : PublicCoinOneWayProtocol X Q Out α B, ∀ x q, P.expectedErrorAt π x q ≤ ε := by
  constructor
  · intro h
    rw [complexity, ENat.iInf_le_natCast_iff] at h
    obtain ⟨B', hB'⟩ := h
    rw [ENat.iInf_le_natCast_iff] at hB'
    obtain ⟨⟨π, hπ⟩, hle⟩ := hB'
    have hle' : B' ≤ B := by exact_mod_cast hle
    refine ⟨pmfPush π (OneWayProtocol.weaken hle'), fun x q => ?_⟩
    rw [expectedErrorAt_eq, pmf_tsum_mul_push π (OneWayProtocol.weaken hle')
      (fun p => P.detError_nonneg p x q)]
    have hpt : ∀ p : OneWayProtocol X Q Out α B',
        P.detError (p.weaken hle') x q = P.detError p x q := by
      intro p
      simp only [detError_eq, OneWayProtocol.run_weaken]
    simpa only [hpt, ← expectedErrorAt_eq] using hπ x q
  · exact P.complexity_le_of_exists

/-- Averaging (easy direction of Yao's principle): for any fixed input distribution `μ`, the
public-coin one-way distributional complexity `R^→_{μ,ε}(Π)` equals the deterministic one-way
distributional complexity `D^→_{μ,ε}(Π)`. -/
theorem distributionalComplexity_eq_det (P : OneWayProblem X Q Out) (α : Type r)
    (μ : PMF (X × Q)) (ε : ℝ) :
    P.distributionalComplexity α μ ε = P.detDistributionalComplexity α μ ε := by
  refine le_antisymm ?_ ?_
  · simp only [distributionalComplexity, detDistributionalComplexity, le_iInf_iff, exists_imp]
    intro B p hp
    exact iInf₂_le B ⟨PMF.pure p, hp⟩
  · simp only [distributionalComplexity, detDistributionalComplexity, le_iInf_iff, exists_imp]
    intro B π hπ
    have hcomm : P.expectedErrorStochastic μ π =
        ∑' p, (π p).toReal * ∑' pq : X × Q, (μ pq).toReal * P.detError p pq.1 pq.2 :=
      pmf_tsum_tsum_comm μ π (fun pq p => P.detError_nonneg p pq.1 pq.2)
        (fun pq p => P.detError_le_one p pq.1 pq.2)
    rw [hcomm] at hπ
    obtain ⟨p, _, hp⟩ := pmf_exists_le_of_tsum_mul_le π
      (fun p => pmf_tsum_mul_nonneg μ fun pq => P.detError_nonneg p pq.1 pq.2)
      (fun p => pmf_tsum_mul_le_one μ (fun pq => P.detError_nonneg p pq.1 pq.2)
        (fun pq => P.detError_le_one p pq.1 pq.2)) hπ
    refine iInf₂_le B ⟨p, ?_⟩
    simpa only [expectedErrorStochastic_eq, expectedErrorAt_pure] using hp

/-- Distributional one-way complexity under any `μ` is at most worst-case one-way complexity. -/
theorem distributionalComplexity_le_complexity (P : OneWayProblem X Q Out) (α : Type r)
    (μ : PMF (X × Q)) (ε : ℝ) :
    P.distributionalComplexity α μ ε ≤ P.complexity α ε := by
  refine le_complexity_iff.mpr fun B π hπ => ?_
  refine P.distributionalComplexity_le_of_exists ⟨π, ?_⟩
  exact pmf_tsum_mul_le_of_le μ (fun pq => P.expectedErrorAt_nonneg π pq.1 pq.2)
    (fun pq => P.expectedErrorAt_le_one π pq.1 pq.2) (fun pq => hπ pq.1 pq.2)

end OneWayProblem

/-! ### Theorem 1: Equivalence of Generation and One-Way Communication (`thm:gen-equiv`) -/

section GenerationCommunicationEquivalence

variable {Ctx : Type u} {Query : Type v} {Out : Type w} {α : Type r} {B : ℕ}

/-- Exact 1-to-1 correspondence between deterministic `GEN` algorithms of budget `B` and
deterministic one-way communication protocols of message length `B` (proof of Theorem 1). -/
def genAlgorithmEquivOneWayProtocol :
    GenAlgorithm Ctx Query Out α B ≃ OneWayProtocol Ctx Query Out α B where
  toFun g := ⟨g.cond, g.interp⟩
  invFun p := ⟨p.alice, p.bob⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem run_genAlgorithmEquivOneWayProtocol (g : GenAlgorithm Ctx Query Out α B)
    (X : Ctx) (q : Query) :
    (genAlgorithmEquivOneWayProtocol g).run X q = g.eval X q := by
  rw [OneWayProtocol.run_eq, GenAlgorithm.eval_eq]
  rfl

/-- Corresponding deterministic `GEN` algorithms and one-way protocols incur identical error on
every input `(X, q)`. -/
theorem detError_genAlgorithmEquivOneWayProtocol (G : ContextGenerationGame Ctx Query Out)
    (g : GenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    G.inducedProblem.detError (genAlgorithmEquivOneWayProtocol g) X q = G.detError g X q := by
  rw [OneWayProblem.detError_eq, OneWayProblem.err_eq, ContextGenerationGame.inducedProblem_val,
    run_genAlgorithmEquivOneWayProtocol, ContextGenerationGame.detError_eq,
    ContextGenerationGame.err_eq]

/-- Exact 1-to-1 correspondence between randomized `GEN` algorithms of budget `B` and public-coin
one-way communication protocols of message length `B` (proof of Theorem 1). -/
noncomputable def randGenAlgorithmEquivPublicCoin :
    RandGenAlgorithm Ctx Query Out α B ≃ PublicCoinOneWayProtocol Ctx Query Out α B :=
  pmfEquivOfEquiv genAlgorithmEquivOneWayProtocol

/-- Corresponding randomized `GEN` algorithms and public-coin one-way protocols have identical
expected error on every input `(X, q)`. -/
theorem expectedErrorAt_randGenAlgorithmEquivPublicCoin (G : ContextGenerationGame Ctx Query Out)
    (alg : RandGenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
    G.inducedProblem.expectedErrorAt (randGenAlgorithmEquivPublicCoin alg) X q =
      G.expectedErrorAt alg X q := by
  rw [OneWayProblem.expectedErrorAt_eq, ContextGenerationGame.expectedErrorAt_eq,
    randGenAlgorithmEquivPublicCoin, pmfEquivOfEquiv_apply,
    pmf_tsum_mul_push alg genAlgorithmEquivOneWayProtocol
      (fun p => G.inducedProblem.detError_nonneg p X q)]
  refine tsum_congr fun g => ?_
  rw [detError_genAlgorithmEquivOneWayProtocol]

/-- Corresponding randomized `GEN` algorithms and public-coin one-way protocols have identical
expected error under every input distribution `μ`. -/
theorem expectedErrorStochastic_randGenAlgorithmEquivPublicCoin
    (G : ContextGenerationGame Ctx Query Out) (μ : PMF (Ctx × Query))
    (alg : RandGenAlgorithm Ctx Query Out α B) :
    G.inducedProblem.expectedErrorStochastic μ (randGenAlgorithmEquivPublicCoin alg) =
      G.expectedErrorStochastic μ alg := by
  rw [OneWayProblem.expectedErrorStochastic_eq, ContextGenerationGame.expectedErrorStochastic_eq]
  refine tsum_congr fun pq => ?_
  rw [expectedErrorAt_randGenAlgorithmEquivPublicCoin]

/-- **Theorem 1, Property 1 (`thm:gen-equiv`)**: in the stochastic query regime under any input
distribution `μ`, the minimum `GEN` budget over alphabet `α` achieving expected error `≤ ε`
equals the `μ`-distributional one-way public-coin randomized communication complexity
`R^→_{μ,ε}(Π_𝒢)`. -/
theorem gen_equiv_oneWay_stochastic (G : ContextGenerationGame Ctx Query Out)
    (α : Type r) (μ : PMF (Ctx × Query)) (ε : ℝ) :
    G.minGenBudgetStochastic α μ ε = G.inducedProblem.distributionalComplexity α μ ε := by
  refine le_antisymm ?_ ?_
  · refine OneWayProblem.le_distributionalComplexity_iff.mpr fun B π hπ => ?_
    refine G.minGenBudgetStochastic_le_of_exists ⟨randGenAlgorithmEquivPublicCoin.symm π, ?_⟩
    rw [← expectedErrorStochastic_randGenAlgorithmEquivPublicCoin, Equiv.apply_symm_apply]
    exact hπ
  · refine ContextGenerationGame.le_minGenBudgetStochastic_iff.mpr fun B alg halg => ?_
    refine G.inducedProblem.distributionalComplexity_le_of_exists
      ⟨randGenAlgorithmEquivPublicCoin alg, ?_⟩
    rwa [expectedErrorStochastic_randGenAlgorithmEquivPublicCoin]

/-- **Theorem 1, Property 2 (`thm:gen-equiv`)**: in the oblivious adversary query regime, the
minimum `GEN` budget over alphabet `α` achieving expected error `≤ ε` on every input `(X, q)`
equals the worst-case one-way public-coin randomized communication complexity `R^→_ε(Π_𝒢)`. -/
theorem gen_equiv_oneWay_oblivious (G : ContextGenerationGame Ctx Query Out)
    (α : Type r) (ε : ℝ) :
    G.minGenBudgetOblivious α ε = G.inducedProblem.complexity α ε := by
  refine le_antisymm ?_ ?_
  · refine OneWayProblem.le_complexity_iff.mpr fun B π hπ => ?_
    refine G.minGenBudgetOblivious_le_of_exists
      ⟨randGenAlgorithmEquivPublicCoin.symm π, fun X q => ?_⟩
    rw [← expectedErrorAt_randGenAlgorithmEquivPublicCoin, Equiv.apply_symm_apply]
    exact hπ X q
  · refine ContextGenerationGame.le_minGenBudgetOblivious_iff.mpr fun B alg halg => ?_
    refine G.inducedProblem.complexity_le_of_exists
      ⟨randGenAlgorithmEquivPublicCoin alg, fun X q => ?_⟩
    rw [expectedErrorAt_randGenAlgorithmEquivPublicCoin]
    exact halg X q

/-- Unified regime-dispatched form of Theorem 1 (`thm:gen-equiv`) over an arbitrary token
alphabet `α`. -/
theorem gen_equiv_oneWay_regime (G : ContextGenerationGame Ctx Query Out)
    (α : Type r) (regime : QueryRegime Ctx Query) (ε : ℝ) :
    G.minGenBudget α regime ε =
      match regime with
      | .stochastic μ => G.inducedProblem.distributionalComplexity α μ ε
      | .oblivious => G.inducedProblem.complexity α ε := by
  cases regime with
  | stochastic μ =>
    rw [ContextGenerationGame.minGenBudget_stochastic]
    exact gen_equiv_oneWay_stochastic G α μ ε
  | oblivious =>
    rw [ContextGenerationGame.minGenBudget_oblivious]
    exact gen_equiv_oneWay_oblivious G α ε

/-- **Theorem 1 (`thm:gen-equiv`, Generation ≡ one-way communication)**: with binary token
alphabet `Σ = {0, 1}`, both Property 1 (stochastic regime for every input distribution `μ`) and
Property 2 (oblivious adversary regime) hold for every Context Generation Game `𝒢` and target
error `ε`. -/
theorem gen_equiv_oneWay (G : ContextGenerationGame Ctx Query Out) (ε : ℝ) :
    (∀ μ : PMF (Ctx × Query),
        G.minGenBudgetStochastic Bool μ ε =
          G.inducedProblem.distributionalComplexity Bool μ ε) ∧
      G.minGenBudgetOblivious Bool ε = G.inducedProblem.complexity Bool ε :=
  ⟨fun μ => gen_equiv_oneWay_stochastic G Bool μ ε, gen_equiv_oneWay_oblivious G Bool ε⟩

/-! ### Alphabet-to-bits conversion remark (Section 4.1) -/

/-- Fixed-length `k`-bit encoding of a `BoundedWord α B` into `BoundedWord Bool (B * k)` when
`α` embeds into `Fin k → Bool` (`|α| ≤ 2^k`). -/
def BoundedWord.encodeToBits {k : ℕ} (e : α ↪ (Fin k → Bool)) (w : BoundedWord α B) :
    BoundedWord Bool (B * k) where
  toList := (w.toList.map fun a => List.ofFn (e a)).flatten
  length_le := by
    have hlen :
        ((w.toList.map fun a => List.ofFn (e a)).flatten).length = w.toList.length * k := by
      rw [List.length_flatten, List.map_map]
      have hconst : (w.toList.map (List.length ∘ fun a => List.ofFn (e a))) =
          List.replicate w.toList.length k := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp
      rw [hconst, List.sum_replicate, smul_eq_mul]
    rw [hlen]
    exact Nat.mul_le_mul_right k w.length_le

/-- `BoundedWord.encodeToBits` is injective whenever `0 < k`. -/
theorem BoundedWord.encodeToBits_injective {k : ℕ} (hk : 0 < k) (e : α ↪ (Fin k → Bool)) :
    Function.Injective (BoundedWord.encodeToBits (B := B) e) := by
  have hfl : ∀ l₁ l₂ : List α,
      (l₁.map fun a => List.ofFn (e a)).flatten = (l₂.map fun a => List.ofFn (e a)).flatten →
      l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ h
      cases l₂ with
      | nil => rfl
      | cons b t₂ =>
        have hlen := congrArg List.length h
        simp only [List.map_nil, List.flatten_nil, List.length_nil, List.map_cons,
          List.flatten_cons, List.length_append, List.length_ofFn] at hlen
        omega
    | cons a t₁ ih =>
      intro l₂ h
      cases l₂ with
      | nil =>
        have hlen := congrArg List.length h
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_ofFn,
          List.map_nil, List.flatten_nil, List.length_nil] at hlen
        omega
      | cons b t₂ =>
        simp only [List.map_cons, List.flatten_cons] at h
        have hlen : (List.ofFn (e a)).length = (List.ofFn (e b)).length := by simp
        have hpair := List.append_inj h hlen
        have hab : a = b := e.injective (List.ofFn_injective hpair.1)
        rw [hab, ih t₂ hpair.2]
  intro w₁ w₂ h
  ext1
  exact hfl w₁.toList w₂.toList (congrArg BoundedWord.toList h)

/-- Token-alphabet-to-bits budget bound (Section 4.1 remark): if `|α| ≤ 2^k` with `0 < k`, then
replacing `α` by binary tokens multiplies the minimum oblivious `GEN` budget by at most `k`. -/
theorem minGenBudgetOblivious_bool_le_mul [Fintype α] (G : ContextGenerationGame Ctx Query Out)
    {k : ℕ} (hk : 0 < k) (hcard : Fintype.card α ≤ 2 ^ k) (ε : ℝ) :
    G.minGenBudgetOblivious Bool ε ≤ (k : ℕ∞) * G.minGenBudgetOblivious α ε := by
  have hcard' : Fintype.card α ≤ Fintype.card (Fin k → Bool) := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard'
  cases h : G.minGenBudgetOblivious α ε using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by exact_mod_cast hk.ne')]
    exact le_top
  | coe B =>
    obtain ⟨alg, halg⟩ := ContextGenerationGame.minGenBudgetOblivious_le_natCast_iff.mp h.le
    let liftAlg : GenAlgorithm Ctx Query Out α B → GenAlgorithm Ctx Query Out Bool (B * k) :=
      fun g =>
        { cond := fun X => BoundedWord.encodeToBits e (g.cond X)
          interp := fun m q => g.interp (Function.invFun (BoundedWord.encodeToBits e) m) q }
    have heval (g : GenAlgorithm Ctx Query Out α B) (X : Ctx) (q : Query) :
        (liftAlg g).eval X q = g.eval X q := by
      simp only [liftAlg, GenAlgorithm.eval_eq]
      rw [Function.leftInverse_invFun (BoundedWord.encodeToBits_injective (B := B) hk e) (g.cond X)]
    have hbound : G.minGenBudgetOblivious Bool ε ≤ ((B * k : ℕ) : ℕ∞) := by
      refine G.minGenBudgetOblivious_le_of_exists ⟨pmfPush alg liftAlg, fun X q => ?_⟩
      have hpt : G.expectedErrorAt (pmfPush alg liftAlg) X q = G.expectedErrorAt alg X q := by
        rw [ContextGenerationGame.expectedErrorAt_eq, ContextGenerationGame.expectedErrorAt_eq,
          pmf_tsum_mul_push alg liftAlg (fun g => G.detError_nonneg g X q)]
        refine tsum_congr fun g => ?_
        simp only [ContextGenerationGame.detError_eq, heval]
      rw [hpt]
      exact halg X q
    simpa only [Nat.cast_mul, mul_comm] using hbound

end GenerationCommunicationEquivalence

/-! ### Corollary 2: Selection as Restricted One-Way Communication (`cor:select-restricted`) -/

section SelectionAsRestrictedCommunication

variable {Item : Type u} {Query : Type v} {Out : Type w} {size : Item → ℕ} {B : ℕ}

/-- A deterministic subset-encoding one-way communication protocol of budget `B` for item
universes `Finset Item` with item sizes `size : Item → ℕ` (Corollary 2, `cor:select-restricted`):
Alice's message identifies a retained subset `S ⊆ X` with `∑ x ∈ S, size x ≤ B`, and Bob's
output depends only on `S` and `q`. -/
@[ext]
structure SubsetEncodingProtocol (Item : Type u) (Query : Type v) (Out : Type w)
    (size : Item → ℕ) (B : ℕ) where
  /-- Subset identified by Alice's message. -/
  alice : Finset Item → Finset Item
  /-- Alice can only select items present in `X`. -/
  subset : ∀ X, alice X ⊆ X
  /-- Additive bit-size budget constraint `∑ x ∈ alice X, size x ≤ B`. -/
  size_le : ∀ X, ∑ x ∈ alice X, size x ≤ B
  /-- Bob's output as a function only of the selected subset and query `q`. -/
  bob : Finset Item → Query → Out

namespace SubsetEncodingProtocol

/-- Output of a deterministic subset-encoding protocol on `(X, q)`. -/
def run (p : SubsetEncodingProtocol Item Query Out size B) (X : Finset Item) (q : Query) : Out :=
  p.bob (p.alice X) q

theorem run_eq (p : SubsetEncodingProtocol Item Query Out size B) (X : Finset Item) (q : Query) :
    p.run X q = p.bob (p.alice X) q := by rfl

@[simp] theorem run_mk (alice : Finset Item → Finset Item) (subset : ∀ X, alice X ⊆ X)
    (size_le : ∀ X, ∑ x ∈ alice X, size x ≤ B) (bob : Finset Item → Query → Out)
    (X : Finset Item) (q : Query) :
    (SubsetEncodingProtocol.mk alice subset size_le bob).run X q = bob (alice X) q := by rfl

end SubsetEncodingProtocol

/-- A public-coin randomized subset-encoding one-way communication protocol of budget `B`. -/
abbrev PublicCoinSubsetEncodingProtocol (Item : Type u) (Query : Type v) (Out : Type w)
    (size : Item → ℕ) (B : ℕ) : Type (max u v w) :=
  PMF (SubsetEncodingProtocol Item Query Out size B)

namespace OneWayProblem

/-- Deterministic error of a subset-encoding protocol on `(X, q)`. -/
def subsetEncodingDetError (P : OneWayProblem (Finset Item) Query Out)
    (p : SubsetEncodingProtocol Item Query Out size B) (X : Finset Item) (q : Query) : ℝ :=
  P.err X q (p.run X q)

theorem subsetEncodingDetError_eq (P : OneWayProblem (Finset Item) Query Out)
    (p : SubsetEncodingProtocol Item Query Out size B) (X : Finset Item) (q : Query) :
    P.subsetEncodingDetError p X q = P.err X q (p.run X q) := by rfl

theorem subsetEncodingDetError_nonneg (P : OneWayProblem (Finset Item) Query Out)
    (p : SubsetEncodingProtocol Item Query Out size B) (X : Finset Item) (q : Query) :
    0 ≤ P.subsetEncodingDetError p X q :=
  P.err_nonneg X q (p.run X q)

/-- Expected error of a public-coin subset-encoding protocol on `(X, q)`. -/
noncomputable def subsetEncodingExpectedErrorAt (P : OneWayProblem (Finset Item) Query Out)
    (π : PublicCoinSubsetEncodingProtocol Item Query Out size B)
    (X : Finset Item) (q : Query) : ℝ :=
  ∑' p, (π p).toReal * P.subsetEncodingDetError p X q

theorem subsetEncodingExpectedErrorAt_eq (P : OneWayProblem (Finset Item) Query Out)
    (π : PublicCoinSubsetEncodingProtocol Item Query Out size B)
    (X : Finset Item) (q : Query) :
    P.subsetEncodingExpectedErrorAt π X q =
      ∑' p, (π p).toReal * P.subsetEncodingDetError p X q := by rfl

/-- Expected error of a public-coin subset-encoding protocol under input distribution `μ`. -/
noncomputable def subsetEncodingExpectedErrorStochastic (P : OneWayProblem (Finset Item) Query Out)
    (μ : PMF (Finset Item × Query))
    (π : PublicCoinSubsetEncodingProtocol Item Query Out size B) : ℝ :=
  ∑' pq : Finset Item × Query, (μ pq).toReal * P.subsetEncodingExpectedErrorAt π pq.1 pq.2

theorem subsetEncodingExpectedErrorStochastic_eq (P : OneWayProblem (Finset Item) Query Out)
    (μ : PMF (Finset Item × Query))
    (π : PublicCoinSubsetEncodingProtocol Item Query Out size B) :
    P.subsetEncodingExpectedErrorStochastic μ π =
      ∑' pq : Finset Item × Query, (μ pq).toReal * P.subsetEncodingExpectedErrorAt π pq.1 pq.2 := by
  rfl

/-- Minimum budget of a public-coin subset-encoding one-way protocol achieving expected error
`≤ ε` under input distribution `μ`. -/
noncomputable def subsetEncodingDistributionalComplexity
    (P : OneWayProblem (Finset Item) Query Out) (size : Item → ℕ)
    (μ : PMF (Finset Item × Query)) (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ π : PublicCoinSubsetEncodingProtocol Item Query Out size B,
      P.subsetEncodingExpectedErrorStochastic μ π ≤ ε), (B : ℕ∞)

/-- Minimum budget of a public-coin subset-encoding one-way protocol achieving expected error
`≤ ε` on every input `(X, q)`. -/
noncomputable def subsetEncodingComplexity (P : OneWayProblem (Finset Item) Query Out)
    (size : Item → ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (B : ℕ) (_ : ∃ π : PublicCoinSubsetEncodingProtocol Item Query Out size B,
      ∀ X q, P.subsetEncodingExpectedErrorAt π X q ≤ ε), (B : ℕ∞)

theorem subsetEncodingDistributionalComplexity_le_of_exists
    (P : OneWayProblem (Finset Item) Query Out)
    {size : Item → ℕ} {μ : PMF (Finset Item × Query)} {ε : ℝ} {B : ℕ}
    (h : ∃ π : PublicCoinSubsetEncodingProtocol Item Query Out size B,
      P.subsetEncodingExpectedErrorStochastic μ π ≤ ε) :
    P.subsetEncodingDistributionalComplexity size μ ε ≤ B :=
  iInf₂_le B h

theorem subsetEncodingComplexity_le_of_exists (P : OneWayProblem (Finset Item) Query Out)
    {size : Item → ℕ} {ε : ℝ} {B : ℕ}
    (h : ∃ π : PublicCoinSubsetEncodingProtocol Item Query Out size B,
      ∀ X q, P.subsetEncodingExpectedErrorAt π X q ≤ ε) :
    P.subsetEncodingComplexity size ε ≤ B :=
  iInf₂_le B h

theorem le_subsetEncodingDistributionalComplexity_iff
    {P : OneWayProblem (Finset Item) Query Out}
    {size : Item → ℕ} {μ : PMF (Finset Item × Query)} {ε : ℝ} {k : ℕ∞} :
    k ≤ P.subsetEncodingDistributionalComplexity size μ ε ↔
      ∀ (B : ℕ) (π : PublicCoinSubsetEncodingProtocol Item Query Out size B),
        P.subsetEncodingExpectedErrorStochastic μ π ≤ ε → k ≤ B := by
  simp only [subsetEncodingDistributionalComplexity, le_iInf_iff, exists_imp]

theorem le_subsetEncodingComplexity_iff {P : OneWayProblem (Finset Item) Query Out}
    {size : Item → ℕ} {ε : ℝ} {k : ℕ∞} :
    k ≤ P.subsetEncodingComplexity size ε ↔
      ∀ (B : ℕ) (π : PublicCoinSubsetEncodingProtocol Item Query Out size B),
        (∀ X q, P.subsetEncodingExpectedErrorAt π X q ≤ ε) → k ≤ B := by
  simp only [subsetEncodingComplexity, le_iInf_iff, exists_imp]

end OneWayProblem

/-- Exact 1-to-1 correspondence between deterministic `SELECT` algorithms and deterministic
subset-encoding one-way communication protocols (Corollary 2, `cor:select-restricted`). -/
def selectAlgorithmEquivSubsetEncoding :
    SelectAlgorithm Item Query Out size B ≃ SubsetEncodingProtocol Item Query Out size B where
  toFun a := ⟨a.select, a.subset, a.size_le, a.interp⟩
  invFun p := ⟨p.alice, p.subset, p.size_le, p.bob⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact 1-to-1 correspondence between randomized `SELECT` algorithms and public-coin
subset-encoding one-way communication protocols (Corollary 2, `cor:select-restricted`). -/
noncomputable def randSelectAlgorithmEquivPublicCoinSubsetEncoding :
    RandSelectAlgorithm Item Query Out size B ≃
      PublicCoinSubsetEncodingProtocol Item Query Out size B :=
  pmfEquivOfEquiv selectAlgorithmEquivSubsetEncoding

/-- Corresponding randomized `SELECT` algorithms and public-coin subset-encoding protocols
achieve identical expected error on every input `(X, q)`. -/
theorem expectedErrorAt_randSelectAlgorithmEquivPublicCoinSubsetEncoding
    (G : ContextGenerationGame (Finset Item) Query Out)
    (alg : RandSelectAlgorithm Item Query Out size B) (X : Finset Item) (q : Query) :
    G.inducedProblem.subsetEncodingExpectedErrorAt
        (randSelectAlgorithmEquivPublicCoinSubsetEncoding alg) X q =
      G.selectExpectedErrorAt alg X q := by
  rw [OneWayProblem.subsetEncodingExpectedErrorAt_eq,
    ContextGenerationGame.selectExpectedErrorAt_eq,
    randSelectAlgorithmEquivPublicCoinSubsetEncoding, pmfEquivOfEquiv_apply,
    pmf_tsum_mul_push alg selectAlgorithmEquivSubsetEncoding
      (fun p => G.inducedProblem.subsetEncodingDetError_nonneg p X q)]
  refine tsum_congr fun a => ?_
  rw [OneWayProblem.subsetEncodingDetError_eq, OneWayProblem.err_eq,
    ContextGenerationGame.inducedProblem_val, SubsetEncodingProtocol.run_eq,
    ContextGenerationGame.selectDetError_eq, ContextGenerationGame.err_eq,
    SelectAlgorithm.eval_eq]
  rfl

/-- **Corollary 2 (`cor:select-restricted`, stochastic regime)**: the minimum `SELECT` budget
at error `ε` under `μ` equals the minimum budget of a public-coin subset-encoding one-way
protocol on `Π_𝒢`. -/
theorem select_equiv_subsetEncoding_stochastic
    (G : ContextGenerationGame (Finset Item) Query Out)
    (size : Item → ℕ) (μ : PMF (Finset Item × Query)) (ε : ℝ) :
    G.minSelectBudgetStochastic size μ ε =
      G.inducedProblem.subsetEncodingDistributionalComplexity size μ ε := by
  refine le_antisymm ?_ ?_
  · refine OneWayProblem.le_subsetEncodingDistributionalComplexity_iff.mpr fun B π hπ => ?_
    refine G.minSelectBudgetStochastic_le_of_exists
      ⟨randSelectAlgorithmEquivPublicCoinSubsetEncoding.symm π, ?_⟩
    rw [ContextGenerationGame.selectExpectedErrorStochastic_eq]
    rw [OneWayProblem.subsetEncodingExpectedErrorStochastic_eq] at hπ
    have hpt : ∀ X q,
        G.selectExpectedErrorAt
            (randSelectAlgorithmEquivPublicCoinSubsetEncoding.symm π) X q =
          G.inducedProblem.subsetEncodingExpectedErrorAt π X q := by
      intro X q
      rw [← expectedErrorAt_randSelectAlgorithmEquivPublicCoinSubsetEncoding,
        Equiv.apply_symm_apply]
    simpa only [hpt] using hπ
  · refine ContextGenerationGame.le_minSelectBudgetStochastic_iff.mpr fun B alg halg => ?_
    refine G.inducedProblem.subsetEncodingDistributionalComplexity_le_of_exists
      ⟨randSelectAlgorithmEquivPublicCoinSubsetEncoding alg, ?_⟩
    rw [OneWayProblem.subsetEncodingExpectedErrorStochastic_eq]
    rw [ContextGenerationGame.selectExpectedErrorStochastic_eq] at halg
    simpa only [expectedErrorAt_randSelectAlgorithmEquivPublicCoinSubsetEncoding] using halg

/-- **Corollary 2 (`cor:select-restricted`, oblivious regime)**: the minimum `SELECT` budget
at worst-case error `ε` equals the minimum budget of a public-coin subset-encoding one-way
protocol on `Π_𝒢`. -/
theorem select_equiv_subsetEncoding_oblivious
    (G : ContextGenerationGame (Finset Item) Query Out)
    (size : Item → ℕ) (ε : ℝ) :
    G.minSelectBudgetOblivious size ε =
      G.inducedProblem.subsetEncodingComplexity size ε := by
  refine le_antisymm ?_ ?_
  · refine OneWayProblem.le_subsetEncodingComplexity_iff.mpr fun B π hπ => ?_
    refine G.minSelectBudgetOblivious_le_of_exists
      ⟨randSelectAlgorithmEquivPublicCoinSubsetEncoding.symm π, fun X q => ?_⟩
    rw [← expectedErrorAt_randSelectAlgorithmEquivPublicCoinSubsetEncoding,
      Equiv.apply_symm_apply]
    exact hπ X q
  · refine ContextGenerationGame.le_minSelectBudgetOblivious_iff.mpr fun B alg halg => ?_
    refine G.inducedProblem.subsetEncodingComplexity_le_of_exists
      ⟨randSelectAlgorithmEquivPublicCoinSubsetEncoding alg, fun X q => ?_⟩
    rw [expectedErrorAt_randSelectAlgorithmEquivPublicCoinSubsetEncoding]
    exact halg X q

/-- **Corollary 2 gap transfer (stochastic regime)**: every strict gap (and exact `ℕ∞` budget
difference) between `SELECT` and `GEN` on `𝒢` equals the corresponding gap between
subset-encoding protocols and unrestricted one-way protocols on `Π_𝒢`. -/
theorem select_gen_gap_stochastic (G : ContextGenerationGame (Finset Item) Query Out)
    (size : Item → ℕ) (μ : PMF (Finset Item × Query)) (ε : ℝ) :
    (G.minGenBudgetStochastic Bool μ ε < G.minSelectBudgetStochastic size μ ε ↔
        G.inducedProblem.distributionalComplexity Bool μ ε <
          G.inducedProblem.subsetEncodingDistributionalComplexity size μ ε) ∧
      G.minSelectBudgetStochastic size μ ε - G.minGenBudgetStochastic Bool μ ε =
        G.inducedProblem.subsetEncodingDistributionalComplexity size μ ε -
          G.inducedProblem.distributionalComplexity Bool μ ε := by
  rw [gen_equiv_oneWay_stochastic, select_equiv_subsetEncoding_stochastic]
  exact ⟨Iff.rfl, rfl⟩

/-- **Corollary 2 gap transfer (oblivious adversary regime)**: every strict gap (and exact `ℕ∞`
budget difference) between `SELECT` and `GEN` on `𝒢` equals the corresponding gap between
subset-encoding protocols and unrestricted one-way protocols on `Π_𝒢`. -/
theorem select_gen_gap_oblivious (G : ContextGenerationGame (Finset Item) Query Out)
    (size : Item → ℕ) (ε : ℝ) :
    (G.minGenBudgetOblivious Bool ε < G.minSelectBudgetOblivious size ε ↔
        G.inducedProblem.complexity Bool ε <
          G.inducedProblem.subsetEncodingComplexity size ε) ∧
      G.minSelectBudgetOblivious size ε - G.minGenBudgetOblivious Bool ε =
        G.inducedProblem.subsetEncodingComplexity size ε -
          G.inducedProblem.complexity Bool ε := by
  rw [gen_equiv_oneWay_oblivious, select_equiv_subsetEncoding_oblivious]
  exact ⟨Iff.rfl, rfl⟩

/-! ### Fixed-size indexed item universe form of Corollary 2 (`S ⊆ [N]` and `{x_i : i ∈ S}`) -/

section IndexedCorollary

variable [DecidableEq Item] {N : ℕ}

/-- A deterministic `SELECT` algorithm on fixed-size item universes `x : Fin N → Item` of size
`N`, matching the explicit `[N]` indexing in Corollary 2 (`cor:select-restricted`): the selector
retains an index subset `S ⊆ Fin N` with `∑ i ∈ S, size (x i) ≤ B`, and the interpreter is a
function only of `S`, `{x i | i ∈ S}`, and the query `q`. -/
@[ext]
structure IndexedSelectAlgorithm (Item : Type u) (Query : Type v) (Out : Type w)
    (N : ℕ) (size : Item → ℕ) (B : ℕ) where
  /-- Index subset `S ⊆ Fin N` retained on item universe `x`. -/
  select : (Fin N → Item) → Finset (Fin N)
  /-- Budget constraint `∑ i ∈ select x, size (x i) ≤ B`. -/
  size_le : ∀ x, ∑ i ∈ select x, size (x i) ≤ B
  /-- Interpreter depending only on `S`, `{x_i : i ∈ S}`, and `q`. -/
  interp : Finset (Fin N) → Finset Item → Query → Out

/-- Output of a deterministic `IndexedSelectAlgorithm` on `(x, q)`. -/
def IndexedSelectAlgorithm.eval (alg : IndexedSelectAlgorithm Item Query Out N size B)
    (x : Fin N → Item) (q : Query) : Out :=
  alg.interp (alg.select x) ((alg.select x).image x) q

/-- A deterministic one-way protocol on fixed-size item universes `x : Fin N → Item` where Alice's
message identifies `S ⊆ Fin N` with `∑ i ∈ S, size (x i) ≤ B` and Bob's output depends only on
`S`, `{x_i : i ∈ S}`, and `q` (Corollary 2, `cor:select-restricted`). -/
@[ext]
structure IndexedSubsetEncodingProtocol (Item : Type u) (Query : Type v) (Out : Type w)
    (N : ℕ) (size : Item → ℕ) (B : ℕ) where
  /-- Index subset `S ⊆ Fin N` identified by Alice's message. -/
  alice : (Fin N → Item) → Finset (Fin N)
  /-- Budget constraint `∑ i ∈ alice x, size (x i) ≤ B`. -/
  size_le : ∀ x, ∑ i ∈ alice x, size (x i) ≤ B
  /-- Bob's output as a function only of `S`, `{x_i : i ∈ S}`, and `q`. -/
  bob : Finset (Fin N) → Finset Item → Query → Out

/-- Output of an `IndexedSubsetEncodingProtocol` on `(x, q)`. -/
def IndexedSubsetEncodingProtocol.run (p : IndexedSubsetEncodingProtocol Item Query Out N size B)
    (x : Fin N → Item) (q : Query) : Out :=
  p.bob (p.alice x) ((p.alice x).image x) q

/-- Exact deterministic bijection for the fixed-`N` indexed formulation of Corollary 2. -/
def indexedSelectEquivSubsetEncoding :
    IndexedSelectAlgorithm Item Query Out N size B ≃
      IndexedSubsetEncodingProtocol Item Query Out N size B where
  toFun a := ⟨a.select, a.size_le, a.interp⟩
  invFun p := ⟨p.alice, p.size_le, p.bob⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact randomized (public-coin) bijection for the fixed-`N` indexed formulation of
Corollary 2. -/
noncomputable def randIndexedSelectEquivPublicCoinSubsetEncoding :
    PMF (IndexedSelectAlgorithm Item Query Out N size B) ≃
      PMF (IndexedSubsetEncodingProtocol Item Query Out N size B) :=
  pmfEquivOfEquiv indexedSelectEquivSubsetEncoding

/-- Output preservation for the fixed-`N` indexed correspondence of Corollary 2. -/
theorem run_indexedSelectEquivSubsetEncoding
    (a : IndexedSelectAlgorithm Item Query Out N size B) (x : Fin N → Item) (q : Query) :
    (indexedSelectEquivSubsetEncoding a).run x q = a.eval x q := by
  rfl

/-- Expected-error preservation for the fixed-`N` public-coin indexed correspondence of
Corollary 2 on any Context Generation Game `G` over `Fin N → Item`. -/
theorem expectedErrorAt_randIndexedSelectEquivPublicCoinSubsetEncoding
    (G : ContextGenerationGame (Fin N → Item) Query Out)
    (alg : PMF (IndexedSelectAlgorithm Item Query Out N size B))
    (x : Fin N → Item) (q : Query) :
    (∑' p, (randIndexedSelectEquivPublicCoinSubsetEncoding alg p).toReal *
        G.inducedProblem.err x q (p.run x q)) =
      ∑' a, (alg a).toReal * G.err x q (a.eval x q) := by
  rw [randIndexedSelectEquivPublicCoinSubsetEncoding, pmfEquivOfEquiv_apply,
    pmf_tsum_mul_push alg indexedSelectEquivSubsetEncoding
      (fun p => G.inducedProblem.err_nonneg x q (p.run x q))]
  refine tsum_congr fun a => ?_
  rw [OneWayProblem.err_eq, ContextGenerationGame.inducedProblem_val,
    run_indexedSelectEquivSubsetEncoding, ContextGenerationGame.err_eq]

end IndexedCorollary

end SelectionAsRestrictedCommunication

/-! ### Bridge to `CslibFrontier` (`Cslib.Communication.Protocol`) -/

section CslibBridge

variable {X : Type u} {Q : Type v} {B : ℕ}

/-- Exact 0–1 Context Generation Game for computing a Boolean function `f : X → Q → Bool`:
output `b` scores `1` if `b = f x q` and `0` otherwise. -/
def booleanGame (f : X → Q → Bool) : ContextGenerationGame X Q Bool where
  val x q b := if b = f x q then 1 else 0
  val_nonneg x q b := by split_ifs <;> norm_num
  val_le_one x q b := by split_ifs <;> norm_num

theorem booleanGame_err_eq_zero_iff (f : X → Q → Bool) (x : X) (q : Q) (b : Bool) :
    (booleanGame f).err x q b = 0 ↔ b = f x q := by
  rw [ContextGenerationGame.err_eq]
  change 1 - (if b = f x q then (1 : ℝ) else 0) = 0 ↔ b = f x q
  by_cases h : b = f x q <;> simp [h]

/-- Convert any deterministic Boolean one-way protocol of message length at most `B` into a
two-party `Cslib.Communication.Protocol X Q Bool` of depth at most `B + 2`: Alice sends a
`(B + 1)`-bit fixed-length encoding of her `BoundedWord Bool B` (which has cardinality
`2 ^ (B + 1) - 1 ≤ 2 ^ (B + 1)`) via `Protocol.aliceSend`, and Bob announces his 1-bit answer. -/
noncomputable def OneWayProtocol.toCslibProtocol (p : OneWayProtocol X Q Bool Bool B) :
    Cslib.Communication.Protocol X Q Bool :=
  have hcard : Fintype.card (BoundedWord Bool B) ≤ Fintype.card (Cslib.BitString (B + 1)) := by
    rw [BoundedWord.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.sub_le _ _
  let e : BoundedWord Bool B ↪ Cslib.BitString (B + 1) :=
    (Function.Embedding.nonempty_of_card_le hcard).some
  Cslib.Communication.Protocol.aliceSend (B + 1) (fun x => e (p.alice x)) fun msg =>
    Cslib.Communication.Protocol.bob (fun q => p.bob (Function.invFun e msg) q)
      (Cslib.Communication.Protocol.output false) (Cslib.Communication.Protocol.output true)

/-- The `Cslib.Communication.Protocol` simulating a `B`-bit Boolean one-way protocol has depth
at most `B + 2`. -/
theorem OneWayProtocol.depth_toCslibProtocol_le (p : OneWayProtocol X Q Bool Bool B) :
    p.toCslibProtocol.depth ≤ B + 2 := by
  unfold toCslibProtocol
  have h := Cslib.Communication.Protocol.depth_aliceSend_le (d := 1)
    (msg := fun x =>
      (Function.Embedding.nonempty_of_card_le (by
        rw [BoundedWord.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.sub_le _ _ :
          Fintype.card (BoundedWord Bool B) ≤ Fintype.card (Cslib.BitString (B + 1)))).some
        (p.alice x))
    (cont := fun msg =>
      Cslib.Communication.Protocol.bob
        (fun q => p.bob (Function.invFun
          (Function.Embedding.nonempty_of_card_le (by
            rw [BoundedWord.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            exact Nat.sub_le _ _ :
              Fintype.card (BoundedWord Bool B) ≤ Fintype.card (Cslib.BitString (B + 1)))).some
          msg) q)
        (Cslib.Communication.Protocol.output false) (Cslib.Communication.Protocol.output true))
    (fun _ => by simp)
  omega

/-- The `Cslib.Communication.Protocol` simulation produces the exact same Boolean output as the
one-way protocol on every input `(x, q)`. -/
theorem OneWayProtocol.run_toCslibProtocol (p : OneWayProtocol X Q Bool Bool B)
    (x : X) (q : Q) :
    p.toCslibProtocol.run x q = p.run x q := by
  unfold toCslibProtocol OneWayProtocol.run
  simp only [Cslib.Communication.Protocol.run_aliceSend, Cslib.Communication.Protocol.run_bob,
    Cslib.Communication.Protocol.run_output]
  have hinv := Function.leftInverse_invFun
    (Function.Embedding.nonempty_of_card_le (by
      rw [BoundedWord.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.sub_le _ _ :
        Fintype.card (BoundedWord Bool B) ≤ Fintype.card (Cslib.BitString (B + 1)))).some.injective
    (p.alice x)
  rw [hinv]
  cases p.bob (p.alice x) q <;> rfl

/-- Zero-error bridge to `CslibFrontier`: for any Boolean function `f : X → Q → Bool`, its
deterministic two-party communication complexity `Cslib.Communication.Protocol.ecomplexityFun f`
is at most the zero-error Context Generation bit budget of `booleanGame f` plus `2`. -/
theorem cslib_protocol_ecomplexityFun_le_minGenBudgetOblivious (f : X → Q → Bool) :
    Cslib.Communication.Protocol.ecomplexityFun f ≤
      (booleanGame f).minGenBudgetOblivious Bool 0 + 2 := by
  rw [gen_equiv_oneWay_oblivious]
  cases h : (booleanGame f).inducedProblem.complexity Bool 0 using ENat.recTopCoe with
  | top => simp
  | coe B =>
    obtain ⟨π, hπ⟩ := OneWayProblem.complexity_le_natCast_iff.mp h.le
    obtain ⟨p, hp⟩ := π.support_nonempty
    have hrun : p.toCslibProtocol.run = f := by
      funext x q
      rw [p.run_toCslibProtocol]
      have herr0 : (booleanGame f).inducedProblem.detError p x q = 0 :=
        pmf_eq_zero_of_tsum_mul_le_zero π
          (fun p' => (booleanGame f).inducedProblem.detError_nonneg p' x q)
          (fun p' => (booleanGame f).inducedProblem.detError_le_one p' x q)
          (hπ x q) hp
      rw [OneWayProblem.detError_eq, OneWayProblem.err_eq,
        ContextGenerationGame.inducedProblem_val, ← ContextGenerationGame.err_eq] at herr0
      exact (booleanGame_err_eq_zero_iff f x q (p.run x q)).mp herr0
    exact (Cslib.Communication.Protocol.ecomplexityFun_le_depth hrun).trans
      (by exact_mod_cast p.depth_toCslibProtocol_le)

end CslibBridge

end Papers.arxiv_2608_01326
