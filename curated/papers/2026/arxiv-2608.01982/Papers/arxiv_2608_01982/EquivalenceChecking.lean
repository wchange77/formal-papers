module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jort van Leenen, Tobias Kappé, "Octopus:
   Practical Equivalence Checking of P4 Packet Parsers", arXiv:2608.01982,
   https://arxiv.org/abs/2608.01982, DOI: https://doi.org/10.1007/978-3-032-32519-8_11. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01982.ParserExamples
public import Papers.arxiv_2608_01982.SymbolicTransitions

/-!
# Symbolic Bisimulation Equivalence Checking, Certificate Validation, and Completeness

This module formalizes certificate validation, the symbolic leap-bisimulation equivalence-checking
worklist algorithm over template-guarded formulas (TGFs), its lexicographic finite-model termination
proof, counterexample packet extraction, soundness and completeness, store-filtered equivalence
checking, and certified concrete parser equivalences and counterexamples in Lean with standard
axioms, following Jort van Leenen and Tobias Kappé, *Octopus: Practical Equivalence Checking of P4
Packet Parsers* (`arXiv:2608.01982`).

Given two loop-free/positive-consumption P4 packet parsers `P₁` and `P₂`, equivalence checking
iteratively explores reachable TGFs from the initial symbolic pair
$\langle \mathsf{start}, \mathsf{start}, 0, 0, \top \rangle$, pruning any TGF whose formula is
semantically entailed by the disjunction of previously discovered or queued TGFs sharing the same
template, failing with a counterexample when acceptance coherence is violated, and otherwise
expanding symbolic leap-step successors via `succTGFs`. Every non-pruned iteration strictly grows
the finite set of concrete configuration pairs modeled by the accumulated certificate `K`, while
every pruned iteration shrinks the worklist `W`, guaranteeing termination.

## Main declarations

- `Papers.«arxiv-2608.01982».IsValidCertificate`,
  `Papers.«arxiv-2608.01982».isLeapBisimulation_denoteTGFSet_of_isValidCertificate`,
  `Papers.«arxiv-2608.01982».exists_bisimulation_of_isValidCertificate`,
  `Papers.«arxiv-2608.01982».accepts_eq_of_isValidCertificate`,
  `Papers.«arxiv-2608.01982».acceptedByAnyStore_eq_of_isValidCertificate`: syntactic TGF
  certificate validation, computable decision procedure, and soundness for leap bisimulations and
  packet language equivalence.
- `Papers.«arxiv-2608.01982».BisimResult`, `Papers.«arxiv-2608.01982».PopChoice`,
  `Papers.«arxiv-2608.01982».defaultPop`,
  `Papers.«arxiv-2608.01982».card_denoteTGFFinset_lt_insert_of_not_entails`,
  `Papers.«arxiv-2608.01982».card_sdiff_denoteTGFFinset_insert_lt_of_not_entails`,
  `Papers.«arxiv-2608.01982».bisimLoop`, `Papers.«arxiv-2608.01982».bisimLoopFrom`,
  `Papers.«arxiv-2608.01982».checkEquivalenceWith`, `Papers.«arxiv-2608.01982».checkEquivalence`:
  symbolic bisimulation worklist algorithm and lexicographic configuration-growth termination.
- `Papers.«arxiv-2608.01982».bisimLoopFrom_equivalent_sound`,
  `Papers.«arxiv-2608.01982».bisimLoopFrom_counterexample_sound`,
  `Papers.«arxiv-2608.01982».bisimLoopFrom_equivalent_iff`,
  `Papers.«arxiv-2608.01982».isValidCertificate_of_checkEquivalence`,
  `Papers.«arxiv-2608.01982».exists_separating_packet_of_checkEquivalence`,
  `Papers.«arxiv-2608.01982».checkEquivalence_equivalent_iff`,
  `Papers.«arxiv-2608.01982».exists_isValidCertificate_iff`: worklist containment characterization,
  counterexample packet extraction, certificate generation soundness, and full completeness.
- `Papers.«arxiv-2608.01982».IsFilteredCoherent`,
  `Papers.«arxiv-2608.01982».IsValidFilteredCertificate`,
  `Papers.«arxiv-2608.01982».checkFilteredEquivalence`,
  `Papers.«arxiv-2608.01982».checkFilteredEquivalence_equivalent_iff`,
  `Papers.«arxiv-2608.01982».exists_isValidFilteredCertificate_iff`: refined store-filtered
  coherence checking and its soundness and completeness.
- `Papers.«arxiv-2608.01982».exampleParser_refactored_certified`,
  `Papers.«arxiv-2608.01982».exampleParser_self_certified`,
  `Papers.«arxiv-2608.01982».uninitDependentParser_self_counterexample`,
  `Papers.«arxiv-2608.01982».strictFilter_lenientFilter_unfiltered_counterexample`,
  `Papers.«arxiv-2608.01982».strictFilter_lenientFilter_filtered_certified`,
  `Papers.«arxiv-2608.01982».parseHeader_parseField_certified`,
  `Papers.«arxiv-2608.01982».parseComplexFanoutOne_parseHeader_certified`: end-to-end equivalence
  certificates and counterexamples on concrete P4 parsers and Whippersnapper parser families.

## Source correspondence

- Symbolic bisimulation worklist algorithm (`algo:bisim`), termination via configuration growth,
  counterexample extraction from SMT models, certificate validation, and worklist containment:
  Section 4, Algorithm 1 and pp. 7–9 (lines 224–328) of `arXiv:2608.01982`.
- Refined coherence modulo downstream external filtering, uninitialized-store sensitivity under
  self-comparison, and Whippersnapper cross-family equivalences (`parse-field`, `parse-header`,
  `parse-complex`): Section 5, pp. 11–12 (lines 396–442) of `arXiv:2608.01982`.
-/

@[expose] public section

namespace Papers.arxiv_2608_01982

/-! ### 1. Same-template entailment bridges and certificate validation -/

/-- Semantic entailment of `γ.formula` by `disjSameTemplate P₁ P₂ S γ.template` implies that every
concrete configuration pair modeled by `γ` belongs to `denoteTGFSet P₁ P₂ S`. -/
theorem denoteTGFSet_of_entails_disjSameTemplate {P₁ P₂ : P4Parser} {S : Finset (TGF P₁ P₂)}
    {γ : TGF P₁ P₂}
    (hent : Formula.Entails P₁.headerSize P₂.headerSize γ.nLeft γ.nRight
      γ.formula (disjSameTemplate P₁ P₂ S γ.template))
    {c₁ : P₁.Config} {c₂ : P₂.Config} (hmod : γ.Models c₁ c₂) :
    denoteTGFSet P₁ P₂ S c₁ c₂ := by
  rcases (TGF.models_iff γ c₁ c₂).mp hmod with ⟨hq₁, hq₂, hn₁, hn₂, hsat⟩
  have hdisj := (Formula.entails_iff.mp hent) c₁.store ⟨c₁.buf, hn₁⟩ c₂.store ⟨c₂.buf, hn₂⟩ hsat
  rcases (sat_disjSameTemplate_iff P₁ P₂ S γ.template c₁.store c₁.buf c₂.store c₂.buf).mp hdisj
    with ⟨γ', hγ'S, hτ, hsat'⟩
  have hq₁' : γ'.qLeft = γ.qLeft := by rw [← TGF.template_qLeft γ', ← TGF.template_qLeft γ, hτ]
  have hq₂' : γ'.qRight = γ.qRight := by rw [← TGF.template_qRight γ', ← TGF.template_qRight γ, hτ]
  have hn₁' : γ'.nLeft = γ.nLeft := by rw [← TGF.template_nLeft γ', ← TGF.template_nLeft γ, hτ]
  have hn₂' : γ'.nRight = γ.nRight := by rw [← TGF.template_nRight γ', ← TGF.template_nRight γ, hτ]
  exact (denoteTGFSet_iff P₁ P₂ S c₁ c₂).mpr ⟨γ', hγ'S, (TGF.models_iff γ' c₁ c₂).mpr
    ⟨hq₁.trans hq₁'.symm, hq₂.trans hq₂'.symm, hn₁.trans hn₁'.symm, hn₂.trans hn₂'.symm, hsat'⟩⟩

/-- For any valid TGF `γ`, `γ.formula` entails `disjSameTemplate P₁ P₂ S γ.template` if and only if
every concrete configuration pair modeled by `γ` lies in `denoteTGFSet P₁ P₂ S`. -/
theorem entails_disjSameTemplate_iff_models_imp_denoteTGFSet {P₁ P₂ : P4Parser}
    {S : Finset (TGF P₁ P₂)} {γ : TGF P₁ P₂} (hγ : γ.IsValid) :
    Formula.Entails P₁.headerSize P₂.headerSize γ.nLeft γ.nRight
        γ.formula (disjSameTemplate P₁ P₂ S γ.template) ↔
      ∀ (c₁ : P₁.Config) (c₂ : P₂.Config), γ.Models c₁ c₂ → denoteTGFSet P₁ P₂ S c₁ c₂ := by
  refine ⟨fun hent _ _ hmod ↦ denoteTGFSet_of_entails_disjSameTemplate hent hmod, fun himp ↦ ?_⟩
  rcases (TGF.isValid_iff γ).mp hγ with ⟨hcap₁, hcap₂⟩
  rw [Formula.entails_iff]
  intro s₁ w₁ s₂ w₂ hsat
  let c₁ : P₁.Config := ⟨γ.qLeft, s₁, w₁.1, w₁.2.symm ▸ hcap₁⟩
  let c₂ : P₂.Config := ⟨γ.qRight, s₂, w₂.1, w₂.2.symm ▸ hcap₂⟩
  have hmod : γ.Models c₁ c₂ := (TGF.models_iff γ c₁ c₂).mpr ⟨rfl, rfl, w₁.2, w₂.2, hsat⟩
  rcases (denoteTGFSet_iff P₁ P₂ S c₁ c₂).mp (himp c₁ c₂ hmod) with ⟨γ', hγ'S, hmod'⟩
  have hτ : γ'.template = γ.template := by
    rw [TGF.template_eq_of_models hmod', TGF.template_def]
    exact Template.ext rfl rfl w₁.2 w₂.2
  exact (sat_disjSameTemplate_iff P₁ P₂ S γ.template s₁ w₁.1 s₂ w₂.1).mpr
    ⟨γ', hγ'S, hτ, ((TGF.models_iff γ' c₁ c₂).mp hmod').2.2.2.2⟩

/-- A finite set `K` of template-guarded formulas is a valid symbolic equivalence certificate for
`P₁` and `P₂` if every `γ ∈ K` satisfies buffer-capacity validity, (1) `initTGF P₁ P₂ ∈ K`,
(2) every `γ ∈ K` agrees on whether its left and right control states equal `accept`, and
(3) every symbolic leap successor `σ ∈ succTGFs P₁ P₂ γ` has its formula entailed by the
disjunction of formulas in `K` sharing template `σ.template`. -/
def IsValidCertificate (P₁ P₂ : P4Parser) (K : Finset (TGF P₁ P₂)) : Prop :=
  (∀ γ ∈ K, γ.IsValid) ∧
    initTGF P₁ P₂ ∈ K ∧
    (∀ γ ∈ K, (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept)) ∧
    (∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
      Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
        σ.formula (disjSameTemplate P₁ P₂ K σ.template))

theorem isValidCertificate_def (P₁ P₂ : P4Parser) (K : Finset (TGF P₁ P₂)) :
    IsValidCertificate P₁ P₂ K =
      ((∀ γ ∈ K, γ.IsValid) ∧
        initTGF P₁ P₂ ∈ K ∧
        (∀ γ ∈ K, (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept)) ∧
        (∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
          Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
            σ.formula (disjSameTemplate P₁ P₂ K σ.template))) := rfl

theorem isValidCertificate_iff {P₁ P₂ : P4Parser} {K : Finset (TGF P₁ P₂)} :
    IsValidCertificate P₁ P₂ K ↔
      (∀ γ ∈ K, γ.IsValid) ∧
        initTGF P₁ P₂ ∈ K ∧
        (∀ γ ∈ K, (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept)) ∧
        (∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
          Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
            σ.formula (disjSameTemplate P₁ P₂ K σ.template)) := Iff.rfl

/-- Computable decision procedure for `IsValidCertificate` over finite stores and fixed-width bit
buffers. -/
instance instDecidableIsValidCertificate (P₁ P₂ : P4Parser) (K : Finset (TGF P₁ P₂)) :
    Decidable (IsValidCertificate P₁ P₂ K) :=
  decidable_of_iff
    ((∀ γ ∈ K, γ.IsValid) ∧
      initTGF P₁ P₂ ∈ K ∧
      (∀ γ ∈ K, (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept)) ∧
      (∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
        ∀ (s₁ : Store P₁.Header P₁.headerSize) (w₁ : { v : List Bool // v.length = σ.nLeft })
          (s₂ : Store P₂.Header P₂.headerSize) (w₂ : { v : List Bool // v.length = σ.nRight }),
          σ.formula.Sat s₁ w₁.1 s₂ w₂.1 →
            ∃ γ' ∈ K, γ'.template = σ.template ∧ γ'.formula.Sat s₁ w₁.1 s₂ w₂.1))
    (by
      rw [isValidCertificate_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun _ _ ↦ forall₂_congr fun σ _ ↦ ?_
      rw [Formula.entails_iff]
      exact forall_congr' fun s₁ ↦ forall_congr' fun w₁ ↦ forall_congr' fun s₂ ↦
        forall_congr' fun w₂ ↦ imp_congr_right fun _ ↦
          (sat_disjSameTemplate_iff P₁ P₂ K σ.template s₁ w₁.1 s₂ w₂.1).symm)

private theorem isLeapBisimulation_denoteTGFSet_of_closed {P₁ P₂ : P4Parser}
    {K : Finset (TGF P₁ P₂)} (hval : ∀ γ ∈ K, γ.IsValid)
    (hcoh : ∀ γ ∈ K, (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept))
    (hcov : ∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
      Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
        σ.formula (disjSameTemplate P₁ P₂ K σ.template)) :
    IsLeapBisimulation P₁ P₂ (denoteTGFSet P₁ P₂ K) := by
  rw [isLeapBisimulation_iff]
  intro c₁ c₂ hden
  rcases (denoteTGFSet_iff P₁ P₂ K c₁ c₂).mp hden with ⟨γ, hγK, hmod⟩
  rcases (TGF.models_iff γ c₁ c₂).mp hmod with ⟨hq₁, hq₂, hn₁, hn₂, _⟩
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rw [P₁.mem_acceptConfigs_iff, P₂.mem_acceptConfigs_iff, hq₁, hq₂]
    exact hcoh γ hγK
  · have hu' : u.length = leapLen P₁ P₂ γ.qLeft γ.nLeft γ.qRight γ.nRight := by
      rwa [hq₁, hn₁, hq₂, hn₂] at hu
    rcases (exists_succTGFs_models_iff (hval γ hγK)
      (P₁.toDetAutomaton.evalFrom c₁ u) (P₂.toDetAutomaton.evalFrom c₂ u)).mpr
      ⟨c₁, c₂, hmod, u, hu', rfl, rfl⟩ with ⟨σ, hσ, hσmod⟩
    exact denoteTGFSet_of_entails_disjSameTemplate (hcov γ hγK σ hσ) hσmod

/-- Soundness of certificate validation: the configuration-pair denotation of any valid certificate
`K` is a leap bisimulation between `P₁` and `P₂`. -/
theorem isLeapBisimulation_denoteTGFSet_of_isValidCertificate {P₁ P₂ : P4Parser}
    {K : Finset (TGF P₁ P₂)} (hcert : IsValidCertificate P₁ P₂ K) :
    IsLeapBisimulation P₁ P₂ (denoteTGFSet P₁ P₂ K) :=
  isLeapBisimulation_denoteTGFSet_of_closed hcert.1 hcert.2.2.1 hcert.2.2.2

/-- Every valid certificate `K` induces a one-bit `IsBisimulation` relating all pairs of initial
configurations across arbitrary uninitialized stores. -/
theorem exists_bisimulation_of_isValidCertificate {P₁ P₂ : P4Parser}
    {K : Finset (TGF P₁ P₂)} (hcert : IsValidCertificate P₁ P₂ K) :
    ∃ R : P₁.Config → P₂.Config → Prop,
      IsBisimulation P₁.toDetAutomaton P₂.toDetAutomaton R ∧
      ∀ s₁ s₂, R (P₁.initConfig s₁) (P₂.initConfig s₂) :=
  ⟨leapClosure P₁ P₂ (denoteTGFSet P₁ P₂ K),
    isBisimulation_leapClosure (isLeapBisimulation_denoteTGFSet_of_isValidCertificate hcert),
    fun s₁ s₂ ↦ sub_leapClosure ((denoteTGFSet_iff P₁ P₂ K _ _).mpr
      ⟨initTGF P₁ P₂, hcert.2.1, initTGF_models_initConfig P₁ P₂ s₁ s₂⟩)⟩

/-- Soundness of certificate validation for universal initial-store language equality. -/
theorem accepts_eq_of_isValidCertificate {P₁ P₂ : P4Parser} {K : Finset (TGF P₁ P₂)}
    (hcert : IsValidCertificate P₁ P₂ K) :
    ∀ s₁ s₂, (P₁.toDFA s₁).accepts = (P₂.toDFA s₂).accepts := fun s₁ s₂ ↦
  accepts_eq_of_isLeapBisimulation
    (isLeapBisimulation_denoteTGFSet_of_isValidCertificate hcert)
    ((denoteTGFSet_iff P₁ P₂ K _ _).mpr
      ⟨initTGF P₁ P₂, hcert.2.1, initTGF_models_initConfig P₁ P₂ s₁ s₂⟩)

/-- Soundness of certificate validation for the union of languages accepted across all initial
stores. -/
theorem acceptedByAnyStore_eq_of_isValidCertificate {P₁ P₂ : P4Parser} {K : Finset (TGF P₁ P₂)}
    (hcert : IsValidCertificate P₁ P₂ K) :
    P₁.acceptedByAnyStore = P₂.acceptedByAnyStore :=
  acceptedByAnyStore_eq_of_isLeapBisimulation
    (isLeapBisimulation_denoteTGFSet_of_isValidCertificate hcert)
    (fun s₁ s₂ ↦ (denoteTGFSet_iff P₁ P₂ K _ _).mpr
      ⟨initTGF P₁ P₂, hcert.2.1, initTGF_models_initConfig P₁ P₂ s₁ s₂⟩)

/-! ### 2. Symbolic bisimulation worklist algorithm and lexicographic termination -/

/-- Outcome of symbolic bisimulation equivalence checking: either a finite certificate `cert` of
TGFs or a counterexample TGF `bad` witnessing acceptance disagreement. -/
inductive BisimResult (P₁ P₂ : P4Parser) : Type where
  /-- Equivalence established with symbolic bisimulation certificate `cert`. -/
  | equivalent (cert : Finset (TGF P₁ P₂))
  /-- Non-equivalence witnessed by a reachable TGF `bad` violating acceptance coherence. -/
  | counterexample (bad : TGF P₁ P₂)
  deriving DecidableEq

/-- Worklist selection policy choosing an element from any nonempty finite worklist of TGFs. -/
abbrev PopChoice (P₁ P₂ : P4Parser) : Type :=
  (W : Finset (TGF P₁ P₂)) → W.Nonempty → { γ : TGF P₁ P₂ // γ ∈ W }

/-- Default classical worklist selection policy choosing an element of `W`. -/
noncomputable def defaultPop (P₁ P₂ : P4Parser) : PopChoice P₁ P₂ :=
  fun _ hW ↦ ⟨hW.choose, hW.choose_spec⟩

theorem defaultPop_def (P₁ P₂ : P4Parser) (W : Finset (TGF P₁ P₂)) (hW : W.Nonempty) :
    defaultPop P₁ P₂ W hW = ⟨hW.choose, hW.choose_spec⟩ := rfl

/-- Any valid TGF `γ` whose formula is not entailed by `disjSameTemplate P₁ P₂ S γ.template` admits
a concrete configuration pair `(c₁, c₂)` modeled by `γ` outside `denoteTGFSet P₁ P₂ S`. -/
theorem exists_models_not_denoteTGFSet_of_not_entails {P₁ P₂ : P4Parser}
    {S : Finset (TGF P₁ P₂)} {γ : TGF P₁ P₂} (hγ : γ.IsValid)
    (hnot : ¬ Formula.Entails P₁.headerSize P₂.headerSize γ.nLeft γ.nRight
      γ.formula (disjSameTemplate P₁ P₂ S γ.template)) :
    ∃ (c₁ : P₁.Config) (c₂ : P₂.Config),
      γ.Models c₁ c₂ ∧ ¬ denoteTGFSet P₁ P₂ S c₁ c₂ := by
  rw [entails_disjSameTemplate_iff_models_imp_denoteTGFSet hγ] at hnot
  push Not at hnot
  exact hnot

/-- Strict configuration-count growth on every non-pruned loop iteration: when a valid TGF `γ` is
not entailed by the same-template disjunction over `K ∪ W'`, inserting `γ` into `K` strictly
increases the cardinality of `denoteTGFFinset P₁ P₂ K`. -/
theorem card_denoteTGFFinset_lt_insert_of_not_entails {P₁ P₂ : P4Parser}
    {K W' : Finset (TGF P₁ P₂)} {γ : TGF P₁ P₂} (hγ : γ.IsValid)
    (hnot : ¬ Formula.Entails P₁.headerSize P₂.headerSize γ.nLeft γ.nRight
      γ.formula (disjSameTemplate P₁ P₂ (K ∪ W') γ.template)) :
    (denoteTGFFinset P₁ P₂ K).card < (denoteTGFFinset P₁ P₂ (insert γ K)).card := by
  rcases exists_models_not_denoteTGFSet_of_not_entails hγ hnot with ⟨c₁, c₂, hmod, hnotKW'⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro p hp
    rcases (mem_denoteTGFFinset_iff P₁ P₂ K p).mp hp with ⟨δ, hδK, hδmod⟩
    exact (mem_denoteTGFFinset_iff P₁ P₂ (insert γ K) p).mpr
      ⟨δ, Finset.mem_insert_of_mem hδK, hδmod⟩
  · intro heq
    have hmem : (c₁, c₂) ∈ denoteTGFFinset P₁ P₂ (insert γ K) :=
      (mem_denoteTGFFinset_iff P₁ P₂ (insert γ K) (c₁, c₂)).mpr
        ⟨γ, Finset.mem_insert_self γ K, hmod⟩
    rw [← heq, mem_denoteTGFFinset_iff] at hmem
    rcases hmem with ⟨δ, hδK, hδmod⟩
    exact hnotKW' ((denoteTGFSet_iff P₁ P₂ (K ∪ W') c₁ c₂).mpr
      ⟨δ, Finset.mem_union_left W' hδK, hδmod⟩)

/-- Complement decrease of unmodeled configuration pairs: every non-pruned insertion of `γ` into
`K` strictly decreases `(Finset.univ \ denoteTGFFinset P₁ P₂ K).card`. -/
theorem card_sdiff_denoteTGFFinset_insert_lt_of_not_entails {P₁ P₂ : P4Parser}
    {K W' : Finset (TGF P₁ P₂)} {γ : TGF P₁ P₂} (hγ : γ.IsValid)
    (hnot : ¬ Formula.Entails P₁.headerSize P₂.headerSize γ.nLeft γ.nRight
      γ.formula (disjSameTemplate P₁ P₂ (K ∪ W') γ.template)) :
    (Finset.univ \ denoteTGFFinset P₁ P₂ (insert γ K)).card <
      (Finset.univ \ denoteTGFFinset P₁ P₂ K).card := by
  rcases exists_models_not_denoteTGFSet_of_not_entails hγ hnot with ⟨c₁, c₂, hmod, hnotKW'⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro p hp
    rw [Finset.mem_sdiff, mem_denoteTGFFinset_iff] at hp ⊢
    exact ⟨hp.1, fun ⟨δ, hδK, hδmod⟩ ↦ hp.2 ⟨δ, Finset.mem_insert_of_mem hδK, hδmod⟩⟩
  · intro heq
    have hmemK : (c₁, c₂) ∈ Finset.univ \ denoteTGFFinset P₁ P₂ K := by
      rw [Finset.mem_sdiff, mem_denoteTGFFinset_iff]
      exact ⟨Finset.mem_univ _, fun ⟨δ, hδK, hδmod⟩ ↦
        hnotKW' ((denoteTGFSet_iff P₁ P₂ (K ∪ W') c₁ c₂).mpr
          ⟨δ, Finset.mem_union_left W' hδK, hδmod⟩)⟩
    rw [← heq, Finset.mem_sdiff, mem_denoteTGFFinset_iff] at hmemK
    exact hmemK.2 ⟨γ, Finset.mem_insert_self γ K, hmod⟩

/-- Symbolic bisimulation worklist loop over template-guarded formulas, parameterized by worklist
pop choice `pop`, active worklist `W`, and accumulated candidate certificate `K`. Terminates under
the lexicographic measure `((Finset.univ \ denoteTGFFinset P₁ P₂ K).card, W.card)`. -/
noncomputable def bisimLoop (P₁ P₂ : P4Parser) (pop : PopChoice P₁ P₂)
    (W K : Finset (TGF P₁ P₂)) (hW : ∀ γ ∈ W, γ.IsValid) : BisimResult P₁ P₂ :=
  if hne : W.Nonempty then
    let γ := (pop W hne).1
    let W' := W.erase γ
    if Formula.Entails P₁.headerSize P₂.headerSize γ.nLeft γ.nRight
        γ.formula (disjSameTemplate P₁ P₂ (K ∪ W') γ.template) then
      bisimLoop P₁ P₂ pop W' K (fun _ h ↦ hW _ (Finset.mem_of_mem_erase h))
    else if ¬ (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept) then
      .counterexample γ
    else
      bisimLoop P₁ P₂ pop (W' ∪ succTGFs P₁ P₂ γ) (insert γ K) (fun _ h ↦
        (Finset.mem_union.mp h).elim (fun h' ↦ hW _ (Finset.mem_of_mem_erase h'))
          (isValid_of_mem_succTGFs (hW γ (pop W hne).2)))
  else
    .equivalent K
termination_by ((Finset.univ \ denoteTGFFinset P₁ P₂ K).card, W.card)
decreasing_by
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem (pop W hne).2)
  · exact Prod.Lex.left _ _
      (card_sdiff_denoteTGFFinset_insert_lt_of_not_entails (hW _ (pop W hne).2) ‹_›)

/-- Runs the symbolic bisimulation worklist algorithm from an arbitrary initial worklist `W₀` and
empty certificate `∅`, checking whether `W₀` is contained in a symbolic leap bisimulation. -/
noncomputable def bisimLoopFrom (P₁ P₂ : P4Parser) (pop : PopChoice P₁ P₂)
    (W₀ : Finset (TGF P₁ P₂)) (hW₀ : ∀ γ ∈ W₀, γ.IsValid) : BisimResult P₁ P₂ :=
  bisimLoop P₁ P₂ pop W₀ ∅ hW₀

theorem bisimLoopFrom_def (P₁ P₂ : P4Parser) (pop : PopChoice P₁ P₂)
    (W₀ : Finset (TGF P₁ P₂)) (hW₀ : ∀ γ ∈ W₀, γ.IsValid) :
    bisimLoopFrom P₁ P₂ pop W₀ hW₀ = bisimLoop P₁ P₂ pop W₀ ∅ hW₀ := rfl

/-- Symbolic parser equivalence checker parameterized by worklist selection policy `pop`, starting
from `{initTGF P₁ P₂}`. -/
noncomputable def checkEquivalenceWith (P₁ P₂ : P4Parser) (pop : PopChoice P₁ P₂) :
    BisimResult P₁ P₂ :=
  bisimLoopFrom P₁ P₂ pop {initTGF P₁ P₂} (fun γ hγ ↦ by
    rw [Finset.mem_singleton] at hγ; subst hγ; exact isValid_initTGF P₁ P₂)

theorem checkEquivalenceWith_def (P₁ P₂ : P4Parser) (pop : PopChoice P₁ P₂) :
    checkEquivalenceWith P₁ P₂ pop =
      bisimLoopFrom P₁ P₂ pop {initTGF P₁ P₂} (fun γ hγ ↦ by
        rw [Finset.mem_singleton] at hγ; subst hγ; exact isValid_initTGF P₁ P₂) := rfl

/-- Symbolic parser equivalence checker instantiating `checkEquivalenceWith` with `defaultPop`. -/
noncomputable def checkEquivalence (P₁ P₂ : P4Parser) : BisimResult P₁ P₂ :=
  checkEquivalenceWith P₁ P₂ (defaultPop P₁ P₂)

theorem checkEquivalence_def (P₁ P₂ : P4Parser) :
    checkEquivalence P₁ P₂ = checkEquivalenceWith P₁ P₂ (defaultPop P₁ P₂) := rfl

/-! ### 3. Worklist containment, counterexample extraction, and completeness -/

private theorem denoteTGFSet_mono {P₁ P₂ : P4Parser} {S₁ S₂ : Finset (TGF P₁ P₂)}
    (hsub : S₁ ⊆ S₂) : denoteTGFSet P₁ P₂ S₁ ≤ denoteTGFSet P₁ P₂ S₂ := fun c₁ c₂ h ↦ by
  rcases (denoteTGFSet_iff P₁ P₂ S₁ c₁ c₂).mp h with ⟨γ, hγ, hmod⟩
  exact (denoteTGFSet_iff P₁ P₂ S₂ c₁ c₂).mpr ⟨γ, hsub hγ, hmod⟩

private theorem denoteTGFSet_union_le_of_entails {P₁ P₂ : P4Parser}
    {W K : Finset (TGF P₁ P₂)} {γ : TGF P₁ P₂}
    (hent : Formula.Entails P₁.headerSize P₂.headerSize γ.nLeft γ.nRight
      γ.formula (disjSameTemplate P₁ P₂ (K ∪ W.erase γ) γ.template)) :
    denoteTGFSet P₁ P₂ (K ∪ W) ≤ denoteTGFSet P₁ P₂ (K ∪ W.erase γ) := by
  intro c₁ c₂ h
  rcases (denoteTGFSet_iff P₁ P₂ (K ∪ W) c₁ c₂).mp h with ⟨δ, hδ, hmod⟩
  rcases Finset.mem_union.mp hδ with hδK | hδW
  · exact (denoteTGFSet_iff P₁ P₂ _ c₁ c₂).mpr ⟨δ, Finset.mem_union_left _ hδK, hmod⟩
  · by_cases heq : δ = γ
    · subst heq; exact denoteTGFSet_of_entails_disjSameTemplate hent hmod
    · exact (denoteTGFSet_iff P₁ P₂ _ c₁ c₂).mpr
        ⟨δ, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, hδW⟩), hmod⟩

private theorem subset_expand {P₁ P₂ : P4Parser} (W K : Finset (TGF P₁ P₂)) (γ : TGF P₁ P₂) :
    K ∪ W ⊆ insert γ K ∪ (W.erase γ ∪ succTGFs P₁ P₂ γ) := by
  intro δ hδ
  rcases Finset.mem_union.mp hδ with hδK | hδW
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hδK)
  · by_cases heq : δ = γ
    · subst heq; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq, hδW⟩))

private theorem succ_models_imp_expand {P₁ P₂ : P4Parser} {W K : Finset (TGF P₁ P₂)}
    {γ : TGF P₁ P₂}
    (hsucc : ∀ δ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ δ,
      ∀ c₁ c₂, σ.Models c₁ c₂ → denoteTGFSet P₁ P₂ (K ∪ W) c₁ c₂) :
    ∀ δ ∈ insert γ K, ∀ σ ∈ succTGFs P₁ P₂ δ,
      ∀ c₁ c₂, σ.Models c₁ c₂ →
        denoteTGFSet P₁ P₂ (insert γ K ∪ (W.erase γ ∪ succTGFs P₁ P₂ γ)) c₁ c₂ := by
  intro δ hδ σ hσ c₁ c₂ hmod
  rcases Finset.mem_insert.mp hδ with rfl | hδK
  · exact (denoteTGFSet_iff P₁ P₂ _ c₁ c₂).mpr
      ⟨σ, Finset.mem_union_right _ (Finset.mem_union_right _ hσ), hmod⟩
  · exact denoteTGFSet_mono (subset_expand W K γ) c₁ c₂ (hsucc δ hδK σ hσ c₁ c₂ hmod)

private theorem reachable_from_W₀_expand {P₁ P₂ : P4Parser} {W₀ W : Finset (TGF P₁ P₂)}
    {γ : TGF P₁ P₂} (hγW : γ ∈ W) (hγ : γ.IsValid)
    (hreach : ∀ δ ∈ W, ∀ c₁ c₂, δ.Models c₁ c₂ →
      ∃ d₁ d₂ pkt, denoteTGFSet P₁ P₂ W₀ d₁ d₂ ∧
        P₁.toDetAutomaton.evalFrom d₁ pkt = c₁ ∧ P₂.toDetAutomaton.evalFrom d₂ pkt = c₂) :
    ∀ δ ∈ W.erase γ ∪ succTGFs P₁ P₂ γ, ∀ c₁' c₂', δ.Models c₁' c₂' →
      ∃ d₁ d₂ pkt, denoteTGFSet P₁ P₂ W₀ d₁ d₂ ∧
        P₁.toDetAutomaton.evalFrom d₁ pkt = c₁' ∧ P₂.toDetAutomaton.evalFrom d₂ pkt = c₂' := by
  intro δ hδ c₁' c₂' hmod'
  rcases Finset.mem_union.mp hδ with hδW' | hδsucc
  · exact hreach δ (Finset.mem_of_mem_erase hδW') c₁' c₂' hmod'
  · rcases (exists_succTGFs_models_iff hγ c₁' c₂').mp ⟨δ, hδsucc, hmod'⟩
      with ⟨c₁, c₂, hmod, z, _, rfl, rfl⟩
    rcases hreach γ hγW c₁ c₂ hmod with ⟨d₁, d₂, pkt₀, h₀, hev₁, hev₂⟩
    refine ⟨d₁, d₂, pkt₀ ++ z, h₀, ?_, ?_⟩
    · rw [DetAutomaton.evalFrom_append, hev₁]
    · rw [DetAutomaton.evalFrom_append, hev₂]

private theorem initTGF_models_iff_eq_initConfig {P₁ P₂ : P4Parser}
    (c₁ : P₁.Config) (c₂ : P₂.Config) :
    (initTGF P₁ P₂).Models c₁ c₂ ↔
      c₁ = P₁.initConfig c₁.store ∧ c₂ = P₂.initConfig c₂.store := by
  rw [TGF.models_iff, initTGF_qLeft, initTGF_qRight, initTGF_nLeft, initTGF_nRight,
    initTGF_formula, Formula.sat_top, and_true]
  refine ⟨fun ⟨hq₁, hq₂, hb₁, hb₂⟩ ↦ ⟨P4Parser.Config.ext ?_ rfl ?_, P4Parser.Config.ext ?_ rfl ?_⟩,
    fun ⟨hc₁, hc₂⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hq₁, P₁.initConfig_state]
  · rw [List.length_eq_zero_iff.mp hb₁, P₁.initConfig_buf]
  · rw [hq₂, P₂.initConfig_state]
  · rw [List.length_eq_zero_iff.mp hb₂, P₂.initConfig_buf]
  · conv_lhs => rw [hc₁]
    exact P₁.initConfig_state _
  · conv_lhs => rw [hc₂]
    exact P₂.initConfig_state _
  · conv_lhs => rw [hc₁]
    rw [P₁.initConfig_buf]; rfl
  · conv_lhs => rw [hc₂]
    rw [P₂.initConfig_buf]; rfl

private theorem not_entails_initTGF_empty (P₁ P₂ : P4Parser) :
    ¬ Formula.Entails P₁.headerSize P₂.headerSize (initTGF P₁ P₂).nLeft (initTGF P₁ P₂).nRight
        (initTGF P₁ P₂).formula (disjSameTemplate P₁ P₂ ∅ (initTGF P₁ P₂).template) := by
  intro hent
  have hden := denoteTGFSet_of_entails_disjSameTemplate hent
    (initTGF_models_initConfig P₁ P₂ (Store.default _ _) (Store.default _ _))
  rcases (denoteTGFSet_iff P₁ P₂ ∅ _ _).mp hden with ⟨_, hmem, _⟩
  exact Finset.notMem_empty _ hmem

private theorem subset_of_bisimLoop_equivalent {P₁ P₂ : P4Parser} (pop : PopChoice P₁ P₂)
    (W K : Finset (TGF P₁ P₂)) (hW : ∀ γ ∈ W, γ.IsValid) {K' : Finset (TGF P₁ P₂)}
    (hres : bisimLoop P₁ P₂ pop W K hW = .equivalent K') : K ⊆ K' := by
  rw [bisimLoop] at hres
  split_ifs at hres with hne
  · dsimp only at hres
    split_ifs at hres with hent
    · exact subset_of_bisimLoop_equivalent pop _ K _ hres
    · exact (Finset.subset_insert _ K).trans (subset_of_bisimLoop_equivalent pop _ _ _ hres)
  · cases hres; exact Finset.Subset.rfl
termination_by ((Finset.univ \ denoteTGFFinset P₁ P₂ K).card, W.card)
decreasing_by
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem (pop W hne).2)
  · exact Prod.Lex.left _ _
      (card_sdiff_denoteTGFFinset_insert_lt_of_not_entails (hW _ (pop W hne).2) hent)

private theorem bisimLoop_spec {P₁ P₂ : P4Parser} (pop : PopChoice P₁ P₂)
    (W₀ W K : Finset (TGF P₁ P₂)) (hW : ∀ γ ∈ W, γ.IsValid)
    (hK_valid : ∀ δ ∈ K, δ.IsValid)
    (hK_sat : ∀ δ ∈ K, ∃ c₁ c₂, δ.Models c₁ c₂)
    (hK_coh : ∀ δ ∈ K, (δ.qLeft = P₁.accept ↔ δ.qRight = P₂.accept))
    (hW₀_sub : denoteTGFSet P₁ P₂ W₀ ≤ denoteTGFSet P₁ P₂ (K ∪ W))
    (hK_succ : ∀ δ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ δ,
      ∀ c₁ c₂, σ.Models c₁ c₂ → denoteTGFSet P₁ P₂ (K ∪ W) c₁ c₂)
    (hW_reach : ∀ δ ∈ W, ∀ c₁ c₂, δ.Models c₁ c₂ →
      ∃ d₁ d₂ pkt, denoteTGFSet P₁ P₂ W₀ d₁ d₂ ∧
        P₁.toDetAutomaton.evalFrom d₁ pkt = c₁ ∧ P₂.toDetAutomaton.evalFrom d₂ pkt = c₂) :
    match bisimLoop P₁ P₂ pop W K hW with
    | .equivalent K' =>
        (∀ δ ∈ K', δ.IsValid) ∧
        (∀ δ ∈ K', ∃ c₁ c₂, δ.Models c₁ c₂) ∧
        (∀ δ ∈ K', (δ.qLeft = P₁.accept ↔ δ.qRight = P₂.accept)) ∧
        denoteTGFSet P₁ P₂ W₀ ≤ denoteTGFSet P₁ P₂ K' ∧
        (∀ δ ∈ K', ∀ σ ∈ succTGFs P₁ P₂ δ,
          Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
            σ.formula (disjSameTemplate P₁ P₂ K' σ.template))
    | .counterexample γ =>
        (∃ c₁ c₂, γ.Models c₁ c₂) ∧
        ¬ (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept) ∧
        ∃ d₁ d₂ pkt,
          denoteTGFSet P₁ P₂ W₀ d₁ d₂ ∧
          γ.Models (P₁.toDetAutomaton.evalFrom d₁ pkt) (P₂.toDetAutomaton.evalFrom d₂ pkt) ∧
          ¬ (pkt ∈ P₁.toDetAutomaton.acceptsFrom d₁ ↔ pkt ∈ P₂.toDetAutomaton.acceptsFrom d₂) := by
  rw [bisimLoop]
  split_ifs with hne
  · dsimp only
    split_ifs with hent hcoh
    · have hle := denoteTGFSet_union_le_of_entails (K := K) hent
      exact bisimLoop_spec pop W₀ (W.erase (pop W hne).1) K
        (fun _ h ↦ hW _ (Finset.mem_of_mem_erase h)) hK_valid hK_sat hK_coh (hW₀_sub.trans hle)
        (fun δ hδ σ hσ c₁ c₂ hm ↦ hle c₁ c₂ (hK_succ δ hδ σ hσ c₁ c₂ hm))
        (fun δ hδ ↦ hW_reach δ (Finset.mem_of_mem_erase hδ))
    · let γ := (pop W hne).1
      have hγW : γ ∈ W := (pop W hne).2
      have hγ : γ.IsValid := hW γ hγW
      rcases exists_models_not_denoteTGFSet_of_not_entails hγ hent with ⟨c₁, c₂, hmod, _⟩
      exact bisimLoop_spec pop W₀ (W.erase γ ∪ succTGFs P₁ P₂ γ) (insert γ K)
        (fun _ h ↦ (Finset.mem_union.mp h).elim (fun h' ↦ hW _ (Finset.mem_of_mem_erase h'))
          (isValid_of_mem_succTGFs hγ))
        (fun δ hδ ↦ (Finset.mem_insert.mp hδ).elim (fun h ↦ h ▸ hγ) (hK_valid δ))
        (fun δ hδ ↦ (Finset.mem_insert.mp hδ).elim (fun h ↦ h ▸ ⟨c₁, c₂, hmod⟩) (hK_sat δ))
        (fun δ hδ ↦ (Finset.mem_insert.mp hδ).elim (fun h ↦ h ▸ hcoh) (hK_coh δ))
        (hW₀_sub.trans (denoteTGFSet_mono (subset_expand W K γ)))
        (succ_models_imp_expand hK_succ)
        (reachable_from_W₀_expand hγW hγ hW_reach)
    · let γ := (pop W hne).1
      have hγ : γ.IsValid := hW γ (pop W hne).2
      rcases exists_models_not_denoteTGFSet_of_not_entails hγ hent with ⟨c₁, c₂, hmod, _⟩
      rcases hW_reach γ (pop W hne).2 c₁ c₂ hmod with ⟨d₁, d₂, pkt, h₀, hev₁, hev₂⟩
      rcases (TGF.models_iff γ c₁ c₂).mp hmod with ⟨hq₁, hq₂, _, _, _⟩
      refine ⟨⟨c₁, c₂, hmod⟩, hcoh, d₁, d₂, pkt, h₀, by rwa [hev₁, hev₂], ?_⟩
      rw [DetAutomaton.mem_acceptsFrom_iff, DetAutomaton.mem_acceptsFrom_iff,
        hev₁, hev₂, P₁.toDetAutomaton_accept, P₂.toDetAutomaton_accept,
        P₁.mem_acceptConfigs_iff, P₂.mem_acceptConfigs_iff, hq₁, hq₂]
      exact hcoh
  · have hunion : K ∪ W = K := by rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.union_empty]
    refine ⟨hK_valid, hK_sat, hK_coh, hunion ▸ hW₀_sub, fun δ hδ σ hσ ↦ ?_⟩
    rw [entails_disjSameTemplate_iff_models_imp_denoteTGFSet
      (isValid_of_mem_succTGFs (hK_valid δ hδ) hσ)]
    intro c₁ c₂ hm
    simpa [hunion] using hK_succ δ hδ σ hσ c₁ c₂ hm
termination_by ((Finset.univ \ denoteTGFFinset P₁ P₂ K).card, W.card)
decreasing_by
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem (pop W hne).2)
  · exact Prod.Lex.left _ _
      (card_sdiff_denoteTGFFinset_insert_lt_of_not_entails (hW _ (pop W hne).2) hent)

private theorem bisimLoopFrom_spec {P₁ P₂ : P4Parser} (pop : PopChoice P₁ P₂)
    (W₀ : Finset (TGF P₁ P₂)) (hW₀ : ∀ γ ∈ W₀, γ.IsValid) :
    match bisimLoopFrom P₁ P₂ pop W₀ hW₀ with
    | .equivalent K =>
        (∀ δ ∈ K, δ.IsValid) ∧
        (∀ δ ∈ K, ∃ c₁ c₂, δ.Models c₁ c₂) ∧
        (∀ δ ∈ K, (δ.qLeft = P₁.accept ↔ δ.qRight = P₂.accept)) ∧
        denoteTGFSet P₁ P₂ W₀ ≤ denoteTGFSet P₁ P₂ K ∧
        (∀ δ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ δ,
          Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
            σ.formula (disjSameTemplate P₁ P₂ K σ.template))
    | .counterexample γ =>
        (∃ c₁ c₂, γ.Models c₁ c₂) ∧
        ¬ (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept) ∧
        ∃ d₁ d₂ pkt,
          denoteTGFSet P₁ P₂ W₀ d₁ d₂ ∧
          γ.Models (P₁.toDetAutomaton.evalFrom d₁ pkt) (P₂.toDetAutomaton.evalFrom d₂ pkt) ∧
          ¬ (pkt ∈ P₁.toDetAutomaton.acceptsFrom d₁ ↔ pkt ∈ P₂.toDetAutomaton.acceptsFrom d₂) :=
  bisimLoop_spec pop W₀ W₀ ∅ hW₀
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (denoteTGFSet_mono (by simp))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun δ hδ c₁ c₂ hm ↦ ⟨c₁, c₂, [], (denoteTGFSet_iff P₁ P₂ W₀ c₁ c₂).mpr ⟨δ, hδ, hm⟩, rfl, rfl⟩)

/-- Worklist containment soundness: when `bisimLoopFrom P₁ P₂ pop W₀ hW₀ = .equivalent K`, `K`
covers `denoteTGFSet P₁ P₂ W₀`, every TGF in `K` is satisfiable, and `denoteTGFSet P₁ P₂ K` is a
leap bisimulation between `P₁` and `P₂`. -/
theorem bisimLoopFrom_equivalent_sound {P₁ P₂ : P4Parser} {pop : PopChoice P₁ P₂}
    {W₀ : Finset (TGF P₁ P₂)} {hW₀ : ∀ γ ∈ W₀, γ.IsValid} {K : Finset (TGF P₁ P₂)}
    (hres : bisimLoopFrom P₁ P₂ pop W₀ hW₀ = .equivalent K) :
    denoteTGFSet P₁ P₂ W₀ ≤ denoteTGFSet P₁ P₂ K ∧
      (∀ γ ∈ K, ∃ c₁ c₂, γ.Models c₁ c₂) ∧
      IsLeapBisimulation P₁ P₂ (denoteTGFSet P₁ P₂ K) := by
  have hspec := bisimLoopFrom_spec pop W₀ hW₀
  rw [hres] at hspec
  exact ⟨hspec.2.2.2.1, hspec.2.1,
    isLeapBisimulation_denoteTGFSet_of_closed hspec.1 hspec.2.2.1 hspec.2.2.2.2⟩

/-- Counterexample soundness for `bisimLoopFrom`: when `bisimLoopFrom P₁ P₂ pop W₀ hW₀ =
.counterexample γ`, `γ` is satisfiable, violates acceptance coherence, and is reached from a pair
in `denoteTGFSet P₁ P₂ W₀` via a separating input packet `pkt`. -/
theorem bisimLoopFrom_counterexample_sound {P₁ P₂ : P4Parser} {pop : PopChoice P₁ P₂}
    {W₀ : Finset (TGF P₁ P₂)} {hW₀ : ∀ γ ∈ W₀, γ.IsValid} {γ : TGF P₁ P₂}
    (hres : bisimLoopFrom P₁ P₂ pop W₀ hW₀ = .counterexample γ) :
    (∃ c₁ c₂, γ.Models c₁ c₂) ∧
      ¬ (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept) ∧
      ∃ c₁₀ c₂₀ pkt,
        denoteTGFSet P₁ P₂ W₀ c₁₀ c₂₀ ∧
        γ.Models (P₁.toDetAutomaton.evalFrom c₁₀ pkt) (P₂.toDetAutomaton.evalFrom c₂₀ pkt) ∧
        ¬ (pkt ∈ P₁.toDetAutomaton.acceptsFrom c₁₀ ↔
          pkt ∈ P₂.toDetAutomaton.acceptsFrom c₂₀) := by
  have hspec := bisimLoopFrom_spec pop W₀ hW₀
  rwa [hres] at hspec

/-- Exact worklist containment characterization: `bisimLoopFrom` returns `.equivalent K` for some
`K` if and only if `denoteTGFSet P₁ P₂ W₀` is contained in a one-bit `IsBisimulation` between `P₁`
and `P₂`. -/
theorem bisimLoopFrom_equivalent_iff {P₁ P₂ : P4Parser} (pop : PopChoice P₁ P₂)
    (W₀ : Finset (TGF P₁ P₂)) (hW₀ : ∀ γ ∈ W₀, γ.IsValid) :
    (∃ K, bisimLoopFrom P₁ P₂ pop W₀ hW₀ = .equivalent K) ↔
      ∃ R : P₁.Config → P₂.Config → Prop,
        IsBisimulation P₁.toDetAutomaton P₂.toDetAutomaton R ∧
        ∀ c₁ c₂, denoteTGFSet P₁ P₂ W₀ c₁ c₂ → R c₁ c₂ := by
  constructor
  · rintro ⟨K, hres⟩
    rcases bisimLoopFrom_equivalent_sound hres with ⟨hsub, _, hleap⟩
    exact ⟨leapClosure P₁ P₂ (denoteTGFSet P₁ P₂ K),
      isBisimulation_leapClosure hleap, fun c₁ c₂ h ↦ sub_leapClosure (hsub c₁ c₂ h)⟩
  · rintro ⟨R, hR, hsub⟩
    cases hres : bisimLoopFrom P₁ P₂ pop W₀ hW₀ with
    | equivalent K => exact ⟨K, rfl⟩
    | counterexample γ =>
        rcases bisimLoopFrom_counterexample_sound hres with ⟨_, _, c₁₀, c₂₀, pkt, h₀, _, hsep⟩
        exact absurd (Iff.of_eq (congrArg (pkt ∈ ·) (hR.acceptsFrom_eq (hsub c₁₀ c₂₀ h₀)))) hsep

private theorem initTGF_mem_of_checkEquivalenceWith {P₁ P₂ : P4Parser} {pop : PopChoice P₁ P₂}
    {K : Finset (TGF P₁ P₂)} (hres : checkEquivalenceWith P₁ P₂ pop = .equivalent K) :
    initTGF P₁ P₂ ∈ K := by
  rw [checkEquivalenceWith_def, bisimLoopFrom_def, bisimLoop] at hres
  split_ifs at hres with hne
  · dsimp only at hres
    split_ifs at hres with hent
    · have hγ_eq : (pop {initTGF P₁ P₂} hne).1 = initTGF P₁ P₂ :=
        Finset.mem_singleton.mp (pop {initTGF P₁ P₂} hne).2
      have hW'_empty : ({initTGF P₁ P₂} : Finset (TGF P₁ P₂)).erase (pop {initTGF P₁ P₂} hne).1 =
          ∅ := by rw [hγ_eq]; exact Finset.erase_singleton _
      rw [hW'_empty, Finset.union_empty, hγ_eq] at hent
      exact absurd hent (not_entails_initTGF_empty P₁ P₂)
    · have hγ_eq : (pop {initTGF P₁ P₂} hne).1 = initTGF P₁ P₂ :=
        Finset.mem_singleton.mp (pop {initTGF P₁ P₂} hne).2
      rw [← hγ_eq]
      exact subset_of_bisimLoop_equivalent pop _ _ _ hres (Finset.mem_insert_self _ ∅)
  · exact absurd (Finset.singleton_nonempty _) hne

/-- Soundness of `checkEquivalenceWith`: whenever `checkEquivalenceWith P₁ P₂ pop = .equivalent K`,
`K` satisfies all conditions of `IsValidCertificate P₁ P₂ K`. -/
theorem isValidCertificate_of_checkEquivalenceWith {P₁ P₂ : P4Parser} {pop : PopChoice P₁ P₂}
    {K : Finset (TGF P₁ P₂)} (hres : checkEquivalenceWith P₁ P₂ pop = .equivalent K) :
    IsValidCertificate P₁ P₂ K := by
  have hinit := initTGF_mem_of_checkEquivalenceWith hres
  have hspec := bisimLoopFrom_spec pop {initTGF P₁ P₂} (fun γ hγ ↦ by
    rw [Finset.mem_singleton] at hγ; subst hγ; exact isValid_initTGF P₁ P₂)
  rw [← checkEquivalenceWith_def, hres] at hspec
  exact ⟨hspec.1, hinit, hspec.2.2.1, hspec.2.2.2.2⟩

/-- Non-redundancy of generated certificates: every TGF `γ ∈ K` produced by `checkEquivalenceWith`
is satisfiable on concrete parser configurations. -/
theorem models_nonempty_of_checkEquivalenceWith {P₁ P₂ : P4Parser} {pop : PopChoice P₁ P₂}
    {K : Finset (TGF P₁ P₂)} (hres : checkEquivalenceWith P₁ P₂ pop = .equivalent K) :
    ∀ γ ∈ K, ∃ c₁ c₂, γ.Models c₁ c₂ := by
  have hspec := bisimLoopFrom_spec pop {initTGF P₁ P₂} (fun γ hγ ↦ by
    rw [Finset.mem_singleton] at hγ; subst hγ; exact isValid_initTGF P₁ P₂)
  rw [← checkEquivalenceWith_def, hres] at hspec
  exact hspec.2.1

/-- Soundness of `checkEquivalence`: whenever `checkEquivalence P₁ P₂ = .equivalent K`, `K` is a
valid symbolic equivalence certificate. -/
theorem isValidCertificate_of_checkEquivalence {P₁ P₂ : P4Parser} {K : Finset (TGF P₁ P₂)}
    (hres : checkEquivalence P₁ P₂ = .equivalent K) :
    IsValidCertificate P₁ P₂ K :=
  isValidCertificate_of_checkEquivalenceWith hres

/-- Every TGF `γ ∈ K` in a certificate returned by `checkEquivalence P₁ P₂` is satisfiable. -/
theorem models_nonempty_of_checkEquivalence {P₁ P₂ : P4Parser} {K : Finset (TGF P₁ P₂)}
    (hres : checkEquivalence P₁ P₂ = .equivalent K) :
    ∀ γ ∈ K, ∃ c₁ c₂, γ.Models c₁ c₂ :=
  models_nonempty_of_checkEquivalenceWith hres

/-- Model-connected counterexample extraction for `checkEquivalenceWith`: whenever
`checkEquivalenceWith P₁ P₂ pop = .counterexample γ`, `γ` is satisfiable, violates acceptance
coherence, and there exist initial stores `s₁`, `s₂` and a packet `pkt` whose execution reaches a
model of `γ` and separates `(P₁.toDFA s₁).accepts` from `(P₂.toDFA s₂).accepts`. -/
theorem counterexample_model_of_checkEquivalenceWith {P₁ P₂ : P4Parser} {pop : PopChoice P₁ P₂}
    {γ : TGF P₁ P₂} (hres : checkEquivalenceWith P₁ P₂ pop = .counterexample γ) :
    (∃ c₁ c₂, γ.Models c₁ c₂) ∧
      ¬ (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept) ∧
      ∃ s₁ s₂ pkt,
        γ.Models (P₁.toDetAutomaton.evalFrom (P₁.initConfig s₁) pkt)
          (P₂.toDetAutomaton.evalFrom (P₂.initConfig s₂) pkt) ∧
        ¬ (pkt ∈ (P₁.toDFA s₁).accepts ↔ pkt ∈ (P₂.toDFA s₂).accepts) := by
  rcases bisimLoopFrom_counterexample_sound hres with ⟨hsat, hcoh, c₁₀, c₂₀, pkt, h₀, hmod, hsep⟩
  rcases (denoteTGFSet_iff P₁ P₂ {initTGF P₁ P₂} c₁₀ c₂₀).mp h₀ with ⟨δ, hδ, hδmod⟩
  rw [Finset.mem_singleton] at hδ; subst hδ
  rcases (initTGF_models_iff_eq_initConfig c₁₀ c₂₀).mp hδmod with ⟨hc₁, hc₂⟩
  refine ⟨hsat, hcoh, c₁₀.store, c₂₀.store, pkt, by rwa [← hc₁, ← hc₂], ?_⟩
  change ¬ (pkt ∈ P₁.toDetAutomaton.acceptsFrom (P₁.initConfig c₁₀.store) ↔
    pkt ∈ P₂.toDetAutomaton.acceptsFrom (P₂.initConfig c₂₀.store))
  rwa [← hc₁, ← hc₂]

/-- Counterexample soundness for `checkEquivalenceWith`: whenever `.counterexample γ` is returned,
`γ` is satisfiable, disagrees on `accept`, and witnesses a separating packet `pkt` for some initial
stores `s₁` and `s₂`. -/
theorem exists_separating_packet_of_checkEquivalenceWith {P₁ P₂ : P4Parser}
    {pop : PopChoice P₁ P₂} {γ : TGF P₁ P₂}
    (hres : checkEquivalenceWith P₁ P₂ pop = .counterexample γ) :
    (∃ c₁ c₂, γ.Models c₁ c₂) ∧
      ¬ (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept) ∧
      ∃ s₁ s₂ pkt, ¬ (pkt ∈ (P₁.toDFA s₁).accepts ↔ pkt ∈ (P₂.toDFA s₂).accepts) := by
  rcases counterexample_model_of_checkEquivalenceWith hres with ⟨hsat, hcoh, s₁, s₂, pkt, _, hsep⟩
  exact ⟨hsat, hcoh, s₁, s₂, pkt, hsep⟩

/-- Counterexample soundness and separating-packet extraction for `checkEquivalence`. -/
theorem exists_separating_packet_of_checkEquivalence {P₁ P₂ : P4Parser} {γ : TGF P₁ P₂}
    (hres : checkEquivalence P₁ P₂ = .counterexample γ) :
    (∃ c₁ c₂, γ.Models c₁ c₂) ∧
      ¬ (γ.qLeft = P₁.accept ↔ γ.qRight = P₂.accept) ∧
      ∃ s₁ s₂ pkt, ¬ (pkt ∈ (P₁.toDFA s₁).accepts ↔ pkt ∈ (P₂.toDFA s₂).accepts) :=
  exists_separating_packet_of_checkEquivalenceWith hres

/-- Soundness and completeness of `checkEquivalenceWith` under any worklist selection policy
`pop`. -/
theorem checkEquivalenceWith_equivalent_iff (P₁ P₂ : P4Parser) (pop : PopChoice P₁ P₂) :
    (∃ K, checkEquivalenceWith P₁ P₂ pop = .equivalent K) ↔
      ∀ s₁ s₂, (P₁.toDFA s₁).accepts = (P₂.toDFA s₂).accepts := by
  refine ⟨fun ⟨K, hres⟩ ↦ accepts_eq_of_isValidCertificate
    (isValidCertificate_of_checkEquivalenceWith hres), fun hall ↦ ?_⟩
  cases hres : checkEquivalenceWith P₁ P₂ pop with
  | equivalent K => exact ⟨K, rfl⟩
  | counterexample γ =>
      rcases exists_separating_packet_of_checkEquivalenceWith hres with ⟨_, _, s₁, s₂, pkt, hsep⟩
      exact absurd (Iff.of_eq (congrArg (pkt ∈ ·) (hall s₁ s₂))) hsep

/-- Soundness and completeness of `checkEquivalence`: the algorithm returns `.equivalent K` for
some certificate `K` if and only if `P₁` and `P₂` accept the same packet language from every pair
of initial uninitialized stores. -/
theorem checkEquivalence_equivalent_iff (P₁ P₂ : P4Parser) :
    (∃ K, checkEquivalence P₁ P₂ = .equivalent K) ↔
      ∀ s₁ s₂, (P₁.toDFA s₁).accepts = (P₂.toDFA s₂).accepts :=
  checkEquivalenceWith_equivalent_iff P₁ P₂ (defaultPop P₁ P₂)

/-- Exact counterexample characterization: `checkEquivalence P₁ P₂` returns `.counterexample γ` for
some `γ` if and only if some pair of initial stores `s₁` and `s₂` induces distinct accepted packet
languages. -/
theorem checkEquivalence_counterexample_iff (P₁ P₂ : P4Parser) :
    (∃ γ, checkEquivalence P₁ P₂ = .counterexample γ) ↔
      ∃ s₁ s₂, (P₁.toDFA s₁).accepts ≠ (P₂.toDFA s₂).accepts := by
  constructor
  · rintro ⟨γ, hres⟩
    rcases exists_separating_packet_of_checkEquivalence hres with ⟨_, _, s₁, s₂, pkt, hsep⟩
    exact ⟨s₁, s₂, fun heq ↦ hsep (Iff.of_eq (congrArg (pkt ∈ ·) heq))⟩
  · rintro ⟨s₁, s₂, hne⟩
    cases hres : checkEquivalence P₁ P₂ with
    | equivalent K =>
        exact absurd ((checkEquivalence_equivalent_iff P₁ P₂).mp ⟨K, hres⟩ s₁ s₂) hne
    | counterexample γ => exact ⟨γ, rfl⟩

/-- Self-comparison characterization: `checkEquivalence P P` returns a counterexample if and only
if `P`'s accepted packet language depends on uninitialized values in the initial store. -/
theorem self_checkEquivalence_counterexample_iff (P : P4Parser) :
    (∃ γ, checkEquivalence P P = .counterexample γ) ↔
      ∃ s₁ s₂, (P.toDFA s₁).accepts ≠ (P.toDFA s₂).accepts :=
  checkEquivalence_counterexample_iff P P

/-- Soundness and completeness of certificate validation: a valid finite TGF certificate exists if
and only if `P₁` and `P₂` accept the same packet language across all initial stores. -/
theorem exists_isValidCertificate_iff (P₁ P₂ : P4Parser) :
    (∃ K, IsValidCertificate P₁ P₂ K) ↔
      ∀ s₁ s₂, (P₁.toDFA s₁).accepts = (P₂.toDFA s₂).accepts := by
  refine ⟨fun ⟨K, hK⟩ ↦ accepts_eq_of_isValidCertificate hK, fun hall ↦ ?_⟩
  rcases (checkEquivalence_equivalent_iff P₁ P₂).mpr hall with ⟨K, hK⟩
  exact ⟨K, isValidCertificate_of_checkEquivalence hK⟩

/-! ### 4. Refined coherence and store-filtered equivalence checking -/

/-- Refined store-filtered coherence predicate on a TGF `γ`: for every concrete store/buffer tuple
satisfying `γ.formula`, `P₁` reaches `accept` in a `filter₁`-valid store if and only if `P₂`
reaches `accept` in a `filter₂`-valid store. -/
def IsFilteredCoherent (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop) (γ : TGF P₁ P₂) : Prop :=
  ∀ (s₁ : Store P₁.Header P₁.headerSize) (w₁ : { v : List Bool // v.length = γ.nLeft })
    (s₂ : Store P₂.Header P₂.headerSize) (w₂ : { v : List Bool // v.length = γ.nRight }),
    γ.formula.Sat s₁ w₁.1 s₂ w₂.1 →
      ((γ.qLeft = P₁.accept ∧ filter₁ s₁) ↔ (γ.qRight = P₂.accept ∧ filter₂ s₂))

theorem isFilteredCoherent_def (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop) (γ : TGF P₁ P₂) :
    IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ =
      (∀ (s₁ : Store P₁.Header P₁.headerSize) (w₁ : { v : List Bool // v.length = γ.nLeft })
        (s₂ : Store P₂.Header P₂.headerSize) (w₂ : { v : List Bool // v.length = γ.nRight }),
        γ.formula.Sat s₁ w₁.1 s₂ w₂.1 →
          ((γ.qLeft = P₁.accept ∧ filter₁ s₁) ↔ (γ.qRight = P₂.accept ∧ filter₂ s₂))) := rfl

theorem isFilteredCoherent_iff {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop} {γ : TGF P₁ P₂} :
    IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ ↔
      ∀ (s₁ : Store P₁.Header P₁.headerSize) (w₁ : { v : List Bool // v.length = γ.nLeft })
        (s₂ : Store P₂.Header P₂.headerSize) (w₂ : { v : List Bool // v.length = γ.nRight }),
        γ.formula.Sat s₁ w₁.1 s₂ w₂.1 →
          ((γ.qLeft = P₁.accept ∧ filter₁ s₁) ↔ (γ.qRight = P₂.accept ∧ filter₂ s₂)) := Iff.rfl

/-- Computable decision procedure for `IsFilteredCoherent` when `filter₁` and `filter₂` are
decidable store predicates. -/
instance instDecidableIsFilteredCoherent (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (γ : TGF P₁ P₂) :
    Decidable (IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ) :=
  inferInstanceAs <| Decidable
    (∀ (s₁ : Store P₁.Header P₁.headerSize) (w₁ : { v : List Bool // v.length = γ.nLeft })
      (s₂ : Store P₂.Header P₂.headerSize) (w₂ : { v : List Bool // v.length = γ.nRight }),
      γ.formula.Sat s₁ w₁.1 s₂ w₂.1 →
        ((γ.qLeft = P₁.accept ∧ filter₁ s₁) ↔ (γ.qRight = P₂.accept ∧ filter₂ s₂)))

private theorem filteredAcceptConfigs_iff_of_isFilteredCoherent {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop} {γ : TGF P₁ P₂}
    (hcoh : IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ)
    {c₁ : P₁.Config} {c₂ : P₂.Config} (hmod : γ.Models c₁ c₂) :
    c₁ ∈ P₁.filteredAcceptConfigs filter₁ ↔ c₂ ∈ P₂.filteredAcceptConfigs filter₂ := by
  rcases (TGF.models_iff γ c₁ c₂).mp hmod with ⟨hq₁, hq₂, hn₁, hn₂, hsat⟩
  rw [P₁.mem_filteredAcceptConfigs_iff, P₂.mem_filteredAcceptConfigs_iff, hq₁, hq₂]
  exact hcoh c₁.store ⟨c₁.buf, hn₁⟩ c₂.store ⟨c₂.buf, hn₂⟩ hsat

private theorem exists_models_not_filteredAccept_of_not_isFilteredCoherent {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop} {γ : TGF P₁ P₂}
    (hγ : γ.IsValid) (hnot : ¬ IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ) :
    ∃ (c₁ : P₁.Config) (c₂ : P₂.Config),
      γ.Models c₁ c₂ ∧
      ¬ (c₁ ∈ P₁.filteredAcceptConfigs filter₁ ↔ c₂ ∈ P₂.filteredAcceptConfigs filter₂) := by
  by_contra hall
  push Not at hall
  refine hnot (isFilteredCoherent_iff.mpr fun s₁ w₁ s₂ w₂ hsat ↦ ?_)
  rcases (TGF.isValid_iff γ).mp hγ with ⟨hcap₁, hcap₂⟩
  let c₁ : P₁.Config := ⟨γ.qLeft, s₁, w₁.1, w₁.2.symm ▸ hcap₁⟩
  let c₂ : P₂.Config := ⟨γ.qRight, s₂, w₂.1, w₂.2.symm ▸ hcap₂⟩
  have hiff := hall c₁ c₂ ((TGF.models_iff γ c₁ c₂).mpr ⟨rfl, rfl, w₁.2, w₂.2, hsat⟩)
  rwa [P₁.mem_filteredAcceptConfigs_iff, P₂.mem_filteredAcceptConfigs_iff] at hiff

/-- Certificate validity predicate modulo store filters `filter₁` and `filter₂`, refining
acceptance coherence via `IsFilteredCoherent`. -/
def IsValidFilteredCertificate (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop) (K : Finset (TGF P₁ P₂)) : Prop :=
  (∀ γ ∈ K, γ.IsValid) ∧
    initTGF P₁ P₂ ∈ K ∧
    (∀ γ ∈ K, IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ) ∧
    (∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
      Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
        σ.formula (disjSameTemplate P₁ P₂ K σ.template))

theorem isValidFilteredCertificate_def (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop) (K : Finset (TGF P₁ P₂)) :
    IsValidFilteredCertificate P₁ P₂ filter₁ filter₂ K =
      ((∀ γ ∈ K, γ.IsValid) ∧
        initTGF P₁ P₂ ∈ K ∧
        (∀ γ ∈ K, IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ) ∧
        (∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
          Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
            σ.formula (disjSameTemplate P₁ P₂ K σ.template))) := rfl

theorem isValidFilteredCertificate_iff {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop} {K : Finset (TGF P₁ P₂)} :
    IsValidFilteredCertificate P₁ P₂ filter₁ filter₂ K ↔
      (∀ γ ∈ K, γ.IsValid) ∧
        initTGF P₁ P₂ ∈ K ∧
        (∀ γ ∈ K, IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ) ∧
        (∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
          Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
            σ.formula (disjSameTemplate P₁ P₂ K σ.template)) := Iff.rfl

/-- Computable decision procedure for `IsValidFilteredCertificate` when `filter₁` and `filter₂` are
decidable store predicates. -/
instance instDecidableIsValidFilteredCertificate (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (K : Finset (TGF P₁ P₂)) :
    Decidable (IsValidFilteredCertificate P₁ P₂ filter₁ filter₂ K) :=
  decidable_of_iff
    ((∀ γ ∈ K, γ.IsValid) ∧
      initTGF P₁ P₂ ∈ K ∧
      (∀ γ ∈ K, IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ) ∧
      (∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
        ∀ (s₁ : Store P₁.Header P₁.headerSize) (w₁ : { v : List Bool // v.length = σ.nLeft })
          (s₂ : Store P₂.Header P₂.headerSize) (w₂ : { v : List Bool // v.length = σ.nRight }),
          σ.formula.Sat s₁ w₁.1 s₂ w₂.1 →
            ∃ γ' ∈ K, γ'.template = σ.template ∧ γ'.formula.Sat s₁ w₁.1 s₂ w₂.1))
    (by
      rw [isValidFilteredCertificate_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun _ _ ↦ forall₂_congr fun σ _ ↦ ?_
      rw [Formula.entails_iff]
      exact forall_congr' fun s₁ ↦ forall_congr' fun w₁ ↦ forall_congr' fun s₂ ↦
        forall_congr' fun w₂ ↦ imp_congr_right fun _ ↦
          (sat_disjSameTemplate_iff P₁ P₂ K σ.template s₁ w₁.1 s₂ w₂.1).symm)

private theorem isFilteredLeapBisimulation_denoteTGFSet_of_closed {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop} {K : Finset (TGF P₁ P₂)}
    (hval : ∀ γ ∈ K, γ.IsValid)
    (hcoh : ∀ γ ∈ K, IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ)
    (hcov : ∀ γ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ γ,
      Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
        σ.formula (disjSameTemplate P₁ P₂ K σ.template)) :
    IsFilteredLeapBisimulation P₁ P₂ (P₁.filteredAcceptConfigs filter₁)
      (P₂.filteredAcceptConfigs filter₂) (denoteTGFSet P₁ P₂ K) := by
  rw [isFilteredLeapBisimulation_iff]
  intro c₁ c₂ hden
  rcases (denoteTGFSet_iff P₁ P₂ K c₁ c₂).mp hden with ⟨γ, hγK, hmod⟩
  rcases (TGF.models_iff γ c₁ c₂).mp hmod with ⟨hq₁, hq₂, hn₁, hn₂, _⟩
  refine ⟨filteredAcceptConfigs_iff_of_isFilteredCoherent (hcoh γ hγK) hmod, fun u hu ↦ ?_⟩
  have hu' : u.length = leapLen P₁ P₂ γ.qLeft γ.nLeft γ.qRight γ.nRight := by
    rwa [hq₁, hn₁, hq₂, hn₂] at hu
  rcases (exists_succTGFs_models_iff (hval γ hγK)
    (P₁.toDetAutomaton.evalFrom c₁ u) (P₂.toDetAutomaton.evalFrom c₂ u)).mpr
    ⟨c₁, c₂, hmod, u, hu', rfl, rfl⟩ with ⟨σ, hσ, hσmod⟩
  exact denoteTGFSet_of_entails_disjSameTemplate (hcov γ hγK σ hσ) hσmod

/-- Soundness of filtered certificate validation: `denoteTGFSet P₁ P₂ K` is a filtered leap
bisimulation for any valid filtered certificate `K`. -/
theorem isFilteredLeapBisimulation_denoteTGFSet_of_isValidFilteredCertificate {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop} {K : Finset (TGF P₁ P₂)}
    (hcert : IsValidFilteredCertificate P₁ P₂ filter₁ filter₂ K) :
    IsFilteredLeapBisimulation P₁ P₂ (P₁.filteredAcceptConfigs filter₁)
      (P₂.filteredAcceptConfigs filter₂) (denoteTGFSet P₁ P₂ K) :=
  isFilteredLeapBisimulation_denoteTGFSet_of_closed hcert.1 hcert.2.2.1 hcert.2.2.2

/-- Soundness of filtered certificate validation for store-filtered accepted packet languages from
all initial stores. -/
theorem acceptsFrom_eq_of_isValidFilteredCertificate {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop} {K : Finset (TGF P₁ P₂)}
    (hcert : IsValidFilteredCertificate P₁ P₂ filter₁ filter₂ K) :
    ∀ s₁ s₂,
      (P₁.toDetAutomatonWith (P₁.filteredAcceptConfigs filter₁)).acceptsFrom (P₁.initConfig s₁) =
        (P₂.toDetAutomatonWith (P₂.filteredAcceptConfigs filter₂)).acceptsFrom
          (P₂.initConfig s₂) := fun s₁ s₂ ↦
  acceptsFrom_eq_of_isFilteredLeapBisimulation
    (fun _ hc ↦ P₁.buf_eq_nil_of_mem_filteredAcceptConfigs filter₁ hc)
    (fun _ hc ↦ P₂.buf_eq_nil_of_mem_filteredAcceptConfigs filter₂ hc)
    (isFilteredLeapBisimulation_denoteTGFSet_of_isValidFilteredCertificate hcert)
    ((denoteTGFSet_iff P₁ P₂ K _ _).mpr
      ⟨initTGF P₁ P₂, hcert.2.1, initTGF_models_initConfig P₁ P₂ s₁ s₂⟩)

/-- Symbolic bisimulation worklist loop with refined store-filtered coherence `IsFilteredCoherent`
replacing syntactic state-only acceptance checking. -/
noncomputable def filteredBisimLoop (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (pop : PopChoice P₁ P₂)
    (W K : Finset (TGF P₁ P₂)) (hW : ∀ γ ∈ W, γ.IsValid) : BisimResult P₁ P₂ :=
  if hne : W.Nonempty then
    let γ := (pop W hne).1
    let W' := W.erase γ
    if Formula.Entails P₁.headerSize P₂.headerSize γ.nLeft γ.nRight
        γ.formula (disjSameTemplate P₁ P₂ (K ∪ W') γ.template) then
      filteredBisimLoop P₁ P₂ filter₁ filter₂ pop W' K
        (fun _ h ↦ hW _ (Finset.mem_of_mem_erase h))
    else if ¬ IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ then
      .counterexample γ
    else
      filteredBisimLoop P₁ P₂ filter₁ filter₂ pop (W' ∪ succTGFs P₁ P₂ γ) (insert γ K)
        (fun _ h ↦ (Finset.mem_union.mp h).elim (fun h' ↦ hW _ (Finset.mem_of_mem_erase h'))
          (isValid_of_mem_succTGFs (hW γ (pop W hne).2)))
  else
    .equivalent K
termination_by ((Finset.univ \ denoteTGFFinset P₁ P₂ K).card, W.card)
decreasing_by
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem (pop W hne).2)
  · exact Prod.Lex.left _ _
      (card_sdiff_denoteTGFFinset_insert_lt_of_not_entails (hW _ (pop W hne).2) ‹_›)

/-- Runs `filteredBisimLoop` from an initial worklist `W₀` and empty certificate `∅`. -/
noncomputable def filteredBisimLoopFrom (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (pop : PopChoice P₁ P₂)
    (W₀ : Finset (TGF P₁ P₂)) (hW₀ : ∀ γ ∈ W₀, γ.IsValid) : BisimResult P₁ P₂ :=
  filteredBisimLoop P₁ P₂ filter₁ filter₂ pop W₀ ∅ hW₀

theorem filteredBisimLoopFrom_def (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (pop : PopChoice P₁ P₂)
    (W₀ : Finset (TGF P₁ P₂)) (hW₀ : ∀ γ ∈ W₀, γ.IsValid) :
    filteredBisimLoopFrom P₁ P₂ filter₁ filter₂ pop W₀ hW₀ =
      filteredBisimLoop P₁ P₂ filter₁ filter₂ pop W₀ ∅ hW₀ := rfl

/-- Store-filtered equivalence checker parameterized by worklist selection policy `pop`. -/
noncomputable def checkFilteredEquivalenceWith (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (pop : PopChoice P₁ P₂) :
    BisimResult P₁ P₂ :=
  filteredBisimLoopFrom P₁ P₂ filter₁ filter₂ pop {initTGF P₁ P₂} (fun γ hγ ↦ by
    rw [Finset.mem_singleton] at hγ; subst hγ; exact isValid_initTGF P₁ P₂)

theorem checkFilteredEquivalenceWith_def (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (pop : PopChoice P₁ P₂) :
    checkFilteredEquivalenceWith P₁ P₂ filter₁ filter₂ pop =
      filteredBisimLoopFrom P₁ P₂ filter₁ filter₂ pop {initTGF P₁ P₂} (fun γ hγ ↦ by
        rw [Finset.mem_singleton] at hγ; subst hγ; exact isValid_initTGF P₁ P₂) := rfl

/-- Store-filtered equivalence checker instantiating `checkFilteredEquivalenceWith` with
`defaultPop`. -/
noncomputable def checkFilteredEquivalence (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] : BisimResult P₁ P₂ :=
  checkFilteredEquivalenceWith P₁ P₂ filter₁ filter₂ (defaultPop P₁ P₂)

theorem checkFilteredEquivalence_def (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] :
    checkFilteredEquivalence P₁ P₂ filter₁ filter₂ =
      checkFilteredEquivalenceWith P₁ P₂ filter₁ filter₂ (defaultPop P₁ P₂) := rfl

private theorem subset_of_filteredBisimLoop_equivalent {P₁ P₂ : P4Parser}
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (pop : PopChoice P₁ P₂)
    (W K : Finset (TGF P₁ P₂)) (hW : ∀ γ ∈ W, γ.IsValid) {K' : Finset (TGF P₁ P₂)}
    (hres : filteredBisimLoop P₁ P₂ filter₁ filter₂ pop W K hW = .equivalent K') : K ⊆ K' := by
  rw [filteredBisimLoop] at hres
  split_ifs at hres with hne
  · dsimp only at hres
    split_ifs at hres with hent
    · exact subset_of_filteredBisimLoop_equivalent filter₁ filter₂ pop _ K _ hres
    · exact (Finset.subset_insert _ K).trans
        (subset_of_filteredBisimLoop_equivalent filter₁ filter₂ pop _ _ _ hres)
  · cases hres; exact Finset.Subset.rfl
termination_by ((Finset.univ \ denoteTGFFinset P₁ P₂ K).card, W.card)
decreasing_by
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem (pop W hne).2)
  · exact Prod.Lex.left _ _
      (card_sdiff_denoteTGFFinset_insert_lt_of_not_entails (hW _ (pop W hne).2) hent)

private theorem filteredBisimLoop_spec {P₁ P₂ : P4Parser}
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (pop : PopChoice P₁ P₂)
    (W₀ W K : Finset (TGF P₁ P₂)) (hW : ∀ γ ∈ W, γ.IsValid)
    (hK_valid : ∀ δ ∈ K, δ.IsValid)
    (hK_sat : ∀ δ ∈ K, ∃ c₁ c₂, δ.Models c₁ c₂)
    (hK_coh : ∀ δ ∈ K, IsFilteredCoherent P₁ P₂ filter₁ filter₂ δ)
    (hW₀_sub : denoteTGFSet P₁ P₂ W₀ ≤ denoteTGFSet P₁ P₂ (K ∪ W))
    (hK_succ : ∀ δ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ δ,
      ∀ c₁ c₂, σ.Models c₁ c₂ → denoteTGFSet P₁ P₂ (K ∪ W) c₁ c₂)
    (hW_reach : ∀ δ ∈ W, ∀ c₁ c₂, δ.Models c₁ c₂ →
      ∃ d₁ d₂ pkt, denoteTGFSet P₁ P₂ W₀ d₁ d₂ ∧
        P₁.toDetAutomaton.evalFrom d₁ pkt = c₁ ∧ P₂.toDetAutomaton.evalFrom d₂ pkt = c₂) :
    match filteredBisimLoop P₁ P₂ filter₁ filter₂ pop W K hW with
    | .equivalent K' =>
        (∀ δ ∈ K', δ.IsValid) ∧
        (∀ δ ∈ K', ∃ c₁ c₂, δ.Models c₁ c₂) ∧
        (∀ δ ∈ K', IsFilteredCoherent P₁ P₂ filter₁ filter₂ δ) ∧
        denoteTGFSet P₁ P₂ W₀ ≤ denoteTGFSet P₁ P₂ K' ∧
        (∀ δ ∈ K', ∀ σ ∈ succTGFs P₁ P₂ δ,
          Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
            σ.formula (disjSameTemplate P₁ P₂ K' σ.template))
    | .counterexample γ =>
        (∃ c₁ c₂, γ.Models c₁ c₂) ∧
        ¬ IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ ∧
        ∃ d₁ d₂ pkt,
          denoteTGFSet P₁ P₂ W₀ d₁ d₂ ∧
          γ.Models (P₁.toDetAutomaton.evalFrom d₁ pkt) (P₂.toDetAutomaton.evalFrom d₂ pkt) ∧
          ¬ (pkt ∈ (P₁.toDetAutomatonWith (P₁.filteredAcceptConfigs filter₁)).acceptsFrom d₁ ↔
            pkt ∈ (P₂.toDetAutomatonWith (P₂.filteredAcceptConfigs filter₂)).acceptsFrom d₂) := by
  rw [filteredBisimLoop]
  split_ifs with hne
  · dsimp only
    split_ifs with hent hcoh
    · have hle := denoteTGFSet_union_le_of_entails (K := K) hent
      exact filteredBisimLoop_spec filter₁ filter₂ pop W₀ (W.erase (pop W hne).1) K
        (fun _ h ↦ hW _ (Finset.mem_of_mem_erase h)) hK_valid hK_sat hK_coh (hW₀_sub.trans hle)
        (fun δ hδ σ hσ c₁ c₂ hm ↦ hle c₁ c₂ (hK_succ δ hδ σ hσ c₁ c₂ hm))
        (fun δ hδ ↦ hW_reach δ (Finset.mem_of_mem_erase hδ))
    · let γ := (pop W hne).1
      have hγW : γ ∈ W := (pop W hne).2
      have hγ : γ.IsValid := hW γ hγW
      rcases exists_models_not_denoteTGFSet_of_not_entails hγ hent with ⟨c₁, c₂, hmod, _⟩
      exact filteredBisimLoop_spec filter₁ filter₂ pop W₀
        (W.erase γ ∪ succTGFs P₁ P₂ γ) (insert γ K)
        (fun _ h ↦ (Finset.mem_union.mp h).elim (fun h' ↦ hW _ (Finset.mem_of_mem_erase h'))
          (isValid_of_mem_succTGFs hγ))
        (fun δ hδ ↦ (Finset.mem_insert.mp hδ).elim (fun h ↦ h ▸ hγ) (hK_valid δ))
        (fun δ hδ ↦ (Finset.mem_insert.mp hδ).elim (fun h ↦ h ▸ ⟨c₁, c₂, hmod⟩) (hK_sat δ))
        (fun δ hδ ↦ (Finset.mem_insert.mp hδ).elim (fun h ↦ h ▸ hcoh) (hK_coh δ))
        (hW₀_sub.trans (denoteTGFSet_mono (subset_expand W K γ)))
        (succ_models_imp_expand hK_succ)
        (reachable_from_W₀_expand hγW hγ hW_reach)
    · let γ := (pop W hne).1
      have hγ : γ.IsValid := hW γ (pop W hne).2
      rcases exists_models_not_filteredAccept_of_not_isFilteredCoherent hγ hcoh
        with ⟨c₁, c₂, hmod, hdis⟩
      rcases hW_reach γ (pop W hne).2 c₁ c₂ hmod with ⟨d₁, d₂, pkt, h₀, hev₁, hev₂⟩
      refine ⟨⟨c₁, c₂, hmod⟩, hcoh, d₁, d₂, pkt, h₀, by rwa [hev₁, hev₂], ?_⟩
      rw [DetAutomaton.mem_acceptsFrom_iff, DetAutomaton.mem_acceptsFrom_iff,
        P₁.toDetAutomatonWith_evalFrom, P₂.toDetAutomatonWith_evalFrom,
        P₁.toDetAutomatonWith_accept, P₂.toDetAutomatonWith_accept, hev₁, hev₂]
      exact hdis
  · have hunion : K ∪ W = K := by rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.union_empty]
    refine ⟨hK_valid, hK_sat, hK_coh, hunion ▸ hW₀_sub, fun δ hδ σ hσ ↦ ?_⟩
    rw [entails_disjSameTemplate_iff_models_imp_denoteTGFSet
      (isValid_of_mem_succTGFs (hK_valid δ hδ) hσ)]
    intro c₁ c₂ hm
    simpa [hunion] using hK_succ δ hδ σ hσ c₁ c₂ hm
termination_by ((Finset.univ \ denoteTGFFinset P₁ P₂ K).card, W.card)
decreasing_by
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem (pop W hne).2)
  · exact Prod.Lex.left _ _
      (card_sdiff_denoteTGFFinset_insert_lt_of_not_entails (hW _ (pop W hne).2) hent)

private theorem filteredBisimLoopFrom_spec {P₁ P₂ : P4Parser}
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] (pop : PopChoice P₁ P₂)
    (W₀ : Finset (TGF P₁ P₂)) (hW₀ : ∀ γ ∈ W₀, γ.IsValid) :
    match filteredBisimLoopFrom P₁ P₂ filter₁ filter₂ pop W₀ hW₀ with
    | .equivalent K =>
        (∀ δ ∈ K, δ.IsValid) ∧
        (∀ δ ∈ K, ∃ c₁ c₂, δ.Models c₁ c₂) ∧
        (∀ δ ∈ K, IsFilteredCoherent P₁ P₂ filter₁ filter₂ δ) ∧
        denoteTGFSet P₁ P₂ W₀ ≤ denoteTGFSet P₁ P₂ K ∧
        (∀ δ ∈ K, ∀ σ ∈ succTGFs P₁ P₂ δ,
          Formula.Entails P₁.headerSize P₂.headerSize σ.nLeft σ.nRight
            σ.formula (disjSameTemplate P₁ P₂ K σ.template))
    | .counterexample γ =>
        (∃ c₁ c₂, γ.Models c₁ c₂) ∧
        ¬ IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ ∧
        ∃ d₁ d₂ pkt,
          denoteTGFSet P₁ P₂ W₀ d₁ d₂ ∧
          γ.Models (P₁.toDetAutomaton.evalFrom d₁ pkt) (P₂.toDetAutomaton.evalFrom d₂ pkt) ∧
          ¬ (pkt ∈ (P₁.toDetAutomatonWith (P₁.filteredAcceptConfigs filter₁)).acceptsFrom d₁ ↔
            pkt ∈ (P₂.toDetAutomatonWith (P₂.filteredAcceptConfigs filter₂)).acceptsFrom d₂) :=
  filteredBisimLoop_spec filter₁ filter₂ pop W₀ W₀ ∅ hW₀
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (denoteTGFSet_mono (by simp))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun δ hδ c₁ c₂ hm ↦ ⟨c₁, c₂, [], (denoteTGFSet_iff P₁ P₂ W₀ c₁ c₂).mpr ⟨δ, hδ, hm⟩, rfl, rfl⟩)

private theorem initTGF_mem_of_checkFilteredEquivalenceWith {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop}
    [DecidablePred filter₁] [DecidablePred filter₂] {pop : PopChoice P₁ P₂}
    {K : Finset (TGF P₁ P₂)}
    (hres : checkFilteredEquivalenceWith P₁ P₂ filter₁ filter₂ pop = .equivalent K) :
    initTGF P₁ P₂ ∈ K := by
  rw [checkFilteredEquivalenceWith_def, filteredBisimLoopFrom_def, filteredBisimLoop] at hres
  split_ifs at hres with hne
  · dsimp only at hres
    split_ifs at hres with hent
    · have hγ_eq : (pop {initTGF P₁ P₂} hne).1 = initTGF P₁ P₂ :=
        Finset.mem_singleton.mp (pop {initTGF P₁ P₂} hne).2
      have hW'_empty : ({initTGF P₁ P₂} : Finset (TGF P₁ P₂)).erase (pop {initTGF P₁ P₂} hne).1 =
          ∅ := by rw [hγ_eq]; exact Finset.erase_singleton _
      rw [hW'_empty, Finset.union_empty, hγ_eq] at hent
      exact absurd hent (not_entails_initTGF_empty P₁ P₂)
    · have hγ_eq : (pop {initTGF P₁ P₂} hne).1 = initTGF P₁ P₂ :=
        Finset.mem_singleton.mp (pop {initTGF P₁ P₂} hne).2
      rw [← hγ_eq]
      exact subset_of_filteredBisimLoop_equivalent filter₁ filter₂ pop _ _ _ hres
        (Finset.mem_insert_self _ ∅)
  · exact absurd (Finset.singleton_nonempty _) hne

/-- Soundness of `checkFilteredEquivalenceWith`: whenever `.equivalent K` is returned, `K` is a
valid store-filtered certificate. -/
theorem isValidFilteredCertificate_of_checkFilteredEquivalenceWith {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop}
    [DecidablePred filter₁] [DecidablePred filter₂] {pop : PopChoice P₁ P₂}
    {K : Finset (TGF P₁ P₂)}
    (hres : checkFilteredEquivalenceWith P₁ P₂ filter₁ filter₂ pop = .equivalent K) :
    IsValidFilteredCertificate P₁ P₂ filter₁ filter₂ K := by
  have hinit := initTGF_mem_of_checkFilteredEquivalenceWith hres
  have hspec := filteredBisimLoopFrom_spec filter₁ filter₂ pop {initTGF P₁ P₂} (fun γ hγ ↦ by
    rw [Finset.mem_singleton] at hγ; subst hγ; exact isValid_initTGF P₁ P₂)
  rw [← checkFilteredEquivalenceWith_def, hres] at hspec
  exact ⟨hspec.1, hinit, hspec.2.2.1, hspec.2.2.2.2⟩

/-- Soundness of `checkFilteredEquivalence`: whenever `.equivalent K` is returned, `K` satisfies
`IsValidFilteredCertificate P₁ P₂ filter₁ filter₂ K`. -/
theorem isValidFilteredCertificate_of_checkFilteredEquivalence {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop}
    [DecidablePred filter₁] [DecidablePred filter₂] {K : Finset (TGF P₁ P₂)}
    (hres : checkFilteredEquivalence P₁ P₂ filter₁ filter₂ = .equivalent K) :
    IsValidFilteredCertificate P₁ P₂ filter₁ filter₂ K :=
  isValidFilteredCertificate_of_checkFilteredEquivalenceWith hres

/-- Every TGF in a certificate returned by `checkFilteredEquivalence` is satisfiable. -/
theorem models_nonempty_of_checkFilteredEquivalence {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop}
    [DecidablePred filter₁] [DecidablePred filter₂] {K : Finset (TGF P₁ P₂)}
    (hres : checkFilteredEquivalence P₁ P₂ filter₁ filter₂ = .equivalent K) :
    ∀ γ ∈ K, ∃ c₁ c₂, γ.Models c₁ c₂ := by
  have hspec := filteredBisimLoopFrom_spec filter₁ filter₂ (defaultPop P₁ P₂) {initTGF P₁ P₂}
    (fun γ hγ ↦ by rw [Finset.mem_singleton] at hγ; subst hγ; exact isValid_initTGF P₁ P₂)
  rw [← checkFilteredEquivalenceWith_def, ← checkFilteredEquivalence_def, hres] at hspec
  exact hspec.2.1

/-- Counterexample soundness for `checkFilteredEquivalence`: whenever `.counterexample γ` is
returned, `γ` is satisfiable, violates `IsFilteredCoherent`, and witnesses a packet `pkt`
separating filtered acceptance from some initial stores `s₁` and `s₂`. -/
theorem exists_separating_packet_of_checkFilteredEquivalence {P₁ P₂ : P4Parser}
    {filter₁ : Store P₁.Header P₁.headerSize → Prop}
    {filter₂ : Store P₂.Header P₂.headerSize → Prop}
    [DecidablePred filter₁] [DecidablePred filter₂] {γ : TGF P₁ P₂}
    (hres : checkFilteredEquivalence P₁ P₂ filter₁ filter₂ = .counterexample γ) :
    (∃ c₁ c₂, γ.Models c₁ c₂) ∧
      ¬ IsFilteredCoherent P₁ P₂ filter₁ filter₂ γ ∧
      ∃ s₁ s₂ pkt,
        ¬ (pkt ∈ (P₁.toDetAutomatonWith (P₁.filteredAcceptConfigs filter₁)).acceptsFrom
            (P₁.initConfig s₁) ↔
          pkt ∈ (P₂.toDetAutomatonWith (P₂.filteredAcceptConfigs filter₂)).acceptsFrom
            (P₂.initConfig s₂)) := by
  have hspec := filteredBisimLoopFrom_spec filter₁ filter₂ (defaultPop P₁ P₂) {initTGF P₁ P₂}
    (fun δ hδ ↦ by rw [Finset.mem_singleton] at hδ; subst hδ; exact isValid_initTGF P₁ P₂)
  rw [← checkFilteredEquivalenceWith_def, ← checkFilteredEquivalence_def, hres] at hspec
  rcases hspec with ⟨hsat, hcoh, c₁₀, c₂₀, pkt, h₀, _, hsep⟩
  rcases (denoteTGFSet_iff P₁ P₂ {initTGF P₁ P₂} c₁₀ c₂₀).mp h₀ with ⟨δ, hδ, hδmod⟩
  rw [Finset.mem_singleton] at hδ; subst hδ
  rcases (initTGF_models_iff_eq_initConfig c₁₀ c₂₀).mp hδmod with ⟨hc₁, hc₂⟩
  refine ⟨hsat, hcoh, c₁₀.store, c₂₀.store, pkt, ?_⟩
  rwa [← hc₁, ← hc₂]

/-- Soundness and completeness of `checkFilteredEquivalence`: `.equivalent K` is returned for some
`K` if and only if `P₁` filtered by `filter₁` and `P₂` filtered by `filter₂` accept the exact same
packet language across all pairs of initial stores. -/
theorem checkFilteredEquivalence_equivalent_iff (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop)
    [DecidablePred filter₁] [DecidablePred filter₂] :
    (∃ K, checkFilteredEquivalence P₁ P₂ filter₁ filter₂ = .equivalent K) ↔
      ∀ s₁ s₂,
        (P₁.toDetAutomatonWith (P₁.filteredAcceptConfigs filter₁)).acceptsFrom
            (P₁.initConfig s₁) =
          (P₂.toDetAutomatonWith (P₂.filteredAcceptConfigs filter₂)).acceptsFrom
            (P₂.initConfig s₂) := by
  refine ⟨fun ⟨K, hres⟩ ↦ acceptsFrom_eq_of_isValidFilteredCertificate
    (isValidFilteredCertificate_of_checkFilteredEquivalence hres), fun hall ↦ ?_⟩
  cases hres : checkFilteredEquivalence P₁ P₂ filter₁ filter₂ with
  | equivalent K => exact ⟨K, rfl⟩
  | counterexample γ =>
      rcases exists_separating_packet_of_checkFilteredEquivalence hres with ⟨_, _, s₁, s₂, pkt, hs⟩
      exact absurd (Iff.of_eq (congrArg (pkt ∈ ·) (hall s₁ s₂))) hs

/-- Soundness and completeness of `IsValidFilteredCertificate` for arbitrary store filters. -/
theorem exists_isValidFilteredCertificate_iff (P₁ P₂ : P4Parser)
    (filter₁ : Store P₁.Header P₁.headerSize → Prop)
    (filter₂ : Store P₂.Header P₂.headerSize → Prop) :
    (∃ K, IsValidFilteredCertificate P₁ P₂ filter₁ filter₂ K) ↔
      ∀ s₁ s₂,
        (P₁.toDetAutomatonWith (P₁.filteredAcceptConfigs filter₁)).acceptsFrom
            (P₁.initConfig s₁) =
          (P₂.toDetAutomatonWith (P₂.filteredAcceptConfigs filter₂)).acceptsFrom
            (P₂.initConfig s₂) := by
  classical
  refine ⟨fun ⟨K, hK⟩ ↦ acceptsFrom_eq_of_isValidFilteredCertificate hK, fun hall ↦ ?_⟩
  rcases (checkFilteredEquivalence_equivalent_iff P₁ P₂ filter₁ filter₂).mpr hall with ⟨K, hK⟩
  exact ⟨K, isValidFilteredCertificate_of_checkFilteredEquivalence hK⟩

/-! ### 5. End-to-end applications to concrete parsers and Whippersnapper families -/

/-- Computable decidability of the downstream protocol-tag filter `lenientValidFilter`. -/
instance instDecidableLenientValidFilter (s : Store FilterField filterFieldSize) :
    Decidable (lenientValidFilter s) :=
  decidable_of_iff (s.val .tag = List.replicate 8 false) (lenientValidFilter_iff s).symm

/-- Computable decidability of `lenientValidFilter` indexed directly on the store type of
`lenientFilterParser`. -/
instance instDecidableLenientValidFilterParser
    (s : Store lenientFilterParser.Header lenientFilterParser.headerSize) :
    Decidable (lenientValidFilter s) :=
  decidable_of_iff (s.val .tag = List.replicate 8 false) (lenientValidFilter_iff s).symm

/-- Certified equivalence between the 128-bit IP/UDP/TCP packet parser `exampleParser` and its
structurally refactored two-stage UDP counterpart `refactoredExampleParser`. -/
theorem exampleParser_refactored_certified :
    ∃ K, checkEquivalence exampleParser refactoredExampleParser = .equivalent K ∧
      IsValidCertificate exampleParser refactoredExampleParser K := by
  rcases (checkEquivalence_equivalent_iff exampleParser refactoredExampleParser).mpr
    forall_init_accepts_eq_exampleParser_refactored with ⟨K, hK⟩
  exact ⟨K, hK, isValidCertificate_of_checkEquivalence hK⟩

/-- Certified self-equivalence of `exampleParser` across all uninitialized 192-bit header stores. -/
theorem exampleParser_self_certified :
    ∃ K, checkEquivalence exampleParser exampleParser = .equivalent K ∧
      IsValidCertificate exampleParser exampleParser K := by
  rcases (checkEquivalence_equivalent_iff exampleParser exampleParser).mpr (fun s₁ s₂ ↦ by
    ext pkt; rw [mem_accepts_exampleParser_iff, mem_accepts_exampleParser_iff]) with ⟨K, hK⟩
  exact ⟨K, hK, isValidCertificate_of_checkEquivalence hK⟩

/-- Self-comparison counterexample for `uninitDependentParser`: because acceptance depends on an
uninitialized store field, `checkEquivalence` returns a counterexample TGF. -/
theorem uninitDependentParser_self_counterexample :
    ∃ γ, checkEquivalence uninitDependentParser uninitDependentParser = .counterexample γ :=
  (self_checkEquivalence_counterexample_iff uninitDependentParser).mpr
    exists_stores_accepts_ne_uninitDependentParser

/-- Without downstream external store filtering, `checkEquivalence` between `strictFilterParser`
and `lenientFilterParser` detects non-equivalence and returns a counterexample TGF. -/
theorem strictFilter_lenientFilter_unfiltered_counterexample :
    ∃ γ, checkEquivalence strictFilterParser lenientFilterParser = .counterexample γ := by
  cases hres : checkEquivalence strictFilterParser lenientFilterParser with
  | counterexample γ => exact ⟨γ, rfl⟩
  | equivalent K =>
      have heq := acceptedByAnyStore_eq_of_isValidCertificate
        (isValidCertificate_of_checkEquivalence hres)
      exact absurd heq (ne_of_lt acceptedByAnyStore_strictFilter_lt_lenientFilter)

private theorem toDetAutomatonWith_filteredAcceptConfigs_true (P : P4Parser) :
    P.toDetAutomatonWith (P.filteredAcceptConfigs (fun _ ↦ True)) = P.toDetAutomaton := by
  refine DetAutomaton.ext (by rw [P.toDetAutomatonWith_step, P.toDetAutomaton_step]) ?_
  rw [P.toDetAutomatonWith_accept, P.toDetAutomaton_accept]
  ext c; rw [P.mem_filteredAcceptConfigs_iff, P.mem_acceptConfigs_iff, and_true]

/-- Modulo the downstream tag-validation predicate `lenientValidFilter`, `checkFilteredEquivalence`
certifies equivalence between `strictFilterParser` and `lenientFilterParser`. -/
theorem strictFilter_lenientFilter_filtered_certified :
    ∃ K, checkFilteredEquivalence strictFilterParser lenientFilterParser
        (fun _ ↦ True) lenientValidFilter = .equivalent K ∧
      IsValidFilteredCertificate strictFilterParser lenientFilterParser
        (fun _ ↦ True) lenientValidFilter K := by
  have hall : ∀ s₁ s₂,
      (strictFilterParser.toDetAutomatonWith
          (strictFilterParser.filteredAcceptConfigs (fun _ ↦ True))).acceptsFrom
          (strictFilterParser.initConfig s₁) =
        (lenientFilterParser.toDetAutomatonWith
          (lenientFilterParser.filteredAcceptConfigs lenientValidFilter)).acceptsFrom
          (lenientFilterParser.initConfig s₂) := fun s₁ s₂ ↦ by
    rw [toDetAutomatonWith_filteredAcceptConfigs_true]
    exact acceptsFrom_strictFilter_eq_filtered_lenientFilter s₁ s₂
  rcases (checkFilteredEquivalence_equivalent_iff strictFilterParser lenientFilterParser
    (fun _ ↦ True) lenientValidFilter).mpr hall with ⟨K, hK⟩
  exact ⟨K, hK, isValidFilteredCertificate_of_checkFilteredEquivalence hK⟩

/-- Whippersnapper cross-family equivalence certificate: for all `n > 0` and `w > 0`,
`checkEquivalence` produces a valid symbolic bisimulation certificate between an `n`-header
`parse-header` parser and a single-header `n`-field `parse-field` parser of field width `w`. -/
theorem parseHeader_parseField_certified (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    ∃ K, checkEquivalence (parseHeaderParser n w hn hw) (parseFieldParser n w hn hw) =
        .equivalent K ∧
      IsValidCertificate (parseHeaderParser n w hn hw) (parseFieldParser n w hn hw) K := by
  rcases (checkEquivalence_equivalent_iff
    (parseHeaderParser n w hn hw) (parseFieldParser n w hn hw)).mpr
    (forall_init_accepts_eq_parseHeader_parseField n w hn hw) with ⟨K, hK⟩
  exact ⟨K, hK, isValidCertificate_of_checkEquivalence hK⟩

/-- Whippersnapper cross-family equivalence certificate: for all `n > 0` and `w > 0`,
`checkEquivalence` produces a valid symbolic bisimulation certificate between a depth-`n`,
fan-out-`1` `parse-complex` parser and an `n`-header `parse-header` parser of field width `w`. -/
theorem parseComplexFanoutOne_parseHeader_certified (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    ∃ K, checkEquivalence (parseComplexFanoutOneParser n w hn hw) (parseHeaderParser n w hn hw) =
        .equivalent K ∧
      IsValidCertificate (parseComplexFanoutOneParser n w hn hw)
        (parseHeaderParser n w hn hw) K := by
  rcases (checkEquivalence_equivalent_iff
    (parseComplexFanoutOneParser n w hn hw) (parseHeaderParser n w hn hw)).mpr
    (forall_init_accepts_eq_parseComplexFanoutOne_parseHeader n w hn hw) with ⟨K, hK⟩
  exact ⟨K, hK, isValidCertificate_of_checkEquivalence hK⟩

/-- Certified self-equivalence of every `parse-field` benchmark parser (`n > 0`, `w > 0`). -/
theorem parseField_self_certified (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    ∃ K, checkEquivalence (parseFieldParser n w hn hw) (parseFieldParser n w hn hw) =
        .equivalent K ∧
      IsValidCertificate (parseFieldParser n w hn hw) (parseFieldParser n w hn hw) K := by
  rcases (checkEquivalence_equivalent_iff
    (parseFieldParser n w hn hw) (parseFieldParser n w hn hw)).mpr
    (fun s₁ s₂ ↦ by rw [accepts_parseFieldParser, accepts_parseFieldParser]) with ⟨K, hK⟩
  exact ⟨K, hK, isValidCertificate_of_checkEquivalence hK⟩

/-- Certified self-equivalence of every `parse-header` benchmark parser (`n > 0`, `w > 0`). -/
theorem parseHeader_self_certified (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    ∃ K, checkEquivalence (parseHeaderParser n w hn hw) (parseHeaderParser n w hn hw) =
        .equivalent K ∧
      IsValidCertificate (parseHeaderParser n w hn hw) (parseHeaderParser n w hn hw) K := by
  rcases (checkEquivalence_equivalent_iff
    (parseHeaderParser n w hn hw) (parseHeaderParser n w hn hw)).mpr
    (fun s₁ s₂ ↦ by rw [accepts_parseHeaderParser, accepts_parseHeaderParser]) with ⟨K, hK⟩
  exact ⟨K, hK, isValidCertificate_of_checkEquivalence hK⟩

/-- Certified self-equivalence of every fan-out-`1` `parse-complex` benchmark parser (`n > 0`,
`w > 0`). -/
theorem parseComplexFanoutOne_self_certified (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    ∃ K, checkEquivalence (parseComplexFanoutOneParser n w hn hw)
        (parseComplexFanoutOneParser n w hn hw) = .equivalent K ∧
      IsValidCertificate (parseComplexFanoutOneParser n w hn hw)
        (parseComplexFanoutOneParser n w hn hw) K := by
  rcases (checkEquivalence_equivalent_iff
    (parseComplexFanoutOneParser n w hn hw) (parseComplexFanoutOneParser n w hn hw)).mpr
    (fun s₁ s₂ ↦ by
      rw [accepts_parseComplexFanoutOneParser, accepts_parseComplexFanoutOneParser]) with ⟨K, hK⟩
  exact ⟨K, hK, isValidCertificate_of_checkEquivalence hK⟩

/-- Explicit 3-element symbolic bisimulation certificate for `parseFieldParser n w hn hw` against
itself: `{initTGF P P, ⟨P.accept, P.accept, 0, 0, .top⟩, ⟨P.reject, P.reject, 0, 0, .top⟩}`. -/
def parseFieldSelfCert (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    Finset (TGF (parseFieldParser n w hn hw) (parseFieldParser n w hn hw)) :=
  let P := parseFieldParser n w hn hw
  {initTGF P P, ⟨P.accept, P.accept, 0, 0, .top⟩, ⟨P.reject, P.reject, 0, 0, .top⟩}

theorem parseFieldSelfCert_def (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    parseFieldSelfCert n w hn hw =
      let P := parseFieldParser n w hn hw
      {initTGF P P, ⟨P.accept, P.accept, 0, 0, .top⟩, ⟨P.reject, P.reject, 0, 0, .top⟩} := rfl

/-- Direct syntactic certificate validation for the explicit 3-TGF certificate
`parseFieldSelfCert n w hn hw`. -/
theorem isValidCertificate_parseFieldSelfCert (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    IsValidCertificate (parseFieldParser n w hn hw) (parseFieldParser n w hn hw)
      (parseFieldSelfCert n w hn hw) := by
  let P := parseFieldParser n w hn hw
  have hval : ∀ γ ∈ parseFieldSelfCert n w hn hw, γ.IsValid := fun γ hγ ↦ by
    rw [parseFieldSelfCert_def] at hγ
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · exact isValid_initTGF P P
    · rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact (TGF.isValid_iff _).mpr ⟨P.bufCap_pos _, P.bufCap_pos _⟩
      · rw [Finset.mem_singleton.mp hγ]
        exact (TGF.isValid_iff _).mpr ⟨P.bufCap_pos _, P.bufCap_pos _⟩
  refine ⟨hval, by rw [parseFieldSelfCert_def]; exact Finset.mem_insert_self _ _, fun γ hγ ↦ ?_,
    fun γ hγ σ hσ ↦ ?_⟩
  · rw [parseFieldSelfCert_def] at hγ
    rcases Finset.mem_insert.mp hγ with rfl | hγ; · exact Iff.rfl
    rcases Finset.mem_insert.mp hγ with rfl | hγ; · exact Iff.rfl
    rw [Finset.mem_singleton.mp hγ]
  · rw [entails_disjSameTemplate_iff_models_imp_denoteTGFSet
      (isValid_of_mem_succTGFs (hval γ hγ) hσ)]
    intro c₁' c₂' hσmod
    rcases (exists_succTGFs_models_iff (hval γ hγ) c₁' c₂').mp ⟨σ, hσ, hσmod⟩
      with ⟨c₁, c₂, hmod, z, hz, rfl, rfl⟩
    rcases (TGF.models_iff γ c₁ c₂).mp hmod with ⟨hq₁, hq₂, hn₁, hn₂, _⟩
    rw [parseFieldSelfCert_def] at hγ
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · have hnt₁ : c₁.state ≠ P.accept ∧ c₁.state ≠ P.reject := hq₁ ▸ P.start_isNonTerminal
      have hnt₂ : c₂.state ≠ P.accept ∧ c₂.state ≠ P.reject := hq₂ ▸ P.start_isNonTerminal
      have hlen : z.length = n * w := by
        rw [hz, leapLen_def, initTGF_qLeft, initTGF_nLeft, initTGF_qRight, initTGF_nRight,
          Nat.sub_zero, min_self, P.bufCap_of_nonTerminal P.start_isNonTerminal]
        exact parseFieldParser_op_bitSize n w hn hw _ _
      have heq₁ : (c₁.buf ++ z).length = (P.op c₁.state hnt₁).bitSize := by
        rw [List.length_append, hn₁, initTGF_nLeft, Nat.zero_add, hlen]
        exact (parseFieldParser_op_bitSize n w hn hw _ _).symm
      have heq₂ : (c₂.buf ++ z).length = (P.op c₂.state hnt₂).bitSize := by
        rw [List.length_append, hn₂, initTGF_nRight, Nat.zero_add, hlen]
        exact (parseFieldParser_op_bitSize n w hn hw _ _).symm
      rw [P.evalFrom_eq_bufCap c₁ z hnt₁ heq₁, P.evalFrom_eq_bufCap c₂ z hnt₂ heq₂]
      refine (denoteTGFSet_iff P P _ _ _).mpr ⟨⟨P.accept, P.accept, 0, 0, .top⟩, ?_, ?_⟩
      · rw [parseFieldSelfCert_def]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact (TGF.models_iff _ _ _).mpr ⟨rfl, rfl, rfl, rfl, by simp⟩
    · have hterm : (c₁.state = P.accept ∨ c₁.state = P.reject) ∧
          (c₂.state = P.accept ∨ c₂.state = P.reject) ∧
          leapLen P P γ.qLeft γ.nLeft γ.qRight γ.nRight = 1 := by
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact ⟨Or.inl hq₁, Or.inl hq₂, by rw [leapLen_def, P.bufCap_accept]; rfl⟩
        · rw [Finset.mem_singleton.mp hγ] at hq₁ hq₂ ⊢
          exact ⟨Or.inr hq₁, Or.inr hq₂, by rw [leapLen_def, P.bufCap_reject]; rfl⟩
      have hzne : z ≠ [] := fun hnil ↦ by
        rw [hnil] at hz; exact absurd (hz.trans hterm.2.2) nofun
      rw [P.evalFrom_terminal_of_nonempty c₁ hterm.1 hzne,
        P.evalFrom_terminal_of_nonempty c₂ hterm.2.1 hzne]
      refine (denoteTGFSet_iff P P _ _ _).mpr ⟨⟨P.reject, P.reject, 0, 0, .top⟩, ?_, ?_⟩
      · rw [parseFieldSelfCert_def]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact (TGF.models_iff _ _ _).mpr ⟨rfl, rfl, rfl, rfl, by simp⟩

end Papers.arxiv_2608_01982
