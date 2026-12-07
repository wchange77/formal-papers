# Mechanized Metatheory of Forward Reasoning for End-to-End Linearizability Proofs

Lean 4 formalization of *Mechanized Metatheory of Forward Reasoning for End-to-End
Linearizability Proofs* by Zachary Kent, Ugur Y. Yavuz, Siddhartha Jayanti, Stephanie Balzer,
and Guy Blelloch (`arXiv:2509.06872`).

All results in the paper—the concurrent system model and operational semantics, the
metaconfiguration tracking soundness, completeness, and adequacy metatheorems, and the
end-to-end linearizability proof for the concurrent read/write register implemented from a
read/CAS base register—are formalized unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Mechanized Metatheory of Forward Reasoning for End-to-End Linearizability Proofs*
- **Author(s)**: Zachary Kent, Ugur Y. Yavuz, Siddhartha Jayanti, Stephanie Balzer, Guy Blelloch
- **Copyright**: Copyright © 2025 Zachary Kent, Ugur Y. Yavuz, Siddhartha Jayanti, Stephanie Balzer, and Guy Blelloch (`\Copyright{Zachary Kent, Ugur Y. Yavuz, Siddhartha Jayanti, Stephanie Balzer, and Guy Blelloch}`)
- **Source**: https://arxiv.org/abs/2509.06872 (`arXiv:2509.06872`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2509_06872` and are re-exported by
`Papers/arxiv_2509_06872.lean`:

- **`Papers/arxiv_2509_06872/Model.lean`** (Section 3):
  Value domain (`Val`), shared object types (`ObjectType`, `Object`), lines and runs (`Line`,
  `Run`, `Run.final`, `Run.behavior`, `WellFormedRun`), imperative term/statement syntax and
  big-step dynamics (`Term`, `Stmt`, `Signal`, `TermEval`, `StmtEval`), frame and global
  implementation dynamics (`Implementation`, `Frame`, `ProcedureSignal`, `FrameEval`,
  `ImplConfig`, `ImplStep`, `WFImpl`), reference atomic runs (`Status`, `AtomicConfig`,
  `AtomicStep`, `WFAtomic`), Lynch-style linearizability (`IsLinearization`, `Linearizable`),
  and the canonical two-line atomic implementation (`atomicImpl`, `atomicImpl_linearizable`).
- **`Papers/arxiv_2509_06872/Tracker.lean`** (Section 4):
  Metaconfigurations (`MetaConfig`), multistep pending linearization `δ*` (`Multistep`),
  tracker update operators (`linearizePending`, `evolveInv`, `evolveRet`, `evolve`), augmented
  configurations and well-formed runs (`AugConfig`, `initialTracker`, `AugStep`, `WFAug`),
  run embedding and projection (`embed`, `project` and their mutual-inverse and well-formedness
  preservation theorems), and the core metatheory (`soundness`, `completeness`, `adequacy`).
- **`Papers/arxiv_2509_06872/RegisterCaseStudy.lean`** (Section 5):
  Specification of the concurrent read/write register (`RWObj`, `RWOp`, `rwDelta`,
  `rwObjectType`) and base read/CAS register (`RCASObj`, `RCASOp`, `rcasDelta`,
  `rcasObjectType`), the concurrent register implementation (`rwImpl`), its end-to-end
  linearizability proof via `adequacy` (`rwImpl_tracker_nonempty`, `rwImpl_linearizable`),
  a concrete two-process witness exercising the future-dependent failed-CAS interleaving
  (`rwImpl_failed_cas_run_witness`), and a sharpness counterexample proving a faulty register
  fails linearizability via the completeness direction of `adequacy`
  (`badRegisterImpl_not_linearizable`).

## Main Results Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2509_06872.*`) | Summary |
| :--- | :--- | :--- |
| §3.1–3.4 (`L471–760`) | `Val`, `ObjectType`, `Object`, `Line`, `Run`, `Implementation`, `ImplStep`, `AtomicStep`, `Linearizable`, `atomicImpl_linearizable` | Concurrent system model, imperative semantics, atomic runs, and Lynch-style linearizability |
| §4.1 (`L948–953`) | `embed`, `project`, `project_embed`, `embed_project_of_wfAug`, `wfAug_embed`, `wfImpl_project` | Isomorphism between implementation runs and well-formed augmented runs |
| Lemma (`\label{lem:soundness}`, `L877–879`) | `soundness` | Every atomic configuration in the final tracker of a well-formed augmented run is the final configuration of a linearization |
| Lemma (`\label{lem:completeness}`, `L919–922`) | `completeness` | Every linearization of a well-formed augmented run has its final configuration in the final tracker |
| Theorem (Adequacy) (`L860–868`, `L954–966`) | `adequacy`, `linearizable_of_tracker_nonempty`, `tracker_nonempty_of_linearizable` | `Linearizable impl ↔ ∀ r, WFAug impl r → ∃ σ f, r.final.tracker σ f` |
| §5 Case Study (`L984–1023`) | `rwImpl`, `rwImpl_tracker_nonempty`, `rwImpl_linearizable` | End-to-end linearizability of the `RWCELL` implementation over `RCASCELL` |
| §5 Non-vacuity & sharpness | `rwImpl_failed_cas_run_witness`, `badRegisterImpl_not_linearizable` | Concrete failed-CAS execution witness and non-linearizable counterexample |

## Formalization Notes

- **Generalization over process and object types:** Instead of requiring `Countable` on process
  identifiers or `EqDecision` on object identifiers (as in the Rocq snippets of `main.tex`),
  single-point updates are expressed via relational predicates (`IsUpdate` and `IsDepUpdate`),
  so all model, tracker, and case-study theorems hold for arbitrary universe-polymorphic
  process types `Proc : Type u`, variable types `Var : Type s`, and independent base/target
  object universes.
- **Concrete syntax and case-study procedures:** The staged arXiv TeX source (`main.tex`)
  references figure labels (`fig:syntax`, `fig:sem:stmt`, `fig:sem:conf`, `fig:sem:atomic`,
  `fig:multistep`, `fig:rwcas`) whose bodies are not inlined in `main.tex`, while defining all
  constructor and evaluation macros in the preamble (`main.tex:35–102`) and describing every
  rule and procedure in prose (`main.tex:559–741, 781–836, 997–1022`). The formalized term,
  statement, frame, configuration, atomic, multistep, and `RWCELL`/`RCASCELL` definitions
  follow those preamble macros and prose specifications faithfully, with two-line `Read`
  (`[x := Read(); return x]`) and three-line `Write(y)`
  (`[x := Read(); CAS(x, y); return ()]`).
- **Well-formedness hypothesis in Adequacy and Soundness:** As stated in the prose of
  `main.tex:860–863` ("every augmented run admitted by that implementation") and used in the
  proof of `\label{lem:soundness}` (`main.tex:890`, "Because we assume that $r$ is
  well-formed"), the formal statements of `adequacy`, `soundness`, and `completeness` carry the
  explicit `WFAug impl r` well-formedness hypothesis.
