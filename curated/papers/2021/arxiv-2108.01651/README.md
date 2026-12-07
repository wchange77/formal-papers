# An Impossibility Result on Strong Linearizability in Message-Passing Systems (`arXiv:2108.01651`)

Lean 4 (`v4.36.0`) formalization of the complete mathematical content of David Yu Cheng Chan, Vassos Hadzilacos, Xing Hu, and Sam Toueg, *"An Impossibility Result on Strong Linearizability in Message-Passing Systems"* (`arXiv:2108.01651`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Impossibility Result on Strong Linearizability in Message-Passing Systems*
- **Author(s)**: David Yu Cheng Chan, Vassos Hadzilacos, Xing Hu, Sam Toueg
- **Copyright**: \copyrightyear{2021}
- **Source**: https://arxiv.org/abs/2108.01651 (`arXiv:2108.01651`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

All definitions, algorithms, observations, claims, subclaims, theorems, and corollaries compiled in `main.tex` (Sections 2, 3.1, 3.2, and Appendix A) are formalized inside `namespace Papers.arxiv_2108_01651` and re-exported by `Papers/arxiv_2108_01651.lean`.

Upstream library reuse:

- **`Cslib`**: `Cslib.LTS`, `Cslib.ωSequence`, `Cslib.LTS.OmegaExecution.flatten_mTr` (transition systems, multistep and omega executions, segment flattening).
- **`CslibFrontier`**: `CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.{Basic,CallIndex,Locality}` and `CslibFrontier.Foundations.Data.List.FilterPos` (`Event`, `History`, `OpCall`, `OpId`, `SeqSpec`, `SeqSpec.ofMachine`, `History.WellFormed`, `History.IsSequential`, `History.complete`, `History.IsExtension`, `History.Equivalent`, `History.prec`, `IsLinearizable`, `countProcCalls`, `opIdAt`, `prec_flatMap_toEvents_opIdAt_iff`, `List.nthFilterPos`).
- **`Mathlib`**: finite sets/types (`Finset`, `Fintype`), multisets (`Multiset`) for unordered asynchronous message buffers, set cardinality (`Set.ncard`), and order/algebra lemmas.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2108_01651.lean](Papers/arxiv_2108_01651/) | Root export module for `Papers.arxiv_2108_01651`. |
| [MessagePassing.lean](Papers/arxiv_2108_01651/MessagePassing.lean) | Section 2: FLP asynchronous message-passing model (`Impl`, `Impl.lts`, `Impl.objHistory`), 1-resilient lock-freedom (`Impl.IsOneResilientLockFree`), linearizability, strong linearizability, Test-or-Set (`tosSpec`), registers (`regSpec`), and write strong-linearizability (`Impl.IsWriteStronglyLinearizable`). |
| [Bivalency.lean](Papers/arxiv_2108_01651/Bivalency.lean) | Generic FLP asynchronous bivalency framework (`AsyncSystem`, commutativity of disjoint steps, fair execution construction, `IsValent`, `IsBivalent`, `bivalent_in_D`, `exists_fair_bivalent_exec`). |
| [TestOrSetAlg.lean](Papers/arxiv_2108_01651/TestOrSetAlg.lean) | Section 3.1 Algorithm `A` (`tosAlg`), invariants (`ToSInv`), step/history/omega projections onto `I`, and response tracking. |
| [TestOrSet.lean](Papers/arxiv_2108_01651/TestOrSet.lean) | Section 3.1: Observations `obs:ToSVal`/`obs:ToSBoV`/`obs:ToSBiV`, Claims `thm:ToSInit`/`thm:ToSCompleteMeansUni`/`thm:ToSNoDeli`, and Theorem 1 (`thm:ToS`). |
| [Reductions.lean](Papers/arxiv_2108_01651/Reductions.lean) | Section 3.1 Corollary 1 (`cor:OO`): generic ToS reduction and impossibility for SWSR registers, max-registers, snapshots, and counters. |
| [Register2W1RAlg.lean](Papers/arxiv_2108_01651/Register2W1RAlg.lean) | Section 3.2 Algorithm `A` (`reg2w1rAlg`, Figure 2) over `M ⊕ Unit`, invariants (`Reg2W1RInv`), and execution projections. |
| [Register2W1RHist.lean](Papers/arxiv_2108_01651/Register2W1RHist.lean) | Section 3.2 per-process history tracking, causal write-before-read precedence (`reg2w1r_history_facts`), and read-response soundness. |
| [Register2W1R.lean](Papers/arxiv_2108_01651/Register2W1R.lean) | Section 3.2: Observations `obs:Val`/`obs:BoV`/`obs:BiV`, Subclaim `scm:Hv`, Claims `thm:2W1RInit`/`thm:2W1RCompleteMeansUni`/`thm:2W1RNoDeli`, and Theorem 2 (`thm:2W1R`). |
| [ProgressComparison.lean](Papers/arxiv_2108_01651/ProgressComparison.lean) | Appendix A: client-server nonblocking (`Impl.IsNonblocking`), Observation `obs:one`, the `(n - 2)`-ack-waiting zero-object implementation (`ackWaitImpl`), and Observation `obs:two`. |
| [Witnesses.lean](Papers/arxiv_2108_01651/Witnesses.lean) | Concrete non-vacuity and drop-one-hypothesis sharpness witnesses on `Fin 2` and `Fin 4` (`immediateImpl`, `centralCoordImpl`). |

## Paper-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2108_01651`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition `def-T` (`main.tex:445-471`), `L-T` (`main.tex:473-478`) | `Impl.IsLinearizationOf`, `Impl.IsLinearizationFn`, `Impl.IsLinearizableImpl` |
| Definition `OneResilient` (`main.tex:486-494`, `1619-1626`) | `Impl.IsOneResilientLockFree` |
| Definition `def-ToS` (`main.tex:506-532`) | `ToSOp`, `ToSResp`, `tosSpec`, `tosCanInvoke`, `mem_tosSpec_flatMap_iff` |
| Definition `def:SL` (`main.tex:540-550`), `L-ToS` (`main.tex:553-558`) | `Impl.IsStrongLinearizationFn`, `Impl.IsStronglyLinearizable`, `IsStronglyLinearizableToS` |
| Definition `def-Reg` (`main.tex:570-597`) | `RegOp`, `RegResp`, `regSpec`, `swsrCanInvoke`, `reg2w1rCanInvoke`, `mem_regSpec_flatMap_iff` |
| Definition `def:WSL` (`main.tex:603-615`), `L-Reag` (`main.tex:618-624`) | `writeSubhistory`, `Impl.IsWriteStrongLinearizationFn`, `Impl.IsWriteStronglyLinearizable` |
| Algorithm `A` (`algo:ToSA`, `main.tex:939-957`) | `tosAlg`, `ToSInv`, `tosProjectStep`, `tosProjectHist`, `tosProject_omega` |
| Observation `obs:ToSVal` (`main.tex:979-988`) | `obs_tos_val` |
| Observation `obs:ToSBoV` (`main.tex:990-1013`) | `obs_tos_not_both_valent` |
| Observation `obs:ToSBiV` (`main.tex:1015-1028`) | `obs_tos_bivalent_reaches_valent` |
| Claim `thm:ToSInit` (`main.tex:1030-1050`) | `claim_tos_init_bivalent` |
| Claim `thm:ToSCompleteMeansUni` (`main.tex:1052-1096`) | `claim_tos_bivalent_no_completed` |
| Claim `thm:ToSNoDeli` (`main.tex:1098-1167`) | `claim_tos_no_deli` |
| **Theorem 1** (`thm:ToS`, `main.tex:925-1196`) | `no_oneResilient_lockFree_stronglyLinearizable_tos`, `no_oneResilient_lockFree_stronglyLinearizable_tos_fin` |
| **Corollary 1** (`cor:OO`, `main.tex:1198-1201`) | `no_oneResilient_lockFree_stronglyLinearizable_swsr`, `no_oneResilient_lockFree_stronglyLinearizable_maxReg`, `no_oneResilient_lockFree_stronglyLinearizable_snapshot`, `no_oneResilient_lockFree_stronglyLinearizable_counter`, `cor_other_objects` |
| Algorithm `A` (`algo:A`, `main.tex:1221-1255`) | `reg2w1rAlg`, `Reg2W1RInv`, `reg2w1rProjectStep`, `reg2w1rProjectHist`, `reg2w1r_history_facts` |
| Observation `obs:Val` (`main.tex:1303-1311`) | `obs_reg2w1r_val` |
| Observation `obs:BoV` (`main.tex:1314-1334`) | `obs_reg2w1r_not_both_valent` |
| Observation `obs:BiV` (`main.tex:1337-1350`) | `obs_reg2w1r_bivalent_reaches_valent` |
| Claim `thm:2W1RInit` (`main.tex:1352-1375`) | `claim_reg2w1r_init_bivalent` |
| Subclaim `scm:Hv` (`main.tex:1403-1423`) | `subclaim_reg2w1r_write_order` |
| Claim `thm:2W1RCompleteMeansUni` (`main.tex:1377-1449`) | `claim_reg2w1r_bivalent_no_completed` |
| Claim `thm:2W1RNoDeli` (`main.tex:1454-1523`) | `claim_reg2w1r_no_deli` |
| **Theorem 2** (`thm:2W1R`, `main.tex:1203-1553`) | `no_oneResilient_lockFree_writeStronglyLinearizable_2w1r`, `no_oneResilient_lockFree_writeStronglyLinearizable_2w1r_fin` |
| Definition `NonBlocking` (`main.tex:1634-1640`) | `csCanInvoke`, `Impl.ActiveClient`, `Impl.IsNonblocking` |
| **Observation `obs:one`** (`main.tex:1644-1669`) | `obs_nonblocking_imp_oneResilient_lockFree` |
| **Observation `obs:two`** (`main.tex:1677-1705`) | `trivialZeroSpec`, `ackWaitImpl`, `ackWaitImpl_isStronglyLinearizable`, `ackWaitImpl_isOneResilientLockFree`, `ackWaitImpl_not_nonblocking`, `obs_exists_oneResilient_lockFree_not_nonblocking` |
| Non-vacuity & sharpness witnesses | `witness_nonblocking_fin4`, `witness_tos_lockFree_without_strongLin`, `centralCoordImpl_isStronglyLinearizable`, `witness_tos_stronglyLinearizable_without_lockFree`, `witness_2w1r_writeStronglyLinearizable_without_lockFree` |
