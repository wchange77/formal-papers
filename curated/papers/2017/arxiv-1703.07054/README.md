# Name-free combinators for concurrency (`arXiv:1703.07054v2`)

Lean 4 formalization of Lucius Gregory Meredith and Michael Stay, *"Name-free combinators for
concurrency"* (`arXiv:1703.07054v2`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

**Scope summary:** All four process calculi (Yoshida combinators, RHO combinators, the
$\rho$-calculus, and the $\pi$-calculus with name equivalence), parametric weak $\mathcal{N}$-barbed
bisimilarity (connected to `Cslib.Foundations.Semantics.LTS`), and every valid structural and
operational result in the paper—including replication unfolding, quote freshness, polarity
preservation, and Appendix Example 1—are formalized and proved. During formalization, both
literal headline biconditionals (**Theorem 1** in §2.2 and **Theorem 2** in the Appendix) were
found to be false as stated under all standing hypotheses of `arXiv:1703.07054v2`; accordingly, this
package commits `0`-`sorry` standard-Lean-axioms disproof theorems and standing-hypothesis
non-vacuity witnesses for both refuted theorems, together with positive faithfulness/repaired
theorems clarifying the minimal semantic repairs (dropping `*(@(P)) ≡ P` in RHO combinators and
replacing `x!(@Q) ↦ x!(Q)` with `x!(y) ↦ x!(*y)` in the $\pi$-to-$\rho$ translation).

## Source & Attribution

- **Title**: *Name-free combinators for concurrency*
- **Author(s)**: Lucius Gregory Meredith, Michael Stay
- **Copyright**: Copyright © 2017 Lucius Gregory Meredith, Michael Stay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1703.07054v2 (`arXiv:1703.07054v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Both literal headline theorems in `main.tex` (`arXiv:1703.07054v2`) are
disproved under all standing and local hypotheses of the paper, strictly under standard Lean axioms:

- **Theorem 1** (`main.tex:777-779`, `arXiv:1703.07054v2`): $P \stackrel{\centerdot}{\approx}_{\pi} Q \iff \llbracket P \rrbracket \stackrel{\centerdot}{\approx}_{\mathsf{FN}(P)} \llbracket Q \rrbracket$ is disproved by `Papers.arxiv_1703_07054.theorem1_literal_refuted` (direct negation of both the literal $\mathsf{FN}(P)$ and symmetrized $\mathsf{FN}(P) \cup \mathsf{FN}(Q)$ biconditionals on `Papers.arxiv_1703_07054.yoshidaToRho`), `Papers.arxiv_1703_07054.theorem1_refuted_asymmetric_fn` (asymmetric observation set $\mathsf{FN}(P)$ on $P = 0$, $Q = \mathsf{m}(@0, @0)$), `Papers.arxiv_1703_07054.theorem1_refuted_backward_symmetric` (reverse direction `⇐` under $\mathsf{FN}(P) = \mathsf{FN}(Q)$), and `Papers.arxiv_1703_07054.theorem1_refuted_forward_symmetric` (forward direction `⇒` for $c \in \mathsf{FN}(P) \cap \mathsf{FN}(Q)$ and every $\mathcal{N} \ni c$, refuting both $\mathsf{FN}(P)$ and $\mathsf{FN}(P) \cup \mathsf{FN}(Q)$). Standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_1703_07054.yoshidaToRho_nonvacuity`, and the repaired strict-RHO variant (omitting `*(@(P)) ≡ P`) recovers exact faithfulness on atomic combinators in `Papers.arxiv_1703_07054.yoshidaAtomicToStrictRho_faithful`.
- **Theorem 2 (Correctness)** (`main.tex:1054-1056`, `arXiv:1703.07054v2`): $P \stackrel{\centerdot}{\approx}_{\pi} Q \iff \llbracket P \rrbracket \stackrel{\centerdot}{\approx}_{r(\mathsf{FN}(P))} \llbracket Q \rrbracket$ is disproved by `Papers.arxiv_1703_07054.theorem2_literal_refuted` (direct negation of both the literal $\mathsf{FN}(P)$ and symmetrized $\mathsf{FN}(P) \cup \mathsf{FN}(Q)$ biconditionals on `Papers.arxiv_1703_07054.piToRho`), `Papers.arxiv_1703_07054.theorem2_refuted_asymmetric_fn` (asymmetric observation set $\mathsf{FN}(P)$ on $P = 0$, $Q = a!(b)$), and `Papers.arxiv_1703_07054.theorem2_refuted_bound_payload` (forward direction `⇒` on the `new`-free, replication-free fragment with $\mathsf{FN}(P) = \mathsf{FN}(Q)$ under both plain $\pi$-calculus reduction and full Appendix §4.4 reduction with name equivalence, for every $\mathcal{N} \ni c$). Standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_1703_07054.piToRho_nonvacuity`, while the repaired output rule $x!(y) \mapsto x!(*y)$ restores the expected weak `{c}`-barb in `Papers.arxiv_1703_07054.repaired_counterexample_exhibits_barb` and proves Appendix Example 1 in `Papers.arxiv_1703_07054.example_repaired_rho_barbedBisim`.

Downstream results not formalized (depend on refuted Theorem 1 / Theorem 2): None (neither refuted
theorem is invoked by any subsequent compiled theorem in `main.tex`).

## Formalization Notes

All references below are to the compiled source `main.tex`
(`arXiv:1703.07054v2`).

### Theorem 1 and the RHO Combinator Calculus (`main.tex:449-802`)

1. **Structural congruence `*(@(P)) ≡ P` (Definition 3, `main.tex:475-481`) interacts globally with dereference reduction (`main.tex:467, 479-480, 777-779`):**
   In the RHO combinator calculus, structural congruence includes the commutative monoid laws
   (`0 | Q ≡ Q`, `main.tex:479`) and `*(@(P)) ≡ P` (`main.tex:480`), while reduction includes
   `*(a) | m(a, P) → P` (`main.tex:467`). Combining these gives
   `Q | m(@Q, P) ≡ *(@Q) | m(@Q, P) → P` for every pair of processes `Q, P`, and in particular
   `m(@0, P) ≡ 0 | m(@0, P) ≡ *(@0) | m(@0, P) → P`
   (`Papers.arxiv_1703_07054.rhoCombRed_deref_collapse`,
   `Papers.arxiv_1703_07054.rhoCombRed_msg_quote_zero`). This breaks both directions of Theorem 1
   even on `new`-free, replication-free Yoshida processes—the reverse direction `⇐` even with
   $\mathsf{FN}(P) = \mathsf{FN}(Q)$
   (`Papers.arxiv_1703_07054.theorem1_refuted_backward_symmetric`), and the forward direction `⇒`
   even with $c \in \mathsf{FN}(P) \cap \mathsf{FN}(Q)$
   (`Papers.arxiv_1703_07054.theorem1_refuted_forward_symmetric`), yielding the direct refutation
   `Papers.arxiv_1703_07054.theorem1_literal_refuted` for both $\mathsf{FN}(P)$ and
   $\mathsf{FN}(P) \cup \mathsf{FN}(Q)$ (with standing-hypothesis non-vacuity witness
   `Papers.arxiv_1703_07054.yoshidaToRho_nonvacuity`). It also affects Remark 1 at
   `main.tex:792-802`: although no rewrite rule introduces `*a`, the structural congruence law
   `*(@(P)) ≡ P` allows any process `P` to be rewritten to `*(@P)` and react with `m(@P, Q)`.
   Omitting `*(@(P)) ≡ P` from structural congruence (`StrictRhoCombStructCong`) preserves the
   3-step replication unfolding of Definition 4 (`Papers.arxiv_1703_07054.strictRhoRep_unfolds`),
   preserves top-level dereference-freeness
   (`Papers.arxiv_1703_07054.strictRhoCombRed_preserves_topDerefFree`), and restores exact
   $\mathcal{N}$-barbed faithfulness on atomic Yoshida combinators
   (`Papers.arxiv_1703_07054.yoshidaAtomicToStrictRho_faithful`).
2. **Asymmetric observation set $\mathsf{FN}(P)$ (`main.tex:777-779`):**
   Because the right-hand side observes only $\mathsf{FN}(P)$ rather than
   $\mathsf{FN}(P) \cup \mathsf{FN}(Q)$, choosing $P = 0$ ($\mathsf{FN}(P) = \emptyset$) and
   $Q = \mathsf{m}(@0, @0)$ makes $\llbracket P \rrbracket \stackrel{\centerdot}{\approx}_{\emptyset} \llbracket Q \rrbracket$
   hold vacuously for every translation while $P \not\stackrel{\centerdot}{\approx}_{\pi} Q$
   (`Papers.arxiv_1703_07054.theorem1_refuted_asymmetric_fn`).
3. **Minor notation and equation notes in §2.1–2.2:**
   - `main.tex:330` writes `f(a,b)` in place of `fw(a,b)`, and `main.tex:338` writes `!P` in
     place of `*P` (`yoshidaFreeNames` in `YoshidaCombinators.lean` uses `{a, b}` for `fw(a,b)`
     and `yoshidaFreeNames P` for `*P`).
   - `main.tex:391` writes $\mathsf{m}(b^+, v) | \mathsf{m}(b^+, v)$ in place of
     $\mathsf{m}(b^+, v) | \mathsf{m}(c^+, v)$ (the polarity-preservation claim at `main.tex:390`
     holds for the rewrite rules `main.tex:364-376` and is proved in
     `Papers.arxiv_1703_07054.yoshidaRed_preserves_polarity`).
   - `main.tex:525` retains an extra $\mathsf{m}(x, D(x,v,w) | P)$ copy in the first step of the
     Definition 4 replication unfolding; the three-step reduction `main.tex:523-529` holds cleanly
     without that extra term (`Papers.arxiv_1703_07054.rhoRep_unfolds`).
   - In §2.2's translation equations: `main.tex:586-587` passes process $\mathsf{m}(x, *x)$ in the
     second (name) argument of $\mathsf{b}_{\mathsf{l}}/\mathsf{b}_{\mathsf{r}}$ (the paper notes at
     `main.tex:599-600` that the exact combinators inside fresh names are immaterial; we use
     well-sorted depth-increasing fresh names `rhoCombFreshLeft`/`rhoCombFreshRight`);
     `main.tex:614` writes $\llbracket \mathsf{m}(a, P) \rrbracket_2$ whereas Yoshida messages carry
     a name $b \in @\mathsf{Proc}$ (`yoshidaToRho2` maps $\mathsf{m}(a, @P)$ to $\mathsf{m}(a, P)$,
     and `IsYoshidaToRhoTranslation` captures the atomic clauses up to structural congruence);
     `main.tex:631` repeats $\mathsf{m}(n^r, *n^l)$ in place of $\mathsf{m}(p^r, *p^l)$;
     `main.tex:638` places $\mathsf{m}(p, *n)$ inside the scope of $\mathsf{for}(x \leftarrow p)$
     rather than in parallel outside; `main.tex:649` writes $D(x)$ (1 argument instead of 3) and
     applies $\llbracket - \rrbracket_4$ to nested prefixes without specifying a base rule for `0`,
     `*a`, or general `m(a, P)` in `main.tex:680-722`. All Theorem 1 refutations apply to the
     `new`-free, replication-free fragment and therefore hold independently of how replication and
     $\mathsf{new}$ are translated.
   - §2.1's presentation of Yoshida's (2002) $\pi$-to-Yoshida prefix elimination
     (`main.tex:393-423`) is background context without a theorem statement in `main.tex` and is
     not re-formalized separately.

### Theorem 2 and the Appendix $\pi$-to-$\rho$ Translation (`main.tex:839-1102`)

1. **Static quote-stripping output clause `[[x!(@Q)]]_2nd(n, p) = x!(Q)` (`main.tex:1011, 1054-1056`):**
   Every $\pi$-calculus name in the Appendix is a $\rho$-name $@Q$ (`main.tex:935-936`). Clause
   `main.tex:1011` strips the outer `@` statically at translation time:
   $\llbracket x!(@Q) \rrbracket_{2nd}(n, p) = x!(Q)$. When a bound input variable $y = @R_y$
   appears in output-payload position—as in
   $P = \mathsf{for}(y \leftarrow a)\, b!(y) \mid \mathsf{for}(z \leftarrow b)\, z!(d) \mid a!(c)$—the
   translation yields $\mathsf{for}(y \leftarrow a)\, b!(R_y) \mid \cdots$, in which $y$ no longer
   occurs free in $R_y$ (for $y \neq @0$). Consequently, substituting $@R_c$ for $y$ leaves the
   payload $R_y$ unchanged instead of forwarding $c$, so $\llbracket P \rrbracket$ never produces a
   barb on $c$, whereas $Q = \mathsf{for}(y \leftarrow a)\, b!(c) \mid \mathsf{for}(z \leftarrow b)\, z!(d) \mid a!(c)$
   is barbed bisimilar to $P$ in the $\pi$-calculus (for every observation set, under both `PiRed`
   and full `PiRhoRed` with name equivalence `main.tex:965` in Definition 10) and
   $\llbracket Q \rrbracket$ exhibits a weak barb on $c$
   (`Papers.arxiv_1703_07054.theorem2_refuted_bound_payload` and
   `Papers.arxiv_1703_07054.theorem2_literal_refuted`, with standing-hypothesis non-vacuity
   witness `Papers.arxiv_1703_07054.piToRho_nonvacuity`).
2. **Asymmetric observation set $r(\mathsf{FN}(P))$ (`main.tex:1054-1056`):**
   As in Theorem 1, taking $P = 0$ ($\mathsf{FN}(P) = \emptyset$) and $Q = a!(b)$ makes the
   right-hand side hold vacuously while $P \not\stackrel{\centerdot}{\approx}_{\pi} Q$
   (`Papers.arxiv_1703_07054.theorem2_refuted_asymmetric_fn`). The map $r$ in `main.tex:1055` is
   not defined in the Appendix because $\pi$-names are already instantiated as $\rho$-names
   (`main.tex:935-936`); our refutations hold for the identity map and for every observation set
   $\mathcal{N} \ni c$.
3. **Repaired output clause and Appendix Example 1 (`main.tex:1069-1101`):**
   Replacing `main.tex:1011` with $\llbracket x!(y) \rrbracket_{2nd}(n, p) = x!(*y)$
   (`Papers.arxiv_1703_07054.piToRhoRepaired2nd`) preserves bound variables under $\rho$-calculus
   substitution (`(*y){@Q/y} = Q`) and matches the authors' own output expressions in Appendix
   Example 1 (`main.tex:1072, 1076`, noting the right-hand parenthesization typo in
   `main.tex:1072`). Under this repaired translation, the Theorem 2 counterexample exhibits the
   expected weak `{c}`-barb (`Papers.arxiv_1703_07054.repaired_counterexample_exhibits_barb`), and
   $(\mathsf{new}\;v)(\mathsf{new}\;v)\,u!(v)$ and $(\mathsf{new}\;v)\,u!(v)$ execute 2 vs. 1
   allocation steps while remaining $\{u\}$-barbed bisimilar
   (`Papers.arxiv_1703_07054.example_doubleNew_two_steps`,
   `Papers.arxiv_1703_07054.example_singleNew_one_step`,
   `Papers.arxiv_1703_07054.example_repaired_rho_barbedBisim`).
4. **Additional Appendix formula notes:**
   - `main.tex:874` omits `*` in $\mathsf{FN}(*x) = \{x\}$.
   - `main.tex:998-1001`: when $\mathsf{FN}(P) = \emptyset$, the empty products give $n = p = @0$,
     violating $n \neq p$; `piInitN`/`piInitP` instead pick `rhoNameOfNat (max + 1)` and
     `rhoNameOfNat (max + 2)`, proved distinct and fresh modulo `RhoNameEq`
     (`piInitN_not_nameEq_initP`, `piInitN_not_mem_freeNames`, `piInitP_not_mem_freeNames`).
   - `main.tex:1023, 1026, 1032, 1037` write $\rho$-calculus names in process-payload positions
     (`p!(n)`, `x!(x)`, `n^r!(n^l)`, `p^r!(p^l)`); following the standard $\rho$-calculus grammar
     (`main.tex:855-858`), we represent name payloads as `*n` (`RhoProc.deref`).
   - `main.tex:1036` reuses the outer bound variable `n` in `n^l` under replication; our Theorem 2
     refutations lie in the `new`-free, replication-free fragment and are independent of the `rep`
     clause.

## Modules & Upstream Reuse

Upstream reuse: `Papers.arxiv_1703_07054.BarbedBisimulation` builds on
`Cslib.Foundations.Semantics.LTS.Basic` and `Cslib.Foundations.Semantics.LTS.Relation`
(`BarbedSystem.toLTS`, `BarbedSystem.multiRed_iff_canReach`).

| Module | Contents & Key Declarations |
| :--- | :--- |
| `BarbedBisimulation.lean` | `BarbedSystem`, `toLTS`, `MultiRed`, `WeakBarb`, `IsBarbedBisim`, `BarbedBisimilar`, `barbedBisimilar_equivalence`, `barbedBisimilar_iff_of_embed` |
| `YoshidaCombinators.lean` | `YoshidaProc`, `YoshidaStructCong`, `YoshidaRed`, `yoshidaRed_preserves_polarity`, `YoshidaBarb`, `yoshidaWeakBarbedBisim`, `yoshidaStructCong_iff_atomicFlat` |
| `RhoCombinators.lean` | `RhoCombProc`, `RhoCombName`, `RhoCombStructCong`, `RhoCombRed`, `rhoRep_unfolds`, `rhoComb_quote_not_mem_subNames`, `rhoCombRed_deref_collapse`, `rhoComb_core_rules_preserve_polarity`, `StrictRhoCombRed`, `strictRhoRep_unfolds`, `strictRhoCombRed_preserves_topDerefFree` |
| `YoshidaToRho.lean` | `yoshidaToRho`, `IsYoshidaToRhoTranslation`, `yoshidaToRho_nonvacuity`, `theorem1_refuted_asymmetric_fn`, `theorem1_refuted_backward_symmetric`, `theorem1_refuted_forward_symmetric`, `theorem1_literal_refuted`, `yoshidaAtomicToStrictRho_faithful` |
| `RhoCalculus.lean` | `RhoProc`, `RhoName`, `RhoStructCong`, `RhoNameEq`, `RhoRed`, `RhoBarb`, `rhoWeakBarbedBisim`, `rhoCanonSig`, `rhoNameOfNat_not_nameEq`, `rhoRed_flatQ` |
| `PiCalculus.lean` | `PiProc`, `piSubst`, `PiStructCong`, `PiRed`, `PiBarb`, `piWeakBarbedBisim`, `piVisibleAtoms`, `piStructCong_visibleAtoms`, `piBarb_iff_visibleAtoms` |
| `PiChainBisim.lean` | Singleton visible-atom inversions and `pi_chain_bisim` |
| `PiRhoCalculus.lean` | Appendix §4.4 $\pi$-calculus with name-equivalence law: `PiRhoStructCong`, `PiRhoRed`, `PiRhoBarb`, `piRhoWeakBarbedBisim`, `piRho_chain_bisim` |
| `PiToRho.lean` | `piToRho`, `IsPiToRhoLiteralTranslation`, `piToRho_nonvacuity`, `theorem2_refuted_asymmetric_fn`, `theorem2_refuted_bound_payload`, `theorem2_literal_refuted`, `piToRhoRepaired2nd`, `repaired_counterexample_exhibits_barb`, `example_doubleNew_two_steps`, `example_singleNew_one_step`, `example_repaired_rho_barbedBisim` |
