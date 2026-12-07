module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boudhayan Gupta, "A replay-attack resistant
   message authentication scheme using time-based keying hash functions and unique message
   identifiers", arXiv:1602.02148v1, https://arxiv.org/abs/1602.02148v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Primitives.PRF.MultiKey
public import Papers.arxiv_1602_02148.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cryptographic Security Reductions for TMAC

This module formalizes the game-based cryptographic security arguments of Section 5.3
(`main.tex:137-143`) and Section 6.3 (`main.tex:182-211`) of Boudhayan Gupta, *A replay-attack
resistant message authentication scheme using time-based keying hash functions and unique message
identifiers* (`arXiv:1602.02148v1`), built directly on `CslibFrontier`'s finite PRF framework
(`Cslib.Crypto.PRF`, `Cslib.Crypto.PRF.multiKeyAdvantage_le_sum`) and forgery game framework
(`Cslib.Crypto.forgeExperiment`):

* **Single-window TMAC PRF reduction (`main.tex:205-210`)**: Viewing
  `TMAC(K, m) = HMAC(HMAC(K, T_C), m)` at a fixed time counter `tc` as `F_out (F_in k tc) m`,
  replacing `F_in k` by a uniformly random function supplies a uniformly random derived key to
  `F_out` (`eval_idealExperiment_kdfDistinguisher`), yielding
  `Adv^{PRF}(TMAC_tc, A) ≤ Adv^{PRF}(F_in, kdfDistinguisher(A)) + Adv^{PRF}(F_out, A)`.
* **Multi-window TMAC PRF reduction (`main.tex:205-211, 282-309`)**: Across `w` distinct time
  counters `tc : Fin w ↪ TC`, replacing `F_in k` by a random function produces `w` independent
  uniform keys (`PMF.uniformOfFintype_pi_map_comp_embedding`), and composing with
  `Cslib.Crypto.PRF.multiKeyAdvantage_le_sum` bounds the `w`-window distinguishing advantage by
  `Adv^{PRF}(F_in, multiWindowKdfDistinguisher(A)) + ∑_{j < w} Adv^{PRF}(F_out, R_j)`.
* **TMAC EUF-CMA and SUF-CMA unforgeability (`main.tex:138, 142, 185-210`)**: Any adaptive MAC
  forger against a finite deterministic keyed function `F` succeeds with probability at most
  `Adv^{PRF}(F, forgeToPrfDistinguisher(A)) + 1 / |Tag|`, and hence TMAC unforgeability (both
  existential `freshMessage` and strong `freshPair`, which coincide by determinism) is bounded by
  `Adv^{PRF}(F_in) + Adv^{PRF}(F_out) + 1 / |Tag|`.
* **Cross-window replay collision bound (`main.tex:140`)**: Instantiating the `w = 2` multi-window
  reduction on distinct time counters `tc₁ ≠ tc₂` bounds the probability that a tag generated at
  `tc₁` accidentally verifies after the counter increments to `tc₂` by
  `Adv^{PRF}(F_in) + ∑_{j < 2} Adv^{PRF}(F_out, R_j) + 1 / |Tag|`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_1602_02148.tmacSingleKey`, `kdfDistinguisher`: single-window TMAC family and
  1-query key-derivation reduction (`main.tex:207-210`).
* `Papers.arxiv_1602_02148.tmacMultiWindowExperiment`, `multiWindowKdfDistinguisher`:
  `w`-window TMAC experiment and `w`-query key-derivation reduction.
* `Papers.arxiv_1602_02148.macForgeExperiment`, `macStrongForgeExperiment`,
  `forgeToPrfDistinguisher`: adaptive EUF-CMA/SUF-CMA forgery games and PRF reduction.
* `Papers.arxiv_1602_02148.crossWindowReplayExperiment`, `replayDistinguisher`: cross-window
  replay verification experiment (`main.tex:140`).

## Main results

* `Papers.arxiv_1602_02148.tmac_prf_advantage_le`: single-window TMAC PRF security.
* `Papers.arxiv_1602_02148.tmac_multiWindow_prf_advantage_le`: `w`-window TMAC PRF security.
* `Papers.arxiv_1602_02148.tmac_eufCma_bound`, `tmac_sufCma_bound`: adaptive existential and
  strong unforgeability bounds for TMAC.
* `Papers.arxiv_1602_02148.tmac_cross_window_replay_prob_le`: cryptographic upper bound on
  cross-window replay collisions (`main.tex:140`).
* `Papers.arxiv_1602_02148.security_nonvacuity_witness`: unconditional non-degenerate finite
  intended-domain witness on `Fin 16`.
-/

public section

namespace Papers.arxiv_1602_02148

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Auxiliary Uniform-Function and Game-Hopping Lemmas -/

/-- Evaluating a uniformly random function `TC → Key` at a single fixed point `tc` yields a
uniformly random element of `Key`. -/
private theorem uniformOfFintype_map_eval {TC Key : Type*} [Fintype TC] [DecidableEq TC]
    [Fintype Key] [Nonempty Key] (tc : TC) :
    (PMF.uniformOfFintype (TC → Key)).map (fun g ↦ g tc) = PMF.uniformOfFintype Key := by
  let e : Unit ↪ TC := ⟨fun _ ↦ tc, fun _ _ _ ↦ rfl⟩
  have hcomp : (fun g : TC → Key ↦ g tc) = (fun h : Unit → Key ↦ h ()) ∘ (fun g _ ↦ g tc) := rfl
  rw [hcomp, ← _root_.PMF.map_comp]
  have h1 : (PMF.uniformOfFintype (TC → Key)).map (fun g (_ : Unit) ↦ g tc) =
      PMF.uniformOfFintype (Unit → Key) :=
    PMF.uniformOfFintype_pi_map_comp_embedding (α := Key) e
  rw [h1]
  exact PMF.uniformOfFintype_map_equiv (Equiv.funUnique Unit Key)

/-- Game-hopping upper bound on success probability:
`succProbability g₁ ≤ advantage g₁ g₂ + succProbability g₂`. -/
private theorem succProbability_le_advantage_add (g₁ g₂ : Game) :
    Game.succProbability g₁ ≤ Game.advantage g₁ g₂ + Game.succProbability g₂ := by
  have h := Game.advantage_triangle g₁ g₂ (PMF.pure false)
  simpa only [Game.advantage_pure_false] using h

/-- For a uniformly random draw `x ← U(Tag)` and any fixed target `t : Tag`, the event
`decide (x = t) = true` has probability `(Fintype.card Tag : ℝ≥0∞)⁻¹`. -/
private theorem uniformOfFintype_map_decide_eq_true {Tag : Type*} [Fintype Tag] [Nonempty Tag]
    [DecidableEq Tag] (t : Tag) :
    ((PMF.uniformOfFintype Tag).map (fun x ↦ decide (x = t))) true =
      (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply]
  trans (∑' x : Tag, if x = t then (Fintype.card Tag : ℝ≥0∞)⁻¹ else 0)
  · refine tsum_congr fun x ↦ ?_
    by_cases hx : x = t
    · simp [hx, PMF.uniformOfFintype_apply]
    · simp [hx]
  · rw [tsum_ite_eq]

/-- Lookup returns `none` whenever the target key does not appear among the first coordinates of
an association list. -/
private theorem list_lookup_eq_none_of_not_mem_map_fst {α β : Type*} [DecidableEq α]
    (l : List (α × β)) {a : α} (h : a ∉ l.map Prod.fst) :
    l.lookup a = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : (a == k) = false := beq_false_of_ne h.1
      simp only [List.lookup, hne]
      exact ih h.2

/-! ### Section 6.3: Single-Window TMAC PRF Reduction (`main.tex:189-211`) -/

/-- Counter-fixed TMAC keyed function family `k ↦ m ↦ F_out (F_in k tc) m` (`equ_tmac_b`,
`main.tex:207`). -/
def tmacSingleKey {Key TC Msg Tag : Type*} (F_in : Key → TC → Key) (F_out : Key → Msg → Tag)
    (tc : TC) (k : Key) (m : Msg) : Tag :=
  tmacOfCounter F_in F_out k tc m

/-- Single-query PRF distinguisher for the inner key-derivation function `F_in` (`main.tex:210`):
query the external oracle once at `tc` to obtain the derived key `k'`, then execute the TMAC
adversary `A` locally against `F_out k'`. -/
noncomputable def kdfDistinguisher {Key TC Msg Tag : Type} (F_out : Key → Msg → Tag) (tc : TC)
    (A : PRF.Adversary Msg Tag) : ProbOracleComp (fun _ : TC ↦ Key) Bool := do
  let derivedKey ← ProbOracleComp.query tc
  ProbOracleComp.sample (A.run fun m ↦ pure (F_out derivedKey m))

/-- `kdfDistinguisher` makes at most `1` query to its oracle `F_in`, regardless of how many
queries `A` makes to `F_out`. -/
theorem isQueryBounded_kdfDistinguisher {Key TC Msg Tag : Type} (F_out : Key → Msg → Tag)
    (tc : TC) (A : PRF.Adversary Msg Tag) :
    (kdfDistinguisher F_out tc A).IsQueryBounded 1 := by
  simpa [kdfDistinguisher] using
    (ProbOracleComp.IsQueryBounded.query (spec := fun _ : TC ↦ Key) tc).bind fun derivedKey ↦
      ProbOracleComp.IsQueryBounded.sample (spec := fun _ : TC ↦ Key)
        (A.run fun m ↦ pure (F_out derivedKey m))

/-- Against the real inner PRF `F_in`, `kdfDistinguisher` simulates the real single-window TMAC
experiment identically (`main.tex:207`). -/
theorem eval_realExperiment_kdfDistinguisher {Key TC Msg Tag : Type} [Fintype Key] [Nonempty Key]
    (F_in : Key → TC → Key) (F_out : Key → Msg → Tag) (tc : TC) (A : PRF.Adversary Msg Tag) :
    ProbComp.eval (PRF.realExperiment F_in (kdfDistinguisher F_out tc A)) =
      ProbComp.eval (PRF.realExperiment (tmacSingleKey F_in F_out tc) A) := by
  simp only [PRF.realExperiment, kdfDistinguisher, tmacSingleKey, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_sample, pure_bind]
  congr 2
  funext k
  congr 1
  funext m
  rw [tmacOfCounter_eq_nested_hmac]

/-- Formalization of Section 6.3 (`main.tex:210`): against an ideal inner random function,
`kdfDistinguisher` feeds a *uniformly random* derived key into the outermost `F_out`, so its
output distribution is identical to the real PRF experiment of `F_out`. -/
theorem eval_idealExperiment_kdfDistinguisher {Key TC Msg Tag : Type} [Fintype Key] [Nonempty Key]
    [Fintype TC] [DecidableEq TC] (F_out : Key → Msg → Tag) (tc : TC)
    (A : PRF.Adversary Msg Tag) :
    ProbComp.eval (PRF.idealExperiment (kdfDistinguisher F_out tc A)) =
      ProbComp.eval (PRF.realExperiment F_out A) := by
  simp only [PRF.idealExperiment, PRF.realExperiment, kdfDistinguisher, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_sample, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  conv_rhs => rw [← uniformOfFintype_map_eval (TC := TC) (Key := Key) tc, PMF.bind_map]
  rfl

/-- Single-window TMAC PRF security theorem (`main.tex:205-210`): the PRF distinguishing advantage
of any adaptive adversary `A` against `TMAC(K, tc, ·) = F_out (F_in K tc) ·` is bounded by the
inner KDF PRF advantage of `kdfDistinguisher` plus the outer PRF advantage of `A` against `F_out`.
-/
theorem tmac_prf_advantage_le {Key TC Msg Tag : Type} [Fintype Key] [Nonempty Key]
    [Fintype TC] [DecidableEq TC] [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [Nonempty Tag]
    (F_in : Key → TC → Key) (F_out : Key → Msg → Tag) (tc : TC) (A : PRF.Adversary Msg Tag) :
    PRF.advantage (tmacSingleKey F_in F_out tc) A ≤
      PRF.advantage F_in (kdfDistinguisher F_out tc A) + PRF.advantage F_out A := by
  calc PRF.advantage (tmacSingleKey F_in F_out tc) A
      ≤ Game.advantage (ProbComp.eval (PRF.realExperiment (tmacSingleKey F_in F_out tc) A))
          (ProbComp.eval (PRF.realExperiment F_out A)) + PRF.advantage F_out A :=
        Game.advantage_triangle _ _ _
    _ = PRF.advantage F_in (kdfDistinguisher F_out tc A) + PRF.advantage F_out A := by
        rw [← eval_realExperiment_kdfDistinguisher F_in F_out tc A,
          ← eval_idealExperiment_kdfDistinguisher F_out tc A]

/-! ### Multi-Window TMAC PRF Reduction (`main.tex:205-211, 282-309`) -/

/-- Query an oracle at `w` specified points `tc 0, ..., tc (w - 1)` and collect the replies as a
tuple `Fin w → Key`. -/
private def queryTuple {TC Key : Type} :
    (w : ℕ) → (Fin w → TC) → ProbOracleComp (fun _ : TC ↦ Key) (Fin w → Key)
  | 0, _ => pure Fin.elim0
  | w + 1, tc =>
      ProbOracleComp.query (tc 0) >>= fun head ↦
        (fun tail ↦ (Fin.cons head tail : Fin (w + 1) → Key)) <$>
          queryTuple w (fun i ↦ tc i.succ)

/-- `queryTuple w tc` makes at most `w` queries to its oracle. -/
private theorem isQueryBounded_queryTuple {TC Key : Type} :
    ∀ (w : ℕ) (tc : Fin w → TC), (queryTuple (Key := Key) w tc).IsQueryBounded w
  | 0, _ => OracleComp.IsCostBounded.pure _ 0
  | w + 1, tc => by
      have h1 : (ProbOracleComp.query (spec := fun _ : TC ↦ Key) (tc 0)).IsQueryBounded 1 :=
        ProbOracleComp.IsQueryBounded.query (tc 0)
      have htail : ∀ head : Key,
          ((fun tail ↦ (Fin.cons head tail : Fin (w + 1) → Key)) <$>
            queryTuple w (fun i ↦ tc i.succ)).IsQueryBounded w := by
        intro head
        rw [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
        exact isQueryBounded_queryTuple w (fun i ↦ tc i.succ)
      simpa [queryTuple, Nat.add_comm] using h1.bind htail

/-- Running `queryTuple w tc` against a deterministic function `g` returns `fun i ↦ g (tc i)`. -/
private theorem run_queryTuple {TC Key : Type} :
    ∀ (w : ℕ) (tc : Fin w → TC) (g : TC → Key),
      (queryTuple w tc).run (fun x ↦ pure (g x)) = pure (fun i ↦ g (tc i))
  | 0, _, _ => by
      simp only [queryTuple, ProbOracleComp.run_pure]
      congr 1
      funext i
      exact Fin.elim0 i
  | w + 1, tc, g => by
      simp only [queryTuple, ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.run_map, run_queryTuple w (fun i ↦ tc i.succ) g, pure_bind, map_pure]
      congr 1
      funext i
      refine Fin.cases rfl (fun j ↦ rfl) i

/-- Real `w`-window TMAC experiment: sample one master key `k ← U(Key)` and answer every query
`(i, m)` (for window `i : Fin w`) with `TMAC(k, tc i, m)`. -/
noncomputable def tmacMultiWindowExperiment {Key TC Msg Tag : Type} {w : ℕ}
    [Fintype Key] [Nonempty Key] (F_in : Key → TC → Key) (F_out : Key → Msg → Tag)
    (tc : Fin w ↪ TC) (A : PRF.MultiKeyAdversary w Msg Tag) : ProbComp Bool := do
  let k ← ProbComp.uniform Key
  A.run fun (i, m) ↦ pure (tmacOfCounter F_in F_out k (tc i) m)

/-- `w`-query KDF distinguisher turning a `w`-window TMAC adversary into an inner-PRF adversary:
query the oracle at the `w` distinct counters `tc 0, ..., tc (w - 1)` to obtain `w` derived keys,
then run `A` locally against `F_out` under those `w` keys. -/
noncomputable def multiWindowKdfDistinguisher {Key TC Msg Tag : Type} {w : ℕ}
    (F_out : Key → Msg → Tag) (tc : Fin w ↪ TC) (A : PRF.MultiKeyAdversary w Msg Tag) :
    ProbOracleComp (fun _ : TC ↦ Key) Bool := do
  let keys ← queryTuple w tc
  ProbOracleComp.sample (A.run fun (i, m) ↦ pure (F_out (keys i) m))

/-- `multiWindowKdfDistinguisher` makes at most `w` queries to `F_in`. -/
theorem isQueryBounded_multiWindowKdfDistinguisher {Key TC Msg Tag : Type} {w : ℕ}
    (F_out : Key → Msg → Tag) (tc : Fin w ↪ TC) (A : PRF.MultiKeyAdversary w Msg Tag) :
    (multiWindowKdfDistinguisher F_out tc A).IsQueryBounded w := by
  have h := (isQueryBounded_queryTuple (Key := Key) w tc).bind fun keys ↦
    ProbOracleComp.IsQueryBounded.sample (spec := fun _ : TC ↦ Key)
      (A.run fun (i, m) ↦ pure (F_out (keys i) m))
  simpa [multiWindowKdfDistinguisher] using h

/-- Against the real inner PRF `F_in`, `multiWindowKdfDistinguisher` simulates
`tmacMultiWindowExperiment` identically. -/
theorem eval_realExperiment_multiWindowKdfDistinguisher {Key TC Msg Tag : Type} {w : ℕ}
    [Fintype Key] [Nonempty Key] (F_in : Key → TC → Key) (F_out : Key → Msg → Tag)
    (tc : Fin w ↪ TC) (A : PRF.MultiKeyAdversary w Msg Tag) :
    ProbComp.eval (PRF.realExperiment F_in (multiWindowKdfDistinguisher F_out tc A)) =
      ProbComp.eval (tmacMultiWindowExperiment F_in F_out tc A) := by
  simp only [PRF.realExperiment, tmacMultiWindowExperiment, multiWindowKdfDistinguisher,
    ProbOracleComp.run_bind, run_queryTuple, ProbOracleComp.run_sample, pure_bind]
  congr 2
  funext k
  congr 1
  funext p
  rcases p with ⟨i, m⟩
  rw [tmacOfCounter_eq_nested_hmac]

/-- Against an ideal inner random function, `multiWindowKdfDistinguisher` supplies `w` independent
uniformly random keys (since `tc : Fin w ↪ TC` is injective), reproducing
`Cslib.Crypto.PRF.multiKeyRealExperiment F_out A` identically. -/
theorem eval_idealExperiment_multiWindowKdfDistinguisher {Key TC Msg Tag : Type} {w : ℕ}
    [Fintype Key] [Nonempty Key] [Fintype TC] [DecidableEq TC] (F_out : Key → Msg → Tag)
    (tc : Fin w ↪ TC) (A : PRF.MultiKeyAdversary w Msg Tag) :
    ProbComp.eval (PRF.idealExperiment (multiWindowKdfDistinguisher F_out tc A)) =
      ProbComp.eval (PRF.multiKeyRealExperiment F_out A) := by
  simp only [PRF.idealExperiment, PRF.multiKeyRealExperiment, multiWindowKdfDistinguisher,
    ProbOracleComp.run_bind, run_queryTuple, ProbOracleComp.run_sample, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  conv_rhs => rw [← PMF.uniformOfFintype_pi_map_comp_embedding (α := Key) tc, PMF.bind_map]
  rfl

/-- Multi-window TMAC PRF security theorem (`main.tex:205-211, 282-309`): across `w` distinct
time windows `tc : Fin w ↪ TC`, the distinguishing advantage of `A` between real `w`-window TMAC
and `w` independent uniformly random functions is bounded by the `w`-query inner PRF advantage
plus the sum of `w` single-key outer PRF advantages via
`Cslib.Crypto.PRF.multiKeyAdvantage_le_sum`. -/
theorem tmac_multiWindow_prf_advantage_le {Key TC Msg Tag : Type} {w : ℕ}
    [Fintype Key] [Nonempty Key] [Fintype TC] [DecidableEq TC] [Fintype Msg] [DecidableEq Msg]
    [Fintype Tag] [Nonempty Tag] (F_in : Key → TC → Key) (F_out : Key → Msg → Tag)
    (tc : Fin w ↪ TC) (A : PRF.MultiKeyAdversary w Msg Tag) :
    Game.advantage (ProbComp.eval (tmacMultiWindowExperiment F_in F_out tc A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) ≤
      PRF.advantage F_in (multiWindowKdfDistinguisher F_out tc A) +
        ∑ j ∈ Finset.range w, PRF.advantage F_out (PRF.multiKeyReduction F_out j A) := by
  calc Game.advantage (ProbComp.eval (tmacMultiWindowExperiment F_in F_out tc A))
          (ProbComp.eval (PRF.multiKeyIdealExperiment A))
      ≤ Game.advantage (ProbComp.eval (tmacMultiWindowExperiment F_in F_out tc A))
            (ProbComp.eval (PRF.multiKeyRealExperiment F_out A)) +
          PRF.multiKeyAdvantage F_out A :=
        Game.advantage_triangle _ _ _
    _ = PRF.advantage F_in (multiWindowKdfDistinguisher F_out tc A) +
          PRF.multiKeyAdvantage F_out A := by
        rw [← eval_realExperiment_multiWindowKdfDistinguisher F_in F_out tc A,
          ← eval_idealExperiment_multiWindowKdfDistinguisher F_out tc A]
    _ ≤ PRF.advantage F_in (multiWindowKdfDistinguisher F_out tc A) +
          ∑ j ∈ Finset.range w, PRF.advantage F_out (PRF.multiKeyReduction F_out j A) :=
        add_le_add le_rfl (PRF.multiKeyAdvantage_le_sum F_out A)

/-! ### Finite PRF-to-MAC Unforgeability (`main.tex:138, 142, 185-210`) -/

/-- Run a probabilistic oracle adversary while recording every `(query, reply)` pair onto an
accumulated log `log₀`, forwarding each query to the external oracle. -/
private def logQueriesFrom {Msg Tag α : Type} (A : ProbOracleComp (fun _ : Msg ↦ Tag) α)
    (log₀ : List (Msg × Tag)) : ProbOracleComp (fun _ : Msg ↦ Tag) (α × List (Msg × Tag)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun n ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (fun (m : Msg) (log : List (Msg × Tag)) ↦ do
        let tag ← ProbOracleComp.query m
        pure (tag, log ++ [(m, tag)]))) A).run log₀

private theorem logQueriesFrom_pure {Msg Tag α : Type} (a : α) (log₀ : List (Msg × Tag)) :
    logQueriesFrom (pure a : ProbOracleComp (fun _ : Msg ↦ Tag) α) log₀ = pure (a, log₀) :=
  rfl

private theorem logQueriesFrom_sample_bind {Msg Tag α : Type} (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : Msg ↦ Tag) α) (log₀ : List (Msg × Tag)) :
    logQueriesFrom (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) log₀ =
      ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i ↦ logQueriesFrom (cont i) log₀ := by
  unfold logQueriesFrom
  rw [ProbOracleComp.sample_unifFin, OracleComp.interpret_bind]
  rfl

private theorem logQueriesFrom_query_bind {Msg Tag α : Type} (m : Msg)
    (cont : Tag → ProbOracleComp (fun _ : Msg ↦ Tag) α) (log₀ : List (Msg × Tag)) :
    logQueriesFrom (ProbOracleComp.query m >>= cont) log₀ =
      ProbOracleComp.query m >>= fun tag ↦ logQueriesFrom (cont tag) (log₀ ++ [(m, tag)]) := by
  unfold logQueriesFrom ProbOracleComp.query
  rw [OracleComp.interpret_bind]
  rfl

/-- Running `logQueriesFrom` against a deterministic oracle `fun m ↦ pure (f m)` reproduces
`ProbOracleComp.runState` with the append-logging oracle of `ProbOracleComp.runLog`. -/
private theorem run_logQueriesFrom {Msg Tag α : Type} (f : Msg → Tag) :
    ∀ (A : ProbOracleComp (fun _ : Msg ↦ Tag) α) (log₀ : List (Msg × Tag)),
      (logQueriesFrom A log₀).run (fun m ↦ pure (f m)) =
        (A.runState fun m log ↦ (fun r ↦ (r, log ++ [(m, r)])) <$> pure (f m)).run log₀ := by
  intro A
  induction A using ProbOracleComp.induction with
  | pure a =>
      intro log₀
      simp [logQueriesFrom_pure, ProbOracleComp.run_pure, ProbOracleComp.runState_pure]
  | sample_bind n cont ih =>
      intro log₀
      simp only [logQueriesFrom_sample_bind, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
        StateT.run_lift, bind_assoc, pure_bind, ih]
  | query_bind m cont ih =>
      intro log₀
      simp only [logQueriesFrom_query_bind, ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind, pure_bind,
        map_pure, ih]
      rfl

/-- Cache-log invariant under lazy uniform random oracle execution: every query key present in the
resulting memoize cache `cache'` either already lay in `cache` or was recorded in `log'`, and all
entries initially in `log₀` remain in `log'`. -/
private theorem mem_cache_of_mem_support_runWith_logQueriesFrom {Msg Tag α : Type}
    [DecidableEq Msg] [Fintype Tag] [Nonempty Tag] :
    ∀ (A : ProbOracleComp (fun _ : Msg ↦ Tag) α) (log₀ cache : List (Msg × Tag))
      (a : α) (log' cache' : List (Msg × Tag)),
      ((a, log'), cache') ∈
        (ProbOracleComp.runWith (memoize fun _ : Msg ↦ PMF.uniformOfFintype Tag)
          (logQueriesFrom A log₀) cache).support →
      (∀ q ∈ log₀.map Prod.fst, q ∈ log'.map Prod.fst) ∧
        (∀ q ∈ cache'.map Prod.fst, q ∈ cache.map Prod.fst ∨ q ∈ log'.map Prod.fst) := by
  intro A
  induction A using ProbOracleComp.induction with
  | pure a =>
      intro log₀ cache a' log' cache' hmem
      rw [logQueriesFrom_pure, ProbOracleComp.runWith_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hmem
      rcases Prod.mk.inj hmem with ⟨h1, rfl⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact ⟨fun _ h ↦ h, fun _ h ↦ Or.inl h⟩
  | sample_bind n cont ih =>
      intro log₀ cache a' log' cache' hmem
      rw [logQueriesFrom_sample_bind, ProbOracleComp.runWith_sample_bind] at hmem
      rw [PMF.support_bind, Set.mem_iUnion] at hmem
      rcases hmem with ⟨i, hmem⟩
      rw [Set.mem_iUnion] at hmem
      exact ih i log₀ cache a' log' cache' hmem.2
  | query_bind m cont ih =>
      intro log₀ cache a' log' cache' hmem
      rw [logQueriesFrom_query_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query] at hmem
      rw [PMF.support_bind, Set.mem_iUnion] at hmem
      rcases hmem with ⟨⟨tag, cache₁⟩, hmem⟩
      rw [Set.mem_iUnion] at hmem
      rcases hmem with ⟨hstep, hcont⟩
      have hrec := ih tag (log₀ ++ [(m, tag)]) cache₁ a' log' cache' hcont
      have hcache₁ : ∀ q ∈ cache₁.map Prod.fst, q ∈ cache.map Prod.fst ∨ q = m := by
        cases hlu : cache.lookup m with
        | some v =>
            rw [memoize_of_some _ m cache v hlu, Probability.PMF.monad_pure_eq_pure,
              PMF.support_pure, Set.mem_singleton_iff] at hstep
            rcases Prod.mk.inj hstep with ⟨_, rfl⟩
            exact fun _ h ↦ Or.inl h
        | none =>
            rw [memoize_of_none _ m cache hlu] at hstep
            have hstep' : (tag, cache₁) ∈
                ((PMF.uniformOfFintype Tag).bind fun v ↦
                  PMF.pure (v, (m, v) :: cache)).support := by
              simpa only [Probability.PMF.monad_bind_eq_bind,
                Probability.PMF.monad_pure_eq_pure] using hstep
            rw [PMF.support_bind, Set.mem_iUnion] at hstep'
            rcases hstep' with ⟨v, hv⟩
            rw [Set.mem_iUnion] at hv
            rw [PMF.support_pure, Set.mem_singleton_iff] at hv
            rcases Prod.mk.inj hv.2 with ⟨_, rfl⟩
            intro q hq
            simp only [List.map_cons, List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact Or.inr rfl
            · exact Or.inl hq
      refine ⟨fun q hq ↦ hrec.1 q (by simp [hq]), fun q hq ↦ ?_⟩
      rcases hrec.2 q hq with hq₁ | hq₂
      · rcases hcache₁ q hq₁ with hc | hqm
        · exact Or.inl hc
        · exact Or.inr (hqm ▸ hrec.1 m (by simp))
      · exact Or.inr hq₂

/-- Existential unforgeability (`EUF-CMA`, `freshMessage`) forgery experiment for a finite
deterministic MAC `F : Key → Msg → Tag`, built directly on `Cslib.Crypto.forgeExperiment`. -/
noncomputable def macForgeExperiment {Key Msg Tag : Type} [Fintype Key] [Nonempty Key]
    [DecidableEq Msg] [DecidableEq Tag] [Inhabited Tag] (F : Key → Msg → Tag)
    (A : ProbOracleComp (fun _ : Msg ↦ Tag) (Msg × Tag)) : Experiment :=
  forgeExperiment
    (((), ·) <$> ProbComp.uniform Key)
    (Signer.ofSign fun k m ↦ pure (F k m))
    (fun _ k m t ↦ decide (F k m = t))
    freshMessage
    (fun _ ↦ A)

/-- Strong unforgeability (`SUF-CMA`, `freshPair`) forgery experiment for a finite deterministic
MAC `F : Key → Msg → Tag`. -/
noncomputable def macStrongForgeExperiment {Key Msg Tag : Type} [Fintype Key] [Nonempty Key]
    [DecidableEq Msg] [DecidableEq Tag] [Inhabited Tag] (F : Key → Msg → Tag)
    (A : ProbOracleComp (fun _ : Msg ↦ Tag) (Msg × Tag)) : Experiment :=
  forgeExperiment
    (((), ·) <$> ProbComp.uniform Key)
    (Signer.ofSign fun k m ↦ pure (F k m))
    (fun _ k m t ↦ decide (F k m = t))
    freshPair
    (fun _ ↦ A)

/-- For any deterministic MAC `F`, existential (`freshMessage`) and strong (`freshPair`) forgery
experiments coincide via `Cslib.Crypto.forgeExperiment_freshPair_eq_freshMessage_of_unique`. -/
theorem eval_macStrongForgeExperiment_eq_macForgeExperiment {Key Msg Tag : Type} [Fintype Key]
    [Nonempty Key] [DecidableEq Msg] [DecidableEq Tag] [Inhabited Tag] (F : Key → Msg → Tag)
    (A : ProbOracleComp (fun _ : Msg ↦ Tag) (Msg × Tag)) :
    ProbComp.eval (macStrongForgeExperiment F A) = ProbComp.eval (macForgeExperiment F A) := by
  apply forgeExperiment_freshPair_eq_freshMessage_of_unique
  intro keys _ m σ hverify log program hsign σ' hσ'
  simp only [Signer.ofSign_apply, Option.some.injEq] at hsign
  subst hsign
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hσ'
  simp only [decide_eq_true_eq] at hverify
  exact hσ'.trans hverify

/-- Standard PRF distinguisher built from a MAC forger `A`: execute `A` while logging queries,
then query the oracle once more on `A`'s candidate message `m` to verify the forged tag `t` and
check freshness against the query log. -/
def forgeToPrfDistinguisher {Msg Tag : Type} [DecidableEq Msg] [DecidableEq Tag]
    (A : ProbOracleComp (fun _ : Msg ↦ Tag) (Msg × Tag)) :
    ProbOracleComp (fun _ : Msg ↦ Tag) Bool := do
  let ((m, t), log) ← logQueriesFrom A []
  let expected ← ProbOracleComp.query m
  pure (decide (expected = t) && freshMessage m t log)

/-- Against the real PRF `F`, `forgeToPrfDistinguisher A` reproduces `macForgeExperiment F A`
identically. -/
theorem eval_realExperiment_forgeToPrfDistinguisher {Key Msg Tag : Type} [Fintype Key]
    [Nonempty Key] [DecidableEq Msg] [DecidableEq Tag] [Inhabited Tag] (F : Key → Msg → Tag)
    (A : ProbOracleComp (fun _ : Msg ↦ Tag) (Msg × Tag)) :
    ProbComp.eval (PRF.realExperiment F (forgeToPrfDistinguisher A)) =
      ProbComp.eval (macForgeExperiment F A) := by
  simp only [PRF.realExperiment, macForgeExperiment, forgeToPrfDistinguisher, forgeExperiment,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map]
  congr 1
  funext k
  rw [run_logQueriesFrom (F k) A []]
  change (ProbComp.eval (A.runLog fun m ↦ pure (F k m))).bind _ =
    (ProbComp.eval (A.runLogWith fun _ m ↦ some (pure (F k m)))).bind _
  simp only [ProbOracleComp.runLogWith_some, ProbComp.eval_pure]

/-- Against a uniformly random function, `forgeToPrfDistinguisher A` succeeds with probability at
most `1 / |Tag|`: any fresh candidate `m ∉ log.map Prod.fst` is absent from the lazy memoize cache,
so the verification query draws an independent uniform tag. -/
theorem succProbability_idealExperiment_forgeToPrfDistinguisher_le {Msg Tag : Type}
    [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (A : ProbOracleComp (fun _ : Msg ↦ Tag) (Msg × Tag)) :
    Game.succProbability (ProbComp.eval (PRF.idealExperiment (forgeToPrfDistinguisher A))) ≤
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  have hle :
      ((ProbOracleComp.runWith (memoize fun _ : Msg ↦ PMF.uniformOfFintype Tag)
          (forgeToPrfDistinguisher A) []).map Prod.fst) true ≤
        (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
    unfold forgeToPrfDistinguisher
    rw [ProbOracleComp.runWith_bind]
    have hmap :
        (((ProbOracleComp.runWith (memoize fun _ : Msg ↦ PMF.uniformOfFintype Tag)
              (logQueriesFrom A []) []).bind
            fun ⟨⟨⟨m, t⟩, log⟩, cache⟩ ↦
              ProbOracleComp.runWith (memoize fun _ : Msg ↦ PMF.uniformOfFintype Tag)
                (ProbOracleComp.query m >>= fun expected ↦
                  pure (decide (expected = t) && freshMessage m t log)) cache).map Prod.fst) =
          (ProbOracleComp.runWith (memoize fun _ : Msg ↦ PMF.uniformOfFintype Tag)
              (logQueriesFrom A []) []).bind
            fun ⟨⟨⟨m, t⟩, log⟩, cache⟩ ↦
              (ProbOracleComp.runWith (memoize fun _ : Msg ↦ PMF.uniformOfFintype Tag)
                (ProbOracleComp.query m >>= fun expected ↦
                  pure (decide (expected = t) && freshMessage m t log)) cache).map Prod.fst := by
      simp [PMF.map_bind]
    rw [hmap]
    apply PMF.bind_apply_le_on_support
    intro ⟨⟨⟨m, t⟩, log⟩, cache⟩ hmem
    dsimp only
    have hinv := (mem_cache_of_mem_support_runWith_logQueriesFrom A [] [] (m, t) log cache hmem).2
    by_cases hfresh : freshMessage m t log = true
    · have hm_not_log : m ∉ log.map Prod.fst := by
        simpa [freshMessage] using hfresh
      have hm_not_cache : m ∉ cache.map Prod.fst := by
        intro hc
        rcases hinv m hc with hnil | hlog
        · simp at hnil
        · exact hm_not_log hlog
      have hlu : cache.lookup m = none := list_lookup_eq_none_of_not_mem_map_fst cache hm_not_cache
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        memoize_of_none _ m cache hlu]
      have hstep :
          (((do
              let v ← PMF.uniformOfFintype Tag
              pure (v, (m, v) :: cache)).bind fun p ↦
              ProbOracleComp.runWith (memoize fun _ : Msg ↦ PMF.uniformOfFintype Tag)
                (pure (decide (p.1 = t) && freshMessage m t log)) p.2).map Prod.fst) =
            (PMF.uniformOfFintype Tag).map (fun v ↦ decide (v = t)) := by
        simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
          ProbOracleComp.runWith_pure, hfresh, Bool.and_true, PMF.bind_bind, PMF.pure_bind,
          PMF.map_bind, PMF.pure_map]
        rfl
      rw [hstep, uniformOfFintype_map_decide_eq_true]
    · have hfalse : freshMessage m t log = false := Bool.eq_false_iff.mpr hfresh
      have hzero :
          ((ProbOracleComp.runWith (memoize fun _ : Msg ↦ PMF.uniformOfFintype Tag)
              (ProbOracleComp.query m >>= fun expected ↦
                pure (decide (expected = t) && freshMessage m t log)) cache).map Prod.fst) =
            PMF.pure false := by
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, hfalse, Bool.and_false, PMF.map_bind, PMF.pure_map,
          PMF.bind_const]
      rw [hzero]
      simp
  have hfin : (Fintype.card Tag : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    have hpos : (Fintype.card Tag : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact ENNReal.inv_ne_top.mpr hpos
  have hto := ENNReal.toNNReal_mono hfin hle
  simpa [Game.succProbability] using hto

/-- Concrete finite PRF-to-MAC unforgeability bound: for any finite deterministic MAC `F` and any
adaptive forger `A`, the EUF-CMA forging probability is at most
`Adv^{PRF}(F, forgeToPrfDistinguisher A) + 1 / |Tag|`. -/
theorem mac_eufCma_bound {Key Msg Tag : Type} [Fintype Key] [Nonempty Key]
    [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] [Inhabited Tag]
    (F : Key → Msg → Tag) (A : ProbOracleComp (fun _ : Msg ↦ Tag) (Msg × Tag)) :
    Experiment.succProbability (macForgeExperiment F A) ≤
      PRF.advantage F (forgeToPrfDistinguisher A) + (Fintype.card Tag : ℝ≥0)⁻¹ := by
  calc Experiment.succProbability (macForgeExperiment F A)
      ≤ Game.advantage (ProbComp.eval (macForgeExperiment F A))
            (ProbComp.eval (PRF.idealExperiment (forgeToPrfDistinguisher A))) +
          Game.succProbability
            (ProbComp.eval (PRF.idealExperiment (forgeToPrfDistinguisher A))) :=
        succProbability_le_advantage_add _ _
    _ = PRF.advantage F (forgeToPrfDistinguisher A) +
          Game.succProbability
            (ProbComp.eval (PRF.idealExperiment (forgeToPrfDistinguisher A))) := by
        rw [← eval_realExperiment_forgeToPrfDistinguisher F A]
    _ ≤ PRF.advantage F (forgeToPrfDistinguisher A) + (Fintype.card Tag : ℝ≥0)⁻¹ :=
        add_le_add le_rfl (succProbability_idealExperiment_forgeToPrfDistinguisher_le A)

/-- Single-window TMAC existential unforgeability (`EUF-CMA`) bound (`main.tex:138, 142, 205-210`):
for any fixed time counter `tc` and any adaptive forger `A`,
`Pr[Forge_{TMAC_tc}(A)] ≤ Adv^{PRF}(F_in, kdfDistinguisher(forgeToPrf(A))) +
Adv^{PRF}(F_out, forgeToPrf(A)) + 1 / |Tag|`. -/
theorem tmac_eufCma_bound {Key TC Msg Tag : Type} [Fintype Key] [Nonempty Key]
    [Fintype TC] [DecidableEq TC] [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [Nonempty Tag]
    [DecidableEq Tag] [Inhabited Tag] (F_in : Key → TC → Key) (F_out : Key → Msg → Tag) (tc : TC)
    (A : ProbOracleComp (fun _ : Msg ↦ Tag) (Msg × Tag)) :
    Experiment.succProbability (macForgeExperiment (tmacSingleKey F_in F_out tc) A) ≤
      PRF.advantage F_in (kdfDistinguisher F_out tc (forgeToPrfDistinguisher A)) +
        PRF.advantage F_out (forgeToPrfDistinguisher A) + (Fintype.card Tag : ℝ≥0)⁻¹ := by
  have h1 := mac_eufCma_bound (tmacSingleKey F_in F_out tc) A
  have h2 := tmac_prf_advantage_le F_in F_out tc (forgeToPrfDistinguisher A)
  exact h1.trans (add_le_add h2 le_rfl)

/-- Single-window TMAC strong unforgeability (`SUF-CMA`, `freshPair`) bound, coinciding with
`tmac_eufCma_bound` by determinism of TMAC. -/
theorem tmac_sufCma_bound {Key TC Msg Tag : Type} [Fintype Key] [Nonempty Key]
    [Fintype TC] [DecidableEq TC] [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [Nonempty Tag]
    [DecidableEq Tag] [Inhabited Tag] (F_in : Key → TC → Key) (F_out : Key → Msg → Tag) (tc : TC)
    (A : ProbOracleComp (fun _ : Msg ↦ Tag) (Msg × Tag)) :
    Experiment.succProbability (macStrongForgeExperiment (tmacSingleKey F_in F_out tc) A) ≤
      PRF.advantage F_in (kdfDistinguisher F_out tc (forgeToPrfDistinguisher A)) +
        PRF.advantage F_out (forgeToPrfDistinguisher A) + (Fintype.card Tag : ℝ≥0)⁻¹ := by
  simp only [Experiment.succProbability,
    eval_macStrongForgeExperiment_eq_macForgeExperiment]
  exact tmac_eufCma_bound F_in F_out tc A

/-! ### Section 5.3: Cross-Window Replay Collision Bound (`main.tex:140`) -/

/-- Embedding of two distinct time counters `tc₁ ≠ tc₂` as `Fin 2 ↪ TC`. -/
def twoWindowEmb {TC : Type} {tc₁ tc₂ : TC} (hne : tc₁ ≠ tc₂) : Fin 2 ↪ TC :=
  ⟨fun i ↦ if i = 0 then tc₁ else tc₂, by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl⟩

/-- Cross-window replay verification experiment (`main.tex:140`): sample a uniform master key `k`
and check whether the TMAC tag of `mid` computed at time counter `tc₁` still equals the TMAC tag
of `mid` recomputed at a distinct time counter `tc₂`. -/
noncomputable def crossWindowReplayExperiment {Key TC Msg Tag : Type} [Fintype Key] [Nonempty Key]
    [DecidableEq Tag] (F_in : Key → TC → Key) (F_out : Key → Msg → Tag) (tc₁ tc₂ : TC)
    (mid : Msg) : Experiment := do
  let k ← ProbComp.uniform Key
  pure (decide (tmacOfCounter F_in F_out k tc₁ mid = tmacOfCounter F_in F_out k tc₂ mid))

/-- Two-window multi-key distinguisher that queries the same intermediate digest `mid` in window `0`
and window `1` and returns whether the two tags match. -/
def replayDistinguisher {Msg Tag : Type} [DecidableEq Tag] (mid : Msg) :
    ProbOracleComp (fun _ : Fin 2 × Msg ↦ Tag) Bool := do
  let t₁ ← ProbOracleComp.query ((0 : Fin 2), mid)
  let t₂ ← ProbOracleComp.query ((1 : Fin 2), mid)
  pure (decide (t₁ = t₂))

/-- Under two independent uniformly random functions `f₀, f₁ : Msg → Tag`, the event
`f₀ mid = f₁ mid` occurs with exact probability `1 / |Tag|`. -/
private theorem succProbability_multiKeyIdeal_replayDistinguisher {Msg Tag : Type}
    [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] (mid : Msg) :
    Game.succProbability
        (ProbComp.eval (PRF.multiKeyIdealExperiment (replayDistinguisher (Tag := Tag) mid))) =
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  have heval :
      ProbComp.eval (PRF.multiKeyIdealExperiment (replayDistinguisher (Tag := Tag) mid)) =
        (PMF.uniformOfFintype (Fin 2 → Tag)).map (fun v ↦ decide (v 0 = v 1)) := by
    simp only [PRF.multiKeyIdealExperiment, replayDistinguisher, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    have hsplit :
        (PMF.uniformOfFintype (Fin 2 → Msg → Tag)).map (fun tables i ↦ tables i mid) =
          PMF.uniformOfFintype (Fin 2 → Tag) := by
      have hpi :
          PMF.uniformOfFintype (Fin 2 → Msg → Tag) =
            PMF.pi (fun _ : Fin 2 ↦ PMF.uniformOfFintype (Msg → Tag)) :=
        (PMF.pi_uniformOfFintype (α := fun _ : Fin 2 ↦ Msg → Tag)).symm
      rw [hpi, ← PMF.pi_map (fun _ : Fin 2 ↦ PMF.uniformOfFintype (Msg → Tag))
        (fun _ (g : Msg → Tag) ↦ g mid)]
      simp only [uniformOfFintype_map_eval mid, PMF.pi_uniformOfFintype]
    conv_rhs => rw [← hsplit, PMF.map_comp]
    rfl
  rw [heval]
  have hprob :
      ((PMF.uniformOfFintype (Fin 2 → Tag)).map (fun v ↦ decide (v 0 = v 1))) true =
        (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
    have hpi :
        PMF.uniformOfFintype (Fin 2 → Tag) =
          (PMF.uniformOfFintype Tag).bind fun t₀ ↦
            (PMF.uniformOfFintype Tag).map fun t₁ ↦ Fin.cons t₀ (Fin.cons t₁ Fin.elim0) := by
      rw [← PMF.pi_uniformOfFintype, PMF.pi_fin_succ 1, PMF.pi_fin_succ 0]
      simp only [PMF.map_bind, PMF.map_comp]
      congr 1
      funext t₀
      have h0 : PMF.pi (fun _ : Fin 0 ↦ PMF.uniformOfFintype Tag) = PMF.pure Fin.elim0 := by
        ext f
        have hf : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        subst hf
        simp [PMF.pi_apply]
      rw [h0]
      simp only [PMF.pure_map]
      rfl
    rw [hpi, PMF.map_bind]
    apply PMF.bind_apply_of_forall
    intro t₀
    rw [PMF.map_comp]
    have hfn :
        ((fun v : Fin 2 → Tag ↦ decide (v 0 = v 1)) ∘
          fun t₁ ↦ Fin.cons t₀ (Fin.cons t₁ Fin.elim0)) =
        fun t₁ ↦ decide (t₁ = t₀) := by
      funext t₁
      simp [eq_comm]
    rw [hfn]
    exact uniformOfFintype_map_decide_eq_true t₀
  simp [Game.succProbability, hprob]

/-- Cross-window replay collision bound (`main.tex:140`): when a message signed at time counter
`tc₁` is replayed after the time counter increments to a distinct counter `tc₂ ≠ tc₁` (after the
recipient flushes its identifier set), the probability over a uniform master key that the replayed
tag accidentally matches the recomputed TMAC at `tc₂` is bounded by the inner KDF PRF advantage
plus two outer PRF advantages plus `1 / |Tag|`. -/
theorem tmac_cross_window_replay_prob_le {Key TC Msg Tag : Type} [Fintype Key] [Nonempty Key]
    [Fintype TC] [DecidableEq TC] [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [Nonempty Tag]
    [DecidableEq Tag] (F_in : Key → TC → Key) (F_out : Key → Msg → Tag) {tc₁ tc₂ : TC}
    (hne : tc₁ ≠ tc₂) (mid : Msg) :
    Experiment.succProbability (crossWindowReplayExperiment F_in F_out tc₁ tc₂ mid) ≤
      PRF.advantage F_in
          (multiWindowKdfDistinguisher F_out (twoWindowEmb hne) (replayDistinguisher mid)) +
        (∑ j ∈ Finset.range 2,
          PRF.advantage F_out (PRF.multiKeyReduction F_out j (replayDistinguisher mid))) +
        (Fintype.card Tag : ℝ≥0)⁻¹ := by
  have heq :
      ProbComp.eval (crossWindowReplayExperiment F_in F_out tc₁ tc₂ mid) =
        ProbComp.eval (tmacMultiWindowExperiment F_in F_out (twoWindowEmb hne)
          (replayDistinguisher mid)) := by
    simp only [crossWindowReplayExperiment, tmacMultiWindowExperiment, replayDistinguisher,
      twoWindowEmb, ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      pure_bind]
    rfl
  have hhop := succProbability_le_advantage_add
    (ProbComp.eval (crossWindowReplayExperiment F_in F_out tc₁ tc₂ mid))
    (ProbComp.eval (PRF.multiKeyIdealExperiment (replayDistinguisher (Tag := Tag) mid)))
  have hmw := tmac_multiWindow_prf_advantage_le F_in F_out (twoWindowEmb hne)
    (replayDistinguisher (Tag := Tag) mid)
  rw [succProbability_multiKeyIdeal_replayDistinguisher (Tag := Tag) mid] at hhop
  calc Experiment.succProbability (crossWindowReplayExperiment F_in F_out tc₁ tc₂ mid)
      ≤ Game.advantage (ProbComp.eval (crossWindowReplayExperiment F_in F_out tc₁ tc₂ mid))
            (ProbComp.eval (PRF.multiKeyIdealExperiment (replayDistinguisher (Tag := Tag) mid))) +
          (Fintype.card Tag : ℝ≥0)⁻¹ := hhop
    _ = Game.advantage (ProbComp.eval (tmacMultiWindowExperiment F_in F_out (twoWindowEmb hne)
            (replayDistinguisher (Tag := Tag) mid)))
            (ProbComp.eval (PRF.multiKeyIdealExperiment (replayDistinguisher (Tag := Tag) mid))) +
          (Fintype.card Tag : ℝ≥0)⁻¹ := by rw [heq]
    _ ≤ PRF.advantage F_in
            (multiWindowKdfDistinguisher F_out (twoWindowEmb hne) (replayDistinguisher mid)) +
          (∑ j ∈ Finset.range 2,
            PRF.advantage F_out (PRF.multiKeyReduction F_out j (replayDistinguisher mid))) +
          (Fintype.card Tag : ℝ≥0)⁻¹ := add_le_add hmw le_rfl

/-! ### Non-Degenerate Finite Intended-Domain Joint Non-Vacuity Witness -/

/-- Unconditional non-degenerate intended-domain witness on `Fin 16` (16 keys, 16 counters, 16
messages, 16 tags) instantiating all four cryptographic security bounds (`tmac_prf_advantage_le`,
`tmac_multiWindow_prf_advantage_le`, `tmac_eufCma_bound`, and `tmac_cross_window_replay_prob_le`)
simultaneously with concrete nontrivial functions. -/
theorem security_nonvacuity_witness :
    let F_in : Fin 16 → Fin 16 → Fin 16 := fun k tc ↦ k + tc
    let F_out : Fin 16 → Fin 16 → Fin 16 := fun k m ↦ k + m
    let A : ProbOracleComp (fun _ : Fin 16 ↦ Fin 16) Bool := do
      let y ← ProbOracleComp.query (3 : Fin 16)
      pure (decide (y = 0))
    let forger : ProbOracleComp (fun _ : Fin 16 ↦ Fin 16) (Fin 16 × Fin 16) := pure (5, 7)
    let hne : (1 : Fin 16) ≠ (2 : Fin 16) := by decide
    PRF.advantage (tmacSingleKey F_in F_out 1) A ≤
        PRF.advantage F_in (kdfDistinguisher F_out 1 A) + PRF.advantage F_out A ∧
      Experiment.succProbability (macForgeExperiment (tmacSingleKey F_in F_out 1) forger) ≤
        PRF.advantage F_in (kdfDistinguisher F_out 1 (forgeToPrfDistinguisher forger)) +
          PRF.advantage F_out (forgeToPrfDistinguisher forger) + (16 : ℝ≥0)⁻¹ ∧
      Experiment.succProbability (crossWindowReplayExperiment F_in F_out 1 2 4) ≤
        PRF.advantage F_in
            (multiWindowKdfDistinguisher F_out (twoWindowEmb hne) (replayDistinguisher 4)) +
          (∑ j ∈ Finset.range 2,
            PRF.advantage F_out (PRF.multiKeyReduction F_out j (replayDistinguisher 4))) +
          (16 : ℝ≥0)⁻¹ := by
  intro F_in F_out A forger hne
  refine ⟨tmac_prf_advantage_le F_in F_out 1 A, ?_, ?_⟩
  · simpa using tmac_eufCma_bound F_in F_out 1 forger
  · simpa using tmac_cross_window_replay_prob_le F_in F_out hne 4

end Papers.arxiv_1602_02148
