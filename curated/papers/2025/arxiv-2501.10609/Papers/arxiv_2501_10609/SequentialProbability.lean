module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10609.DMCPosterior
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Sequential Probability Assignments and Induced Probability Mass Functions

Formalizes sequential probability assignments (SPAs) and their induced joint, future-block,
delayed, and lookahead conditional probability mass functions, together with the canonical
empirical/true SPAs induced by discrete-time stochastic processes and finite sequences, from
Section III and Section V of `main.tex`.

## Main declarations

- `Papers.arxiv_2501_10609.SequentialProbAssignment` (Definition III.3),
- `Papers.arxiv_2501_10609.jointPMF`, `Papers.arxiv_2501_10609.jointPMF_eq_prod`,
  `Papers.arxiv_2501_10609.map_castLE_jointPMF`,
- `Papers.arxiv_2501_10609.condFuturePMF`, `Papers.arxiv_2501_10609.condFuturePMF_eq_prod`
  (Eq. (19)),
- `Papers.arxiv_2501_10609.delayCondPMF`, `Papers.arxiv_2501_10609.delayCondPMF_one`,
- `Papers.arxiv_2501_10609.lookaheadCondPMF` (Eq. (18)),
- `Papers.arxiv_2501_10609.trueProcessSPA`, `Papers.arxiv_2501_10609.trueSeqSPA`.

## Source correspondence

Corresponds to `main.tex` Section III (Definition III.3) and
Section V.C (Eqs. (18)–(19), lines 857–865).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2501_10609

/-! ### 1. Sequential probability assignments and induced PMFs -/

section SequentialProbabilityAssignments

/-- A sequential probability assignment (SPA) assigns to every 0-indexed time `t : ℕ` and history
`h : Fin t → AZ` a next-symbol `PMF AZ`. -/
abbrev SequentialProbAssignment (AZ : Type*) := (t : ℕ) → (Fin t → AZ) → PMF AZ

private lemma bind_snoc_apply {AZ : Type*} {m : ℕ} (ν : PMF (Fin m → AZ))
    (κ : (Fin m → AZ) → PMF AZ) (u : Fin m → AZ) (a : AZ) :
    (ν.bind fun z ↦ (κ z).map (fun b ↦ (Fin.snoc z b : Fin (m + 1) → AZ))) (Fin.snoc u a) =
      ν u * κ u a := by
  classical
  rw [PMF.bind_apply, tsum_eq_single u]
  · simp only [PMF.map_apply]
    congr 1
    rw [tsum_eq_single a] <;> simp +contextual [Fin.snoc_inj, eq_comm]
  · intro u' hu'
    simp only [mul_eq_zero, PMF.map_apply]
    right
    rw [tsum_eq_zero_iff]
    intro a'
    split_ifs with heq
    · exact (hu' (Fin.snoc_inj.mp heq).1.symm).elim
    · rfl

private lemma map_init_bind_snoc {AZ : Type*} {m : ℕ} (ν : PMF (Fin m → AZ))
    (κ : (Fin m → AZ) → PMF AZ) :
    (ν.bind fun z ↦ (κ z).map (fun b ↦ (Fin.snoc z b : Fin (m + 1) → AZ))).map Fin.init = ν := by
  rw [PMF.map_bind]
  have hconst : (fun z : Fin m → AZ ↦
      ((κ z).map (fun b ↦ (Fin.snoc z b : Fin (m + 1) → AZ))).map Fin.init) =
      fun z : Fin m → AZ ↦ PMF.pure z := by
    ext z
    rw [PMF.map_comp, show Fin.init ∘ (fun b ↦ (Fin.snoc z b : Fin (m + 1) → AZ)) =
      Function.const AZ z by ext b i; simp [Fin.init_snoc], PMF.map_const]
  rw [hconst, PMF.bind_pure]

/-- Joint `PMF` over `Fin n → AZ` induced by a sequential probability assignment `Q`. -/
noncomputable def jointPMF {AZ : Type*} (Q : SequentialProbAssignment AZ) :
    (n : ℕ) → PMF (Fin n → AZ)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (jointPMF Q n).bind fun z ↦ (Q n z).map (fun a ↦ (Fin.snoc z a : Fin (n + 1) → AZ))

@[simp] lemma jointPMF_zero {AZ : Type*} (Q : SequentialProbAssignment AZ) :
    jointPMF Q 0 = PMF.pure Fin.elim0 := by
  unfold jointPMF
  rfl

lemma jointPMF_zero_apply {AZ : Type*} (Q : SequentialProbAssignment AZ) (z : Fin 0 → AZ) :
    jointPMF Q 0 z = 1 := by
  rw [show z = Fin.elim0 from funext fun i ↦ Fin.elim0 i, jointPMF_zero, PMF.pure_apply]
  simp

lemma jointPMF_succ {AZ : Type*} (Q : SequentialProbAssignment AZ) (n : ℕ) :
    jointPMF Q (n + 1) = (jointPMF Q n).bind fun z ↦
      (Q n z).map (fun a ↦ (Fin.snoc z a : Fin (n + 1) → AZ)) := by
  conv_lhs => unfold jointPMF

/-- Chain-rule step `jointPMF Q (n + 1) (snoc z a) = jointPMF Q n z * Q n z a`. -/
@[simp, grind =] theorem jointPMF_snoc {AZ : Type*} (Q : SequentialProbAssignment AZ) (n : ℕ)
    (z : Fin n → AZ) (a : AZ) :
    jointPMF Q (n + 1) (Fin.snoc z a : Fin (n + 1) → AZ) = jointPMF Q n z * Q n z a := by
  rw [jointPMF_succ]
  exact bind_snoc_apply (jointPMF Q n) (Q n) z a

/-- Chain-rule decomposition at `n + 1` in terms of `Fin.init` and `Fin.last`. -/
theorem jointPMF_succ_apply {AZ : Type*} (Q : SequentialProbAssignment AZ) (n : ℕ)
    (v : Fin (n + 1) → AZ) :
    jointPMF Q (n + 1) v = jointPMF Q n (Fin.init v) * Q n (Fin.init v) (v (Fin.last n)) := by
  conv_lhs => rw [← Fin.snoc_init_self v]
  exact jointPMF_snoc Q n (Fin.init v) (v (Fin.last n))

/-- Full sequential product formula $Q(v_0^{n-1}) = \prod_{i=0}^{n-1} Q_i(v_i \mid v_0^{i-1})$. -/
theorem jointPMF_eq_prod {AZ : Type*} (Q : SequentialProbAssignment AZ) :
    ∀ (n : ℕ) (v : Fin n → AZ), jointPMF Q n v = ∏ i : Fin n,
      Q i.1 (fun j : Fin i.1 ↦ v (Fin.castLE (Nat.le_of_lt i.2) j)) (v i)
  | 0, _ => by rw [jointPMF_zero_apply]; simp
  | n + 1, v => by
    rw [jointPMF_succ_apply, jointPMF_eq_prod Q n (Fin.init v), Fin.prod_univ_castSucc]
    rfl

/-- Marginalizing the final symbol of `jointPMF Q (n + 1)` recovers `jointPMF Q n`. -/
@[simp] theorem map_init_jointPMF {AZ : Type*} (Q : SequentialProbAssignment AZ) (n : ℕ) :
    (jointPMF Q (n + 1)).map Fin.init = jointPMF Q n := by
  rw [jointPMF_succ]
  exact map_init_bind_snoc (jointPMF Q n) (Q n)

/-- Marginalizing `jointPMF Q n` to any prefix length `m ≤ n` recovers `jointPMF Q m`. -/
theorem map_castLE_jointPMF {AZ : Type*} (Q : SequentialProbAssignment AZ) {m n : ℕ}
    (hmn : m ≤ n) :
    (jointPMF Q n).map (fun v (i : Fin m) ↦ v (Fin.castLE hmn i)) = jointPMF Q m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact PMF.map_id _
  | succ k ih =>
    have hcomp : (fun (v : Fin (m + (k + 1)) → AZ) (i : Fin m) ↦
        v (Fin.castLE (Nat.le_add_right m (k + 1)) i)) =
        (fun (w : Fin (m + k) → AZ) (i : Fin m) ↦ w (Fin.castLE (Nat.le_add_right m k) i)) ∘
          Fin.init := by ext v i; rfl
    rw [hcomp, ← PMF.map_comp]
    change PMF.map (fun w i ↦ w (Fin.castLE (Nat.le_add_right m k) i))
      (PMF.map Fin.init (jointPMF Q ((m + k) + 1))) = jointPMF Q m
    rw [map_init_jointPMF Q (m + k), ih (Nat.le_add_right m k)]

/-- Conditional law of future block $Z_t^{t+k-1}$ given history `h : Fin t → AZ`. -/
noncomputable def condFuturePMF {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (t : ℕ) (h : Fin t → AZ) : (k : ℕ) → PMF (Fin k → AZ)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => (condFuturePMF Q t h k).bind fun u ↦
      (Q (t + k) (Fin.append h u)).map (fun a ↦ (Fin.snoc u a : Fin (k + 1) → AZ))

@[simp] lemma condFuturePMF_zero {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (t : ℕ) (h : Fin t → AZ) : condFuturePMF Q t h 0 = PMF.pure Fin.elim0 := by
  unfold condFuturePMF
  rfl

lemma condFuturePMF_zero_apply {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (t : ℕ) (h : Fin t → AZ) (v : Fin 0 → AZ) : condFuturePMF Q t h 0 v = 1 := by
  rw [show v = Fin.elim0 from funext fun i ↦ Fin.elim0 i, condFuturePMF_zero, PMF.pure_apply]
  simp

lemma condFuturePMF_succ {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (t : ℕ) (h : Fin t → AZ) (k : ℕ) :
    condFuturePMF Q t h (k + 1) = (condFuturePMF Q t h k).bind fun u ↦
      (Q (t + k) (Fin.append h u)).map (fun a ↦ (Fin.snoc u a : Fin (k + 1) → AZ)) := by
  conv_lhs => unfold condFuturePMF

/-- Stepwise evaluation of `condFuturePMF` on `Fin.snoc u a`. -/
@[simp, grind =] theorem condFuturePMF_snoc {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (t : ℕ) (h : Fin t → AZ) (k : ℕ) (u : Fin k → AZ) (a : AZ) :
    condFuturePMF Q t h (k + 1) (Fin.snoc u a : Fin (k + 1) → AZ) =
      condFuturePMF Q t h k u * Q (t + k) (Fin.append h u) a := by
  rw [condFuturePMF_succ]
  exact bind_snoc_apply (condFuturePMF Q t h k) (fun u ↦ Q (t + k) (Fin.append h u)) u a

/-- Evaluation of `condFuturePMF Q t h (k + 1)` in terms of `Fin.init` and `Fin.last`. -/
theorem condFuturePMF_succ_apply {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (t : ℕ) (h : Fin t → AZ) (k : ℕ) (v : Fin (k + 1) → AZ) :
    condFuturePMF Q t h (k + 1) v =
      condFuturePMF Q t h k (Fin.init v) *
        Q (t + k) (Fin.append h (Fin.init v)) (v (Fin.last k)) := by
  conv_lhs => rw [← Fin.snoc_init_self v]
  exact condFuturePMF_snoc Q t h k (Fin.init v) _

/-- Product formula $Q(v_0^{k-1} \mid h) = \prod_{j=0}^{k-1} Q_{t+j}(v_j \mid h, v_0^{j-1})$. -/
theorem condFuturePMF_eq_prod {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (t : ℕ) (h : Fin t → AZ) :
    ∀ (k : ℕ) (v : Fin k → AZ), condFuturePMF Q t h k v =
      ∏ j : Fin k, Q (t + j.1)
        (Fin.append h (fun r : Fin j.1 ↦ v (Fin.castLE (Nat.le_of_lt j.2) r))) (v j)
  | 0, _ => by rw [condFuturePMF_zero_apply]; simp
  | k + 1, v => by
    rw [condFuturePMF_succ_apply, condFuturePMF_eq_prod Q t h k (Fin.init v),
      Fin.prod_univ_castSucc]
    rfl

/-- Marginalizing the final symbol of `condFuturePMF Q t h (k + 1)` recovers step `k`. -/
@[simp] theorem map_init_condFuturePMF {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (t : ℕ) (h : Fin t → AZ) (k : ℕ) :
    (condFuturePMF Q t h (k + 1)).map Fin.init = condFuturePMF Q t h k := by
  rw [condFuturePMF_succ]
  exact map_init_bind_snoc (condFuturePMF Q t h k) (fun u ↦ Q (t + k) (Fin.append h u))

private lemma append_snoc {AZ : Type*} {t k : ℕ} (h : Fin t → AZ) (u : Fin k → AZ) (a : AZ) :
    Fin.append h (Fin.snoc u a : Fin (k + 1) → AZ) = Fin.snoc (Fin.append h u) a := by
  ext i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · change Fin.append h (Fin.snoc u a) (Fin.last (t + k)) = _
    rw [show Fin.last (t + k) = Fin.natAdd t (Fin.last k) by ext; simp,
      Fin.append_right, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) i'
    · rw [show (Fin.castAdd k l).castSucc = Fin.castAdd (k + 1) l by ext; simp,
        Fin.append_left, Fin.append_left]
    · rw [show (Fin.natAdd t r).castSucc = Fin.natAdd t r.castSucc by ext; simp,
        Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private lemma append_elim0_eq {AZ : Type*} {t : ℕ} (h : Fin t → AZ) :
    Fin.append h Fin.elim0 = h := by
  ext i
  conv_lhs => rw [show i = Fin.castAdd 0 i by ext; simp]
  exact Fin.append_left h Fin.elim0 i

/-- Prefix-suffix factorization of `jointPMF` on `Fin.append h v`. -/
theorem jointPMF_append {AZ : Type*} (Q : SequentialProbAssignment AZ) (t : ℕ)
    (h : Fin t → AZ) : ∀ (k : ℕ) (v : Fin k → AZ),
      jointPMF Q (t + k) (Fin.append h v) = jointPMF Q t h * condFuturePMF Q t h k v
  | 0, v => by
    have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hv
    rw [append_elim0_eq h, condFuturePMF_zero_apply, mul_one]
    rfl
  | k + 1, v => by
    conv_lhs => rw [← Fin.snoc_init_self v, append_snoc]
    change jointPMF Q ((t + k) + 1)
      (Fin.snoc (Fin.append h (Fin.init v)) (v (Fin.last k)) : Fin ((t + k) + 1) → AZ) = _
    rw [jointPMF_snoc Q (t + k) (Fin.append h (Fin.init v)) (v (Fin.last k)),
      jointPMF_append Q t h k (Fin.init v), mul_assoc, ← condFuturePMF_succ_apply]

private lemma Q_cast {AZ : Type*} (Q : SequentialProbAssignment AZ) {m n : ℕ} (hmn : m = n)
    (x : Fin m → AZ) : Q m x = Q n (x ∘ Fin.cast hmn.symm) := by
  subst hmn
  rfl

/-- Head-tail decomposition of `condFuturePMF` on `Fin.cons a u`. -/
theorem condFuturePMF_cons {AZ : Type*} (Q : SequentialProbAssignment AZ) (t : ℕ)
    (h : Fin t → AZ) : ∀ (k : ℕ) (a : AZ) (u : Fin k → AZ),
      condFuturePMF Q t h (k + 1) (Fin.cons a u : Fin (k + 1) → AZ) =
        Q t h a * condFuturePMF Q (t + 1) (Fin.snoc h a) k u
  | 0, a, u => by
    have hu : u = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hu
    rw [show (Fin.cons a Fin.elim0 : Fin 1 → AZ) = Fin.snoc Fin.elim0 a by
      ext i; rw [show i = (0 : Fin 1) from Fin.ext (by omega)]; simp [Fin.snoc],
      condFuturePMF_snoc, condFuturePMF_zero_apply, one_mul, append_elim0_eq h,
      condFuturePMF_zero_apply, mul_one]
    exact congrArg (fun p ↦ p a) (Q_cast Q (Nat.add_zero t) h)
  | k + 1, a, u => by
    rw [show (Fin.cons a u : Fin (k + 2) → AZ) =
        Fin.snoc (Fin.cons a (Fin.init u) : Fin (k + 1) → AZ) (u (Fin.last k)) by
      ext i
      refine Fin.lastCases (by simp) (fun i' ↦ ?_) i
      rw [Fin.snoc_castSucc]
      refine Fin.cases (by simp) (fun j ↦ ?_) i'
      simp [Fin.init],
      condFuturePMF_snoc, condFuturePMF_cons Q t h k a (Fin.init u), mul_assoc]
    congr 1
    have hcast_eq : t + (k + 1) = (t + 1) + k := by omega
    rw [Q_cast Q hcast_eq]
    rw [show (Fin.append h (Fin.cons a (Fin.init u))) ∘ Fin.cast hcast_eq.symm =
        Fin.append (Fin.snoc h a : Fin (t + 1) → AZ) (Fin.init u) by
      ext i
      simp only [Function.comp_apply]
      refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) i
      · refine Fin.lastCases ?_ (fun l' ↦ ?_) l
        · rw [show Fin.cast hcast_eq.symm (Fin.castAdd k (Fin.last t)) = Fin.natAdd t 0 by
            ext; simp, Fin.append_right, Fin.append_left, Fin.snoc_last, Fin.cons_zero]
        · rw [show Fin.cast hcast_eq.symm (Fin.castAdd k l'.castSucc) = Fin.castAdd (k + 1) l' by
            ext; simp, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
      · rw [show Fin.cast hcast_eq.symm (Fin.natAdd (t + 1) r) = Fin.natAdd t r.succ by
          ext; simp; omega, Fin.append_right, Fin.append_right, Fin.cons_succ],
      ← condFuturePMF_succ_apply]

/-- Delayed conditional distribution $Q_{Z_t \mid Z^{t-d}}$ at 0-indexed step `t` with delay `d`
(where 1-indexed step `t + 1` observes prefix `h : Fin ((t + 1) - d) → AZ`). -/
noncomputable def delayCondPMF {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (d t : ℕ) (h : Fin ((t + 1) - d) → AZ) : PMF AZ :=
  (condFuturePMF Q ((t + 1) - d) h (t - ((t + 1) - d) + 1)).map
    (fun v ↦ v (Fin.last (t - ((t + 1) - d))))

/-- Definitional unfolding of `delayCondPMF`. -/
lemma delayCondPMF_def {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (d t : ℕ) (h : Fin ((t + 1) - d) → AZ) :
    delayCondPMF Q d t h =
      (condFuturePMF Q ((t + 1) - d) h (t - ((t + 1) - d) + 1)).map
        (fun v ↦ v (Fin.last (t - ((t + 1) - d)))) := by
  unfold delayCondPMF
  rfl

/-- Marginalization representation of `delayCondPMF` over the unobserved `(t - ((t + 1) - d))`
intermediate symbols. -/
theorem delayCondPMF_eq_bind {AZ : Type*} (Q : SequentialProbAssignment AZ)
    (d t : ℕ) (h : Fin ((t + 1) - d) → AZ) :
    delayCondPMF Q d t h =
      (condFuturePMF Q ((t + 1) - d) h (t - ((t + 1) - d))).bind fun u ↦
        Q (((t + 1) - d) + (t - ((t + 1) - d))) (Fin.append h u) := by
  rw [delayCondPMF_def, condFuturePMF_succ, PMF.map_bind]
  refine congrArg _ (funext fun u ↦ ?_)
  rw [PMF.map_comp]
  rw [show (fun v : Fin (t - ((t + 1) - d) + 1) → AZ ↦ v (Fin.last (t - ((t + 1) - d)))) ∘
      (fun a ↦ (Fin.snoc u a : Fin (t - ((t + 1) - d) + 1) → AZ)) = id by ext a; simp, PMF.map_id]

private lemma append_cast_elim0 {AZ : Type*} {s k : ℕ} (hk : k = 0) (h : Fin s → AZ) :
    Fin.append h (Fin.elim0 ∘ Fin.cast hk) = h ∘ Fin.cast (by omega) := by
  subst hk
  rw [show Fin.elim0 ∘ Fin.cast rfl = Fin.elim0 from rfl, append_elim0_eq]
  rfl

/-- At unit delay `d = 1` (noisy prediction), `delayCondPMF Q 1 t` equals the direct SPA step
`Q t` (up to `(t + 1) - 1 = t`). -/
@[simp] theorem delayCondPMF_one {AZ : Type*} (Q : SequentialProbAssignment AZ) (t : ℕ)
    (h : Fin ((t + 1) - 1) → AZ) :
    delayCondPMF Q 1 t h = Q t (h ∘ Fin.cast (by omega)) := by
  rw [delayCondPMF_eq_bind]
  have hsub : t - ((t + 1) - 1) = 0 := by omega
  have hcond0 : ∀ {k : ℕ} (hk : k = 0) (f : (Fin k → AZ) → PMF AZ),
      (condFuturePMF Q ((t + 1) - 1) h k).bind f = f (Fin.elim0 ∘ Fin.cast hk) := by
    intro k hk f
    subst hk
    rw [condFuturePMF_zero, PMF.pure_bind]
    rfl
  rw [hcond0 hsub, append_cast_elim0 hsub h,
    Q_cast Q (by omega : ((t + 1) - 1) + (t - ((t + 1) - 1)) = t)]
  rfl

lemma lookaheadCondPMF_sum_eq_one {AZ : Type*} [Fintype AZ]
    (Q : SequentialProbAssignment AZ) (t l : ℕ) (h : Fin t → AZ) (fut : Fin l → AZ)
    (hW : ∑ a : AZ, Q t h a * condFuturePMF Q (t + 1) (Fin.snoc h a) l fut ≠ 0) :
    ∑ a : AZ, (Q t h a * condFuturePMF Q (t + 1) (Fin.snoc h a) l fut) /
      (∑ b : AZ, Q t h b * condFuturePMF Q (t + 1) (Fin.snoc h b) l fut) = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  exact ENNReal.mul_inv_cancel hW (ne_top_of_lt (ENNReal.sum_lt_top.mpr fun a _ ↦
    ENNReal.mul_lt_top (PMF.apply_lt_top _ _) (PMF.apply_lt_top _ _)))

/-- Lookahead conditional distribution $Q_{Z_t \mid Z^{t-1} = h, Z_{t+1}^{t+l} = \mathrm{fut}}$,
falling back to `PMF.uniformFintype AZ` on zero-weight windows. -/
noncomputable def lookaheadCondPMF {AZ : Type*} [Fintype AZ] [Nonempty AZ]
    (Q : SequentialProbAssignment AZ) (t l : ℕ) (h : Fin t → AZ) (fut : Fin l → AZ) : PMF AZ := by
  classical
  exact if hW : ∑ a : AZ, Q t h a * condFuturePMF Q (t + 1) (Fin.snoc h a) l fut = 0 then
    PMF.uniformFintype AZ
  else
    PMF.ofFintype (fun a ↦ (Q t h a * condFuturePMF Q (t + 1) (Fin.snoc h a) l fut) /
      ∑ b : AZ, Q t h b * condFuturePMF Q (t + 1) (Fin.snoc h b) l fut)
      (lookaheadCondPMF_sum_eq_one Q t l h fut hW)

/-- Bayesian lookahead product formula on positive-weight lookahead windows. -/
theorem lookaheadCondPMF_apply_of_ne_zero {AZ : Type*} [Fintype AZ] [Nonempty AZ]
    (Q : SequentialProbAssignment AZ) (t l : ℕ) (h : Fin t → AZ) (fut : Fin l → AZ)
    (hW : ∑ b : AZ, Q t h b * condFuturePMF Q (t + 1) (Fin.snoc h b) l fut ≠ 0) (a : AZ) :
    lookaheadCondPMF Q t l h fut a =
      (Q t h a * condFuturePMF Q (t + 1) (Fin.snoc h a) l fut) /
        ∑ b : AZ, Q t h b * condFuturePMF Q (t + 1) (Fin.snoc h b) l fut := by
  classical
  unfold lookaheadCondPMF
  rw [dite_eq_right hW, PMF.ofFintype_apply]

/-- Fallback value of `lookaheadCondPMF` on zero-weight lookahead windows. -/
theorem lookaheadCondPMF_eq_uniform_of_eq_zero {AZ : Type*} [Fintype AZ] [Nonempty AZ]
    (Q : SequentialProbAssignment AZ) (t l : ℕ) (h : Fin t → AZ) (fut : Fin l → AZ)
    (hW : ∑ b : AZ, Q t h b * condFuturePMF Q (t + 1) (Fin.snoc h b) l fut = 0) :
    lookaheadCondPMF Q t l h fut = PMF.uniformFintype AZ := by
  classical
  unfold lookaheadCondPMF
  exact dite_eq_left hW

/-- Zero lookahead (`l = 0`) reduces `lookaheadCondPMF` to the causal SPA `Q t h`. -/
@[simp] theorem lookaheadCondPMF_zero {AZ : Type*} [Fintype AZ] [Nonempty AZ]
    (Q : SequentialProbAssignment AZ) (t : ℕ) (h : Fin t → AZ) (fut : Fin 0 → AZ) :
    lookaheadCondPMF Q t 0 h fut = Q t h := by
  have hW : (∑ a : AZ, Q t h a * condFuturePMF Q (t + 1) (Fin.snoc h a) 0 fut) = 1 := by
    simp only [condFuturePMF_zero_apply, mul_one]
    exact (tsum_fintype _).symm.trans (Q t h).tsum_coe
  ext a
  rw [lookaheadCondPMF_apply_of_ne_zero Q t 0 h fut (by rw [hW]; exact one_ne_zero) a,
    condFuturePMF_zero_apply, mul_one, hW, div_one]

/-- Real-valued Bayesian lookahead ratio on positive-weight lookahead windows. -/
theorem lookaheadCondPMF_toReal_of_ne_zero {AZ : Type*} [Fintype AZ] [Nonempty AZ]
    (Q : SequentialProbAssignment AZ) (t l : ℕ) (h : Fin t → AZ) (fut : Fin l → AZ)
    (hW : ∑ b : AZ, Q t h b * condFuturePMF Q (t + 1) (Fin.snoc h b) l fut ≠ 0) (a : AZ) :
    (lookaheadCondPMF Q t l h fut a).toReal =
      (Q t h a * condFuturePMF Q (t + 1) (Fin.snoc h a) l fut).toReal /
        ∑ b : AZ, (Q t h b * condFuturePMF Q (t + 1) (Fin.snoc h b) l fut).toReal := by
  rw [lookaheadCondPMF_apply_of_ne_zero Q t l h fut hW a, ENNReal.toReal_div, ENNReal.toReal_sum]
  intro b _
  exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Joint-PMF ratio formula for `lookaheadCondPMF`. -/
theorem lookaheadCondPMF_toReal_of_joint_ne_zero {AZ : Type*} [Fintype AZ] [Nonempty AZ]
    (Q : SequentialProbAssignment AZ) (t l : ℕ) (h : Fin t → AZ) (fut : Fin l → AZ)
    (hJ : ∑ b : AZ, jointPMF Q (t + (l + 1)) (Fin.append h (Fin.cons b fut)) ≠ 0) (a : AZ) :
    (lookaheadCondPMF Q t l h fut a).toReal =
      (jointPMF Q (t + (l + 1)) (Fin.append h (Fin.cons a fut))).toReal /
        ∑ b : AZ, (jointPMF Q (t + (l + 1)) (Fin.append h (Fin.cons b fut))).toReal := by
  have hjoint_eq : ∀ b : AZ, jointPMF Q (t + (l + 1)) (Fin.append h (Fin.cons b fut)) =
      jointPMF Q t h * (Q t h b * condFuturePMF Q (t + 1) (Fin.snoc h b) l fut) := fun b ↦ by
    rw [jointPMF_append, condFuturePMF_cons]
  simp_rw [hjoint_eq, ← Finset.mul_sum] at hJ ⊢
  rw [lookaheadCondPMF_toReal_of_ne_zero Q t l h fut (right_ne_zero_of_mul hJ) a]
  simp_rw [ENNReal.toReal_mul, ← Finset.mul_sum]
  exact (mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.mpr
    ⟨left_ne_zero_of_mul hJ, PMF.apply_ne_top _ _⟩)).symm

/-- True conditional SPA induced by an infinite process `Z : ℕ → Ω → AZ` under `μ`. -/
noncomputable def trueProcessSPA {Ω AZ : Type*} [MeasurableSpace Ω] [Fintype AZ] [Nonempty AZ]
    (μ : Measure Ω) (Z : ℕ → Ω → AZ) : SequentialProbAssignment AZ := fun t h ↦ by
  classical
  exact if μ.real {ω | ∀ i : Fin t, Z i.1 ω = h i} = 0 then
    PMF.uniformFintype AZ
  else if hs : ∑ a : AZ, ENNReal.ofReal
      (condProbVec μ (Z t) (fun ω (i : Fin t) ↦ Z i.1 ω) h a) = 1 then
    PMF.ofFintype
      (fun a ↦ ENNReal.ofReal (condProbVec μ (Z t) (fun ω (i : Fin t) ↦ Z i.1 ω) h a)) hs
  else PMF.uniformFintype AZ

/-- On every positive-probability history `h`, `trueProcessSPA μ Z t h` matches `condProbVec`. -/
theorem trueProcessSPA_toReal_of_ne_zero {Ω AZ : Type*} [MeasurableSpace Ω] [Fintype AZ]
    [Nonempty AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → AZ}
    (hZ : ∀ t, AEMeasurable (Z t) μ) (t : ℕ) {h : Fin t → AZ}
    (hh : μ.real {ω | ∀ i : Fin t, Z i.1 ω = h i} ≠ 0) (a : AZ) :
    (trueProcessSPA μ Z t h a).toReal =
      condProbVec μ (Z t) (fun ω (i : Fin t) ↦ Z i.1 ω) h a := by
  classical
  have hs : ∑ a' : AZ, ENNReal.ofReal
      (condProbVec μ (Z t) (fun ω (i : Fin t) ↦ Z i.1 ω) h a') = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ condProbVec_nonneg _ _ _ _ _),
      sum_condProbVec_eq_one (hZ t) (by convert hh using 2; ext ω; simp [funext_iff]),
      ENNReal.ofReal_one]
  unfold trueProcessSPA
  rw [ite_eq_right hh, dite_eq_left hs, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (condProbVec_nonneg _ _ _ _ _)]

/-- For any horizon `n : ℕ`, `jointPMF (trueProcessSPA μ Z) n` matches the law of `Z`. -/
theorem jointPMF_trueProcessSPA_toReal {Ω AZ : Type*} [MeasurableSpace Ω] [Fintype AZ]
    [Nonempty AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → AZ}
    (hZ : ∀ t, AEMeasurable (Z t) μ) :
    ∀ (n : ℕ) (z : Fin n → AZ),
      (jointPMF (trueProcessSPA μ Z) n z).toReal = probVec μ (fun ω (i : Fin n) ↦ Z i.1 ω) z
  | 0, z => by
    rw [jointPMF_zero_apply, ENNReal.toReal_one, probVec_apply,
      show {ω | (fun (i : Fin 0) ↦ Z i.1 ω) = z} = Set.univ by ext ω; simp [funext_iff],
      probReal_univ]
  | n + 1, z => by
    rw [jointPMF_succ_apply, ENNReal.toReal_mul, jointPMF_trueProcessSPA_toReal hZ n (Fin.init z)]
    have hset : {ω | (fun (i : Fin (n + 1)) ↦ Z i.1 ω) = z} =
        {ω | Z n ω = z (Fin.last n) ∧ (fun (i : Fin n) ↦ Z i.1 ω) = Fin.init z} := by
      ext ω
      simp only [Set.mem_ofPred_eq, funext_iff]
      exact ⟨fun h ↦ ⟨h (Fin.last n), fun i ↦ h i.castSucc⟩,
        fun ⟨hl, hi⟩ i ↦ Fin.lastCases hl hi i⟩
    rcases eq_or_ne (probVec μ (fun ω (i : Fin n) ↦ Z i.1 ω) (Fin.init z)) 0 with h0 | h0
    · rw [h0, zero_mul, probVec_apply, hset]
      rw [probVec_apply] at h0
      have hsub : {ω | Z n ω = z (Fin.last n) ∧ (fun (i : Fin n) ↦ Z i.1 ω) = Fin.init z} ⊆
          {ω | (fun (i : Fin n) ↦ Z i.1 ω) = Fin.init z} := fun _ h ↦ h.2
      exact (le_antisymm ((measureReal_mono hsub).trans_eq h0) measureReal_nonneg).symm
    · have hh : μ.real {ω | ∀ i : Fin n, Z i.1 ω = Fin.init z i} ≠ 0 := by
        simpa [probVec_apply, funext_iff] using h0
      rw [trueProcessSPA_toReal_of_ne_zero hZ n hh (z (Fin.last n)), condProbVec_apply,
        probVec_apply, probVec_apply, hset]
      exact mul_div_cancel₀ _ (by simpa [probVec_apply] using h0)

/-- True conditional SPA induced by a finite sequence `Z : Fin N → Ω → AZ` under `μ`. -/
noncomputable def trueSeqSPA {Ω AZ : Type*} [MeasurableSpace Ω] [Fintype AZ] [Nonempty AZ]
    (μ : Measure Ω) {N : ℕ} (Z : Fin N → Ω → AZ) : SequentialProbAssignment AZ :=
  trueProcessSPA μ (fun t ω ↦ if ht : t < N then Z ⟨t, ht⟩ ω else Classical.arbitrary AZ)

/-- On every prefix `n ≤ N`, `jointPMF (trueSeqSPA μ Z) n` matches the prefix law of `Z`. -/
theorem jointPMF_trueSeqSPA_toReal {Ω AZ : Type*} [MeasurableSpace Ω] [Fintype AZ]
    [Nonempty AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {Z : Fin N → Ω → AZ}
    (hZ : ∀ t, AEMeasurable (Z t) μ) {n : ℕ} (hn : n ≤ N) (z : Fin n → AZ) :
    (jointPMF (trueSeqSPA μ Z) n z).toReal =
      probVec μ (fun ω (i : Fin n) ↦ Z (Fin.castLE hn i) ω) z := by
  let Z' : ℕ → Ω → AZ := fun t ω ↦ if ht : t < N then Z ⟨t, ht⟩ ω else Classical.arbitrary AZ
  have hZ' : ∀ t, AEMeasurable (Z' t) μ := fun t ↦ by
    by_cases ht : t < N
    · simpa [Z', ht] using hZ ⟨t, ht⟩
    · rw [show Z' t = fun _ ↦ Classical.arbitrary AZ by ext ω; simp [Z', ht]]
      exact aemeasurable_const
  rw [trueSeqSPA, jointPMF_trueProcessSPA_toReal hZ' n z]
  congr 1
  ext ω i
  simp [Z', Nat.lt_of_lt_of_le i.2 hn]
  rfl

end SequentialProbabilityAssignments

end Papers.arxiv_2501_10609
