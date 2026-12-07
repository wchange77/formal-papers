module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Xie, Minquan Cheng, Yongbing Zhang,
   "Freshness-Optimal Caching for Information Updating Systems with Limited Cache Storage
   Capacity", arXiv:2012.14323 (v1), https://arxiv.org/abs/2012.14323v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cache Network Parameters and Freshness Index

Formalizes the heterogeneous cache updating network parameters, conditional per-user file
popularity distributions, the stationary freshness index on the 3-state Poisson update continuous-
time Markov chain and renewal update cycle, strict concavity, rate monotonicity, and iso-freshness
comparative statics from `arXiv:2012.14323v1`.

## Main declarations

- `Papers.arxiv_2012_14323.CacheNetwork`: cache updating network parameters with canonical
  `ProbabilityTheory.IsProbDist` file popularity and relay preference distributions.
- `Papers.arxiv_2012_14323.CacheNetwork.userFileProb`: conditional per-user file request
  probability distribution.
- `Papers.arxiv_2012_14323.pairFreshness`, `freshnessCTMCGenerator`, `freshnessStationary`:
  pair freshness index and stationary balance verification on the 3-state Poisson update CTMC.
- `Papers.arxiv_2012_14323.meanFreshDuration`, `meanStaleDuration`, `meanUpdateCycle`,
  `pairFreshness_eq_renewal_ratio`: renewal-cycle expectation ratio derivation of `pairFreshness`.
- `Papers.arxiv_2012_14323.strictConcaveOn_pairFreshness_relay`, `isoFreshnessRate`:
  concavity, rate monotonicity, and iso-freshness comparative statics.

## Source correspondence

Source file: `Freshness-2020-12-25.tex` (`arXiv:2012.14323v1`):

- Section II.A (, Fig. 1 ): `CacheNetwork`,
  `CacheNetwork.userFiles`, `CacheNetwork.userFileCount`, `CacheNetwork.userFileCount_le_card`,
  `CacheNetwork.sum_userFileCount`.
- Section II.B (conditional file and relay request probabilities): `CacheNetwork.userFileProb`,
  `CacheNetwork.sum_userFileProb_userFiles`, `CacheNetwork.isProbDist_userFileProb`.
- Section III.B (, Fig. 2 ): `userUpdateFactor`,
  `relayUpdateFactor`, `pairFreshness`, `freshnessCTMCGenerator`, `freshnessStationary_balance`,
  `meanStaleDuration_fixed_point`, `pairFreshness_eq_renewal_ratio`,
  `strictConcaveOn_pairFreshness_relay`, `strictMonoOn_pairFreshness_relay`,
  `mono_pairFreshness_user`, `anti_pairFreshness_server`, `isoFreshnessRate`,
  `pairFreshness_isoFreshnessRate`, `isoFreshnessRate_strictAnti_user`,
  `isoFreshnessRate_strictMono_server`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory Set

namespace Papers.arxiv_2012_14323

/-! ### 1. Network Parameters and User File Distributions -/

section Network

/-- Parameters of a cache updating network consisting of a server storing files indexed by `ιF`,
relays indexed by `ιR`, and users indexed by `ιU`. Each file belongs to a unique user (`owner`),
and each user requests at least one file (`owner_surj`). Global file popularities and per-user
relay request preferences are canonical finite probability distributions (`IsProbDist`). -/
@[ext]
structure CacheNetwork (ιR ιU ιF : Type*) [Fintype ιR] [Fintype ιU] [Fintype ιF] where
  /-- Unique user owning and requesting each file. -/
  owner : ιF → ιU
  /-- Every user requests at least one file. -/
  owner_surj : Function.Surjective owner
  /-- Storage capacity $C_k$ of relay $r_k$. -/
  relayCap : ιR → ℕ
  /-- Total update rate budget $G_k$ of relay $r_k$. -/
  relayBudget : ιR → ℝ
  /-- Nonnegativity of relay update budgets. -/
  relayBudget_nonneg : ∀ k, 0 ≤ relayBudget k
  /-- Server update rate $\lambda_{r_0, f_j} > 0$ for each file. -/
  serverRate : ιF → ℝ
  /-- Strict positivity of server update rates. -/
  serverRate_pos : ∀ f, 0 < serverRate f
  /-- User update request rate $\lambda_{u_i, f_j} \ge 0$ for each file. -/
  userRate : ιF → ℝ
  /-- Nonnegativity of user update request rates. -/
  userRate_nonneg : ∀ f, 0 ≤ userRate f
  /-- Global file request probability distribution $p_{f_j}$. -/
  fileProb : ιF → ℝ
  /-- Global file probabilities form a probability distribution. -/
  fileProb_dist : IsProbDist fileProb
  /-- Every file has strictly positive request probability. -/
  fileProb_pos : ∀ f, 0 < fileProb f
  /-- Relay request preference $p_{r_k, u_i}$ for each user $u_i$. -/
  relayPref : ιU → ιR → ℝ
  /-- For each user, relay request preferences form a probability distribution. -/
  relayPref_dist : ∀ u, IsProbDist (relayPref u)

variable {ιR ιU ιF : Type*} [Fintype ιR] [Fintype ιU] [Fintype ιF]

/-- Every `CacheNetwork` has a nonempty relay index type. -/
lemma CacheNetwork.nonempty_relays (N : CacheNetwork ιR ιU ιF) : Nonempty ιR := by
  have : Nonempty ιF := N.fileProb_dist.nonempty
  exact (N.relayPref_dist (N.owner (Classical.arbitrary ιF))).nonempty

/-- Every `CacheNetwork` has a nonempty user index type. -/
lemma CacheNetwork.nonempty_users (N : CacheNetwork ιR ιU ιF) : Nonempty ιU :=
  ⟨N.owner N.fileProb_dist.nonempty.some⟩

/-- Every `CacheNetwork` has a nonempty file index type. -/
lemma CacheNetwork.nonempty_files (N : CacheNetwork ιR ιU ιF) : Nonempty ιF :=
  N.fileProb_dist.nonempty

/-- Subset $\mathcal{F}_{u_i}$ of files requested by user `u`. -/
def CacheNetwork.userFiles (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] (u : ιU) :
    Finset ιF :=
  Finset.univ.filter (fun f ↦ N.owner f = u)

/-- Unfolding formula for `CacheNetwork.userFiles`. -/
theorem CacheNetwork.userFiles_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] (u : ιU) :
    N.userFiles u = Finset.univ.filter (fun f ↦ N.owner f = u) := by rfl

@[simp, grind =]
lemma CacheNetwork.mem_userFiles_iff (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    {u : ιU} {f : ιF} : f ∈ N.userFiles u ↔ N.owner f = u := by
  simp [userFiles_def]

/-- Every user's file set is nonempty. -/
lemma CacheNetwork.userFiles_nonempty (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] (u : ιU) :
    (N.userFiles u).Nonempty := by
  obtain ⟨f, hf⟩ := N.owner_surj u
  exact ⟨f, N.mem_userFiles_iff.mpr hf⟩

/-- Distinct users have disjoint file sets. -/
lemma CacheNetwork.disjoint_userFiles (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    {u v : ιU} (huv : u ≠ v) : Disjoint (N.userFiles u) (N.userFiles v) :=
  Finset.disjoint_left.mpr fun _ hfu hfv ↦
    huv ((N.mem_userFiles_iff.mp hfu).symm.trans (N.mem_userFiles_iff.mp hfv))

/-- Number of files $n_i = |\mathcal{F}_{u_i}|$ requested by user `u`. -/
def CacheNetwork.userFileCount (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] (u : ιU) : ℕ :=
  (N.userFiles u).card

/-- Unfolding formula for `CacheNetwork.userFileCount`. -/
theorem CacheNetwork.userFileCount_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] (u : ιU) :
    N.userFileCount u = (N.userFiles u).card := by rfl

/-- Every user requests a strictly positive number of files. -/
lemma CacheNetwork.userFileCount_pos (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] (u : ιU) :
    0 < N.userFileCount u :=
  Finset.card_pos.mpr (N.userFiles_nonempty u)

/-- Each user's file count $n_i$ is at most the total number of server files $N$. -/
theorem CacheNetwork.userFileCount_le_card (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] (u : ιU) :
    N.userFileCount u ≤ Fintype.card ιF :=
  Finset.card_le_univ (N.userFiles u)

/-- The user file counts sum to the total number of files. -/
theorem CacheNetwork.sum_userFileCount (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] :
    ∑ u : ιU, N.userFileCount u = Fintype.card ιF := by
  classical
  simp only [userFileCount_def, userFiles_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext f
    simp
  · intro u _ v _ huv
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huv (h1.symm.trans h2)

/-- Total file popularity mass belonging to user `u` is strictly positive. -/
lemma CacheNetwork.sum_fileProb_userFiles_pos (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (u : ιU) : 0 < ∑ f ∈ N.userFiles u, N.fileProb f := by
  obtain ⟨f, hf⟩ := N.userFiles_nonempty u
  exact Finset.sum_pos' (fun g _ ↦ (N.fileProb_pos g).le) ⟨f, hf, N.fileProb_pos f⟩

/-- Conditional probability $p_{u_i, f_j} = p_{f_j} / \sum_{g \in \mathcal{F}_{u_i}} p_g$
that user `u` requests file `f` (zero outside `u`'s file set). -/
def CacheNetwork.userFileProb (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (u : ιU) (f : ιF) : ℝ :=
  if N.owner f = u then N.fileProb f / ∑ g ∈ N.userFiles u, N.fileProb g else 0

/-- Unfolding formula for `CacheNetwork.userFileProb`. -/
theorem CacheNetwork.userFileProb_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (u : ιU) (f : ιF) :
    N.userFileProb u f =
      if N.owner f = u then N.fileProb f / ∑ g ∈ N.userFiles u, N.fileProb g else 0 := by rfl

@[simp]
lemma CacheNetwork.userFileProb_of_owner (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    {u : ιU} {f : ιF} (h : N.owner f = u) :
    N.userFileProb u f = N.fileProb f / ∑ g ∈ N.userFiles u, N.fileProb g := by
  simp [userFileProb_def, h]

@[simp]
lemma CacheNetwork.userFileProb_of_ne_owner (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    {u : ιU} {f : ιF} (h : N.owner f ≠ u) :
    N.userFileProb u f = 0 := by
  simp [userFileProb_def, h]

/-- Conditional per-user file probabilities are nonnegative. -/
lemma CacheNetwork.userFileProb_nonneg (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (u : ιU) (f : ιF) : 0 ≤ N.userFileProb u f := by
  by_cases h : N.owner f = u
  · rw [N.userFileProb_of_owner h]
    exact div_nonneg (N.fileProb_pos f).le (N.sum_fileProb_userFiles_pos u).le
  · rw [N.userFileProb_of_ne_owner h]

/-- Conditional per-user file probabilities are strictly positive on `N.userFiles u`. -/
lemma CacheNetwork.userFileProb_pos_of_mem (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    {u : ιU} {f : ιF} (hf : f ∈ N.userFiles u) : 0 < N.userFileProb u f := by
  rw [N.userFileProb_of_owner (N.mem_userFiles_iff.mp hf)]
  exact div_pos (N.fileProb_pos f) (N.sum_fileProb_userFiles_pos u)

/-- Conditional per-user file probabilities sum to `1` over `N.userFiles u`. -/
theorem CacheNetwork.sum_userFileProb_userFiles (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (u : ιU) : ∑ f ∈ N.userFiles u, N.userFileProb u f = 1 := by
  have hsum :
      ∑ f ∈ N.userFiles u, N.userFileProb u f =
        ∑ f ∈ N.userFiles u, N.fileProb f / ∑ g ∈ N.userFiles u, N.fileProb g := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    exact N.userFileProb_of_owner (N.mem_userFiles_iff.mp hf)
  rw [hsum, ← Finset.sum_div, div_self (N.sum_fileProb_userFiles_pos u).ne']

/-- Conditional per-user file probabilities form a canonical `IsProbDist` on all files. -/
theorem CacheNetwork.isProbDist_userFileProb (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (u : ιU) : IsProbDist (N.userFileProb u) := by
  refine isProbDist_iff.mpr ⟨N.userFileProb_nonneg u, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f ↦ N.owner f = u)]
  have hzero : ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ N.owner f = u), N.userFileProb u f = 0 :=
    Finset.sum_eq_zero fun f hf ↦ N.userFileProb_of_ne_owner (Finset.mem_filter.mp hf).2
  rw [hzero, add_zero]
  simpa [userFiles_def] using N.sum_userFileProb_userFiles u

end Network

/-! ### 2. Freshness Index, CTMC & Renewal-Cycle Derivations, Concavity, and Monotonicity -/

section FreshnessIndex

/-- User update factor $\mu = \lambda_u / (\lambda_u + \lambda_s)$. -/
def userUpdateFactor (lamU lamS : ℝ) : ℝ := lamU / (lamU + lamS)

/-- Unfolding formula for `userUpdateFactor`. -/
theorem userUpdateFactor_def (lamU lamS : ℝ) :
    userUpdateFactor lamU lamS = lamU / (lamU + lamS) := by rfl

/-- Relay update factor $\lambda_r / (\lambda_r + \lambda_s)$. -/
def relayUpdateFactor (lamS lamR : ℝ) : ℝ := lamR / (lamR + lamS)

/-- Unfolding formula for `relayUpdateFactor`. -/
theorem relayUpdateFactor_def (lamS lamR : ℝ) :
    relayUpdateFactor lamS lamR = lamR / (lamR + lamS) := by rfl

/-- Pair freshness index
$F_{r_k, u_i, f_j} = \frac{\lambda_u}{\lambda_u + \lambda_s} \cdot
\frac{\lambda_r}{\lambda_r + \lambda_s}$. -/
def pairFreshness (lamU lamS lamR : ℝ) : ℝ :=
  userUpdateFactor lamU lamS * relayUpdateFactor lamS lamR

/-- Unfolding formula for `pairFreshness`. -/
theorem pairFreshness_def (lamU lamS lamR : ℝ) :
    pairFreshness lamU lamS lamR =
      (lamU / (lamU + lamS)) * (lamR / (lamR + lamS)) := by rfl

/-- Product-of-factors form of `pairFreshness`. -/
theorem pairFreshness_eq_mul (lamU lamS lamR : ℝ) :
    pairFreshness lamU lamS lamR =
      userUpdateFactor lamU lamS * relayUpdateFactor lamS lamR := by rfl

lemma userUpdateFactor_nonneg {lamU lamS : ℝ} (hu : 0 ≤ lamU) (hs : 0 < lamS) :
    0 ≤ userUpdateFactor lamU lamS :=
  div_nonneg hu (by linarith)

lemma userUpdateFactor_pos {lamU lamS : ℝ} (hu : 0 < lamU) (hs : 0 < lamS) :
    0 < userUpdateFactor lamU lamS :=
  div_pos hu (by linarith)

lemma userUpdateFactor_lt_one {lamU lamS : ℝ} (hu : 0 ≤ lamU) (hs : 0 < lamS) :
    userUpdateFactor lamU lamS < 1 := by
  rw [userUpdateFactor_def, div_lt_one (by linarith)]
  linarith

lemma relayUpdateFactor_nonneg {lamS lamR : ℝ} (hs : 0 < lamS) (hr : 0 ≤ lamR) :
    0 ≤ relayUpdateFactor lamS lamR :=
  div_nonneg hr (by linarith)

lemma relayUpdateFactor_pos {lamS lamR : ℝ} (hs : 0 < lamS) (hr : 0 < lamR) :
    0 < relayUpdateFactor lamS lamR :=
  div_pos hr (by linarith)

lemma relayUpdateFactor_lt_one {lamS lamR : ℝ} (hs : 0 < lamS) (hr : 0 ≤ lamR) :
    relayUpdateFactor lamS lamR < 1 := by
  rw [relayUpdateFactor_def, div_lt_one (by linarith)]
  linarith

/-- Freshness values are nonnegative when `0 ≤ lamU`, `0 < lamS`, and `0 ≤ lamR`. -/
theorem pairFreshness_nonneg {lamU lamS lamR : ℝ}
    (hu : 0 ≤ lamU) (hs : 0 < lamS) (hr : 0 ≤ lamR) :
    0 ≤ pairFreshness lamU lamS lamR :=
  mul_nonneg (userUpdateFactor_nonneg hu hs) (relayUpdateFactor_nonneg hs hr)

/-- Freshness values are strictly positive when all three update rates are strictly positive. -/
theorem pairFreshness_pos {lamU lamS lamR : ℝ}
    (hu : 0 < lamU) (hs : 0 < lamS) (hr : 0 < lamR) :
    0 < pairFreshness lamU lamS lamR :=
  mul_pos (userUpdateFactor_pos hu hs) (relayUpdateFactor_pos hs hr)

/-- Freshness values are strictly bounded above by `1` whenever `0 < lamS`. -/
theorem pairFreshness_lt_one {lamU lamS lamR : ℝ}
    (hu : 0 ≤ lamU) (hs : 0 < lamS) (hr : 0 ≤ lamR) :
    pairFreshness lamU lamS lamR < 1 := by
  calc
    pairFreshness lamU lamS lamR
        ≤ 1 * relayUpdateFactor lamS lamR :=
      mul_le_mul_of_nonneg_right (userUpdateFactor_lt_one hu hs).le
        (relayUpdateFactor_nonneg hs hr)
    _ = relayUpdateFactor lamS lamR := one_mul _
    _ < 1 := relayUpdateFactor_lt_one hs hr

/-- Generator matrix $Q$ of the 3-state Poisson update CTMC (state 0: relay and user stale;
state 1: relay fresh, user stale; state 2: relay and user fresh). -/
def freshnessCTMCGenerator (lamU lamS lamR : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -lamR
    | 0, 1 => lamR
    | 0, 2 => 0
    | 1, 0 => lamS
    | 1, 1 => -(lamS + lamU)
    | 1, 2 => lamU
    | 2, 0 => lamS
    | 2, 1 => 0
    | 2, 2 => -lamS

/-- Stationary probability vector for the 3-state Poisson update CTMC. -/
def freshnessStationary (lamU lamS lamR : ℝ) : Fin 3 → ℝ
  | 0 => lamS / (lamR + lamS)
  | 1 => (lamR / (lamR + lamS)) * (lamS / (lamU + lamS))
  | 2 => pairFreshness lamU lamS lamR

@[simp]
lemma freshnessStationary_two (lamU lamS lamR : ℝ) :
    freshnessStationary lamU lamS lamR 2 = pairFreshness lamU lamS lamR := by rfl

/-- The stationary distribution of the 3-state Poisson update CTMC satisfies $\pi Q = 0$,
`IsProbDist π`, and has fresh-state mass
$\pi_2 = \mathrm{pairFreshness}(\lambda_u,\lambda_s,\lambda_r)$. -/
theorem freshnessStationary_balance {lamU lamS lamR : ℝ}
    (hu : 0 ≤ lamU) (hs : 0 < lamS) (hr : 0 ≤ lamR) :
    IsProbDist (freshnessStationary lamU lamS lamR) ∧
      Matrix.vecMul (freshnessStationary lamU lamS lamR)
        (freshnessCTMCGenerator lamU lamS lamR) = 0 := by
  have hrs : lamR + lamS ≠ 0 := by linarith
  have hus : lamU + lamS ≠ 0 := by linarith
  refine ⟨isProbDist_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact div_nonneg hs.le (by linarith)
    · exact mul_nonneg (div_nonneg hr (by linarith)) (div_nonneg hs.le (by linarith))
    · exact pairFreshness_nonneg hu hs hr
  · simp only [Fin.sum_univ_three, freshnessStationary, pairFreshness_def]
    field_simp
    ring
  · ext j
    fin_cases j <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, freshnessStationary,
        freshnessCTMCGenerator, Matrix.of_apply, pairFreshness_def, Pi.zero_apply] <;>
      · field_simp
        ring

/-- Every row of `freshnessCTMCGenerator` sums to `0`. -/
lemma freshnessCTMCGenerator_row_sum (lamU lamS lamR : ℝ) (i : Fin 3) :
    ∑ j : Fin 3, freshnessCTMCGenerator lamU lamS lamR i j = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_three, freshnessCTMCGenerator]

/-- Expected fresh duration $\mathbb{E}[T] = 1 / \lambda_s$ within one user update cycle. -/
def meanFreshDuration (lamS : ℝ) : ℝ := 1 / lamS

/-- Unfolding formula for `meanFreshDuration`. -/
theorem meanFreshDuration_def (lamS : ℝ) : meanFreshDuration lamS = 1 / lamS := by rfl

/-- Expected stale duration $(\lambda_u + \lambda_s + \lambda_r) / (\lambda_r \lambda_u)$
between the end of a fresh period and the next successful fresh download by the user. -/
def meanStaleDuration (lamU lamS lamR : ℝ) : ℝ :=
  (lamU + lamS + lamR) / (lamR * lamU)

/-- Unfolding formula for `meanStaleDuration`. -/
theorem meanStaleDuration_def (lamU lamS lamR : ℝ) :
    meanStaleDuration lamU lamS lamR = (lamU + lamS + lamR) / (lamR * lamU) := by rfl

/-- Expected total update cycle duration $\mathbb{E}[I] = \mathbb{E}[T] + E_{\mathrm{stale}}$. -/
def meanUpdateCycle (lamU lamS lamR : ℝ) : ℝ :=
  meanFreshDuration lamS + meanStaleDuration lamU lamS lamR

/-- Unfolding formula for `meanUpdateCycle`. -/
theorem meanUpdateCycle_def (lamU lamS lamR : ℝ) :
    meanUpdateCycle lamU lamS lamR =
      meanFreshDuration lamS + meanStaleDuration lamU lamS lamR := by rfl

/-- First-step Markov renewal equation for `meanStaleDuration`: waiting $1/\lambda_r$ for the
relay to refresh, followed by $1/(\lambda_u + \lambda_s)$ until either the user downloads the
fresh file or a server arrival at rate $\lambda_s$ restarts the stale phase. -/
theorem meanStaleDuration_fixed_point {lamU lamS lamR : ℝ}
    (hu : 0 < lamU) (hs : 0 < lamS) (hr : 0 < lamR) :
    meanStaleDuration lamU lamS lamR =
      1 / lamR + 1 / (lamU + lamS) +
        (lamS / (lamU + lamS)) * meanStaleDuration lamU lamS lamR := by
  have hus : lamU + lamS ≠ 0 := by linarith
  rw [meanStaleDuration_def]
  field_simp [hu.ne', hr.ne', hus]

/-- Renewal-reward ratio identity $\mathbb{E}[T] / \mathbb{E}[I] = \mathrm{pairFreshness}$. -/
theorem pairFreshness_eq_renewal_ratio {lamU lamS lamR : ℝ}
    (hu : 0 < lamU) (hs : 0 < lamS) (hr : 0 < lamR) :
    meanFreshDuration lamS / meanUpdateCycle lamU lamS lamR =
      pairFreshness lamU lamS lamR := by
  have hus : lamU + lamS ≠ 0 := by linarith
  have hrs : lamR + lamS ≠ 0 := by linarith
  have hcyc : 0 < lamR * lamU + lamS * (lamU + lamS + lamR) := by positivity
  rw [meanUpdateCycle_def, meanFreshDuration_def, meanStaleDuration_def, pairFreshness_def]
  field_simp [hu.ne', hs.ne', hr.ne', hus, hrs, hcyc.ne']
  ring

/-- Exact rational identity underlying strict concavity of `r ↦ r / (r + s)`. -/
private lemma relayFactor_convex_gap {s x y a b : ℝ} (hx : x + s ≠ 0) (hy : y + s ≠ 0)
    (hab : a + b = 1) (hxy : a * x + b * y + s ≠ 0) :
    (a * x + b * y) / (a * x + b * y + s) - (a * (x / (x + s)) + b * (y / (y + s))) =
      s * a * b * (x - y) ^ 2 / ((x + s) * (y + s) * (a * x + b * y + s)) := by
  have hb : b = 1 - a := by linarith
  subst hb
  field_simp
  ring

/-- `relayUpdateFactor lamS` is strictly concave on `[0, ∞)` when `0 < lamS`. -/
theorem strictConcaveOn_relayUpdateFactor {lamS : ℝ} (hs : 0 < lamS) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (relayUpdateFactor lamS) := by
  refine ⟨convex_Ici (0 : ℝ), fun x hx y hy hne ↦ ?_⟩
  intro a b ha hb hab
  have hx' : 0 < x + lamS := by linarith [Set.mem_Ici.mp hx]
  have hy' : 0 < y + lamS := by linarith [Set.mem_Ici.mp hy]
  have hcomb : 0 < a * x + b * y + lamS := by
    have : 0 ≤ a * x := mul_nonneg ha.le (Set.mem_Ici.mp hx)
    have : 0 ≤ b * y := mul_nonneg hb.le (Set.mem_Ici.mp hy)
    linarith
  have hgap := relayFactor_convex_gap hx'.ne' hy'.ne' hab hcomb.ne'
  have hpos : 0 < lamS * a * b * (x - y) ^ 2 /
      ((x + lamS) * (y + lamS) * (a * x + b * y + lamS)) := by
    apply div_pos
    · exact mul_pos (mul_pos (mul_pos hs ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    · exact mul_pos (mul_pos hx' hy') hcomb
  simp only [smul_eq_mul, relayUpdateFactor_def]
  linarith

/-- `pairFreshness lamU lamS` is strictly concave in the relay update rate on `[0, ∞)`
when `0 < lamU` and `0 < lamS`. -/
theorem strictConcaveOn_pairFreshness_relay {lamU lamS : ℝ} (hu : 0 < lamU) (hs : 0 < lamS) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (pairFreshness lamU lamS) := by
  have hmu : 0 < userUpdateFactor lamU lamS := userUpdateFactor_pos hu hs
  refine ⟨convex_Ici (0 : ℝ), fun x hx y hy hne ↦ ?_⟩
  intro a b ha hb hab
  have hsc := (strictConcaveOn_relayUpdateFactor hs).2 hx hy hne ha hb hab
  simp only [smul_eq_mul, pairFreshness_eq_mul] at hsc ⊢
  nlinarith

/-- `relayUpdateFactor lamS` is strictly increasing on `[0, ∞)` when `0 < lamS`. -/
theorem strictMonoOn_relayUpdateFactor {lamS : ℝ} (hs : 0 < lamS) :
    StrictMonoOn (relayUpdateFactor lamS) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx' : 0 < x + lamS := by linarith [Set.mem_Ici.mp hx]
  have hy' : 0 < y + lamS := by linarith [Set.mem_Ici.mp hy]
  rw [relayUpdateFactor_def, relayUpdateFactor_def, div_lt_div_iff₀ hx' hy']
  nlinarith

/-- `pairFreshness lamU lamS` is strictly increasing in the relay update rate on `[0, ∞)`
when `0 < lamU` and `0 < lamS`. -/
theorem strictMonoOn_pairFreshness_relay {lamU lamS : ℝ} (hu : 0 < lamU) (hs : 0 < lamS) :
    StrictMonoOn (pairFreshness lamU lamS) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [pairFreshness_eq_mul, pairFreshness_eq_mul]
  exact mul_lt_mul_of_pos_left (strictMonoOn_relayUpdateFactor hs hx hy hxy)
    (userUpdateFactor_pos hu hs)

/-- `pairFreshness` is monotone nondecreasing in the relay update rate on `[0, ∞)`. -/
theorem mono_pairFreshness_relay {lamU lamS lamR₁ lamR₂ : ℝ}
    (hu : 0 ≤ lamU) (hs : 0 < lamS) (hr₁ : 0 ≤ lamR₁) (hle : lamR₁ ≤ lamR₂) :
    pairFreshness lamU lamS lamR₁ ≤ pairFreshness lamU lamS lamR₂ := by
  rw [pairFreshness_eq_mul, pairFreshness_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (userUpdateFactor_nonneg hu hs)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact ((strictMonoOn_relayUpdateFactor hs) hr₁ (hr₁.trans hle) hlt).le

/-- `pairFreshness` is monotone nondecreasing in the user update rate on `[0, ∞)`. -/
theorem mono_pairFreshness_user {lamU₁ lamU₂ lamS lamR : ℝ}
    (hu₁ : 0 ≤ lamU₁) (hle : lamU₁ ≤ lamU₂) (hs : 0 < lamS) (hr : 0 ≤ lamR) :
    pairFreshness lamU₁ lamS lamR ≤ pairFreshness lamU₂ lamS lamR := by
  rw [pairFreshness_eq_mul, pairFreshness_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (relayUpdateFactor_nonneg hs hr)
  rw [userUpdateFactor_def, userUpdateFactor_def, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `pairFreshness` is monotone nonincreasing in the server update rate on `(0, ∞)`. -/
theorem anti_pairFreshness_server {lamU lamS₁ lamS₂ lamR : ℝ}
    (hu : 0 ≤ lamU) (hs₁ : 0 < lamS₁) (hle : lamS₁ ≤ lamS₂) (hr : 0 ≤ lamR) :
    pairFreshness lamU lamS₂ lamR ≤ pairFreshness lamU lamS₁ lamR := by
  have hs₂ : 0 < lamS₂ := hs₁.trans_le hle
  have h1 : userUpdateFactor lamU lamS₂ ≤ userUpdateFactor lamU lamS₁ := by
    rw [userUpdateFactor_def, userUpdateFactor_def, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : relayUpdateFactor lamS₂ lamR ≤ relayUpdateFactor lamS₁ lamR := by
    rw [relayUpdateFactor_def, relayUpdateFactor_def, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rw [pairFreshness_eq_mul, pairFreshness_eq_mul]
  exact mul_le_mul h1 h2 (relayUpdateFactor_nonneg hs₂ hr) (userUpdateFactor_nonneg hu hs₁)

/-- Required relay update rate to attain a target freshness level `F₀` given user rate `lamU`
and server rate `lamS`. -/
def isoFreshnessRate (F₀ lamU lamS : ℝ) : ℝ :=
  F₀ * lamS * (lamU + lamS) / (lamU - F₀ * (lamU + lamS))

/-- Unfolding formula for `isoFreshnessRate`. -/
theorem isoFreshnessRate_def (F₀ lamU lamS : ℝ) :
    isoFreshnessRate F₀ lamU lamS =
      F₀ * lamS * (lamU + lamS) / (lamU - F₀ * (lamU + lamS)) := by rfl

/-- `isoFreshnessRate` is nonnegative and attains the exact target freshness level `F₀`. -/
theorem pairFreshness_isoFreshnessRate {F₀ lamU lamS : ℝ}
    (hF₀ : 0 ≤ F₀) (hu : 0 < lamU) (hs : 0 < lamS)
    (hlt : F₀ < userUpdateFactor lamU lamS) :
    0 ≤ isoFreshnessRate F₀ lamU lamS ∧
      pairFreshness lamU lamS (isoFreshnessRate F₀ lamU lamS) = F₀ := by
  have hus : 0 < lamU + lamS := by linarith
  have hden : 0 < lamU - F₀ * (lamU + lamS) := by
    rw [userUpdateFactor_def, lt_div_iff₀ hus] at hlt
    linarith
  have hnn : 0 ≤ isoFreshnessRate F₀ lamU lamS :=
    div_nonneg (mul_nonneg (mul_nonneg hF₀ hs.le) hus.le) hden.le
  refine ⟨hnn, ?_⟩
  have hrel :
      isoFreshnessRate F₀ lamU lamS / (isoFreshnessRate F₀ lamU lamS + lamS) =
        F₀ * (lamU + lamS) / lamU := by
    rw [isoFreshnessRate_def]
    field_simp [hden.ne', hu.ne']
    ring
  rw [pairFreshness_def, hrel]
  field_simp [hus.ne', hu.ne']

/-- For fixed target freshness `F₀ > 0` and server rate `lamS > 0`, increasing the user update
rate strictly decreases the required relay update rate. -/
theorem isoFreshnessRate_strictAnti_user {F₀ lamU₁ lamU₂ lamS : ℝ}
    (hF₀ : 0 < F₀) (hu₁ : 0 < lamU₁) (hs : 0 < lamS) (hlt_u : lamU₁ < lamU₂)
    (hlt₁ : F₀ < userUpdateFactor lamU₁ lamS) :
    isoFreshnessRate F₀ lamU₂ lamS < isoFreshnessRate F₀ lamU₁ lamS := by
  have hus₁ : 0 < lamU₁ + lamS := by linarith
  have hden₁ : 0 < lamU₁ - F₀ * (lamU₁ + lamS) := by
    rw [userUpdateFactor_def, lt_div_iff₀ hus₁] at hlt₁
    linarith
  have hF1 : F₀ < 1 := hlt₁.trans (userUpdateFactor_lt_one hu₁.le hs)
  have hden₂ : 0 < lamU₂ - F₀ * (lamU₂ + lamS) := by nlinarith
  rw [isoFreshnessRate_def, isoFreshnessRate_def, div_lt_div_iff₀ hden₂ hden₁]
  have hid :
      F₀ * lamS * (lamU₁ + lamS) * (lamU₂ - F₀ * (lamU₂ + lamS)) -
        F₀ * lamS * (lamU₂ + lamS) * (lamU₁ - F₀ * (lamU₁ + lamS)) =
      F₀ * lamS ^ 2 * (lamU₂ - lamU₁) := by ring
  have hpos : 0 < F₀ * lamS ^ 2 * (lamU₂ - lamU₁) :=
    mul_pos (mul_pos hF₀ (sq_pos_of_pos hs)) (sub_pos.mpr hlt_u)
  linarith

/-- Non-strict version of `isoFreshnessRate_strictAnti_user`. -/
theorem isoFreshnessRate_anti_user {F₀ lamU₁ lamU₂ lamS : ℝ}
    (hF₀ : 0 < F₀) (hu₁ : 0 < lamU₁) (hs : 0 < lamS) (hle : lamU₁ ≤ lamU₂)
    (hlt₁ : F₀ < userUpdateFactor lamU₁ lamS) :
    isoFreshnessRate F₀ lamU₂ lamS ≤ isoFreshnessRate F₀ lamU₁ lamS := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (isoFreshnessRate_strictAnti_user hF₀ hu₁ hs hlt hlt₁).le

/-- For fixed target freshness `F₀ > 0` and user rate `lamU > 0`, increasing the server update
rate strictly increases the required relay update rate. -/
theorem isoFreshnessRate_strictMono_server {F₀ lamU lamS₁ lamS₂ : ℝ}
    (hF₀ : 0 < F₀) (hu : 0 < lamU) (hs₁ : 0 < lamS₁) (hlt_s : lamS₁ < lamS₂)
    (hlt₂ : F₀ < userUpdateFactor lamU lamS₂) :
    isoFreshnessRate F₀ lamU lamS₁ < isoFreshnessRate F₀ lamU lamS₂ := by
  have hus₂ : 0 < lamU + lamS₂ := by linarith
  have hden₂ : 0 < lamU - F₀ * (lamU + lamS₂) := by
    rw [userUpdateFactor_def, lt_div_iff₀ hus₂] at hlt₂
    linarith
  have hden₁ : 0 < lamU - F₀ * (lamU + lamS₁) := by nlinarith
  rw [isoFreshnessRate_def, isoFreshnessRate_def, div_lt_div_iff₀ hden₁ hden₂]
  have hid :
      F₀ * lamS₂ * (lamU + lamS₂) * (lamU - F₀ * (lamU + lamS₁)) -
        F₀ * lamS₁ * (lamU + lamS₁) * (lamU - F₀ * (lamU + lamS₂)) =
      F₀ * (lamS₂ - lamS₁) *
        (lamU * (lamU + lamS₁ + lamS₂) - F₀ * (lamU + lamS₁) * (lamU + lamS₂)) := by ring
  have hpos : 0 < F₀ * (lamS₂ - lamS₁) *
      (lamU * (lamU + lamS₁ + lamS₂) - F₀ * (lamU + lamS₁) * (lamU + lamS₂)) := by
    refine mul_pos (mul_pos hF₀ (sub_pos.mpr hlt_s)) ?_
    nlinarith
  linarith

/-- Non-strict version of `isoFreshnessRate_strictMono_server`. -/
theorem isoFreshnessRate_mono_server {F₀ lamU lamS₁ lamS₂ : ℝ}
    (hF₀ : 0 < F₀) (hu : 0 < lamU) (hs₁ : 0 < lamS₁) (hle : lamS₁ ≤ lamS₂)
    (hlt₂ : F₀ < userUpdateFactor lamU lamS₂) :
    isoFreshnessRate F₀ lamU lamS₁ ≤ isoFreshnessRate F₀ lamU lamS₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (isoFreshnessRate_strictMono_server hF₀ hu hs₁ hlt hlt₂).le

end FreshnessIndex

end Papers.arxiv_2012_14323
