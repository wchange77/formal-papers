module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Umar B. Niazi, Michelle S. Chong, Amr
   Alanwar, Karl H. Johansson, "Secure Set-based State Estimation for Safety-Critical
   Applications under Adversarial Attacks on Sensors", arXiv:2309.05075 (v4),
   https://arxiv.org/abs/2309.05075, DOI: https://doi.org/10.1145/3837859. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConstrainedZonotope
public import PaperLib.Optimization.Control.Controllability.Basic

/-!
# Problem Definition and Secure Set-Based State Estimation (S3E) Operators (`arXiv:2309.05075v4`)

This module formalizes the linear time-invariant (LTI) multi-sensor plant model, adversarial sensor
attack decomposition, standing Assumption 1 (`\label{assum:main}`), and the set-based operators of
Algorithm 1 (`\label{alg:s3e}`) in `arXiv:2309.05075v4` under standard Lean axioms:

- **LTI plant and sensor measurements (`\label{eq:system}`)**:
  - `IsStateTrajectory`: $x(k + 1) = A x(k) + B u(k) + w(k)$ in `EuclideanSpace ℝ (Fin n_x)`.
  - `IsSensorMeasurement`: $y_i(k) = C_i x(k) + v_i(k) + a_i(k)$ in `EuclideanSpace ℝ (Fin (m i))`
    for each sensor $i \in \mathrm{Fin}\,p$.
  - `stackedSensorMatrix`: row-stacked output matrix $C_{\mathsf{J}}$ over a sensor subset
    $\mathsf{J} \subseteq \mathrm{Fin}\,p$.
  - `safeSensors`, `attackedSensors`: uncompromised sensor set
    $\mathsf{S}_k = \{ i \mid a_i(k) = 0 \}$ and compromised sensor set
    $\mathsf{A}_k = \mathrm{Fin}\,p \setminus \mathsf{S}_k$.
- **Standing assumptions (`\label{assum:main}`)**:
  - `IsMaxAttackedSensors`: $|\mathsf{A}_k| \le q < p$ at every time $k \in \mathbb{N}$
    (implying $|\mathsf{S}_k| \ge p - q$).
  - `IsRedundantlyObservable`: $c_{\mathsf{J}} \le p - q$ and $(A, C_{\mathsf{J}})$ is observable
    (`Matrix.IsObservable`) for every sensor subset $\mathsf{J}$ of cardinality $c_{\mathsf{J}}$.
  - `StandingAssumptions`: full standing Assumption 1 (`\label{assum:main}`(i)–(iv)), combining
    maximum attack count, redundant observability, initial bounded state inclusion $x(0) \in
    \mathcal{X}_0$, and bounded process and measurement noise in centered zonotopes $\mathcal{W}$
    and $\mathcal{V}_i$.
- **S3E set-based filtering operators (`\label{sec:algo}`, `\label{alg:s3e}`)**:
  - `timeUpdateSet` (`\label{eq:time_update}`):
    $\hat{\mathcal{X}}_{k \mid k-1} = A \hat{\mathcal{X}}_{k-1} + \{B u(k-1)\} + \mathcal{W}$,
    together with centered/constrained zonotope realizations `timeUpdateCenteredZonotope` and
    `timeUpdateConstrainedZonotope`.
  - `outputMeasZonotope`, `outputMeasSet` (`\label{eq:output_sets}`):
    $\mathcal{Y}_k^i = \{y_i(k)\} - \mathcal{V}_i = \langle y_i(k) - c_{v_i}, G_{v_i} \rangle$.
  - `measUpdateSet` (`\label{eq:meas_update_i}`) and `measUpdateConstrainedZonotope`:
    $\hat{\mathcal{Z}}_k^i = \hat{\mathcal{X}}_{k \mid k-1} \cap_{C_i} \mathcal{Y}_k^i$, realized
    explicitly as a constrained zonotope via `Convex.ConstrainedZonotope.genInter`.
  - `sensorCombinations`, `agreementSet` (`\label{eq:agreement_protocol}`):
    the $\binom{p}{c_{\mathsf{J}}}$ sensor subsets $\mathsf{J}$ of cardinality $c_{\mathsf{J}}$ and
    their agreement intersections $\mathcal{I}_k^{\mathsf{J}} = \bigcap_{j \in \mathsf{J}}
    \hat{\mathcal{Z}}_k^j$.
  - `estimatedSetFromPred` (`\label{eq:estimated_set}`) and recursive `s3eEstimatedSet` /
    `s3eTimeUpdateSet` (`\label{alg:s3e}`): full S3E recursion initialized at
    $\hat{\mathcal{X}}_0 = \mathcal{X}_0$.

## Main declarations

- `Papers.arxiv_2309_05075.IsStateTrajectory`
- `Papers.arxiv_2309_05075.IsSensorMeasurement`
- `Papers.arxiv_2309_05075.stackedSensorMatrix`
- `Papers.arxiv_2309_05075.safeSensors`, `Papers.arxiv_2309_05075.attackedSensors`
- `Papers.arxiv_2309_05075.IsMaxAttackedSensors`,
  `Papers.arxiv_2309_05075.IsRedundantlyObservable`
- `Papers.arxiv_2309_05075.StandingAssumptions`
- `Papers.arxiv_2309_05075.timeUpdateSet`, `Papers.arxiv_2309_05075.outputMeasZonotope`,
  `Papers.arxiv_2309_05075.outputMeasSet`, `Papers.arxiv_2309_05075.measUpdateSet`,
  `Papers.arxiv_2309_05075.measUpdateConstrainedZonotope`
- `Papers.arxiv_2309_05075.sensorCombinations`, `Papers.arxiv_2309_05075.agreementSet`,
  `Papers.arxiv_2309_05075.estimatedSetFromPred`, `Papers.arxiv_2309_05075.s3eEstimatedSet`,
  `Papers.arxiv_2309_05075.s3eTimeUpdateSet`

## Source correspondence

- `main_v3.tex` `\label{sec:preliminaries}`: realized on
  canonical `Convex.CenteredZonotope`, `Convex.ConstrainedZonotope`, `Convex.genInter`,
  `Convex.hypercubeSet`, and `Convex.setRadius`.
- `\label{eq:system}`: `IsStateTrajectory`, `IsSensorMeasurement`, `safeSensors`,
  `attackedSensors`.
- `\label{assum:main}`: `IsMaxAttackedSensors`, `IsRedundantlyObservable`,
  `StandingAssumptions`, `card_safeSensors_ge`.
- `\label{eq:time_update}`: `timeUpdateSet`, `timeUpdateCenteredZonotope`,
  `timeUpdateConstrainedZonotope`.
- `\label{eq:output_sets}`: `outputMeasZonotope`, `outputMeasSet`,
  `outputMeasSet_eq_singleton_sub`.
- `\label{eq:meas_update_i}`: `measUpdateSet`, `measUpdateConstrainedZonotope`,
  `toSet_measUpdateConstrainedZonotope`.
- `\label{eq:agreement_protocol}`: `sensorCombinations`, `card_sensorCombinations`,
  `agreementSet`.
- `\label{eq:estimated_set}` & `\label{alg:s3e}`: `estimatedSetFromPred`,
  `s3eEstimatedSet`, `s3eTimeUpdateSet`.
-/

public section

open Convex Finset Function Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2309_05075

/-! ### LTI Multi-Sensor System and Adversarial Sensor Attacks (`\label{eq:system}`) -/

/-- State evolution equation (\ref{eq:system_state}):
$x(k + 1) = A x(k) + B u(k) + w(k)$ for all $k \in \mathbb{N}$. -/
def IsStateTrajectory {n_x n_u : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (w : ℕ → EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∀ k : ℕ,
    x (k + 1) = WithLp.toLp 2 (A *ᵥ (x k).ofLp) + WithLp.toLp 2 (B *ᵥ (u k).ofLp) + w k

theorem isStateTrajectory_def {n_x n_u : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (w : ℕ → EuclideanSpace ℝ (Fin n_x)) :
    IsStateTrajectory A B x u w =
      ∀ k : ℕ,
        x (k + 1) = WithLp.toLp 2 (A *ᵥ (x k).ofLp) + WithLp.toLp 2 (B *ᵥ (u k).ofLp) + w k := by
  rfl

@[simp, grind =]
theorem isStateTrajectory_iff {n_x n_u : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)} {u : ℕ → EuclideanSpace ℝ (Fin n_u)}
    {w : ℕ → EuclideanSpace ℝ (Fin n_x)} :
    IsStateTrajectory A B x u w ↔
      ∀ k : ℕ,
        x (k + 1) = WithLp.toLp 2 (A *ᵥ (x k).ofLp) + WithLp.toLp 2 (B *ᵥ (u k).ofLp) + w k :=
  Iff.rfl

/-- Sensor output equation (\ref{eq:system_output}):
$y_i(k) = C_i x(k) + v_i(k) + a_i(k)$ for every sensor $i \in \mathrm{Fin}\,p$ and time
$k \in \mathbb{N}$. -/
def IsSensorMeasurement {n_x p : ℕ} {m : Fin p → ℕ}
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n_x))
    (v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) : Prop :=
  ∀ (i : Fin p) (k : ℕ),
    y i k = WithLp.toLp 2 (C i *ᵥ (x k).ofLp) + v i k + a i k

theorem isSensorMeasurement_def {n_x p : ℕ} {m : Fin p → ℕ}
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n_x))
    (v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) :
    IsSensorMeasurement C x v a y =
      ∀ (i : Fin p) (k : ℕ),
        y i k = WithLp.toLp 2 (C i *ᵥ (x k).ofLp) + v i k + a i k := by
  rfl

@[simp, grind =]
theorem isSensorMeasurement_iff {n_x p : ℕ} {m : Fin p → ℕ}
    {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} :
    IsSensorMeasurement C x v a y ↔
      ∀ (i : Fin p) (k : ℕ),
        y i k = WithLp.toLp 2 (C i *ᵥ (x k).ofLp) + v i k + a i k :=
  Iff.rfl

/-- Row-stacked sensor observation matrix $C_{\mathsf{J}}$ associated with a sensor subset
$\mathsf{J} \subseteq \mathrm{Fin}\,p$, indexed by `Σ i : {i : Fin p // i ∈ J}, Fin (m i.1)`. -/
def stackedSensorMatrix {n_x p : ℕ} {m : Fin p → ℕ}
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ) (J : Finset (Fin p)) :
    Matrix (Σ i : {i : Fin p // i ∈ J}, Fin (m i.1)) (Fin n_x) ℝ :=
  Matrix.of fun idx col ↦ C idx.1.1 idx.2 col

@[simp]
theorem stackedSensorMatrix_apply {n_x p : ℕ} {m : Fin p → ℕ}
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ) (J : Finset (Fin p))
    (idx : Σ i : {i : Fin p // i ∈ J}, Fin (m i.1)) (col : Fin n_x) :
    stackedSensorMatrix C J idx col = C idx.1.1 idx.2 col := by
  rfl

/-- Uncompromised (safe) sensors $\mathsf{S}_k = \{ i \in \mathrm{Fin}\,p \mid a_i(k) = 0 \}$ at
time $k \in \mathbb{N}$. -/
noncomputable def safeSensors {p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter fun i : Fin p ↦ a i k = 0

/-- Compromised (attacked) sensors $\mathsf{A}_k = \mathrm{Fin}\,p \setminus \mathsf{S}_k =
\{ i \in \mathrm{Fin}\,p \mid a_i(k) \ne 0 \}$ at time $k \in \mathbb{N}$. -/
noncomputable def attackedSensors {p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ) : Finset (Fin p) :=
  Finset.univ \ safeSensors a k

@[simp, grind =]
theorem mem_safeSensors_iff {p : ℕ} {m : Fin p → ℕ}
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {k : ℕ} {i : Fin p} :
    i ∈ safeSensors a k ↔ a i k = 0 := by
  classical
  change i ∈ Finset.univ.filter (fun j : Fin p ↦ a j k = 0) ↔ a i k = 0
  simp

@[simp, grind =]
theorem mem_attackedSensors_iff {p : ℕ} {m : Fin p → ℕ}
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {k : ℕ} {i : Fin p} :
    i ∈ attackedSensors a k ↔ a i k ≠ 0 := by
  simp [attackedSensors]

/-- `attackedSensors a k` is the complement of `safeSensors a k` in `Finset.univ`. -/
theorem attackedSensors_eq_sdiff {p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ) :
    attackedSensors a k = Finset.univ \ safeSensors a k := by rfl

/-- `safeSensors a k` is the complement of `attackedSensors a k` in `Finset.univ`. -/
theorem safeSensors_eq_sdiff {p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ) :
    safeSensors a k = Finset.univ \ attackedSensors a k := by
  ext i
  simp

/-- Disjoint partition `safeSensors a k ∪ attackedSensors a k = Finset.univ`. -/
theorem card_safeSensors_add_card_attackedSensors {p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (k : ℕ) :
    (safeSensors a k).card + (attackedSensors a k).card = p := by
  have hle : (safeSensors a k).card ≤ p := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (safeSensors a k)
  rw [attackedSensors_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]
  exact Nat.add_sub_of_le hle

/-! ### Standing Assumption 1 (`\label{assum:main}`) -/

/-- Assumption 1(i) (`\label{assum:main_numAttacks}`): at most $q < p$ sensors are attacked at
every time $k \in \mathbb{N}$. -/
def IsMaxAttackedSensors {p : ℕ} {m : Fin p → ℕ}
    (a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) (q : ℕ) : Prop :=
  q < p ∧ ∀ k : ℕ, (attackedSensors a k).card ≤ q

@[simp, grind =]
theorem isMaxAttackedSensors_iff {p : ℕ} {m : Fin p → ℕ}
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {q : ℕ} :
    IsMaxAttackedSensors a q ↔ q < p ∧ ∀ k : ℕ, (attackedSensors a k).card ≤ q := Iff.rfl

/-- Under Assumption 1(i), at least $p - q$ sensors are uncompromised at every time $k$:
$|\mathsf{S}_k| \ge p - q$ (L265–267). -/
theorem card_safeSensors_ge {p : ℕ} {m : Fin p → ℕ}
    {a : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))} {q : ℕ}
    (ha : IsMaxAttackedSensors a q) (k : ℕ) :
    p - q ≤ (safeSensors a k).card := by
  have hsum := card_safeSensors_add_card_attackedSensors a k
  have hle := ha.2 k
  omega

/-- Assumption 1(ii) (`\label{assum:main_observability}`): $c_{\mathsf{J}} \le p - q$ and for every
sensor subset $\mathsf{J} \subseteq \mathrm{Fin}\,p$ of cardinality $c_{\mathsf{J}}$, the pair
$(A, C_{\mathsf{J}})$ is observable (`Matrix.IsObservable`). -/
def IsRedundantlyObservable {n_x p : ℕ} {m : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ) (q c_J : ℕ) : Prop :=
  c_J ≤ p - q ∧
    ∀ J : Finset (Fin p), J.card = c_J → Matrix.IsObservable A (stackedSensorMatrix C J)

@[simp, grind =]
theorem isRedundantlyObservable_iff {n_x p : ℕ} {m : Fin p → ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ}
    {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ} {q c_J : ℕ} :
    IsRedundantlyObservable A C q c_J ↔
      c_J ≤ p - q ∧
        ∀ J : Finset (Fin p), J.card = c_J → Matrix.IsObservable A (stackedSensorMatrix C J) :=
  Iff.rfl

/-- Full standing Assumption 1 (`\label{assum:main}`(i)–(iv)) on the LTI multi-sensor plant
(\ref{eq:system}):
(i) up to $q < p$ sensors are attacked at any time $k$;
(ii) $(A, C_{\mathsf{J}})$ is observable for every subset $\mathsf{J}$ with $|\mathsf{J}| =
c_{\mathsf{J}} \le p - q$;
(iii) $x(0) \in \mathcal{X}_0$ for a bounded initial set $\mathcal{X}_0 \subseteq \mathbb{R}^{n_x}$;
(iv) process noise $w(k) \in \mathcal{W}$ and measurement noise $v_i(k) \in \mathcal{V}_i$ lie in
the known centered zonotopes $\mathcal{W}$ and $\mathcal{V}_1, \dots, \mathcal{V}_p$. -/
structure StandingAssumptions {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (q c_J : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (w : ℕ → EuclideanSpace ℝ (Fin n_x))
    (v a y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) : Prop where
  /-- State trajectory satisfies (\ref{eq:system_state}). -/
  state_traj : IsStateTrajectory A B x u w
  /-- Sensor outputs satisfy (\ref{eq:system_output}). -/
  sensor_meas : IsSensorMeasurement C x v a y
  /-- Assumption 1(i): at most $q < p$ sensors are attacked at each time $k$. -/
  max_attacks : IsMaxAttackedSensors a q
  /-- Assumption 1(ii): redundant observability with parameter $c_{\mathsf{J}} \le p - q$. -/
  redundant_obs : IsRedundantlyObservable A C q c_J
  /-- Assumption 1(iii): $\mathcal{X}_0$ is bounded. -/
  compact_init : Bornology.IsBounded X₀
  /-- Assumption 1(iii): initial state inclusion $x(0) \in \mathcal{X}_0$. -/
  init_mem : x 0 ∈ X₀
  /-- Assumption 1(iv): process noise bound $w(k) \in \mathcal{W}$ for all $k \in \mathbb{N}$. -/
  proc_noise_mem : ∀ k : ℕ, w k ∈ W.toSet
  /-- Assumption 1(iv): measurement noise bound $v_i(k) \in \mathcal{V}_i$ for all $i, k$. -/
  meas_noise_mem : ∀ (i : Fin p) (k : ℕ), v i k ∈ (V i).toSet

/-! ### S3E Algorithm Operators (`\label{sec:algo}`, `\label{alg:s3e}`) -/

/-- Time update (\ref{eq:time_update}):
$\hat{\mathcal{X}}_{k \mid k-1} = A \hat{\mathcal{X}}_{k-1} \oplus B u(k-1) \oplus \mathcal{W}$. -/
def timeUpdateSet {n_x n_u : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (X_prev : Set (EuclideanSpace ℝ (Fin n_x)))
    (u_prev : EuclideanSpace ℝ (Fin n_u))
    (W_set : Set (EuclideanSpace ℝ (Fin n_x))) : Set (EuclideanSpace ℝ (Fin n_x)) :=
  ((fun z : EuclideanSpace ℝ (Fin n_x) ↦ WithLp.toLp 2 (A *ᵥ z.ofLp)) '' X_prev) +
    ({WithLp.toLp 2 (B *ᵥ u_prev.ofLp)} : Set (EuclideanSpace ℝ (Fin n_x))) + W_set

theorem timeUpdateSet_def {n_x n_u : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (X_prev : Set (EuclideanSpace ℝ (Fin n_x)))
    (u_prev : EuclideanSpace ℝ (Fin n_u))
    (W_set : Set (EuclideanSpace ℝ (Fin n_x))) :
    timeUpdateSet A B X_prev u_prev W_set =
      ((fun z : EuclideanSpace ℝ (Fin n_x) ↦ WithLp.toLp 2 (A *ᵥ z.ofLp)) '' X_prev) +
        ({WithLp.toLp 2 (B *ᵥ u_prev.ofLp)} : Set (EuclideanSpace ℝ (Fin n_x))) + W_set := by
  rfl

/-- One-step state propagation into `timeUpdateSet`: if $x_{\mathrm{prev}} \in
\hat{\mathcal{X}}_{\mathrm{prev}}$ and $w_{\mathrm{prev}} \in \mathcal{W}$, then
$A x_{\mathrm{prev}} + B u_{\mathrm{prev}} + w_{\mathrm{prev}} \in
\mathrm{timeUpdateSet}\,A\,B\,\hat{\mathcal{X}}_{\mathrm{prev}}\,u_{\mathrm{prev}}\,\mathcal{W}$. -/
theorem next_state_mem_timeUpdateSet {n_x n_u : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    {X_prev : Set (EuclideanSpace ℝ (Fin n_x))}
    (u_prev : EuclideanSpace ℝ (Fin n_u))
    {W_set : Set (EuclideanSpace ℝ (Fin n_x))}
    {x_prev w_prev : EuclideanSpace ℝ (Fin n_x)}
    (hx : x_prev ∈ X_prev) (hw : w_prev ∈ W_set) :
    WithLp.toLp 2 (A *ᵥ x_prev.ofLp) + WithLp.toLp 2 (B *ᵥ u_prev.ofLp) + w_prev ∈
      timeUpdateSet A B X_prev u_prev W_set := by
  rw [timeUpdateSet_def]
  exact Set.add_mem_add
    (Set.add_mem_add ⟨x_prev, hx, rfl⟩ (Set.mem_singleton _)) hw

/-- Centered-zonotope realization of the time update when the previous set is a centered zonotope
`Z_prev`. -/
def timeUpdateCenteredZonotope {n_x n_u : ℕ} {ξ_x ξ_w : Type*}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Z_prev : CenteredZonotope (Fin n_x) ξ_x)
    (u_prev : EuclideanSpace ℝ (Fin n_u))
    (W : CenteredZonotope (Fin n_x) ξ_w) :
    CenteredZonotope (Fin n_x) (ξ_x ⊕ ξ_w) :=
  ((Z_prev.map A).translate (WithLp.toLp 2 (B *ᵥ u_prev.ofLp))).minkowskiSum W

/-- Exact point-set agreement between `timeUpdateCenteredZonotope` and `timeUpdateSet`. -/
@[simp]
theorem toSet_timeUpdateCenteredZonotope {n_x n_u : ℕ} {ξ_x ξ_w : Type*}
    [Fintype ξ_x] [Fintype ξ_w]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Z_prev : CenteredZonotope (Fin n_x) ξ_x)
    (u_prev : EuclideanSpace ℝ (Fin n_u))
    (W : CenteredZonotope (Fin n_x) ξ_w) :
    (timeUpdateCenteredZonotope A B Z_prev u_prev W).toSet =
      timeUpdateSet A B Z_prev.toSet u_prev W.toSet := by
  rw [timeUpdateCenteredZonotope, CenteredZonotope.toSet_minkowskiSum,
    CenteredZonotope.toSet_translate, CenteredZonotope.toSet_map, timeUpdateSet_def]

/-- Constrained-zonotope realization of the time update when a candidate component in
$\hat{\mathcal{X}}_{k-1}$ is a constrained zonotope `Z_prev`. -/
def timeUpdateConstrainedZonotope {n_x n_u : ℕ} {ξ_x ξ_w μ_x : Type*}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Z_prev : ConstrainedZonotope (Fin n_x) ξ_x μ_x)
    (u_prev : EuclideanSpace ℝ (Fin n_u))
    (W : CenteredZonotope (Fin n_x) ξ_w) :
    ConstrainedZonotope (Fin n_x) (ξ_x ⊕ ξ_w) (μ_x ⊕ Empty) :=
  (Z_prev.map A).minkowskiSum
    ((W.translate (WithLp.toLp 2 (B *ᵥ u_prev.ofLp))).toConstrainedZonotope)

/-- Exact point-set agreement between `timeUpdateConstrainedZonotope` and `timeUpdateSet`. -/
@[simp]
theorem toSet_timeUpdateConstrainedZonotope {n_x n_u : ℕ} {ξ_x ξ_w μ_x : Type*}
    [Fintype ξ_x] [Fintype ξ_w]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Z_prev : ConstrainedZonotope (Fin n_x) ξ_x μ_x)
    (u_prev : EuclideanSpace ℝ (Fin n_u))
    (W : CenteredZonotope (Fin n_x) ξ_w) :
    (timeUpdateConstrainedZonotope A B Z_prev u_prev W).toSet =
      timeUpdateSet A B Z_prev.toSet u_prev W.toSet := by
  rw [timeUpdateConstrainedZonotope, ConstrainedZonotope.toSet_minkowskiSum,
    CenteredZonotope.toSet_toConstrainedZonotope, CenteredZonotope.toSet_translate,
    ConstrainedZonotope.toSet_map, timeUpdateSet_def]
  abel_nf

/-- Sensor $i$'s output measurement zonotope (\ref{eq:output_sets}):
$\mathcal{Y}_k^i = \langle y_i(k) - c_{v_i}, G_{v_i} \rangle$. -/
def outputMeasZonotope {m_i : ℕ} {ξ_v : Type*}
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    CenteredZonotope (Fin m_i) ξ_v :=
  ⟨y_ik - V_i.center, V_i.gen⟩

@[simp]
theorem center_outputMeasZonotope {m_i : ℕ} {ξ_v : Type*}
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    (outputMeasZonotope y_ik V_i).center = y_ik - V_i.center := by rfl

@[simp]
theorem gen_outputMeasZonotope {m_i : ℕ} {ξ_v : Type*}
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    (outputMeasZonotope y_ik V_i).gen = V_i.gen := by rfl

/-- Sensor $i$'s output measurement set $\mathcal{Y}_k^i = y_i(k) - \mathcal{V}_i$
(\ref{eq:output_sets}). -/
def outputMeasSet {m_i : ℕ} {ξ_v : Type*} [Fintype ξ_v]
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    Set (EuclideanSpace ℝ (Fin m_i)) :=
  (outputMeasZonotope y_ik V_i).toSet

theorem outputMeasSet_def {m_i : ℕ} {ξ_v : Type*} [Fintype ξ_v]
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    outputMeasSet y_ik V_i = (outputMeasZonotope y_ik V_i).toSet := by rfl

/-- Identity (\ref{eq:output_sets}):
`{y_i(k)} - V_i.toSet = (outputMeasZonotope y_ik V_i).toSet`. -/
theorem outputMeasSet_eq_singleton_sub {m_i : ℕ} {ξ_v : Type*} [Fintype ξ_v]
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    outputMeasSet y_ik V_i = ({y_ik} : Set (EuclideanSpace ℝ (Fin m_i))) - V_i.toSet :=
  (CenteredZonotope.singleton_sub_toSet y_ik V_i).symm

/-- `outputMeasZonotope y_ik V_i` and `V_i` share the same $\ell_\infty$ radius:
$\mathrm{rad}(\mathcal{Y}_k^i) = \mathrm{rad}(\mathcal{V}_i)$. -/
@[simp]
theorem radius_outputMeasZonotope {m_i : ℕ} {ξ_v : Type*} [Fintype ξ_v]
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    (outputMeasZonotope y_ik V_i).radius = V_i.radius :=
  CenteredZonotope.radius_eq_of_gen_eq _ _ rfl

/-- Sensor $i$'s measurement update set (\ref{eq:meas_update_i}):
$\hat{\mathcal{Z}}_k^i = \hat{\mathcal{X}}_{k \mid k-1} \cap_{C_i} \mathcal{Y}_k^i =
\{ x \in \hat{\mathcal{X}}_{k \mid k-1} \mid C_i x \in \mathcal{Y}_k^i \}$. -/
def measUpdateSet {n_x m_i : ℕ} {ξ_v : Type*} [Fintype ξ_v]
    (X_pred : Set (EuclideanSpace ℝ (Fin n_x)))
    (C_i : Matrix (Fin m_i) (Fin n_x) ℝ)
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    Set (EuclideanSpace ℝ (Fin n_x)) :=
  Convex.genInter X_pred C_i (outputMeasSet y_ik V_i)

theorem measUpdateSet_def {n_x m_i : ℕ} {ξ_v : Type*} [Fintype ξ_v]
    (X_pred : Set (EuclideanSpace ℝ (Fin n_x)))
    (C_i : Matrix (Fin m_i) (Fin n_x) ℝ)
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    measUpdateSet X_pred C_i y_ik V_i =
      Convex.genInter X_pred C_i (outputMeasSet y_ik V_i) := by rfl

@[simp, grind =]
theorem mem_measUpdateSet_iff {n_x m_i : ℕ} {ξ_v : Type*} [Fintype ξ_v]
    {X_pred : Set (EuclideanSpace ℝ (Fin n_x))}
    {C_i : Matrix (Fin m_i) (Fin n_x) ℝ}
    {y_ik : EuclideanSpace ℝ (Fin m_i)}
    {V_i : CenteredZonotope (Fin m_i) ξ_v}
    {x : EuclideanSpace ℝ (Fin n_x)} :
    x ∈ measUpdateSet X_pred C_i y_ik V_i ↔
      x ∈ X_pred ∧ WithLp.toLp 2 (C_i *ᵥ x.ofLp) ∈ outputMeasSet y_ik V_i := by
  rw [measUpdateSet_def, Convex.mem_genInter_iff]

/-- Constrained-zonotope computation (\ref{eq:gen_int_comp}) of the measurement update
(\ref{eq:meas_update_i}) on a constrained-zonotope component `Z_pred` of
$\hat{\mathcal{X}}_{k \mid k-1}$. -/
def measUpdateConstrainedZonotope {n_x m_i : ℕ} {ξ_x μ_x ξ_v : Type*}
    (Z_pred : ConstrainedZonotope (Fin n_x) ξ_x μ_x)
    (C_i : Matrix (Fin m_i) (Fin n_x) ℝ)
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    ConstrainedZonotope (Fin n_x) (ξ_x ⊕ ξ_v) ((μ_x ⊕ Empty) ⊕ Fin m_i) :=
  Z_pred.genInter C_i (outputMeasZonotope y_ik V_i).toConstrainedZonotope

/-- Exactness of `measUpdateConstrainedZonotope` via (\ref{eq:gen_int_comp}). -/
@[simp]
theorem toSet_measUpdateConstrainedZonotope {n_x m_i : ℕ} {ξ_x μ_x ξ_v : Type*}
    [Fintype ξ_x] [Fintype ξ_v]
    (Z_pred : ConstrainedZonotope (Fin n_x) ξ_x μ_x)
    (C_i : Matrix (Fin m_i) (Fin n_x) ℝ)
    (y_ik : EuclideanSpace ℝ (Fin m_i))
    (V_i : CenteredZonotope (Fin m_i) ξ_v) :
    (measUpdateConstrainedZonotope Z_pred C_i y_ik V_i).toSet =
      measUpdateSet Z_pred.toSet C_i y_ik V_i := by
  simp [measUpdateConstrainedZonotope, measUpdateSet_def, outputMeasSet_def]

/-- Family of all $c_{\mathsf{J}}$-element sensor subsets $\mathsf{J} \subseteq \mathrm{Fin}\,p$
used in the set-based agreement protocol (\ref{eq:agreement_protocol}). -/
def sensorCombinations (p c_J : ℕ) : Finset (Finset (Fin p)) :=
  (Finset.univ : Finset (Fin p)).powersetCard c_J

@[simp, grind =]
theorem mem_sensorCombinations_iff {p c_J : ℕ} {J : Finset (Fin p)} :
    J ∈ sensorCombinations p c_J ↔ J.card = c_J := by
  simp [sensorCombinations]

/-- Number of agreement combinations $n_{\mathsf{J}} = \binom{p}{c_{\mathsf{J}}}$ (L327). -/
@[simp]
theorem card_sensorCombinations (p c_J : ℕ) :
    (sensorCombinations p c_J).card = Nat.choose p c_J := by
  simp [sensorCombinations]

/-- Agreement set (\ref{eq:agreement_protocol}) associated with a sensor subset
$\mathsf{J} \subseteq \mathrm{Fin}\,p$:
$\mathcal{I}_k^{\mathsf{J}} = \bigcap_{j \in \mathsf{J}} \hat{\mathcal{Z}}_k^j$ (inside
$\mathbb{R}^{n_x}$). -/
def agreementSet {n_x p : ℕ}
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) (J : Finset (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n_x)) :=
  ⋂ j ∈ J, Z_k j

theorem agreementSet_def {n_x p : ℕ}
    (Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))) (J : Finset (Fin p)) :
    agreementSet Z_k J = ⋂ j ∈ J, Z_k j := by rfl

@[simp, grind =]
theorem mem_agreementSet_iff {n_x p : ℕ}
    {Z_k : Fin p → Set (EuclideanSpace ℝ (Fin n_x))} {J : Finset (Fin p)}
    {x : EuclideanSpace ℝ (Fin n_x)} :
    x ∈ agreementSet Z_k J ↔ ∀ j ∈ J, x ∈ Z_k j := by
  simp [agreementSet_def]

/-- Estimated set (\ref{eq:estimated_set}) formed from a time-update set `X_pred`:
$\hat{\mathcal{X}}_k = \bigcup_{\mathsf{J} \in \binom{\mathrm{Fin}\,p}{c_{\mathsf{J}}}}
\bigcap_{j \in \mathsf{J}} \hat{\mathcal{Z}}_k^j$. -/
def estimatedSetFromPred {n_x p : ℕ} {m ξ_v : Fin p → ℕ}
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (c_J : ℕ)
    (X_pred : Set (EuclideanSpace ℝ (Fin n_x)))
    (y_k : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) :
    Set (EuclideanSpace ℝ (Fin n_x)) :=
  ⋃ J ∈ sensorCombinations p c_J,
    agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y_k i) (V i)) J

theorem estimatedSetFromPred_def {n_x p : ℕ} {m ξ_v : Fin p → ℕ}
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (c_J : ℕ)
    (X_pred : Set (EuclideanSpace ℝ (Fin n_x)))
    (y_k : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))) :
    estimatedSetFromPred C V c_J X_pred y_k =
      ⋃ J ∈ sensorCombinations p c_J,
        agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y_k i) (V i)) J := by
  rfl

@[simp, grind =]
theorem mem_estimatedSetFromPred_iff {n_x p : ℕ} {m ξ_v : Fin p → ℕ}
    {C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ}
    {V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i))}
    {c_J : ℕ} {X_pred : Set (EuclideanSpace ℝ (Fin n_x))}
    {y_k : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))}
    {x : EuclideanSpace ℝ (Fin n_x)} :
    x ∈ estimatedSetFromPred C V c_J X_pred y_k ↔
      ∃ J ∈ sensorCombinations p c_J,
        x ∈ agreementSet (fun i ↦ measUpdateSet X_pred (C i) (y_k i) (V i)) J := by
  simp [estimatedSetFromPred_def]

/-- Recursive S3E estimated set sequence $\hat{\mathcal{X}}_k$ (`\label{alg:s3e}`,
`\label{eq:estimated_set}`), initialized at $\hat{\mathcal{X}}_0 = \mathcal{X}_0$ and updated for
$k + 1 \ge 1$ via time update (\ref{eq:time_update}), measurement update (\ref{eq:meas_update_i}),
agreement protocol (\ref{eq:agreement_protocol}), and union (\ref{eq:estimated_set}). -/
def s3eEstimatedSet {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) :
    ℕ → Set (EuclideanSpace ℝ (Fin n_x))
  | 0 => X₀
  | k + 1 =>
      let X_pred := timeUpdateSet A B (s3eEstimatedSet A B C W V X₀ c_J u y k) (u k) W.toSet
      estimatedSetFromPred C V c_J X_pred (fun i ↦ y i (k + 1))

@[simp]
theorem s3eEstimatedSet_zero {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i))) :
    s3eEstimatedSet A B C W V X₀ c_J u y 0 = X₀ := by rfl

/-- Time-update set $\hat{\mathcal{X}}_{k+1 \mid k}$ at step $k + 1$ in Algorithm 1
(`\label{alg:s3e}`). -/
def s3eTimeUpdateSet {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i)))
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin n_x)) :=
  timeUpdateSet A B (s3eEstimatedSet A B C W V X₀ c_J u y k) (u k) W.toSet

theorem s3eTimeUpdateSet_def {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i)))
    (k : ℕ) :
    s3eTimeUpdateSet A B C W V X₀ c_J u y k =
      timeUpdateSet A B (s3eEstimatedSet A B C W V X₀ c_J u y k) (u k) W.toSet := by rfl

@[simp]
theorem s3eEstimatedSet_succ {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i)))
    (k : ℕ) :
    s3eEstimatedSet A B C W V X₀ c_J u y (k + 1) =
      estimatedSetFromPred C V c_J (s3eTimeUpdateSet A B C W V X₀ c_J u y k)
        (fun i ↦ y i (k + 1)) := by rfl

/-- Sensor $i$'s measurement update set $\hat{\mathcal{Z}}_{k+1}^i$ at step $k + 1$ in
Algorithm 1 (`\label{alg:s3e}`). -/
def s3eMeasUpdateSet {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i)))
    (k : ℕ) (i : Fin p) : Set (EuclideanSpace ℝ (Fin n_x)) :=
  measUpdateSet (s3eTimeUpdateSet A B C W V X₀ c_J u y k) (C i) (y i (k + 1)) (V i)

theorem s3eMeasUpdateSet_def {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i)))
    (k : ℕ) (i : Fin p) :
    s3eMeasUpdateSet A B C W V X₀ c_J u y k i =
      measUpdateSet (s3eTimeUpdateSet A B C W V X₀ c_J u y k) (C i) (y i (k + 1)) (V i) := by rfl

/-- Agreement set $\mathcal{I}_{k+1}^{\mathsf{J}}$ at step $k + 1$ in Algorithm 1
(`\label{alg:s3e}`). -/
def s3eAgreementSet {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i)))
    (k : ℕ) (J : Finset (Fin p)) : Set (EuclideanSpace ℝ (Fin n_x)) :=
  agreementSet (s3eMeasUpdateSet A B C W V X₀ c_J u y k) J

theorem s3eAgreementSet_def {n_x n_u p ξ_w : ℕ} {m ξ_v : Fin p → ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : ∀ i : Fin p, Matrix (Fin (m i)) (Fin n_x) ℝ)
    (W : CenteredZonotope (Fin n_x) (Fin ξ_w))
    (V : ∀ i : Fin p, CenteredZonotope (Fin (m i)) (Fin (ξ_v i)))
    (X₀ : Set (EuclideanSpace ℝ (Fin n_x)))
    (c_J : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (y : ∀ i : Fin p, ℕ → EuclideanSpace ℝ (Fin (m i)))
    (k : ℕ) (J : Finset (Fin p)) :
    s3eAgreementSet A B C W V X₀ c_J u y k J =
      agreementSet (s3eMeasUpdateSet A B C W V X₀ c_J u y k) J := by rfl

end Papers.arxiv_2309_05075
