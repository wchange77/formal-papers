module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Didier, Toon van Waterschoot, Simon
   Doclo, Jörg Bitzer, Pourya Behmandpoor, Henri Gode, Marc Moonen, "Distributed Multichannel
   Wiener Filtering for Wireless Acoustic Sensor Networks", arXiv:2603.09735 (v2),
   https://arxiv.org/abs/2603.09735v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! # Distributed Multichannel Wiener Filtering: Definitions and Signal Model

Core combinatorial, algebraic, and statistical structures for the distributed multichannel
Wiener filter (dMWF) in fully connected wireless acoustic sensor networks (WASNs), following
Didier et al., *Distributed Multichannel Wiener Filtering for Wireless Acoustic Sensor
Networks* (`arXiv:2603.09735v2`).

## Main declarations

* `Papers.arxiv_2603_09735.WASNConfig`: sensor counts, speech/noise source counts, desired
  channel count, and per-node source observability sets.
* `Papers.arxiv_2603_09735.sharedObs`, `Papers.arxiv_2603_09735.numShared`: the set
  $\mathring{\mathcal{O}}_k$ of sources observed by node $k$ and at least one other node, and
  its cardinality $\bar{Q}_k$.
* `Papers.arxiv_2603_09735.IsPODS`, `Papers.arxiv_2603_09735.IsFODS`: partially and fully
  overlapping desired subspace scenarios.
* `Papers.arxiv_2603_09735.WASNModel`: steering matrices, latent source powers, self-noise
  spatial covariance matrices, observability support, and shared-column linear independence,
  together with the explicit predicate `Papers.arxiv_2603_09735.WASNModel.DiscoveryNonDegen`.
* `Papers.arxiv_2603_09735.WASNModel.centralizedMWF`,
  `Papers.arxiv_2603_09735.WASNModel.fusionMatrix`,
  `Papers.arxiv_2603_09735.WASNModel.dmwfEstFilter`,
  `Papers.arxiv_2603_09735.WASNModel.networkWideFilter`: the centralized MWF, dMWF discovery
  fusion matrices, dMWF estimation filter, and equivalent network-wide filter.
* `Papers.arxiv_2603_09735.SignalRealization`: square-integrable zero-mean uncorrelated
  random signal model realizing the spatial covariance matrices via Bochner expectation.

## Source correspondence

* `pd_dmwf2025.tex` Section II and Section III.

## Formalization notes

* Under the Section II.A and III.A signal model (`WASNModel` with $M_q > \bar{Q}_q$ and full
  column rank of observed local steering), the cross-node discovery sum defining
  `WASNModel.DiscoveryNonDegen` is not automatically invertible; see
  `Papers.arxiv_2603_09735.DiscoveryCounterexamples` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2603_09735

open scoped Matrix ComplexOrder

/-- Combinatorial configuration of a $K$-node wireless acoustic sensor network (WASN) with
`Q_s` latent speech sources, `Q_n` latent noise sources, `D` desired signal channels per node,
and per-node source observability sets `obs k`. -/
@[ext]
structure WASNConfig (K : ℕ) where
  /-- Number of sensors $M_k$ at node $k$. -/
  M : Fin K → ℕ
  /-- Number of latent speech sources $Q^{(\mathrm{s})}$. -/
  Q_s : ℕ
  /-- Number of latent noise sources $Q^{(\mathrm{n})}$. -/
  Q_n : ℕ
  /-- Number of desired channels $D$ extracted at each node. -/
  D : ℕ
  /-- Each node possesses at least $D$ sensors. -/
  hD : ∀ k : Fin K, D ≤ M k
  /-- Set $\mathcal{O}_k$ of source indices observed by node $k$. -/
  obs : Fin K → Finset (Fin Q_s ⊕ Fin Q_n)

variable {K : ℕ}

/-- Combined index type for all $Q = Q^{(\mathrm{s})} + Q^{(\mathrm{n})}$ sound sources
(speech sources on the left, noise sources on the right). -/
abbrev SourceIdx (cfg : WASNConfig K) : Type := Fin cfg.Q_s ⊕ Fin cfg.Q_n

/-- Stacked network-wide sensor index $(k, m)$ with $k \in \mathcal{K}$ and
$m \in \{1, \dots, M_k\}$. -/
abbrev SensorIdx (cfg : WASNConfig K) : Type := (k : Fin K) × Fin (cfg.M k)

/-- Total number of sensors $M = \sum_{k \in \mathcal{K}} M_k$ across the WASN. -/
def totalSensors (cfg : WASNConfig K) : ℕ := ∑ k : Fin K, cfg.M k

/-- Other nodes $\mathcal{K}_k = \mathcal{K} \setminus \{k\}$ in the network. -/
def otherNodes (K : ℕ) (k : Fin K) : Finset (Fin K) := Finset.univ.erase k

@[simp]
theorem mem_otherNodes {k q : Fin K} : q ∈ otherNodes K k ↔ q ≠ k :=
  Finset.mem_erase.trans (and_iff_left (Finset.mem_univ q))

@[simp]
theorem card_otherNodes (k : Fin K) : (otherNodes K k).card = K - 1 := by
  simp [otherNodes]

/-- Set $\mathcal{O}_{kq} = \mathcal{O}_k \cap \mathcal{O}_q$ of sources observed jointly by
nodes $k$ and $q$. -/
def jointObs (cfg : WASNConfig K) (k q : Fin K) : Finset (SourceIdx cfg) :=
  cfg.obs k ∩ cfg.obs q

@[simp]
theorem mem_jointObs {cfg : WASNConfig K} {k q : Fin K} {j : SourceIdx cfg} :
    j ∈ jointObs cfg k q ↔ j ∈ cfg.obs k ∧ j ∈ cfg.obs q :=
  Finset.mem_inter

@[simp]
theorem jointObs_self (cfg : WASNConfig K) (k : Fin K) :
    jointObs cfg k k = cfg.obs k :=
  Finset.inter_self _

theorem jointObs_comm (cfg : WASNConfig K) (k q : Fin K) :
    jointObs cfg k q = jointObs cfg q k :=
  Finset.inter_comm _ _

/-- Number $Q_k = |\mathcal{O}_k|$ of sources observed by node $k$. -/
def numObs (cfg : WASNConfig K) (k : Fin K) : ℕ := (cfg.obs k).card

/-- Number $Q_{kq} = |\mathcal{O}_{kq}|$ of sources jointly observed by nodes $k$ and $q$. -/
def numJointObs (cfg : WASNConfig K) (k q : Fin K) : ℕ := (jointObs cfg k q).card

/-- Set $\mathring{\mathcal{O}}_k = \bigcup_{q \in \mathcal{K}_k} \mathcal{O}_{kq}$ of sources
observed by node $k$ and at least one other node. -/
def sharedObs (cfg : WASNConfig K) (k : Fin K) : Finset (SourceIdx cfg) :=
  (otherNodes K k).biUnion (fun q ↦ jointObs cfg k q)

@[simp]
theorem mem_sharedObs {cfg : WASNConfig K} {k : Fin K} {j : SourceIdx cfg} :
    j ∈ sharedObs cfg k ↔ j ∈ cfg.obs k ∧ ∃ q : Fin K, q ≠ k ∧ j ∈ cfg.obs q := by
  simp only [sharedObs, Finset.mem_biUnion, mem_otherNodes, mem_jointObs]
  constructor
  · rintro ⟨q, hqk, hjk, hjq⟩
    exact ⟨hjk, q, hqk, hjq⟩
  · rintro ⟨hjk, q, hqk, hjq⟩
    exact ⟨q, hqk, hjk, hjq⟩

theorem sharedObs_subset_obs (cfg : WASNConfig K) (k : Fin K) :
    sharedObs cfg k ⊆ cfg.obs k := by
  intro j hj
  exact (mem_sharedObs.mp hj).1

theorem jointObs_subset_sharedObs {cfg : WASNConfig K} {k q : Fin K} (hqk : q ≠ k) :
    jointObs cfg k q ⊆ sharedObs cfg k := by
  intro j hj
  rw [mem_jointObs] at hj
  exact mem_sharedObs.mpr ⟨hj.1, q, hqk, hj.2⟩

/-- Number $\bar{Q}_k = |\mathring{\mathcal{O}}_k|$ of sources observed by node $k$ and at least
one other node. -/
def numShared (cfg : WASNConfig K) (k : Fin K) : ℕ := (sharedObs cfg k).card

theorem numShared_eq_card (cfg : WASNConfig K) (k : Fin K) :
    numShared cfg k = (sharedObs cfg k).card := rfl

theorem numShared_le_numObs (cfg : WASNConfig K) (k : Fin K) :
    numShared cfg k ≤ numObs cfg k :=
  Finset.card_le_card (sharedObs_subset_obs cfg k)

theorem numJointObs_le_numShared {cfg : WASNConfig K} {k q : Fin K} (hqk : q ≠ k) :
    numJointObs cfg k q ≤ numShared cfg k :=
  Finset.card_le_card (jointObs_subset_sharedObs hqk)

/-- Canonical enumeration $\mathrm{Fin}\,\bar{Q}_q \hookrightarrow \mathcal{Q}$
of the shared source set $\mathring{\mathcal{O}}_q$. -/
noncomputable def sharedOrderEmb (cfg : WASNConfig K) (q : Fin K) :
    Fin (numShared cfg q) ↪ SourceIdx cfg :=
  (sharedObs cfg q).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem sharedOrderEmb_mem (cfg : WASNConfig K) (q : Fin K) (r : Fin (numShared cfg q)) :
    sharedOrderEmb cfg q r ∈ sharedObs cfg q :=
  ((sharedObs cfg q).equivFin.symm r).2

/-- Fully overlapping desired subspaces (FODS) scenario: every node observes the exact same
subset of desired speech sources. -/
def IsFODS (cfg : WASNConfig K) : Prop :=
  ∀ k q : Fin K,
    (cfg.obs k).filter (fun j ↦ j.isLeft) = (cfg.obs q).filter (fun j ↦ j.isLeft)

/-- General partially overlapping desired subspaces (PODS) scenario: arbitrary per-node source
observability sets $\mathcal{O}_k$ with no equality constraint across nodes (requiring only the
standing sensor-count validity `cfg.D ≤ cfg.M k`, so every `IsFODS` configuration is also a PODS
configuration). -/
def IsPODS (cfg : WASNConfig K) : Prop :=
  ∀ k : Fin K, cfg.D ≤ cfg.M k

/-- Strictly partially overlapping desired subspaces scenario: not all nodes observe the same
set of speech sources. -/
def IsStrictlyPODS (cfg : WASNConfig K) : Prop :=
  ¬ IsFODS cfg

theorem isFODS_implies_isPODS {cfg : WASNConfig K} (_h : IsFODS cfg) : IsPODS cfg :=
  cfg.hD

/-- Combined local steering matrix $\mathbf{C}_k = [\mathbf{A}_k \mid \mathbf{B}_k]$ at
node $k$. -/
def localSteering {cfg : WASNConfig K}
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (k : Fin K) : Matrix (Fin (cfg.M k)) (SourceIdx cfg) ℂ :=
  Matrix.of fun m j ↦
    match j with
    | Sum.inl s => A k m s
    | Sum.inr n => B k m n

@[simp]
theorem localSteering_apply_inl {cfg : WASNConfig K}
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (k : Fin K) (m : Fin (cfg.M k)) (s : Fin cfg.Q_s) :
    localSteering A B k m (Sum.inl s) = A k m s := rfl

@[simp]
theorem localSteering_apply_inr {cfg : WASNConfig K}
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (k : Fin K) (m : Fin (cfg.M k)) (n : Fin cfg.Q_n) :
    localSteering A B k m (Sum.inr n) = B k m n := rfl

/-- Stacked network-wide speech steering matrix
$\mathbf{A} \in \mathbb{C}^{M \times Q^{(\mathrm{s})}}$. -/
def centralizedSpeechSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ) :
    Matrix (SensorIdx cfg) (Fin cfg.Q_s) ℂ :=
  Matrix.of fun ⟨k, m⟩ s ↦ A k m s

@[simp]
theorem centralizedSpeechSteering_apply (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (k : Fin K) (m : Fin (cfg.M k)) (s : Fin cfg.Q_s) :
    centralizedSpeechSteering cfg A ⟨k, m⟩ s = A k m s := rfl

/-- Stacked network-wide noise steering matrix
$\mathbf{B} \in \mathbb{C}^{M \times Q^{(\mathrm{n})}}$. -/
def centralizedNoiseSteering (cfg : WASNConfig K)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ) :
    Matrix (SensorIdx cfg) (Fin cfg.Q_n) ℂ :=
  Matrix.of fun ⟨k, m⟩ n ↦ B k m n

@[simp]
theorem centralizedNoiseSteering_apply (cfg : WASNConfig K)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (k : Fin K) (m : Fin (cfg.M k)) (n : Fin cfg.Q_n) :
    centralizedNoiseSteering cfg B ⟨k, m⟩ n = B k m n := rfl

/-- Stacked network-wide combined steering matrix $\mathbf{C} = [\mathbf{A} \mid \mathbf{B}]$. -/
def centralizedSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ) :
    Matrix (SensorIdx cfg) (SourceIdx cfg) ℂ :=
  Matrix.of fun ⟨k, m⟩ j ↦
    match j with
    | Sum.inl s => A k m s
    | Sum.inr n => B k m n

@[simp]
theorem centralizedSteering_apply_inl (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (k : Fin K) (m : Fin (cfg.M k)) (s : Fin cfg.Q_s) :
    centralizedSteering cfg A B ⟨k, m⟩ (Sum.inl s) = A k m s := rfl

@[simp]
theorem centralizedSteering_apply_inr (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (k : Fin K) (m : Fin (cfg.M k)) (n : Fin cfg.Q_n) :
    centralizedSteering cfg A B ⟨k, m⟩ (Sum.inr n) = B k m n := rfl

/-- Shared-source local steering matrix $\mathring{\mathbf{C}}_q$ keeping only columns in
$\mathring{\mathcal{O}}_q$ and zeroing all others. -/
def sharedLocalSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) : Matrix (Fin (cfg.M q)) (SourceIdx cfg) ℂ :=
  Matrix.of fun m j ↦ if j ∈ sharedObs cfg q then localSteering A B q m j else 0

@[simp]
theorem sharedLocalSteering_apply (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) (m : Fin (cfg.M q)) (j : SourceIdx cfg) :
    sharedLocalSteering cfg A B q m j =
      if j ∈ sharedObs cfg q then localSteering A B q m j else 0 := rfl

/-- Unshared-source local steering matrix $\dot{\mathbf{C}}_q$ zeroing columns in
$\mathring{\mathcal{O}}_q$ and keeping columns outside $\mathring{\mathcal{O}}_q$. -/
def unsharedLocalSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) : Matrix (Fin (cfg.M q)) (SourceIdx cfg) ℂ :=
  Matrix.of fun m j ↦ if j ∈ sharedObs cfg q then 0 else localSteering A B q m j

@[simp]
theorem unsharedLocalSteering_apply (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) (m : Fin (cfg.M q)) (j : SourceIdx cfg) :
    unsharedLocalSteering cfg A B q m j =
      if j ∈ sharedObs cfg q then 0 else localSteering A B q m j := rfl

theorem sharedLocalSteering_add_unsharedLocalSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) :
    sharedLocalSteering cfg A B q + unsharedLocalSteering cfg A B q = localSteering A B q := by
  ext m j
  simp only [Matrix.add_apply, sharedLocalSteering_apply, unsharedLocalSteering_apply]
  split_ifs <;> simp

/-- Stacked network-wide shared steering matrix $\mathring{\mathbf{C}}$. -/
def sharedCentralSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ) :
    Matrix (SensorIdx cfg) (SourceIdx cfg) ℂ :=
  Matrix.of fun ⟨q, m⟩ j ↦ sharedLocalSteering cfg A B q m j

@[simp]
theorem sharedCentralSteering_apply (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) (m : Fin (cfg.M q)) (j : SourceIdx cfg) :
    sharedCentralSteering cfg A B ⟨q, m⟩ j = sharedLocalSteering cfg A B q m j := rfl

/-- Stacked network-wide unshared steering matrix $\dot{\mathbf{C}}$. -/
def unsharedCentralSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ) :
    Matrix (SensorIdx cfg) (SourceIdx cfg) ℂ :=
  Matrix.of fun ⟨q, m⟩ j ↦ unsharedLocalSteering cfg A B q m j

@[simp]
theorem unsharedCentralSteering_apply (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) (m : Fin (cfg.M q)) (j : SourceIdx cfg) :
    unsharedCentralSteering cfg A B ⟨q, m⟩ j = unsharedLocalSteering cfg A B q m j := rfl

theorem sharedCentralSteering_add_unsharedCentralSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ) :
    sharedCentralSteering cfg A B + unsharedCentralSteering cfg A B =
      centralizedSteering cfg A B := by
  ext ⟨q, m⟩ j
  have h := congr_fun (congr_fun (sharedLocalSteering_add_unsharedLocalSteering cfg A B q) m) j
  cases j <;> exact h

/-- Reduced shared steering matrix
$\underline{\mathring{\mathbf{C}}}_q \in \mathbb{C}^{M_q \times \bar{Q}_q}$
retaining only the $\bar{Q}_q$ columns indexed by $\mathring{\mathcal{O}}_q$. -/
noncomputable def reducedSharedSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) : Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ :=
  Matrix.of fun m r ↦ localSteering A B q m (sharedOrderEmb cfg q r)

@[simp]
theorem reducedSharedSteering_apply (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) (m : Fin (cfg.M q)) (r : Fin (numShared cfg q)) :
    reducedSharedSteering cfg A B q m r = localSteering A B q m (sharedOrderEmb cfg q r) := rfl

/-- Reduced shared steering matrix
$\underline{\mathring{\mathbf{C}}}_{k,q} \in \mathbb{C}^{M_k \times \bar{Q}_q}$
keeping the columns of $\mathring{\mathbf{C}}_k$ at indices $\mathring{\mathcal{O}}_q$. -/
noncomputable def reducedSharedSteeringAt (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (k q : Fin K) : Matrix (Fin (cfg.M k)) (Fin (numShared cfg q)) ℂ :=
  Matrix.of fun m r ↦ sharedLocalSteering cfg A B k m (sharedOrderEmb cfg q r)

@[simp]
theorem reducedSharedSteeringAt_apply (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (k q : Fin K) (m : Fin (cfg.M k)) (r : Fin (numShared cfg q)) :
    reducedSharedSteeringAt cfg A B k q m r =
      sharedLocalSteering cfg A B k m (sharedOrderEmb cfg q r) := rfl

/-- Canonical enumeration $\mathrm{Fin}\,Q_q \hookrightarrow \mathcal{Q}$
of the observed source set $\mathcal{O}_q$. -/
noncomputable def obsOrderEmb (cfg : WASNConfig K) (q : Fin K) :
    Fin (numObs cfg q) ↪ SourceIdx cfg :=
  (cfg.obs q).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem obsOrderEmb_mem (cfg : WASNConfig K) (q : Fin K) (r : Fin (numObs cfg q)) :
    obsOrderEmb cfg q r ∈ cfg.obs q :=
  ((cfg.obs q).equivFin.symm r).2

/-- Reduced observed steering matrix $\underline{\mathbf{C}}_q \in \mathbb{C}^{M_q \times Q_q}$
retaining the $Q_q$ columns of $[\mathbf{A}_q \mid \mathbf{B}_q]$ indexed by $\mathcal{O}_q$
(`pd_dmwf2025.tex` Section II.A, lines 170–172). -/
noncomputable def reducedObsSteering (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) : Matrix (Fin (cfg.M q)) (Fin (numObs cfg q)) ℂ :=
  Matrix.of fun m r ↦ localSteering A B q m (obsOrderEmb cfg q r)

@[simp]
theorem reducedObsSteering_apply (cfg : WASNConfig K)
    (A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ)
    (B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ)
    (q : Fin K) (m : Fin (cfg.M q)) (r : Fin (numObs cfg q)) :
    reducedObsSteering cfg A B q m r = localSteering A B q m (obsOrderEmb cfg q r) := rfl

/-- Local desired channel selection matrix $\mathbf{E}_{kk} \in \{0,1\}^{M_k \times D}$
extracting the first $D$ channels of node $k$. -/
def localDesiredSel (cfg : WASNConfig K) (k : Fin K) : Matrix (Fin (cfg.M k)) (Fin cfg.D) ℂ :=
  Matrix.of fun m d ↦ if m.val = d.val then 1 else 0

@[simp]
theorem localDesiredSel_apply (cfg : WASNConfig K) (k : Fin K)
    (m : Fin (cfg.M k)) (d : Fin cfg.D) :
    localDesiredSel cfg k m d = if m.val = d.val then 1 else 0 := rfl

/-- Centralized desired channel selection matrix $\mathbf{E}_k \in \{0,1\}^{M \times D}$
extracting the first $D$ channels of node $k$ from the stacked network vector. -/
def centralDesiredSel (cfg : WASNConfig K) (k : Fin K) : Matrix (SensorIdx cfg) (Fin cfg.D) ℂ :=
  Matrix.of fun ⟨k', m⟩ d ↦ if k' = k ∧ m.val = d.val then 1 else 0

@[simp]
theorem centralDesiredSel_apply (cfg : WASNConfig K) (k k' : Fin K)
    (m : Fin (cfg.M k')) (d : Fin cfg.D) :
    centralDesiredSel cfg k ⟨k', m⟩ d = if k' = k ∧ m.val = d.val then 1 else 0 := rfl

/-- Ideal shared-signal channel selector
$\mathring{\mathbf{E}}_q \in \{0,1\}^{M_q \times \bar{Q}_q}$
selecting the first $\bar{Q}_q$ channels of node $q$. -/
def idealSharedSel (cfg : WASNConfig K) (q : Fin K) :
    Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ :=
  Matrix.of fun m r ↦ if m.val = r.val then 1 else 0

@[simp]
theorem idealSharedSel_apply (cfg : WASNConfig K) (q : Fin K)
    (m : Fin (cfg.M q)) (r : Fin (numShared cfg q)) :
    idealSharedSel cfg q m r = if m.val = r.val then 1 else 0 := rfl

/-- Discovery channel selection matrix $\mathbf{E}_{k \to q} \in \{0,1\}^{M_k \times \bar{Q}_q}$
selecting the first $\min(M_k, \bar{Q}_q)$ channels of node $k$. -/
def discoverySel (cfg : WASNConfig K) (k q : Fin K) :
    Matrix (Fin (cfg.M k)) (Fin (numShared cfg q)) ℂ :=
  Matrix.of fun m r ↦ if m.val = r.val then 1 else 0

@[simp]
theorem discoverySel_apply (cfg : WASNConfig K) (k q : Fin K)
    (m : Fin (cfg.M k)) (r : Fin (numShared cfg q)) :
    discoverySel cfg k q m r = if m.val = r.val then 1 else 0 := rfl

/-- Reduced-bandwidth discovery channel selector
$\mathbf{E}_{k \to q}^{\mathrm{red}} \in \{0,1\}^{M_k \times Q_{kq}}$ selecting the first
$\min(M_k, Q_{kq})$ channels of node $k$. -/
def reducedDiscoverySel (cfg : WASNConfig K) (k q : Fin K) :
    Matrix (Fin (cfg.M k)) (Fin (numJointObs cfg k q)) ℂ :=
  Matrix.of fun m r ↦ if m.val = r.val then 1 else 0

@[simp]
theorem reducedDiscoverySel_apply (cfg : WASNConfig K) (k q : Fin K)
    (m : Fin (cfg.M k)) (r : Fin (numJointObs cfg k q)) :
    reducedDiscoverySel cfg k q m r = if m.val = r.val then 1 else 0 := rfl

/-- Padding extension matrix
$\begin{bmatrix} \mathbf{I}_{Q_{kq}} \\ \boldsymbol{\Pi}_{kq} \end{bmatrix}$
mapping $Q_{kq}$-channel reduced discovery vectors to $\bar{Q}_q$ channels at node $q$. -/
def extendedDiscoveryPad (cfg : WASNConfig K) (k q : Fin K)
    (pad : Matrix (Fin (numShared cfg q - numJointObs cfg k q)) (Fin (numJointObs cfg k q)) ℂ) :
    Matrix (Fin (numShared cfg q)) (Fin (numJointObs cfg k q)) ℂ :=
  Matrix.of fun r c ↦
    if h : r.val < numJointObs cfg k q then
      if r.val = c.val then 1 else 0
    else
      pad ⟨r.val - numJointObs cfg k q, by omega⟩ c

@[simp]
theorem extendedDiscoveryPad_apply (cfg : WASNConfig K) (k q : Fin K)
    (pad : Matrix (Fin (numShared cfg q - numJointObs cfg k q)) (Fin (numJointObs cfg k q)) ℂ)
    (r : Fin (numShared cfg q)) (c : Fin (numJointObs cfg k q)) :
    extendedDiscoveryPad cfg k q pad r c =
      if h : r.val < numJointObs cfg k q then
        if r.val = c.val then 1 else 0
      else
        pad ⟨r.val - numJointObs cfg k q, by omega⟩ c := rfl

/-- Observation vector index type at node $k$, of dimension
$\tilde{M}_k = M_k + \sum_{q \in \mathcal{K}_k} \bar{Q}_q$, stacking local sensors on the left
and incoming fused channels from all $q \neq k$ on the right. -/
abbrev ObsIdx (cfg : WASNConfig K) (k : Fin K) : Type :=
  Fin (cfg.M k) ⊕ ((q : {q : Fin K // q ≠ k}) × Fin (numShared cfg q.1))

/-- Network-wide lifting matrix $\mathbf{D}_k \in \mathbb{C}^{M \times \tilde{M}_k}$ satisfying
$\tilde{\mathbf{y}}_k = \mathbf{D}_k^{\mathrm{H}} \mathbf{y}$ for a family of fusion matrices
$\{\overline{\mathbf{P}}_q\}_{q \in \mathcal{K}}$. -/
def liftMatrix (cfg : WASNConfig K)
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) : Matrix (SensorIdx cfg) (ObsIdx cfg k) ℂ :=
  Matrix.of fun ⟨k', m'⟩ idx ↦
    match idx with
    | Sum.inl m => if h : k' = k then (if h ▸ m' = m then 1 else 0) else 0
    | Sum.inr ⟨q, r⟩ => if h : k' = q.1 then P q.1 (h ▸ m') r else 0

@[simp]
theorem liftMatrix_apply_inl (cfg : WASNConfig K)
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k k' : Fin K) (m' : Fin (cfg.M k')) (m : Fin (cfg.M k)) :
    liftMatrix cfg P k ⟨k', m'⟩ (Sum.inl m) =
      if h : k' = k then (if h ▸ m' = m then 1 else 0) else 0 := rfl

@[simp]
theorem liftMatrix_apply_inr (cfg : WASNConfig K)
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k k' : Fin K) (m' : Fin (cfg.M k'))
    (q : {q : Fin K // q ≠ k}) (r : Fin (numShared cfg q.1)) :
    liftMatrix cfg P k ⟨k', m'⟩ (Sum.inr ⟨q, r⟩) =
      if h : k' = q.1 then P q.1 (h ▸ m') r else 0 := rfl

/-- Selection matrix
$\tilde{\mathbf{E}}_k = [\mathbf{E}_{kk}^{\mathrm{T}} \mid \mathbf{0}]^{\mathrm{T}}$
extracting the first $D$ local channels from $\tilde{\mathbf{y}}_k$. -/
def estDesiredSel (cfg : WASNConfig K) (k : Fin K) : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ :=
  Matrix.of fun idx d ↦
    match idx with
    | Sum.inl m => if m.val = d.val then 1 else 0
    | Sum.inr _ => 0

@[simp]
theorem estDesiredSel_apply_inl (cfg : WASNConfig K) (k : Fin K)
    (m : Fin (cfg.M k)) (d : Fin cfg.D) :
    estDesiredSel cfg k (Sum.inl m) d = if m.val = d.val then 1 else 0 := rfl

@[simp]
theorem estDesiredSel_apply_inr (cfg : WASNConfig K) (k : Fin K)
    (qr : (q : {q : Fin K // q ≠ k}) × Fin (numShared cfg q.1)) (d : Fin cfg.D) :
    estDesiredSel cfg k (Sum.inr qr) d = 0 := rfl

/-- Full second-order acoustic signal model on a WASN configuration `cfg`, bundling steering
matrices, positive latent source powers, positive definite local self-noise covariances,
observability support, and linear independence of shared-source steering columns
(`pd_dmwf2025.tex` Section II.A and III.A). -/
structure WASNModel (cfg : WASNConfig K) where
  /-- Speech steering matrices $\mathbf{A}_k \in \mathbb{C}^{M_k \times Q^{(\mathrm{s})}}$. -/
  A : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_s) ℂ
  /-- Noise steering matrices $\mathbf{B}_k \in \mathbb{C}^{M_k \times Q^{(\mathrm{n})}}$. -/
  B : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin cfg.Q_n) ℂ
  /-- Positive variances (powers) of the uncorrelated latent speech sources. -/
  speechPower : Fin cfg.Q_s → ℝ
  /-- Strict positivity of speech source powers. -/
  hSpeechPower : ∀ s : Fin cfg.Q_s, 0 < speechPower s
  /-- Positive variances (powers) of the uncorrelated latent noise sources. -/
  noisePower : Fin cfg.Q_n → ℝ
  /-- Strict positivity of noise source powers. -/
  hNoisePower : ∀ n : Fin cfg.Q_n, 0 < noisePower n
  /-- Node-local self-noise spatial covariance matrices $\mathbf{R}_{\mathbf{v}_k\mathbf{v}_k}$. -/
  selfNoiseCov : ∀ k : Fin K, Matrix (Fin (cfg.M k)) (Fin (cfg.M k)) ℂ
  /-- Positive definiteness of each local self-noise covariance matrix. -/
  hSelfNoisePosDef : ∀ k : Fin K, (selfNoiseCov k).PosDef
  /-- Unobserved sources ($j \notin \mathcal{O}_k$) have zero steering columns at node $k$. -/
  hObsZero : ∀ (k : Fin K) (j : SourceIdx cfg),
    j ∉ cfg.obs k → ∀ m : Fin (cfg.M k), localSteering A B k m j = 0
  /-- The $\bar{Q}_q$ nonzero shared-source columns $\underline{\mathring{\mathbf{C}}}_q$
  are linearly independent (full column rank). -/
  hFullColRank : ∀ q : Fin K, Function.Injective (reducedSharedSteering cfg A B q).mulVec

namespace WASNModel

variable {cfg : WASNConfig K} (mod : WASNModel cfg)

/-- Non-degeneracy of the cross-node discovery sum
$\sum_{k \in \mathcal{K}_q} \underline{\mathring{\mathbf{C}}}_{k,q}^{\mathrm{H}}
\mathbf{E}_{k \to q}$ at every node $q \in \mathcal{K}$. -/
def DiscoveryNonDegen : Prop :=
  ∀ q : Fin K,
    IsUnit (∑ k ∈ otherNodes K q,
      (reducedSharedSteeringAt cfg mod.A mod.B k q)ᴴ * discoverySel cfg k q)

/-- Diagonal latent speech covariance matrix $\mathbf{R}_{\mathbf{ss}}^{\mathrm{lat}}$. -/
def R_ss_lat : Matrix (Fin cfg.Q_s) (Fin cfg.Q_s) ℂ :=
  Matrix.diagonal fun s ↦ (mod.speechPower s : ℂ)

/-- Diagonal latent noise covariance matrix $\mathbf{R}_{\mathbf{nn}}^{\mathrm{lat}}$. -/
def R_nn_lat : Matrix (Fin cfg.Q_n) (Fin cfg.Q_n) ℂ :=
  Matrix.diagonal fun n ↦ (mod.noisePower n : ℂ)

/-- Combined diagonal latent source covariance matrix
$\mathbf{R}_{\mathbf{xx}}^{\mathrm{lat}} =
\mathrm{blkdiag}(\mathbf{R}_{\mathbf{ss}}^{\mathrm{lat}},
\mathbf{R}_{\mathbf{nn}}^{\mathrm{lat}})$. -/
def R_xx_lat : Matrix (SourceIdx cfg) (SourceIdx cfg) ℂ :=
  Matrix.fromBlocks mod.R_ss_lat 0 0 mod.R_nn_lat

/-- Speech-only extended latent covariance matrix
$\mathbf{R}_{\mathbf{ss},\mathrm{ext}}^{\mathrm{lat}} =
\mathrm{blkdiag}(\mathbf{R}_{\mathbf{ss}}^{\mathrm{lat}}, \mathbf{0})$. -/
def R_ss_ext_lat : Matrix (SourceIdx cfg) (SourceIdx cfg) ℂ :=
  Matrix.fromBlocks mod.R_ss_lat 0 0 0

/-- Block-diagonal network-wide self-noise covariance matrix
$\mathbf{R}_{\mathbf{vv}} =
\mathrm{blkdiag}(\mathbf{R}_{\mathbf{v}_1\mathbf{v}_1}, \dots,
\mathbf{R}_{\mathbf{v}_K\mathbf{v}_K})$. -/
def R_vv : Matrix (SensorIdx cfg) (SensorIdx cfg) ℂ :=
  Matrix.blockDiagonal' mod.selfNoiseCov

/-- Centralized speech spatial covariance matrix
$\mathbf{R}_{\mathbf{ss}} =
\mathbf{A}\mathbf{R}_{\mathbf{ss}}^{\mathrm{lat}}\mathbf{A}^{\mathrm{H}}$. -/
def R_ss : Matrix (SensorIdx cfg) (SensorIdx cfg) ℂ :=
  centralizedSpeechSteering cfg mod.A * mod.R_ss_lat * (centralizedSpeechSteering cfg mod.A)ᴴ

/-- Centralized noise spatial covariance matrix
$\mathbf{R}_{\mathbf{nn}} =
\mathbf{B}\mathbf{R}_{\mathbf{nn}}^{\mathrm{lat}}\mathbf{B}^{\mathrm{H}}$. -/
def R_nn : Matrix (SensorIdx cfg) (SensorIdx cfg) ℂ :=
  centralizedNoiseSteering cfg mod.B * mod.R_nn_lat * (centralizedNoiseSteering cfg mod.B)ᴴ

/-- Centralized total received signal spatial covariance matrix
$\mathbf{R}_{\mathbf{yy}} = \mathbf{R}_{\mathbf{ss}} + \mathbf{R}_{\mathbf{nn}} +
\mathbf{R}_{\mathbf{vv}}$. -/
def R_yy : Matrix (SensorIdx cfg) (SensorIdx cfg) ℂ :=
  mod.R_ss + mod.R_nn + mod.R_vv

/-- Centralized cross-covariance
$\mathbf{R}_{\mathbf{y}\mathbf{d}_k} = \mathbf{R}_{\mathbf{ss}}\mathbf{E}_k$. -/
def R_yd (k : Fin K) : Matrix (SensorIdx cfg) (Fin cfg.D) ℂ :=
  mod.R_ss * centralDesiredSel cfg k

/-- Local received signal covariance matrix
$\mathbf{R}_{\mathbf{y}_q\mathbf{y}_q} =
\mathbf{C}_q\mathbf{R}_{\mathbf{xx}}^{\mathrm{lat}}\mathbf{C}_q^{\mathrm{H}} +
\mathbf{R}_{\mathbf{v}_q\mathbf{v}_q}$. -/
def R_yy_local (q : Fin K) : Matrix (Fin (cfg.M q)) (Fin (cfg.M q)) ℂ :=
  localSteering mod.A mod.B q * mod.R_xx_lat * (localSteering mod.A mod.B q)ᴴ +
    mod.selfNoiseCov q

/-- Local unshared residual covariance matrix
$\mathbf{R}_{\dot{\mathbf{y}}_q\dot{\mathbf{y}}_q} =
\dot{\mathbf{C}}_q\mathbf{R}_{\mathbf{xx}}^{\mathrm{lat}}\dot{\mathbf{C}}_q^{\mathrm{H}} +
\mathbf{R}_{\mathbf{v}_q\mathbf{v}_q}$. -/
def R_ydot_local (q : Fin K) : Matrix (Fin (cfg.M q)) (Fin (cfg.M q)) ℂ :=
  unsharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
    (unsharedLocalSteering cfg mod.A mod.B q)ᴴ + mod.selfNoiseCov q

/-- Network-wide block-diagonal unshared residual covariance matrix
$\mathbf{R}_{\dot{\mathbf{y}}\dot{\mathbf{y}}} =
\mathrm{blkdiag}(\mathbf{R}_{\dot{\mathbf{y}}_1\dot{\mathbf{y}}_1}, \dots,
\mathbf{R}_{\dot{\mathbf{y}}_K\dot{\mathbf{y}}_K})$. -/
def R_ydot : Matrix (SensorIdx cfg) (SensorIdx cfg) ℂ :=
  Matrix.blockDiagonal' mod.R_ydot_local

/-- Discovery cross-covariance $\mathbf{R}_{\mathbf{y}_q\boldsymbol{\rho}_q}$ between node $q$'s
local signal and the sum of incoming discovery signals $\boldsymbol{\rho}_q$. -/
def R_yq_rho (q : Fin K) : Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ :=
  ∑ k ∈ otherNodes K q,
    sharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
      (sharedLocalSteering cfg mod.A mod.B k)ᴴ * discoverySel cfg k q

/-- Ideal shared-component cross-covariance
$\mathbf{R}_{\mathbf{y}_q\mathring{\mathbf{y}}_q} =
\mathring{\mathbf{C}}_q\mathbf{R}_{\mathbf{xx}}^{\mathrm{lat}}
\mathring{\mathbf{C}}_q^{\mathrm{H}}$. -/
def R_yq_ycirc (q : Fin K) : Matrix (Fin (cfg.M q)) (Fin (cfg.M q)) ℂ :=
  sharedLocalSteering cfg mod.A mod.B q * mod.R_xx_lat *
    (sharedLocalSteering cfg mod.A mod.B q)ᴴ

/-- Centralized multichannel Wiener filter
$\hat{\mathbf{W}}_k = \mathbf{R}_{\mathbf{yy}}^{-1}\mathbf{R}_{\mathbf{y}\mathbf{d}_k}$
at node $k$. -/
noncomputable def centralizedMWF (k : Fin K) : Matrix (SensorIdx cfg) (Fin cfg.D) ℂ :=
  mod.R_yy⁻¹ * mod.R_yd k

/-- Ideal local fusion matrix
$\overline{\mathbf{P}}_q^{\mathrm{ideal}} =
\mathbf{R}_{\mathbf{y}_q\mathbf{y}_q}^{-1}\mathbf{R}_{\mathbf{y}_q\mathring{\mathbf{y}}_q}
\mathring{\mathbf{E}}_q$ at node $q$. -/
noncomputable def idealFusionMatrix (q : Fin K) :
    Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ :=
  (mod.R_yy_local q)⁻¹ * (mod.R_yq_ycirc q * idealSharedSel cfg q)

/-- Practical dMWF discovery fusion matrix
$\overline{\mathbf{P}}_q =
\mathbf{R}_{\mathbf{y}_q\mathbf{y}_q}^{-1}
\mathbf{R}_{\mathbf{y}_q\boldsymbol{\rho}_q}$ at node $q$. -/
noncomputable def fusionMatrix (q : Fin K) : Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ :=
  (mod.R_yy_local q)⁻¹ * mod.R_yq_rho q

/-- Compressed observation covariance matrix
$\mathbf{R}_{\tilde{\mathbf{y}}_k\tilde{\mathbf{y}}_k} =
\mathbf{D}_k^{\mathrm{H}}\mathbf{R}_{\mathbf{yy}}\mathbf{D}_k$ at node $k$. -/
def R_ytilde_ytilde (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) : Matrix (ObsIdx cfg k) (ObsIdx cfg k) ℂ :=
  (liftMatrix cfg P k)ᴴ * mod.R_yy * liftMatrix cfg P k

/-- Compressed observation-desired cross-covariance
$\mathbf{R}_{\tilde{\mathbf{y}}_k\mathbf{d}_k} =
\mathbf{D}_k^{\mathrm{H}}\mathbf{R}_{\mathbf{y}\mathbf{d}_k}$ at node $k$. -/
def R_ytilde_d (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ :=
  (liftMatrix cfg P k)ᴴ * mod.R_yd k

/-- dMWF estimation filter
$\tilde{\mathbf{W}}_k =
\mathbf{R}_{\tilde{\mathbf{y}}_k\tilde{\mathbf{y}}_k}^{-1}
\mathbf{R}_{\tilde{\mathbf{y}}_k\mathbf{d}_k}$ at node $k$. -/
noncomputable def dmwfEstFilter
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ :=
  (mod.R_ytilde_ytilde P k)⁻¹ * mod.R_ytilde_d P k

/-- Network-wide filter $\mathbf{W}_k = \mathbf{D}_k \tilde{\mathbf{W}}_k$ equivalent to the
dMWF estimation filter at node $k$. -/
noncomputable def networkWideFilter
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) : Matrix (SensorIdx cfg) (Fin cfg.D) ℂ :=
  liftMatrix cfg P k * mod.dmwfEstFilter P k

/-- Local filter component $\mathbf{W}_{kk} \in \mathbb{C}^{M_k \times D}$ extracted from
$\tilde{\mathbf{W}}_k$. -/
def estLocalPart {k : Fin K} (Wtilde : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ) :
    Matrix (Fin (cfg.M k)) (Fin cfg.D) ℂ :=
  Matrix.of fun m d ↦ Wtilde (Sum.inl m) d

/-- Remote fused-signal filter component $\mathbf{G}_{kq} \in \mathbb{C}^{\bar{Q}_q \times D}$
($q \neq k$) extracted from $\tilde{\mathbf{W}}_k$. -/
def estRemotePart {k : Fin K} (Wtilde : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ)
    (q : Fin K) (hqk : q ≠ k) : Matrix (Fin (numShared cfg q)) (Fin cfg.D) ℂ :=
  Matrix.of fun r d ↦ Wtilde (Sum.inr ⟨⟨q, hqk⟩, r⟩) d

/-- Reassemble a partitioned filter $(\mathbf{W}_{kk}, \{\mathbf{G}_{kq}\}_{q \neq k})$ into a
composite filter $\tilde{\mathbf{W}}_k$ on `ObsIdx cfg k`. -/
def assembleEstFilter {k : Fin K} (Wkk : Matrix (Fin (cfg.M k)) (Fin cfg.D) ℂ)
    (G : ∀ q : Fin K, q ≠ k → Matrix (Fin (numShared cfg q)) (Fin cfg.D) ℂ) :
    Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ :=
  Matrix.of fun idx d ↦
    match idx with
    | Sum.inl m => Wkk m d
    | Sum.inr ⟨q, r⟩ => G q.1 q.2 r d

@[simp]
theorem estLocalPart_assembleEstFilter {k : Fin K}
    (Wkk : Matrix (Fin (cfg.M k)) (Fin cfg.D) ℂ)
    (G : ∀ q : Fin K, q ≠ k → Matrix (Fin (numShared cfg q)) (Fin cfg.D) ℂ) :
    estLocalPart (assembleEstFilter Wkk G) = Wkk := by
  ext m d; rfl

@[simp]
theorem estRemotePart_assembleEstFilter {k : Fin K}
    (Wkk : Matrix (Fin (cfg.M k)) (Fin cfg.D) ℂ)
    (G : ∀ q : Fin K, q ≠ k → Matrix (Fin (numShared cfg q)) (Fin cfg.D) ℂ)
    (q : Fin K) (hqk : q ≠ k) :
    estRemotePart (assembleEstFilter Wkk G) q hqk = G q hqk := by
  ext r d; rfl

end WASNModel

/-- Measure-theoretic signal realization of a `WASNModel` on a probability space `(Ω, μ)`,
representing complex frequency-domain latent speech, latent noise, and sensor self-noise
random vectors with second-order moments matching the spatial covariance matrices. -/
structure SignalRealization {cfg : WASNConfig K} (mod : WASNModel cfg)
    (Ω : Type*) [MeasureTheory.MeasureSpace Ω] (μ : MeasureTheory.Measure Ω) where
  /-- Latent speech random vector
  $\mathbf{s}^{\mathrm{lat}}(\omega) \in \mathbb{C}^{Q^{(\mathrm{s})}}$. -/
  s_lat : Ω → Fin cfg.Q_s → ℂ
  /-- Latent noise random vector
  $\mathbf{n}^{\mathrm{lat}}(\omega) \in \mathbb{C}^{Q^{(\mathrm{n})}}$. -/
  n_lat : Ω → Fin cfg.Q_n → ℂ
  /-- Sensor self-noise random vectors $\mathbf{v}_k(\omega) \in \mathbb{C}^{M_k}$. -/
  v : Ω → ∀ k : Fin K, Fin (cfg.M k) → ℂ
  /-- Pairwise integrability of speech components. -/
  int_ss : ∀ s₁ s₂, MeasureTheory.Integrable (fun ω ↦ s_lat ω s₁ * star (s_lat ω s₂)) μ
  /-- Pairwise integrability of noise components. -/
  int_nn : ∀ n₁ n₂, MeasureTheory.Integrable (fun ω ↦ n_lat ω n₁ * star (n_lat ω n₂)) μ
  /-- Pairwise integrability of self-noise components. -/
  int_vv : ∀ k₁ m₁ k₂ m₂,
    MeasureTheory.Integrable (fun ω ↦ v ω k₁ m₁ * star (v ω k₂ m₂)) μ
  /-- Pairwise integrability of speech-noise cross terms. -/
  int_sn : ∀ s n, MeasureTheory.Integrable (fun ω ↦ s_lat ω s * star (n_lat ω n)) μ
  /-- Pairwise integrability of speech-self-noise cross terms. -/
  int_sv : ∀ s k m, MeasureTheory.Integrable (fun ω ↦ s_lat ω s * star (v ω k m)) μ
  /-- Pairwise integrability of noise-self-noise cross terms. -/
  int_nv : ∀ n k m, MeasureTheory.Integrable (fun ω ↦ n_lat ω n * star (v ω k m)) μ
  /-- Second-moment identity
  $\mathbb{E}[\mathbf{s}^{\mathrm{lat}}(\mathbf{s}^{\mathrm{lat}})^{\mathrm{H}}] =
  \mathbf{R}_{\mathbf{ss}}^{\mathrm{lat}}$. -/
  cov_ss : ∀ s₁ s₂,
    ∫ ω, s_lat ω s₁ * star (s_lat ω s₂) ∂μ = mod.R_ss_lat s₁ s₂
  /-- Second-moment identity
  $\mathbb{E}[\mathbf{n}^{\mathrm{lat}}(\mathbf{n}^{\mathrm{lat}})^{\mathrm{H}}] =
  \mathbf{R}_{\mathbf{nn}}^{\mathrm{lat}}$. -/
  cov_nn : ∀ n₁ n₂,
    ∫ ω, n_lat ω n₁ * star (n_lat ω n₂) ∂μ = mod.R_nn_lat n₁ n₂
  /-- Second-moment identity
  $\mathbb{E}[\mathbf{v}_{k_1}\mathbf{v}_{k_2}^{\mathrm{H}}] =
  \delta_{k_1 k_2} \mathbf{R}_{\mathbf{v}_{k_1}\mathbf{v}_{k_1}}$. -/
  cov_vv : ∀ k₁ m₁ k₂ m₂,
    ∫ ω, v ω k₁ m₁ * star (v ω k₂ m₂) ∂μ =
      if h : k₁ = k₂ then mod.selfNoiseCov k₁ m₁ (h ▸ m₂) else 0
  /-- Uncorrelatedness of speech and noise sources. -/
  cov_sn : ∀ s n, ∫ ω, s_lat ω s * star (n_lat ω n) ∂μ = 0
  /-- Uncorrelatedness of speech sources and sensor self-noise. -/
  cov_sv : ∀ s k m, ∫ ω, s_lat ω s * star (v ω k m) ∂μ = 0
  /-- Uncorrelatedness of noise sources and sensor self-noise. -/
  cov_nv : ∀ n k m, ∫ ω, n_lat ω n * star (v ω k m) ∂μ = 0

namespace SignalRealization

variable {cfg : WASNConfig K} {mod : WASNModel cfg} {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
  {μ : MeasureTheory.Measure Ω} (sig : SignalRealization mod Ω μ)

/-- Received signal vector
$\mathbf{y}_k(\omega) = \mathbf{A}_k \mathbf{s}^{\mathrm{lat}}(\omega) +
\mathbf{B}_k \mathbf{n}^{\mathrm{lat}}(\omega) + \mathbf{v}_k(\omega)$
at node $k$. -/
def localSignal (k : Fin K) (ω : Ω) : Fin (cfg.M k) → ℂ :=
  mod.A k *ᵥ sig.s_lat ω + mod.B k *ᵥ sig.n_lat ω + sig.v ω k

/-- Stacked network-wide received signal vector $\mathbf{y}(\omega) \in \mathbb{C}^M$. -/
def centralSignal (ω : Ω) : SensorIdx cfg → ℂ :=
  fun ⟨k, m⟩ ↦ sig.localSignal k ω m

/-- Desired speech component
$\mathbf{d}_k(\omega) = \mathbf{E}_{kk}^{\mathrm{T}}
(\mathbf{A}_k \mathbf{s}^{\mathrm{lat}}(\omega)) \in \mathbb{C}^D$
at node $k$. -/
def desiredSignal (k : Fin K) (ω : Ω) : Fin cfg.D → ℂ :=
  (localDesiredSel cfg k)ᵀ *ᵥ (mod.A k *ᵥ sig.s_lat ω)

/-- Fused signal
$\tilde{\mathbf{z}}_q(\omega) = \overline{\mathbf{P}}_q^{\mathrm{H}} \mathbf{y}_q(\omega)
\in \mathbb{C}^{\bar{Q}_q}$ transmitted by node $q$. -/
def fusedSignal (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (q : Fin K) (ω : Ω) : Fin (numShared cfg q) → ℂ :=
  (P q)ᴴ *ᵥ sig.localSignal q ω

/-- Observation vector
$\tilde{\mathbf{y}}_k(\omega) = \mathbf{D}_k^{\mathrm{H}} \mathbf{y}(\omega)
\in \mathbb{C}^{\tilde{M}_k}$ assembled at node $k$. -/
def obsSignal (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (k : Fin K) (ω : Ω) : ObsIdx cfg k → ℂ :=
  (liftMatrix cfg P k)ᴴ *ᵥ sig.centralSignal ω

/-- Linear estimate $\widehat{\mathbf{d}}_k(\omega) = \mathbf{W}^{\mathrm{H}} \mathbf{y}(\omega)$
produced by a network-wide filter $\mathbf{W}$. -/
def applyCentralFilter (W : Matrix (SensorIdx cfg) (Fin cfg.D) ℂ) (ω : Ω) : Fin cfg.D → ℂ :=
  Wᴴ *ᵥ sig.centralSignal ω

/-- Linear estimate
$\widehat{\mathbf{d}}_k(\omega) = \tilde{\mathbf{W}}_k^{\mathrm{H}} \tilde{\mathbf{y}}_k(\omega)$
produced by a dMWF estimation filter $\tilde{\mathbf{W}}_k$. -/
def applyEstFilter {k : Fin K}
    (P : ∀ q : Fin K, Matrix (Fin (cfg.M q)) (Fin (numShared cfg q)) ℂ)
    (Wtilde : Matrix (ObsIdx cfg k) (Fin cfg.D) ℂ) (ω : Ω) : Fin cfg.D → ℂ :=
  Wtildeᴴ *ᵥ sig.obsSignal P k ω

end SignalRealization

end Papers.arxiv_2603_09735
