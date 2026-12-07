module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keziban Saloglu, Ehsan Taheri,
   "Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional
   Trajectories", arXiv:2501.01583 (v1), https://arxiv.org/abs/2501.01583v1. Original paper
   copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Kepler.Elliptic

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Multi-Impulse 3D Base Trajectories and Multi-Anchor Keplerian Chains

Formalization of the foundational 3D impulsive trajectory and multi-anchor base chain carriers of
Sections I, II, part of III.B (`TOF_p`), and Section V of Keziban Saloglu and Ehsan Taheri,
*"Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional
Trajectories"* (`arXiv:2501.01583v1`), under standard Lean axioms.

## Main declarations

- `ImpulsiveKeplerTrajectory`, `IsImpulsiveKeplerTrajectory`, `IsPhaseFreeTransfer`,
  `IsTimeFixedRendezvous`, `phaseFreeLowerBound_le_timeFixedRendezvous`: piecewise 3D Keplerian
  impulsive trajectories, phase-free transfers, time-fixed rendezvous maneuvers, and the
  lower-bound optimality certificate.
- `sphericalAnchorPos`, `norm_sphericalAnchorPos`, `exists_sphericalAnchorPos`, `yzMirrorEquiv`,
  `ImpulsiveKeplerTrajectory.yzMirror`, `totalImpulse_yzMirror`: spherical midcourse anchor
  coordinates and $y$-$z$ plane mirror symmetry.
- `BaseAnchorChain`, `IsBoundKeplerChain`, `TwoImpulseBaseTrajectory`, `ThreeImpulseBaseTrajectory`,
  `BaseAnchorChain.toImpulsiveTrajectory`: unified multi-anchor base trajectory chains, bound
  3D Keplerian chain invariants, and global-time trajectory assembly.

## Source correspondence

From `arXiv:2501.01583v1`:
- `Methods.tex` Eqs. `\eqref{eq:biimpopt}` (1), `\eqref{eq:Tava2imp}` (2),
  `\eqref{eq:threeimpopt}` (7), `\eqref{eq:Tava3imp0}` (8), and line 232 (Eq. (12), `TOF_p`):
  `ImpulsiveKeplerTrajectory`, `BaseAnchorChain`, `TwoImpulseBaseTrajectory`,
  `ThreeImpulseBaseTrajectory`, `availableTOF`, `phasingAvailableTOF`.
- `Methods.tex` Sec. II (line 75) & `Discussion.tex` Sec. V.B (line 67 Remark):
  `sphericalAnchorPos`, `yzMirrorEquiv`, `ImpulsiveKeplerTrajectory.yzMirror`,
  `totalImpulse_yzMirror`.
- `Methods.tex` Sec. II.A (line 155) & `Discussion.tex` Sec. V.A (lines 41–43):
  `phaseFreeLowerBound_le_timeFixedRendezvous`.

## Formalization notes

None in this module (see `Papers/arxiv_2501_01583/README.md` for compiled-source discrepancy
analyses in Sections I.B, III, III.B, and the Appendix).
-/

public section

namespace Papers.arxiv_2501_01583

open scoped InnerProductSpace BigOperators

private lemma deriv_shift_sub (r : ℝ → EuclideanSpace ℝ (Fin 3)) (c t : ℝ) :
    deriv (fun u ↦ r (u - c)) t = deriv r (t - c) := by
  simpa only [sub_eq_add_neg] using deriv_comp_add_const r (-c) t

/-! ### Multi-impulse three-dimensional Keplerian trajectories -/

/-- Piecewise three-dimensional trajectory with `m` impulsive velocity discontinuities at interior
switching instants `times 1, ..., times m` between `times 0` and `times (m + 1)`. -/
@[ext]
structure ImpulsiveKeplerTrajectory (m : ℕ) where
  /-- Ordered switching instants $t_0 \le t_1 \le \dots \le t_{m+1}$. -/
  times : Fin (m + 2) → ℝ
  /-- Smooth coasting arcs on the $m + 1$ subintervals $[t_j, t_{j+1}]$. -/
  arcs : Fin (m + 1) → ℝ → EuclideanSpace ℝ (Fin 3)

/-- Physical validity of a multi-impulse 3D Keplerian trajectory for gravitational parameter `mu`.
-/
def IsImpulsiveKeplerTrajectory (mu : ℝ) {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) : Prop :=
  Monotone traj.times ∧
    (∀ j : Fin (m + 1), Dynamics.IsKeplerSolutionOn mu (traj.arcs j)
      (Set.Icc (traj.times j.castSucc) (traj.times j.succ))) ∧
    (∀ i : Fin m, traj.arcs i.castSucc (traj.times i.succ.castSucc) =
      traj.arcs i.succ (traj.times i.succ.castSucc))

lemma isImpulsiveKeplerTrajectory_def (mu : ℝ) {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    IsImpulsiveKeplerTrajectory mu traj = (Monotone traj.times ∧
      (∀ j : Fin (m + 1), Dynamics.IsKeplerSolutionOn mu (traj.arcs j)
        (Set.Icc (traj.times j.castSucc) (traj.times j.succ))) ∧
      (∀ i : Fin m, traj.arcs i.castSucc (traj.times i.succ.castSucc) =
        traj.arcs i.succ (traj.times i.succ.castSucc))) := by rfl

@[simp, grind =] lemma isImpulsiveKeplerTrajectory_iff {mu : ℝ} {m : ℕ}
    {traj : ImpulsiveKeplerTrajectory m} : IsImpulsiveKeplerTrajectory mu traj ↔
      Monotone traj.times ∧ (∀ j : Fin (m + 1), Dynamics.IsKeplerSolutionOn mu (traj.arcs j)
        (Set.Icc (traj.times j.castSucc) (traj.times j.succ))) ∧
      (∀ i : Fin m, traj.arcs i.castSucc (traj.times i.succ.castSucc) =
        traj.arcs i.succ (traj.times i.succ.castSucc)) := by rfl

namespace ImpulsiveKeplerTrajectory

/-- Initial departure epoch $t_0$ of `traj`. -/
def departureTime {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) : ℝ := traj.times 0
lemma departureTime_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    traj.departureTime = traj.times 0 := by rfl

/-- Final arrival epoch $t_{m+1}$ of `traj`. -/
def arrivalTime {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) : ℝ := traj.times (Fin.last (m + 1))
lemma arrivalTime_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    traj.arrivalTime = traj.times (Fin.last (m + 1)) := by rfl

/-- Total mission duration $t_{m+1} - t_0$ of `traj`. -/
def missionDuration {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) : ℝ :=
  traj.arrivalTime - traj.departureTime
lemma missionDuration_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    traj.missionDuration = traj.arrivalTime - traj.departureTime := by rfl

/-- Initial 3D position vector at `departureTime`. -/
def departurePos {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) : EuclideanSpace ℝ (Fin 3) :=
  traj.arcs 0 (traj.times 0)
@[simp, grind =] lemma departurePos_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    traj.departurePos = traj.arcs 0 (traj.times 0) := by rfl

/-- Initial 3D velocity vector immediately prior to any impulse at `departureTime`. -/
noncomputable def departureVel {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    EuclideanSpace ℝ (Fin 3) := deriv (traj.arcs 0) (traj.times 0)
@[simp, grind =] lemma departureVel_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    traj.departureVel = deriv (traj.arcs 0) (traj.times 0) := by rfl

/-- Terminal 3D position vector at `arrivalTime`. -/
def arrivalPos {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) : EuclideanSpace ℝ (Fin 3) :=
  traj.arcs (Fin.last m) (traj.times (Fin.last (m + 1)))
@[simp, grind =] lemma arrivalPos_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    traj.arrivalPos = traj.arcs (Fin.last m) (traj.times (Fin.last (m + 1))) := by rfl

/-- Terminal 3D velocity vector on the final coast segment at `arrivalTime`. -/
noncomputable def arrivalVel {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    EuclideanSpace ℝ (Fin 3) := deriv (traj.arcs (Fin.last m)) (traj.times (Fin.last (m + 1)))
@[simp, grind =] lemma arrivalVel_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    traj.arrivalVel = deriv (traj.arcs (Fin.last m)) (traj.times (Fin.last (m + 1))) := by rfl

/-- Three-dimensional position of the `i`-th impulse switching instant. -/
def impulseAnchorPos {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) (i : Fin m) :
    EuclideanSpace ℝ (Fin 3) := traj.arcs i.castSucc (traj.times i.succ.castSucc)
@[simp, grind =] lemma impulseAnchorPos_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m)
    (i : Fin m) : traj.impulseAnchorPos i = traj.arcs i.castSucc (traj.times i.succ.castSucc) := by
  rfl

/-- Impulsive velocity jump $\Delta \bm{v}_i = \dot{\bm{r}}_{i+1}(t_{i+1}) -
\dot{\bm{r}}_i(t_{i+1})$ at switching index `i`. -/
noncomputable def impulseVector {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) (i : Fin m) :
    EuclideanSpace ℝ (Fin 3) :=
  deriv (traj.arcs i.succ) (traj.times i.succ.castSucc) -
    deriv (traj.arcs i.castSucc) (traj.times i.succ.castSucc)
lemma impulseVector_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) (i : Fin m) :
    traj.impulseVector i = deriv (traj.arcs i.succ) (traj.times i.succ.castSucc) -
      deriv (traj.arcs i.castSucc) (traj.times i.succ.castSucc) := by rfl

/-- Total velocity impulse $\Delta v_{\mathrm{total}} = \sum_{i=1}^m \|\Delta \bm{v}_i\|$. -/
noncomputable def totalImpulse {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) : ℝ :=
  ∑ i : Fin m, ‖traj.impulseVector i‖
lemma totalImpulse_def {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    traj.totalImpulse = ∑ i : Fin m, ‖traj.impulseVector i‖ := by rfl

end ImpulsiveKeplerTrajectory

export ImpulsiveKeplerTrajectory
  (departureTime arrivalTime missionDuration departurePos departureVel arrivalPos arrivalVel
    impulseAnchorPos impulseVector totalImpulse departureTime_def arrivalTime_def
    missionDuration_def departurePos_def departureVel_def arrivalPos_def arrivalVel_def
    impulseAnchorPos_def impulseVector_def totalImpulse_def)

/-- Nonnegativity of `totalImpulse` for any `ImpulsiveKeplerTrajectory`. -/
theorem totalImpulse_nonneg {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    0 ≤ traj.totalImpulse := Finset.sum_nonneg fun i _ ↦ norm_nonneg (traj.impulseVector i)

/-- Single-impulse thruster bound $\|\Delta \bm{v}_i\| \le \Delta v_{\max}$ across all switching
instants. -/
def IsWithinImpulseBound (dvMax : ℝ) {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) : Prop :=
  ∀ i : Fin m, ‖impulseVector traj i‖ ≤ dvMax
lemma isWithinImpulseBound_def (dvMax : ℝ) {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    IsWithinImpulseBound dvMax traj = ∀ i : Fin m, ‖impulseVector traj i‖ ≤ dvMax := by rfl
@[simp, grind =] lemma isWithinImpulseBound_iff {dvMax : ℝ} {m : ℕ}
    {traj : ImpulsiveKeplerTrajectory m} :
    IsWithinImpulseBound dvMax traj ↔ ∀ i : Fin m, ‖impulseVector traj i‖ ≤ dvMax := by rfl

/-- Phase-free orbital transfer matching the state of initial orbit `r₀` at some parameter `s₀`
and target orbit `r_f` at some parameter `s_f`. -/
def IsPhaseFreeTransfer (mu : ℝ) (r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)) {m : ℕ}
    (traj : ImpulsiveKeplerTrajectory m) : Prop :=
  IsImpulsiveKeplerTrajectory mu traj ∧
    ∃ s₀ s_f : ℝ, traj.departurePos = r₀ s₀ ∧ traj.departureVel = deriv r₀ s₀ ∧
      traj.arrivalPos = r_f s_f ∧ traj.arrivalVel = deriv r_f s_f

lemma isPhaseFreeTransfer_def (mu : ℝ) (r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)) {m : ℕ}
    (traj : ImpulsiveKeplerTrajectory m) :
    IsPhaseFreeTransfer mu r₀ r_f traj =
      (IsImpulsiveKeplerTrajectory mu traj ∧
        ∃ s₀ s_f : ℝ, traj.departurePos = r₀ s₀ ∧ traj.departureVel = deriv r₀ s₀ ∧
          traj.arrivalPos = r_f s_f ∧ traj.arrivalVel = deriv r_f s_f) := by rfl

@[simp, grind =] lemma isPhaseFreeTransfer_iff {mu : ℝ} {r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {m : ℕ} {traj : ImpulsiveKeplerTrajectory m} :
    IsPhaseFreeTransfer mu r₀ r_f traj ↔
      IsImpulsiveKeplerTrajectory mu traj ∧
        ∃ s₀ s_f : ℝ, traj.departurePos = r₀ s₀ ∧ traj.departureVel = deriv r₀ s₀ ∧
          traj.arrivalPos = r_f s_f ∧ traj.arrivalVel = deriv r_f s_f := by rfl

/-- Time-fixed rendezvous maneuver matching `(r₀(t₀), r₀'(t₀))` at departure epoch `t₀` and
`(r_f(t_f), r_f'(t_f))` at arrival epoch `t_f`. -/
def IsTimeFixedRendezvous (mu : ℝ) (r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ t_f : ℝ) {m : ℕ}
    (traj : ImpulsiveKeplerTrajectory m) : Prop :=
  IsImpulsiveKeplerTrajectory mu traj ∧ traj.departureTime = t₀ ∧ traj.arrivalTime = t_f ∧
    traj.departurePos = r₀ t₀ ∧ traj.departureVel = deriv r₀ t₀ ∧
    traj.arrivalPos = r_f t_f ∧ traj.arrivalVel = deriv r_f t_f

lemma isTimeFixedRendezvous_def (mu : ℝ) (r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ t_f : ℝ)
    {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    IsTimeFixedRendezvous mu r₀ r_f t₀ t_f traj =
      (IsImpulsiveKeplerTrajectory mu traj ∧ traj.departureTime = t₀ ∧ traj.arrivalTime = t_f ∧
        traj.departurePos = r₀ t₀ ∧ traj.departureVel = deriv r₀ t₀ ∧
        traj.arrivalPos = r_f t_f ∧ traj.arrivalVel = deriv r_f t_f) := by rfl

@[simp, grind =] lemma isTimeFixedRendezvous_iff {mu : ℝ}
    {r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f : ℝ} {m : ℕ}
    {traj : ImpulsiveKeplerTrajectory m} :
    IsTimeFixedRendezvous mu r₀ r_f t₀ t_f traj ↔
      IsImpulsiveKeplerTrajectory mu traj ∧ traj.departureTime = t₀ ∧ traj.arrivalTime = t_f ∧
        traj.departurePos = r₀ t₀ ∧ traj.departureVel = deriv r₀ t₀ ∧
        traj.arrivalPos = r_f t_f ∧ traj.arrivalVel = deriv r_f t_f := by rfl

/-- Every time-fixed rendezvous maneuver is in particular a phase-free orbital transfer. -/
theorem IsTimeFixedRendezvous.isPhaseFreeTransfer {mu : ℝ}
    {r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f : ℝ} {m : ℕ}
    {traj : ImpulsiveKeplerTrajectory m} (h : IsTimeFixedRendezvous mu r₀ r_f t₀ t_f traj) :
    IsPhaseFreeTransfer mu r₀ r_f traj := by
  rcases h with ⟨hK, _, _, hdp, hdv, hap, hav⟩; exact ⟨hK, t₀, t_f, hdp, hdv, hap, hav⟩

/-- **Phase-free lower-bound optimality certificate**: any uniform lower bound `dvMin` on the
total impulse of phase-free transfers between `r₀` and `r_f` bounds from below the total impulse of
every time-fixed rendezvous maneuver between `r₀` at `t₀` and `r_f` at `t_f`. -/
theorem phaseFreeLowerBound_le_timeFixedRendezvous {mu dvMin : ℝ}
    {r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f : ℝ}
    (hLower : ∀ {n : ℕ} (tr : ImpulsiveKeplerTrajectory n),
      IsPhaseFreeTransfer mu r₀ r_f tr → dvMin ≤ tr.totalImpulse)
    {m : ℕ} {traj : ImpulsiveKeplerTrajectory m}
    (hFixed : IsTimeFixedRendezvous mu r₀ r_f t₀ t_f traj) :
    dvMin ≤ traj.totalImpulse := hLower traj hFixed.isPhaseFreeTransfer

/-! ### Spherical midcourse anchor parametrization and $y$-$z$ mirror symmetry -/

/-- Three-dimensional midcourse impulse position parameterized by radius `rMid`, azimuth `phi`,
and elevation `lam`. -/
noncomputable def sphericalAnchorPos (rMid phi lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![rMid * Real.cos lam * Real.cos phi, rMid * Real.cos lam * Real.sin phi, rMid * Real.sin lam]

lemma sphericalAnchorPos_def (rMid phi lam : ℝ) :
    sphericalAnchorPos rMid phi lam = WithLp.toLp 2
      ![rMid * Real.cos lam * Real.cos phi, rMid * Real.cos lam * Real.sin phi,
        rMid * Real.sin lam] := by rfl

private lemma norm_sq_euclidean3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

@[simp, grind =] theorem norm_sphericalAnchorPos {rMid : ℝ} (hr : 0 ≤ rMid) (phi lam : ℝ) :
    ‖sphericalAnchorPos rMid phi lam‖ = rMid := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [sphericalAnchorPos_def, norm_sq_euclidean3]; dsimp
  calc (rMid * Real.cos lam * Real.cos phi) ^ 2 + (rMid * Real.cos lam * Real.sin phi) ^ 2 +
        (rMid * Real.sin lam) ^ 2
      = rMid ^ 2 * (Real.cos lam ^ 2 * (Real.cos phi ^ 2 + Real.sin phi ^ 2) +
          Real.sin lam ^ 2) := by ring
    _ = rMid ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq, mul_one]

/-- Surjectivity of spherical midcourse coordinates onto `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_sphericalAnchorPos (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ phi lam : ℝ, sphericalAnchorPos ‖p‖ phi lam = p := by
  set x : ℝ := p.ofLp 0; set y : ℝ := p.ofLp 1; set z : ℝ := p.ofLp 2; set r : ℝ := ‖p‖
  have hp_eq : p = WithLp.toLp 2 ![x, y, z] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := norm_sq_euclidean3 p
  rcases eq_or_lt_of_le (norm_nonneg p) with hr0 | hr_pos
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, hr_sq, hr0]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, hr_sq, hr0]
    have hz0 : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, hr_sq, hr0]
    exact ⟨0, 0, by dsimp [r]; rw [← hr0, sphericalAnchorPos_def, hp_eq, hx0, hy0, hz0]; simp⟩
  · have hr_pos' : 0 < r := hr_pos; set ρ : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hz_le : (z / r) ^ 2 ≤ 1 := by rw [div_pow, div_le_one (sq_pos_of_pos hr_pos')]; nlinarith
    set lam : ℝ := Real.arcsin (z / r)
    have hsin_lam : r * Real.sin lam = z := by
      dsimp [lam]; rw [Real.sin_arcsin (by nlinarith) (by nlinarith), mul_div_cancel₀ _ hr_pos'.ne']
    have hcos_lam : r * Real.cos lam = ρ := by
      dsimp [lam]; rw [Real.cos_arcsin, show 1 - (z / r) ^ 2 = (ρ / r) ^ 2 by
        rw [div_pow, div_pow]; field_simp [hr_pos'.ne']; linarith [hr_sq, hρ_sq],
        Real.sqrt_sq (div_nonneg hρ_nn hr_pos'.le), mul_div_cancel₀ _ hr_pos'.ne']
    rcases eq_or_lt_of_le hρ_nn with hρ0 | hρ_pos
    · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, hρ_sq, hρ0]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, hρ_sq, hρ0]
      exact ⟨0, lam, by
        rw [sphericalAnchorPos_def, hp_eq, hcos_lam, hsin_lam, ← hρ0, hx0, hy0]; simp⟩
    · have hx_le : (x / ρ) ^ 2 ≤ 1 := by rw [div_pow, div_le_one (sq_pos_of_pos hρ_pos)]; nlinarith
      have hy_sq : 1 - (x / ρ) ^ 2 = (y / ρ) ^ 2 := by
        rw [div_pow, div_pow]; field_simp [hρ_pos.ne']; linarith [hρ_sq]
      by_cases hy : 0 ≤ y
      · refine ⟨Real.arccos (x / ρ), lam, ?_⟩
        rw [sphericalAnchorPos_def, hp_eq, hcos_lam, hsin_lam,
          Real.cos_arccos (by nlinarith) (by nlinarith), Real.sin_arccos, hy_sq,
          Real.sqrt_sq (div_nonneg hy hρ_pos.le), mul_div_cancel₀ _ hρ_pos.ne',
          mul_div_cancel₀ _ hρ_pos.ne']
      · push Not at hy; refine ⟨-Real.arccos (x / ρ), lam, ?_⟩
        rw [sphericalAnchorPos_def, hp_eq, hcos_lam, hsin_lam, Real.cos_neg, Real.sin_neg,
          Real.cos_arccos (by nlinarith) (by nlinarith), Real.sin_arccos, hy_sq,
          Real.sqrt_sq_eq_abs, abs_of_neg (div_neg_of_neg_of_pos hy hρ_pos), neg_neg,
          mul_div_cancel₀ _ hρ_pos.ne', mul_div_cancel₀ _ hρ_pos.ne']

private noncomputable def yzMirrorLinearMap :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2 ![-v.ofLp 0, v.ofLp 1, v.ofLp 2]
  map_add' u v := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

/-- Orthogonal reflection across the $y$-$z$ plane $(x, y, z) \mapsto (-x, y, z)$. -/
noncomputable def yzMirrorEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv := LinearEquiv.ofInvolutive yzMirrorLinearMap fun v ↦ by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [yzMirrorLinearMap]
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_euclidean3, norm_sq_euclidean3]; simp [yzMirrorLinearMap]

@[simp, grind =] lemma yzMirrorEquiv_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    (yzMirrorEquiv v).ofLp 0 = -v.ofLp 0 := by rfl
@[simp, grind =] lemma yzMirrorEquiv_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    (yzMirrorEquiv v).ofLp 1 = v.ofLp 1 := by rfl
@[simp, grind =] lemma yzMirrorEquiv_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    (yzMirrorEquiv v).ofLp 2 = v.ofLp 2 := by rfl
@[simp, grind =] lemma yzMirrorEquiv_involutive (v : EuclideanSpace ℝ (Fin 3)) :
    yzMirrorEquiv (yzMirrorEquiv v) = v := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

private lemma deriv_comp_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (r : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : deriv (fun u ↦ U (r u)) s = U (deriv r s) := by
  change deriv (U.toContinuousLinearEquiv ∘ r) s = U.toContinuousLinearEquiv (deriv r s)
  rw [deriv, U.toContinuousLinearEquiv.comp_fderiv]; rfl

/-- Mirror image of a multi-impulse trajectory across the $y$-$z$ plane. -/
noncomputable def ImpulsiveKeplerTrajectory.yzMirror {m : ℕ}
    (traj : ImpulsiveKeplerTrajectory m) : ImpulsiveKeplerTrajectory m where
  times := traj.times
  arcs j t := yzMirrorEquiv (traj.arcs j t)

/-- Preservation of `IsImpulsiveKeplerTrajectory` under $y$-$z$ plane reflection. -/
theorem IsImpulsiveKeplerTrajectory.yzMirror {mu : ℝ} {m : ℕ}
    {traj : ImpulsiveKeplerTrajectory m} (h : IsImpulsiveKeplerTrajectory mu traj) :
    IsImpulsiveKeplerTrajectory mu traj.yzMirror :=
  ⟨h.1, fun j ↦ (h.2.1 j).comp_linearIsometryEquiv yzMirrorEquiv,
    fun i ↦ congrArg yzMirrorEquiv (h.2.2 i)⟩

@[simp, grind =] theorem impulseVector_yzMirror {m : ℕ} (traj : ImpulsiveKeplerTrajectory m)
    (i : Fin m) : traj.yzMirror.impulseVector i = yzMirrorEquiv (traj.impulseVector i) := by
  rw [impulseVector_def, impulseVector_def]; dsimp [ImpulsiveKeplerTrajectory.yzMirror]
  rw [deriv_comp_linearIsometryEquiv, deriv_comp_linearIsometryEquiv, map_sub]

/-- **Exact $\Delta v_{\mathrm{total}}$ invariance under $y$-$z$ mirror symmetry**: reflecting a
multi-impulse trajectory across the $y$-$z$ plane preserves `totalImpulse`. -/
@[simp, grind =] theorem totalImpulse_yzMirror {m : ℕ} (traj : ImpulsiveKeplerTrajectory m) :
    traj.yzMirror.totalImpulse = traj.totalImpulse := by
  rw [totalImpulse_def, totalImpulse_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [impulseVector_yzMirror, LinearIsometryEquiv.norm_map]

/-! ### Unified multi-anchor base trajectory chains and zero-impulse embedding -/

/-- Multi-anchor base trajectory chain with `n_i` impulse anchor positions separating `n_i + 1`
local-time Keplerian coast segments. -/
@[ext]
structure BaseAnchorChain (n_i : ℕ) where
  /-- Local-time Keplerian curves on the $n_i + 1$ coast segments. -/
  baseArcs : Fin (n_i + 1) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Coast durations $t_s \ge 0$ spent on each of the $n_i + 1$ base segments. -/
  segDurations : Fin (n_i + 1) → ℝ

namespace BaseAnchorChain

/-- Three-dimensional position of the `i`-th impulse anchor position along `chain`. -/
def anchorPos {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) : EuclideanSpace ℝ (Fin 3) :=
  chain.baseArcs i.castSucc (chain.segDurations i.castSucc)
lemma anchorPos_def {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    chain.anchorPos i = chain.baseArcs i.castSucc (chain.segDurations i.castSucc) := by rfl

/-- Incoming velocity $\bm{v}_{\mathrm{in},i}$ at the `i`-th impulse anchor position. -/
noncomputable def velIn {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    EuclideanSpace ℝ (Fin 3) := deriv (chain.baseArcs i.castSucc) (chain.segDurations i.castSucc)
lemma velIn_def {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    chain.velIn i = deriv (chain.baseArcs i.castSucc) (chain.segDurations i.castSucc) := by rfl

/-- Outgoing velocity $\bm{v}_{\mathrm{out},i}$ at the `i`-th impulse anchor position. -/
noncomputable def velOut {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    EuclideanSpace ℝ (Fin 3) := deriv (chain.baseArcs i.succ) 0
lemma velOut_def {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    chain.velOut i = deriv (chain.baseArcs i.succ) 0 := by rfl

/-- Base impulse vector $\Delta \bm{v}_i = \bm{v}_{\mathrm{out},i} - \bm{v}_{\mathrm{in},i}$ at
anchor `i`. -/
noncomputable def anchorDeltaV {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    EuclideanSpace ℝ (Fin 3) := chain.velOut i - chain.velIn i
lemma anchorDeltaV_def {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    chain.anchorDeltaV i = chain.velOut i - chain.velIn i := by rfl

@[simp, grind =] lemma velIn_add_anchorDeltaV {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (i : Fin n_i) : chain.velIn i + chain.anchorDeltaV i = chain.velOut i := by
  rw [anchorDeltaV_def, add_sub_cancel]

/-- Total base impulse $\Delta v_{\mathrm{total}} = \sum_{i=1}^{n_i} \|\Delta \bm{v}_i\|$ of
`chain`. -/
noncomputable def chainTotalImpulse {n_i : ℕ} (chain : BaseAnchorChain n_i) : ℝ :=
  ∑ i : Fin n_i, ‖chain.anchorDeltaV i‖
lemma chainTotalImpulse_def {n_i : ℕ} (chain : BaseAnchorChain n_i) :
    chain.chainTotalImpulse = ∑ i : Fin n_i, ‖chain.anchorDeltaV i‖ := by rfl

/-- Keplerian orbital period of coast segment `s` for gravitational parameter `mu`. -/
noncomputable def segPeriod (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (s : Fin (n_i + 1)) : ℝ :=
  Dynamics.keplerStatePeriod mu (chain.baseArcs s 0) (deriv (chain.baseArcs s) 0)
lemma segPeriod_def (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) (s : Fin (n_i + 1)) :
    chain.segPeriod mu s =
      Dynamics.keplerStatePeriod mu (chain.baseArcs s 0) (deriv (chain.baseArcs s) 0) := by rfl

/-- Orbital period $T_0$ of the initial departure segment `0`. -/
noncomputable def initialPeriod (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) : ℝ :=
  chain.segPeriod mu 0
lemma initialPeriod_def (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) :
    chain.initialPeriod mu = chain.segPeriod mu 0 := by rfl

/-- Orbital period $T_f$ of the final arrival segment `Fin.last n_i`. -/
noncomputable def targetPeriod (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) : ℝ :=
  chain.segPeriod mu (Fin.last n_i)
lemma targetPeriod_def (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) :
    chain.targetPeriod mu = chain.segPeriod mu (Fin.last n_i) := by rfl

/-- Total coast duration $\sum_{s=0}^{n_i} t_s$ spent along the base segments of `chain`. -/
def baseCoastTime {n_i : ℕ} (chain : BaseAnchorChain n_i) : ℝ :=
  ∑ s : Fin (n_i + 1), chain.segDurations s
lemma baseCoastTime_def {n_i : ℕ} (chain : BaseAnchorChain n_i) :
    chain.baseCoastTime = ∑ s : Fin (n_i + 1), chain.segDurations s := by rfl

/-- Available time of flight $TOF = \text{missionTime} - t_{\mathrm{coast}}$ remaining after
subtracting `baseCoastTime`. -/
def availableTOF {n_i : ℕ} (chain : BaseAnchorChain n_i) (missionTime : ℝ) : ℝ :=
  missionTime - chain.baseCoastTime
lemma availableTOF_def {n_i : ℕ} (chain : BaseAnchorChain n_i) (missionTime : ℝ) :
    chain.availableTOF missionTime = missionTime - chain.baseCoastTime := by rfl

/-- Phasing-only available time of flight $TOF_p$ remaining after subtracting full base-segment
revolutions `extraRevs` from `availableTOF`. -/
noncomputable def phasingAvailableTOF (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (missionTime : ℝ) (extraRevs : Fin (n_i + 1) → ℕ) : ℝ :=
  chain.availableTOF missionTime - ∑ s : Fin (n_i + 1), (extraRevs s : ℝ) * chain.segPeriod mu s
lemma phasingAvailableTOF_def (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (missionTime : ℝ) (extraRevs : Fin (n_i + 1) → ℕ) :
    chain.phasingAvailableTOF mu missionTime extraRevs = chain.availableTOF missionTime -
      ∑ s : Fin (n_i + 1), (extraRevs s : ℝ) * chain.segPeriod mu s := by rfl

/-- Intermediate phasing orbital period $T_i(\alpha) = T_\mu(\bm{r}_i, \bm{v}_{\mathrm{in},i} +
\alpha \Delta \bm{v}_i)$ at anchor `i` for impulse ratio `α`. -/
noncomputable def anchorPeriodAt (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i)
    (α : ℝ) : ℝ :=
  Dynamics.keplerStatePeriod mu (chain.anchorPos i) (chain.velIn i + α • chain.anchorDeltaV i)
lemma anchorPeriodAt_def (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) (α : ℝ) :
    chain.anchorPeriodAt mu i α = Dynamics.keplerStatePeriod mu (chain.anchorPos i)
      (chain.velIn i + α • chain.anchorDeltaV i) := by rfl

/-- Pre-impulse orbital period $T_i(0) = T_\mu(\bm{r}_i, \bm{v}_{\mathrm{in},i})$ at anchor `i`. -/
noncomputable def anchorPeriodZero (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (i : Fin n_i) : ℝ := Dynamics.keplerStatePeriod mu (chain.anchorPos i) (chain.velIn i)
lemma anchorPeriodZero_def (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    chain.anchorPeriodZero mu i =
      Dynamics.keplerStatePeriod mu (chain.anchorPos i) (chain.velIn i) := by rfl

/-- Post-impulse orbital period $T_i(1) = T_\mu(\bm{r}_i, \bm{v}_{\mathrm{out},i})$ at anchor `i`.
-/
noncomputable def anchorPeriodOne (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (i : Fin n_i) : ℝ := Dynamics.keplerStatePeriod mu (chain.anchorPos i) (chain.velOut i)
lemma anchorPeriodOne_def (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    chain.anchorPeriodOne mu i =
      Dynamics.keplerStatePeriod mu (chain.anchorPos i) (chain.velOut i) := by rfl

@[simp, grind =] lemma anchorPeriodAt_zero (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (i : Fin n_i) : chain.anchorPeriodAt mu i 0 = chain.anchorPeriodZero mu i := by
  rw [anchorPeriodAt_def, zero_smul, add_zero, anchorPeriodZero_def]

@[simp, grind =] lemma anchorPeriodAt_one (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (i : Fin n_i) : chain.anchorPeriodAt mu i 1 = chain.anchorPeriodOne mu i := by
  rw [anchorPeriodAt_def, one_smul, velIn_add_anchorDeltaV, anchorPeriodOne_def]

/-- Lower endpoint period bound $\min(T_i(0), T_i(1))$ at anchor `i`. -/
noncomputable def anchorPeriodMin (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (i : Fin n_i) : ℝ := min (chain.anchorPeriodZero mu i) (chain.anchorPeriodOne mu i)
lemma anchorPeriodMin_def (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    chain.anchorPeriodMin mu i =
      min (chain.anchorPeriodZero mu i) (chain.anchorPeriodOne mu i) := by rfl

/-- Upper endpoint period bound $\max(T_i(0), T_i(1))$ at anchor `i`. -/
noncomputable def anchorPeriodMax (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (i : Fin n_i) : ℝ := max (chain.anchorPeriodZero mu i) (chain.anchorPeriodOne mu i)
lemma anchorPeriodMax_def (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    chain.anchorPeriodMax mu i =
      max (chain.anchorPeriodZero mu i) (chain.anchorPeriodOne mu i) := by rfl

end BaseAnchorChain

export BaseAnchorChain
  (anchorPos velIn velOut anchorDeltaV chainTotalImpulse segPeriod initialPeriod targetPeriod
    baseCoastTime availableTOF phasingAvailableTOF anchorPeriodAt anchorPeriodZero anchorPeriodOne
    anchorPeriodMin anchorPeriodMax anchorPos_def velIn_def velOut_def anchorDeltaV_def
    velIn_add_anchorDeltaV chainTotalImpulse_def segPeriod_def initialPeriod_def targetPeriod_def
    baseCoastTime_def availableTOF_def phasingAvailableTOF_def anchorPeriodAt_def
    anchorPeriodZero_def anchorPeriodOne_def anchorPeriodAt_zero anchorPeriodAt_one
    anchorPeriodMin_def anchorPeriodMax_def)

/-- Well-posedness predicate for a bound elliptic non-collinear multi-anchor Keplerian base chain.
-/
def IsBoundKeplerChain (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) : Prop :=
  0 < mu ∧ (∀ s : Fin (n_i + 1), 0 ≤ chain.segDurations s) ∧
    (∀ s : Fin (n_i + 1), Dynamics.IsKeplerSolutionOn mu (chain.baseArcs s) Set.univ) ∧
    (∀ s : Fin (n_i + 1),
      Dynamics.visVivaEnergy mu (chain.baseArcs s 0) (deriv (chain.baseArcs s) 0) < 0) ∧
    (∀ s : Fin (n_i + 1), LinearIndependent ℝ ![chain.baseArcs s 0, deriv (chain.baseArcs s) 0]) ∧
    (∀ s : Fin (n_i + 1), ∀ k : ℤ, ∀ t : ℝ,
      chain.baseArcs s (t + (k : ℝ) * chain.segPeriod mu s) = chain.baseArcs s t ∧
        deriv (chain.baseArcs s) (t + (k : ℝ) * chain.segPeriod mu s) =
          deriv (chain.baseArcs s) t) ∧
    (∀ i : Fin n_i,
      chain.baseArcs i.castSucc (chain.segDurations i.castSucc) = chain.baseArcs i.succ 0)

lemma isBoundKeplerChain_iff {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i} :
    IsBoundKeplerChain mu chain ↔
      0 < mu ∧ (∀ s : Fin (n_i + 1), 0 ≤ chain.segDurations s) ∧
        (∀ s : Fin (n_i + 1), Dynamics.IsKeplerSolutionOn mu (chain.baseArcs s) Set.univ) ∧
        (∀ s : Fin (n_i + 1),
          Dynamics.visVivaEnergy mu (chain.baseArcs s 0) (deriv (chain.baseArcs s) 0) < 0) ∧
        (∀ s : Fin (n_i + 1),
          LinearIndependent ℝ ![chain.baseArcs s 0, deriv (chain.baseArcs s) 0]) ∧
        (∀ s : Fin (n_i + 1), ∀ k : ℤ, ∀ t : ℝ,
          chain.baseArcs s (t + (k : ℝ) * chain.segPeriod mu s) = chain.baseArcs s t ∧
            deriv (chain.baseArcs s) (t + (k : ℝ) * chain.segPeriod mu s) =
              deriv (chain.baseArcs s) t) ∧
        (∀ i : Fin n_i,
          chain.baseArcs i.castSucc (chain.segDurations i.castSucc) = chain.baseArcs i.succ 0) := by
  rfl

namespace IsBoundKeplerChain

lemma mu_pos {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) : 0 < mu := h.1
lemma segDurations_nonneg {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (s : Fin (n_i + 1)) : 0 ≤ chain.segDurations s := h.2.1 s
lemma isKeplerSolutionOn {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (s : Fin (n_i + 1)) :
    Dynamics.IsKeplerSolutionOn mu (chain.baseArcs s) Set.univ := h.2.2.1 s
lemma visVivaEnergy_zero_neg {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (s : Fin (n_i + 1)) :
    Dynamics.visVivaEnergy mu (chain.baseArcs s 0) (deriv (chain.baseArcs s) 0) < 0 := h.2.2.2.1 s
lemma linearIndependent_zero {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (s : Fin (n_i + 1)) :
    LinearIndependent ℝ ![chain.baseArcs s 0, deriv (chain.baseArcs s) 0] := h.2.2.2.2.1 s
lemma periodic {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (s : Fin (n_i + 1)) (k : ℤ) (t : ℝ) :
    chain.baseArcs s (t + (k : ℝ) * chain.segPeriod mu s) = chain.baseArcs s t ∧
      deriv (chain.baseArcs s) (t + (k : ℝ) * chain.segPeriod mu s) =
        deriv (chain.baseArcs s) t := h.2.2.2.2.2.1 s k t
lemma junction_eq {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) :
    chain.baseArcs i.castSucc (chain.segDurations i.castSucc) = chain.baseArcs i.succ 0 :=
  h.2.2.2.2.2.2 i

/-- Strict positivity of every base-segment orbital period along a bound chain. -/
theorem segPeriod_pos {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (s : Fin (n_i + 1)) : 0 < chain.segPeriod mu s :=
  Dynamics.keplerStatePeriod_pos h.mu_pos (h.visVivaEnergy_zero_neg s)

/-- Strict positivity of `initialPeriod` along a bound chain. -/
theorem initialPeriod_pos {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) : 0 < chain.initialPeriod mu := h.segPeriod_pos 0

/-- Strict positivity of `targetPeriod` along a bound chain. -/
theorem targetPeriod_pos {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) : 0 < chain.targetPeriod mu := h.segPeriod_pos (Fin.last n_i)

/-- Linear independence of `(anchorPos i, velIn i)` at every anchor of a bound chain. -/
theorem linearIndependent_velIn {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) :
    LinearIndependent ℝ ![chain.anchorPos i, chain.velIn i] := by
  rw [anchorPos_def, velIn_def, ← Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent,
    (h.isKeplerSolutionOn i.castSucc).keplerAngularMomentumSq_eq_of_convex convex_univ
      (Set.mem_univ _) (Set.mem_univ 0),
    Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent]
  exact h.linearIndependent_zero i.castSucc

/-- Linear independence of `(anchorPos i, velOut i)` at every anchor of a bound chain. -/
theorem linearIndependent_velOut {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) :
    LinearIndependent ℝ ![chain.anchorPos i, chain.velOut i] := by
  rw [anchorPos_def, h.junction_eq i, velOut_def]; exact h.linearIndependent_zero i.succ

/-- Nonvanishing 3D pre-impulse angular momentum at every anchor of a bound chain. -/
theorem keplerAngularMomentum3D_velIn_ne_zero {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) :
    Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velIn i) ≠ 0 :=
  Dynamics.keplerAngularMomentum3D_ne_zero_iff_linearIndependent.mpr (h.linearIndependent_velIn i)

/-- Nonvanishing 3D post-impulse angular momentum at every anchor of a bound chain. -/
theorem keplerAngularMomentum3D_velOut_ne_zero {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) :
    Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velOut i) ≠ 0 :=
  Dynamics.keplerAngularMomentum3D_ne_zero_iff_linearIndependent.mpr (h.linearIndependent_velOut i)

/-- Bound negative vis-viva energy of incoming velocity at anchor `i`. -/
theorem visVivaEnergy_velIn_neg {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) :
    Dynamics.visVivaEnergy mu (chain.anchorPos i) (chain.velIn i) < 0 := by
  rw [anchorPos_def, velIn_def, (h.isKeplerSolutionOn i.castSucc).visVivaEnergy_eq_of_convex
    convex_univ (Set.mem_univ _) (Set.mem_univ 0)]
  exact h.visVivaEnergy_zero_neg i.castSucc

/-- Bound negative vis-viva energy of outgoing velocity at anchor `i`. -/
theorem visVivaEnergy_velOut_neg {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) :
    Dynamics.visVivaEnergy mu (chain.anchorPos i) (chain.velOut i) < 0 := by
  rw [anchorPos_def, h.junction_eq i, velOut_def]; exact h.visVivaEnergy_zero_neg i.succ

/-- Bound negative vis-viva energy along the collinear velocity segment `α ∈ [0, 1]` at anchor `i`.
-/
theorem visVivaEnergy_anchor_add_smul_neg {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Dynamics.visVivaEnergy mu (chain.anchorPos i)
      (chain.velIn i + α • chain.anchorDeltaV i) < 0 := by
  refine Dynamics.visVivaEnergy_add_smul_neg (h.visVivaEnergy_velIn_neg i) ?_ hα
  rw [velIn_add_anchorDeltaV]; exact h.visVivaEnergy_velOut_neg i

/-- Strict positivity of `anchorPeriodAt` for every `α ∈ [0, 1]` at anchor `i`. -/
theorem anchorPeriodAt_pos {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 < chain.anchorPeriodAt mu i α :=
  Dynamics.keplerStatePeriod_pos h.mu_pos (h.visVivaEnergy_anchor_add_smul_neg i hα)

/-- Pre-impulse period `anchorPeriodZero` equals incoming segment period `segPeriod i.castSucc`. -/
theorem anchorPeriodZero_eq_segPeriod {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) :
    chain.anchorPeriodZero mu i = chain.segPeriod mu i.castSucc := by
  rw [anchorPeriodZero_def, segPeriod_def, Dynamics.keplerStatePeriod_eq_iff_visVivaEnergy_eq
    h.mu_pos (h.visVivaEnergy_velIn_neg i) (h.visVivaEnergy_zero_neg i.castSucc),
    anchorPos_def, velIn_def]
  exact (h.isKeplerSolutionOn i.castSucc).visVivaEnergy_eq_of_convex convex_univ
    (Set.mem_univ _) (Set.mem_univ 0)

/-- At the first anchor `0`, `anchorPeriodZero` equals `initialPeriod`. -/
theorem anchorPeriodZero_zero_eq_initialPeriod {mu : ℝ} {m : ℕ}
    {chain : BaseAnchorChain (m + 1)} (h : IsBoundKeplerChain mu chain) :
    chain.anchorPeriodZero mu 0 = chain.initialPeriod mu := by
  rw [h.anchorPeriodZero_eq_segPeriod 0, initialPeriod_def]; rfl

/-- Post-impulse period `anchorPeriodOne` equals outgoing segment period `segPeriod i.succ`. -/
theorem anchorPeriodOne_eq_segPeriod {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (i : Fin n_i) :
    chain.anchorPeriodOne mu i = chain.segPeriod mu i.succ := by
  rw [anchorPeriodOne_def, anchorPos_def, h.junction_eq i, velOut_def, segPeriod_def]

/-- At the final anchor `Fin.last m`, `anchorPeriodOne` equals `targetPeriod`. -/
theorem anchorPeriodOne_last_eq_targetPeriod {mu : ℝ} {m : ℕ}
    {chain : BaseAnchorChain (m + 1)} (h : IsBoundKeplerChain mu chain) :
    chain.anchorPeriodOne mu (Fin.last m) = chain.targetPeriod mu := by
  rw [h.anchorPeriodOne_eq_segPeriod (Fin.last m), targetPeriod_def, Fin.succ_last]

/-- Period continuity `T_i(1) = T_{i+1}(0)` across consecutive anchors along a bound chain. -/
theorem anchorPeriodOne_eq_anchorPeriodZero_succ {mu : ℝ} {m : ℕ}
    {chain : BaseAnchorChain (m + 1)} (h : IsBoundKeplerChain mu chain) (i : Fin m) :
    chain.anchorPeriodOne mu i.castSucc = chain.anchorPeriodZero mu i.succ := by
  rw [h.anchorPeriodOne_eq_segPeriod i.castSucc, h.anchorPeriodZero_eq_segPeriod i.succ,
    Fin.succ_castSucc]

end IsBoundKeplerChain

/-- Mirror image of a multi-anchor base chain across the $y$-$z$ plane. -/
noncomputable def BaseAnchorChain.yzMirror {n_i : ℕ}
    (chain : BaseAnchorChain n_i) : BaseAnchorChain n_i where
  baseArcs s t := yzMirrorEquiv (chain.baseArcs s t)
  segDurations := chain.segDurations

/-- Preservation of `IsBoundKeplerChain` under $y$-$z$ plane reflection. -/
theorem IsBoundKeplerChain.yzMirror {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) : IsBoundKeplerChain mu chain.yzMirror := by
  have hper : ∀ s : Fin (n_i + 1), chain.yzMirror.segPeriod mu s = chain.segPeriod mu s := by
    intro s; rw [segPeriod_def, segPeriod_def]; dsimp [BaseAnchorChain.yzMirror]
    rw [deriv_comp_linearIsometryEquiv, ← LinearIsometryEquiv.coe_toLinearIsometry]
    exact Dynamics.keplerStatePeriod_linearIsometry yzMirrorEquiv.toLinearIsometry mu _ _
  refine ⟨h.mu_pos, h.segDurations_nonneg,
    fun s ↦ (h.isKeplerSolutionOn s).comp_linearIsometryEquiv yzMirrorEquiv,
    fun s ↦ ?_, fun s ↦ ?_, fun s k t ↦ ?_, fun i ↦ congrArg yzMirrorEquiv (h.junction_eq i)⟩
  · dsimp [BaseAnchorChain.yzMirror]; rw [deriv_comp_linearIsometryEquiv,
      ← LinearIsometryEquiv.coe_toLinearIsometry, Dynamics.visVivaEnergy_linearIsometry]
    exact h.visVivaEnergy_zero_neg s
  · dsimp [BaseAnchorChain.yzMirror]; rw [deriv_comp_linearIsometryEquiv,
      ← Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent,
      Dynamics.keplerAngularMomentumSq_linearIsometryEquiv,
      Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent]
    exact h.linearIndependent_zero s
  · rw [hper s]; dsimp [BaseAnchorChain.yzMirror]
    rw [deriv_comp_linearIsometryEquiv, deriv_comp_linearIsometryEquiv]
    exact ⟨congrArg yzMirrorEquiv (h.periodic s k t).1,
      congrArg yzMirrorEquiv (h.periodic s k t).2⟩

@[simp, grind =] theorem chainTotalImpulse_yzMirror {n_i : ℕ} (chain : BaseAnchorChain n_i) :
    chain.yzMirror.chainTotalImpulse = chain.chainTotalImpulse := by
  simp only [chainTotalImpulse_def, anchorDeltaV_def, velOut_def, velIn_def,
    BaseAnchorChain.yzMirror, deriv_comp_linearIsometryEquiv, ← map_sub,
    LinearIsometryEquiv.norm_map]

private def cumCoastTime (t₀ : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (k : Fin (n_i + 2)) : ℝ :=
  t₀ + ∑ s : Fin (n_i + 1), if s.val < k.val then chain.segDurations s else 0

private lemma cumCoastTime_zero (t₀ : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) :
    cumCoastTime t₀ chain 0 = t₀ := by simp [cumCoastTime]

private lemma cumCoastTime_last (t₀ : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i) :
    cumCoastTime t₀ chain (Fin.last (n_i + 1)) = t₀ + chain.baseCoastTime := by
  simp only [cumCoastTime, Fin.val_last, Fin.is_lt, ↓reduceIte, baseCoastTime_def]

private lemma cumCoastTime_succ (t₀ : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (j : Fin (n_i + 1)) :
    cumCoastTime t₀ chain j.succ = cumCoastTime t₀ chain j.castSucc + chain.segDurations j := by
  have hsplit : ∀ s : Fin (n_i + 1),
      (if s.val < j.succ.val then chain.segDurations s else 0) =
        (if s.val < j.castSucc.val then chain.segDurations s else 0) +
          (if s = j then chain.segDurations s else 0) := fun s ↦ by
    rw [Fin.val_succ, Fin.val_castSucc]; by_cases hsj : s = j
    · subst hsj; simp
    · have hne : s.val ≠ j.val := fun h ↦ hsj (Fin.ext h)
      simp [hsj, show s.val < j.val + 1 ↔ s.val < j.val by omega]
  simp only [cumCoastTime, funext hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]; ring

/-- Global-time `ImpulsiveKeplerTrajectory` assembled from a `BaseAnchorChain` starting at `t₀`. -/
noncomputable def BaseAnchorChain.toImpulsiveTrajectory (t₀ : ℝ) {n_i : ℕ}
    (chain : BaseAnchorChain n_i) : ImpulsiveKeplerTrajectory n_i where
  times := cumCoastTime t₀ chain
  arcs j t := chain.baseArcs j (t - cumCoastTime t₀ chain j.castSucc)

@[simp, grind =] theorem departureTime_toImpulsiveTrajectory (t₀ : ℝ) {n_i : ℕ}
    (chain : BaseAnchorChain n_i) : (chain.toImpulsiveTrajectory t₀).departureTime = t₀ :=
  cumCoastTime_zero t₀ chain

@[simp, grind =] theorem arrivalTime_toImpulsiveTrajectory (t₀ : ℝ) {n_i : ℕ}
    (chain : BaseAnchorChain n_i) :
    (chain.toImpulsiveTrajectory t₀).arrivalTime = t₀ + chain.baseCoastTime :=
  cumCoastTime_last t₀ chain

@[simp, grind =] theorem missionDuration_toImpulsiveTrajectory (t₀ : ℝ) {n_i : ℕ}
    (chain : BaseAnchorChain n_i) :
    (chain.toImpulsiveTrajectory t₀).missionDuration = chain.baseCoastTime := by
  rw [missionDuration_def, arrivalTime_toImpulsiveTrajectory, departureTime_toImpulsiveTrajectory,
    add_sub_cancel_left]

@[simp, grind =] theorem impulseVector_toImpulsiveTrajectory (t₀ : ℝ) {n_i : ℕ}
    (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    (chain.toImpulsiveTrajectory t₀).impulseVector i = chain.anchorDeltaV i := by
  rw [impulseVector_def, anchorDeltaV_def, velOut_def, velIn_def]
  dsimp [BaseAnchorChain.toImpulsiveTrajectory]
  rw [deriv_shift_sub, deriv_shift_sub, sub_self, cumCoastTime_succ, add_sub_cancel_left]

@[simp, grind =] theorem totalImpulse_toImpulsiveTrajectory (t₀ : ℝ) {n_i : ℕ}
    (chain : BaseAnchorChain n_i) :
    (chain.toImpulsiveTrajectory t₀).totalImpulse = chain.chainTotalImpulse := by
  simp only [totalImpulse_def, chainTotalImpulse_def, impulseVector_toImpulsiveTrajectory]

/-- Any `IsBoundKeplerChain` assembles via `toImpulsiveTrajectory` into a valid
`IsImpulsiveKeplerTrajectory`. -/
theorem IsBoundKeplerChain.isImpulsiveKeplerTrajectory_toImpulsiveTrajectory {mu : ℝ} {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain) (t₀ : ℝ) :
    IsImpulsiveKeplerTrajectory mu (chain.toImpulsiveTrajectory t₀) := by
  refine ⟨Fin.monotone_iff_le_succ.mpr fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · dsimp [BaseAnchorChain.toImpulsiveTrajectory]; rw [cumCoastTime_succ]
    linarith [h.segDurations_nonneg j]
  · dsimp [BaseAnchorChain.toImpulsiveTrajectory]
    have hshift := (h.isKeplerSolutionOn j).shift (-cumCoastTime t₀ chain j.castSucc)
    rw [show (fun t ↦ chain.baseArcs j (t - cumCoastTime t₀ chain j.castSucc)) =
      fun t ↦ chain.baseArcs j (t + -cumCoastTime t₀ chain j.castSucc) by
        funext t; rw [sub_eq_add_neg]]
    exact hshift.mono fun _ _ ↦ Set.mem_univ _
  · dsimp [BaseAnchorChain.toImpulsiveTrajectory]
    rw [sub_self, cumCoastTime_succ, add_sub_cancel_left]; exact h.junction_eq i

/-- When `t_f - t₀ = chain.baseCoastTime` and terminal states match `(r₀, r_f)`,
`chain.toImpulsiveTrajectory t₀` satisfies `IsTimeFixedRendezvous`. -/
theorem IsBoundKeplerChain.isTimeFixedRendezvous_toImpulsiveTrajectory {mu : ℝ} {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain)
    {r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f : ℝ} (ht : t_f - t₀ = chain.baseCoastTime)
    (hr₀ : chain.baseArcs 0 0 = r₀ t₀) (hv₀ : deriv (chain.baseArcs 0) 0 = deriv r₀ t₀)
    (hrf : chain.baseArcs (Fin.last n_i) (chain.segDurations (Fin.last n_i)) = r_f t_f)
    (hvf : deriv (chain.baseArcs (Fin.last n_i)) (chain.segDurations (Fin.last n_i)) =
      deriv r_f t_f) :
    IsTimeFixedRendezvous mu r₀ r_f t₀ t_f (chain.toImpulsiveTrajectory t₀) := by
  have hsub_last : cumCoastTime t₀ chain (Fin.last (n_i + 1)) -
      cumCoastTime t₀ chain (Fin.last n_i).castSucc = chain.segDurations (Fin.last n_i) := by
    rw [← Fin.succ_last n_i, cumCoastTime_succ, add_sub_cancel_left]
  refine ⟨h.isImpulsiveKeplerTrajectory_toImpulsiveTrajectory t₀,
    departureTime_toImpulsiveTrajectory t₀ chain,
    by rw [arrivalTime_toImpulsiveTrajectory]; linarith,
    by simp [BaseAnchorChain.toImpulsiveTrajectory, cumCoastTime_zero, hr₀], ?_,
    by dsimp [arrivalPos, BaseAnchorChain.toImpulsiveTrajectory]; rwa [hsub_last],
    by dsimp [arrivalVel, BaseAnchorChain.toImpulsiveTrajectory]; rwa [deriv_shift_sub, hsub_last]⟩
  dsimp [departureVel, BaseAnchorChain.toImpulsiveTrajectory]
  rw [cumCoastTime_zero, deriv_shift_sub, sub_self, hv₀]

/-- Two-impulse base trajectory specialization (`BaseAnchorChain 2`). -/
abbrev TwoImpulseBaseTrajectory : Type := BaseAnchorChain 2

/-- Constructor assembling a `TwoImpulseBaseTrajectory` from three coast arcs and durations. -/
def mkTwoImpulseBase (r₀ r_pf r_f : ℝ → EuclideanSpace ℝ (Fin 3)) (t_c1 t_pf t_c2 : ℝ) :
    TwoImpulseBaseTrajectory :=
  { baseArcs := ![r₀, r_pf, r_f], segDurations := ![t_c1, t_pf, t_c2] }

@[simp, grind =] lemma mkTwoImpulseBase_baseArcs (r₀ r_pf r_f : ℝ → EuclideanSpace ℝ (Fin 3))
    (t_c1 t_pf t_c2 : ℝ) :
    (mkTwoImpulseBase r₀ r_pf r_f t_c1 t_pf t_c2).baseArcs = ![r₀, r_pf, r_f] := by rfl

@[simp, grind =] lemma mkTwoImpulseBase_segDurations (r₀ r_pf r_f : ℝ → EuclideanSpace ℝ (Fin 3))
    (t_c1 t_pf t_c2 : ℝ) :
    (mkTwoImpulseBase r₀ r_pf r_f t_c1 t_pf t_c2).segDurations = ![t_c1, t_pf, t_c2] := by rfl

/-- Explicit two-term expansion of `chainTotalImpulse` for a `TwoImpulseBaseTrajectory`. -/
theorem chainTotalImpulse_twoImpulse (chain : TwoImpulseBaseTrajectory) :
    chain.chainTotalImpulse = ‖chain.anchorDeltaV 0‖ + ‖chain.anchorDeltaV 1‖ := by
  rw [chainTotalImpulse_def, Fin.sum_univ_two]

/-- Available time of flight `(t_f - t₀) - (t_c1 + t_pf + t_c2)` for a two-impulse base chain. -/
theorem availableTOF_twoImpulse (r₀ r_pf r_f : ℝ → EuclideanSpace ℝ (Fin 3))
    (t₀ t_f t_c1 t_pf t_c2 : ℝ) :
    (mkTwoImpulseBase r₀ r_pf r_f t_c1 t_pf t_c2).availableTOF (t_f - t₀) =
      (t_f - t₀) - (t_c1 + t_pf + t_c2) := by
  simp [availableTOF_def, baseCoastTime_def, Fin.sum_univ_three, add_assoc]

/-- Three-impulse base trajectory specialization (`BaseAnchorChain 3`). -/
abbrev ThreeImpulseBaseTrajectory : Type := BaseAnchorChain 3

/-- Constructor assembling a `ThreeImpulseBaseTrajectory` from four coast arcs and durations. -/
def mkThreeImpulseBase (r₀ r_pf1 r_pf2 r_f : ℝ → EuclideanSpace ℝ (Fin 3))
    (t_c1 t_pf1 t_pf2 t_c2 : ℝ) : ThreeImpulseBaseTrajectory :=
  { baseArcs := ![r₀, r_pf1, r_pf2, r_f], segDurations := ![t_c1, t_pf1, t_pf2, t_c2] }

@[simp, grind =] lemma mkThreeImpulseBase_baseArcs
    (r₀ r_pf1 r_pf2 r_f : ℝ → EuclideanSpace ℝ (Fin 3)) (t_c1 t_pf1 t_pf2 t_c2 : ℝ) :
    (mkThreeImpulseBase r₀ r_pf1 r_pf2 r_f t_c1 t_pf1 t_pf2 t_c2).baseArcs =
      ![r₀, r_pf1, r_pf2, r_f] := by rfl

@[simp, grind =] lemma mkThreeImpulseBase_segDurations
    (r₀ r_pf1 r_pf2 r_f : ℝ → EuclideanSpace ℝ (Fin 3)) (t_c1 t_pf1 t_pf2 t_c2 : ℝ) :
    (mkThreeImpulseBase r₀ r_pf1 r_pf2 r_f t_c1 t_pf1 t_pf2 t_c2).segDurations =
      ![t_c1, t_pf1, t_pf2, t_c2] := by rfl

/-- Explicit three-term expansion of `chainTotalImpulse` for a `ThreeImpulseBaseTrajectory`. -/
theorem chainTotalImpulse_threeImpulse (chain : ThreeImpulseBaseTrajectory) :
    chain.chainTotalImpulse =
      ‖chain.anchorDeltaV 0‖ + ‖chain.anchorDeltaV 1‖ + ‖chain.anchorDeltaV 2‖ := by
  rw [chainTotalImpulse_def, Fin.sum_univ_three]

/-- Available time of flight `(t_f - t₀) - (t_c1 + t_pf1 + t_pf2 + t_c2)` for a three-impulse
base chain. -/
theorem availableTOF_threeImpulse (r₀ r_pf1 r_pf2 r_f : ℝ → EuclideanSpace ℝ (Fin 3))
    (t₀ t_f t_c1 t_pf1 t_pf2 t_c2 : ℝ) :
    (mkThreeImpulseBase r₀ r_pf1 r_pf2 r_f t_c1 t_pf1 t_pf2 t_c2).availableTOF (t_f - t₀) =
      (t_f - t₀) - (t_c1 + t_pf1 + t_pf2 + t_c2) := by
  simp [availableTOF_def, baseCoastTime_def, Fin.sum_univ_four, add_assoc]

end Papers.arxiv_2501_01583
