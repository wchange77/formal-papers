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
public import Papers.arxiv_2501_01583.BaseTrajectory

/-!
# Collinear Impulse Allocation, Multi-Anchor Phasing Synthesis, and 3D Period Non-Monotonicity

Formalization of collinear $\Delta v$-allocation at impulse anchors, thruster single-impulse
bounds, prograde and retrograde orbital-period monotonicity and quadratic root uniqueness, genuine
3D multi-anchor `ImpulsiveKeplerTrajectory` synthesis, and the 3D inclination-change period
non-monotonicity counterexample for Keziban Saloglu and Ehsan Taheri, *"Classification and
Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional Trajectories"*
(`arXiv:2501.01583v1`), under standard Lean axioms.

## Main declarations

- `IsValidAlphaChain`, `isValidAlphaChain_def`, `isValidAlphaChain_iff`, `isValidAlphaChain_zero`,
  `extendedAlpha`, `extendedAlpha_def`, `extendedAlpha_succ_castSucc`, `subImpulseStep`,
  `subImpulseStep_def`, `subImpulseVec`,
  `subImpulseVec_def`, `sum_subImpulseStep`, `sum_subImpulseVec`, `sum_subImpulseVec_le_eq_smul`,
  `IsValidAlphaChain.sum_norm_subImpulseVec`, `uniformAlphaChain`, `uniformAlphaChain_def`,
  `isValidAlphaChain_uniformAlphaChain`, `norm_subImpulseVec_uniformAlphaChain`,
  `exists_uniformAlphaChain_norm_le`: open-simplex impulse ratios, collinear norm-preserving
  sub-impulses, and uniform thruster-bounded partitioning.
- `IsProgradeAnchor`, `isProgradeAnchor_def`, `isProgradeAnchor_iff`, `IsRetrogradeAnchor`,
  `isRetrogradeAnchor_def`, `isRetrogradeAnchor_iff`,
  `IsBoundKeplerChain.anchorPeriodAt_eq_iff_quadratic`,
  `IsBoundKeplerChain.strictMonoOn_anchorPeriodAt_of_prograde`,
  `IsBoundKeplerChain.bijOn_anchorPeriodAt_Ioo_of_prograde`,
  `IsBoundKeplerChain.existsUnique_alpha_of_prograde`,
  `IsBoundKeplerChain.existsUnique_validAlphaChain_of_prograde`,
  `IsBoundKeplerChain.strictAntiOn_anchorPeriodAt_of_retrograde`,
  `IsBoundKeplerChain.bijOn_anchorPeriodAt_Ioo_of_retrograde`,
  `IsBoundKeplerChain.existsUnique_alpha_of_retrograde`,
  `IsBoundKeplerChain.existsUnique_validAlphaChain_of_retrograde`: prograde/retrograde period
  monotonicity, open-interval bijections, quadratic equation, and unique target-period inversion.
- `IsNonOpposingAnchor`, `isNonOpposingAnchor_def`, `isNonOpposingAnchor_iff`,
  `IsBoundKeplerChain.isNonOpposingAnchor_of_inner_nonneg`, `extendBaseRevs`,
  `baseArcs_extendBaseRevs`, `segDurations_extendBaseRevs`, `expandPhasingChain`,
  `synthesizeMultiAPTrajectory`, `synthesizeMultiAPTrajectory_def`,
  `isImpulsiveKeplerTrajectory_synthesizeMultiAPTrajectory`,
  `totalImpulse_synthesizeMultiAPTrajectory`, `missionDuration_synthesizeMultiAPTrajectory`,
  `isTimeFixedRendezvous_synthesizeMultiAPTrajectory`,
  `isWithinImpulseBound_synthesizeMultiAPTrajectory`, `synthesizeMultiAPTrajectory_injective`:
  non-opposing 3D angular-momentum condition and multi-anchor phasing trajectory synthesis.
- `discrepancy2Chain`, `isBoundKeplerChain_discrepancy2Chain`,
  `segDurations_one_pos_discrepancy2Chain`, `anchorDeltaV_ne_zero_discrepancy2Chain`,
  `anchorPeriodZero_lt_anchorPeriodOne_discrepancy2Chain`,
  `initialPeriod_lt_targetPeriod_discrepancy2Chain`, `isNonOpposingAnchor_discrepancy2Chain`,
  `anchorPeriodAt_lt_min_discrepancy2Chain`, `not_monotoneOn_anchorPeriodAt_discrepancy2Chain`,
  `not_antitoneOn_anchorPeriodAt_discrepancy2Chain`: explicit non-degenerate 3D bound Keplerian
  chain (`0 < t_pf`, nonzero impulses at both anchors) whose phasing period $T(\alpha)$ drops
  strictly below $\min(T(0), T(1))$ on $(0, 1)$.

## Source correspondence

From `arXiv:2501.01583v1`: `Methods.tex` Sec. I.B Fig. `\ref{fig:alpha_param}` (Fig. 2),
Eqs. (4)–(6), line 79 ($\Delta v \le \Delta v_{\max}$), Sec. III.A Eqs. (10)–(11) & lines 226–227,
and `Introduction.tex` lines 41 & 46.

## Formalization notes

In `arXiv:2501.01583v1`, `Methods.tex` Sec. I.B (lines 60–65) and Sec. III.B (line 255) treat
endpoint periods as bounding intermediate phasing periods. For 3D inclination changes with
$\langle \bm{v}_{\mathrm{in}}, \Delta \bm{v}\rangle < 0 <
\langle \bm{v}_{\mathrm{out}}, \Delta \bm{v}\rangle$, $T(\alpha)$ attains an interior minimum
below $\min(T(0), T(1))$ (`discrepancy2Chain`, `anchorPeriodAt_lt_min_discrepancy2Chain`).
-/

public section
namespace Papers.arxiv_2501_01583
open scoped InnerProductSpace BigOperators

/-! ### Strict simplex impulse-ratio chains and norm-preserving sub-impulses -/

/-- Strict open-simplex ordering $0 < \alpha_1 < \dots < \alpha_{n_p} < 1$ on `Fin n_p`. -/
def IsValidAlphaChain {n_p : ℕ} (α : Fin n_p → ℝ) : Prop :=
  StrictMono α ∧ ∀ k : Fin n_p, α k ∈ Set.Ioo (0 : ℝ) 1
lemma isValidAlphaChain_def {n_p : ℕ} (α : Fin n_p → ℝ) :
    IsValidAlphaChain α = (StrictMono α ∧ ∀ k : Fin n_p, α k ∈ Set.Ioo (0 : ℝ) 1) := by rfl
@[simp, grind =] lemma isValidAlphaChain_iff {n_p : ℕ} {α : Fin n_p → ℝ} :
    IsValidAlphaChain α ↔ StrictMono α ∧ ∀ k : Fin n_p, α k ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- The empty impulse-ratio chain on `Fin 0` is vacuously valid. -/
@[grind .] theorem isValidAlphaChain_zero (α : Fin 0 → ℝ) : IsValidAlphaChain α :=
  ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩

namespace IsValidAlphaChain
lemma strictMono {n_p : ℕ} {α : Fin n_p → ℝ} (h : IsValidAlphaChain α) : StrictMono α := h.1
lemma mem_Ioo {n_p : ℕ} {α : Fin n_p → ℝ} (h : IsValidAlphaChain α) (k : Fin n_p) :
    α k ∈ Set.Ioo (0 : ℝ) 1 := h.2 k
lemma mem_Icc {n_p : ℕ} {α : Fin n_p → ℝ} (h : IsValidAlphaChain α) (k : Fin n_p) :
    α k ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (h.2 k)
end IsValidAlphaChain

/-- Boundary-extended impulse-ratio sequence $(0, \alpha_1, \dots, \alpha_{n_p}, 1)$. -/
def extendedAlpha {n_p : ℕ} (α : Fin n_p → ℝ) (j : Fin (n_p + 2)) : ℝ :=
  if h0 : j.val = 0 then 0 else if h1 : j.val = n_p + 1 then 1 else α ⟨j.val - 1, by omega⟩
lemma extendedAlpha_def {n_p : ℕ} (α : Fin n_p → ℝ) (j : Fin (n_p + 2)) :
    extendedAlpha α j = if h0 : j.val = 0 then 0 else if h1 : j.val = n_p + 1 then 1
      else α ⟨j.val - 1, by omega⟩ := by rfl
@[simp, grind =] theorem extendedAlpha_zero {n_p : ℕ} (α : Fin n_p → ℝ) :
    extendedAlpha α 0 = 0 := by simp [extendedAlpha_def]
@[simp, grind =] theorem extendedAlpha_last {n_p : ℕ} (α : Fin n_p → ℝ) :
    extendedAlpha α (Fin.last (n_p + 1)) = 1 := by simp [extendedAlpha_def]
@[simp, grind =] theorem extendedAlpha_castSucc_succ {n_p : ℕ} (α : Fin n_p → ℝ) (k : Fin n_p) :
    extendedAlpha α k.castSucc.succ = α k := by
  rw [extendedAlpha_def]; split_ifs with h0 h1
  · simp at h0
  · simp only [Fin.val_succ, Fin.val_castSucc] at h1; omega
  · simp
/-- Interior evaluation of `extendedAlpha α` at `k.succ.castSucc`. -/
theorem extendedAlpha_succ_castSucc {n_p : ℕ} (α : Fin n_p → ℝ) (k : Fin n_p) :
    extendedAlpha α k.succ.castSucc = α k := by
  rw [Fin.castSucc_succ, extendedAlpha_castSucc_succ]

/-- Strict monotonicity of `extendedAlpha α` on `Fin (n_p + 2)` for a valid chain `α`. -/
theorem IsValidAlphaChain.strictMono_extendedAlpha {n_p : ℕ} {α : Fin n_p → ℝ}
    (h : IsValidAlphaChain α) : StrictMono (extendedAlpha α) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
  rcases n_p with _ | m
  · fin_cases j; change extendedAlpha α 0 < extendedAlpha α (Fin.last 1)
    rw [extendedAlpha_zero, extendedAlpha_last]; exact zero_lt_one
  · by_cases hj0 : j.val = 0
    · have h0 : j = 0 := Fin.ext hj0; subst h0
      rw [Fin.castSucc_zero, extendedAlpha_zero,
        show (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).succ.castSucc from Fin.ext (by simp),
        extendedAlpha_succ_castSucc]; exact (h.mem_Ioo 0).1
    · by_cases hj1 : j.val = m + 1
      · have hl : j = Fin.last (m + 1) := Fin.ext hj1; subst hl
        rw [show (Fin.last (m + 1)).castSucc = (Fin.last m).succ.castSucc from Fin.ext (by simp),
          extendedAlpha_succ_castSucc, Fin.succ_last, extendedAlpha_last]
        exact (h.mem_Ioo (Fin.last m)).2
      · let k₁ : Fin (m + 1) := ⟨j.val - 1, by omega⟩
        let k₂ : Fin (m + 1) := ⟨j.val, by omega⟩
        rw [show j.castSucc = k₁.succ.castSucc from Fin.ext (by simp [k₁]; omega),
          show j.succ = k₂.succ.castSucc from Fin.ext (by simp [k₂]),
          extendedAlpha_succ_castSucc, extendedAlpha_succ_castSucc]
        exact h.strictMono (show k₁ < k₂ by change j.val - 1 < j.val; omega)

/-- Incremental impulse fraction $\Delta \alpha_j = \tilde{\alpha}_{j+1} - \tilde{\alpha}_j$. -/
def subImpulseStep {n_p : ℕ} (α : Fin n_p → ℝ) (j : Fin (n_p + 1)) : ℝ :=
  extendedAlpha α j.succ - extendedAlpha α j.castSucc
lemma subImpulseStep_def {n_p : ℕ} (α : Fin n_p → ℝ) (j : Fin (n_p + 1)) :
    subImpulseStep α j = extendedAlpha α j.succ - extendedAlpha α j.castSucc := by rfl

/-- Collinear `j`-th sub-impulse vector $\Delta \bm{v}_j = \Delta \alpha_j \Delta \bm{v}$. -/
def subImpulseVec {n_p : ℕ} (α : Fin n_p → ℝ) (dv : EuclideanSpace ℝ (Fin 3))
    (j : Fin (n_p + 1)) : EuclideanSpace ℝ (Fin 3) := subImpulseStep α j • dv
lemma subImpulseVec_def {n_p : ℕ} (α : Fin n_p → ℝ) (dv : EuclideanSpace ℝ (Fin 3))
    (j : Fin (n_p + 1)) : subImpulseVec α dv j = subImpulseStep α j • dv := by rfl

/-- Strict positivity $\Delta \alpha_j > 0$ of every sub-impulse step for a valid chain. -/
theorem IsValidAlphaChain.subImpulseStep_pos {n_p : ℕ} {α : Fin n_p → ℝ}
    (h : IsValidAlphaChain α) (j : Fin (n_p + 1)) : 0 < subImpulseStep α j :=
  sub_pos.mpr (h.strictMono_extendedAlpha j.castSucc_lt_succ)

private lemma sum_subImpulseStep_lt {n_p : ℕ} (α : Fin n_p → ℝ) (m : Fin (n_p + 2)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n_p + 1) ↦ j.val < m.val), subImpulseStep α j =
      extendedAlpha α m := by
  induction m using Fin.induction with
  | zero => simp
  | succ j ih =>
      have hset : Finset.univ.filter (fun s : Fin (n_p + 1) ↦ s.val < j.succ.val) =
          insert j (Finset.univ.filter (fun s : Fin (n_p + 1) ↦ s.val < j.castSucc.val)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
      rw [hset, Finset.sum_insert (by simp), ih, subImpulseStep_def, sub_add_cancel]

/-- Telescoping partition-of-unity identity $\sum_{j=0}^{n_p} \Delta \alpha_j = 1$. -/
@[simp, grind =] theorem sum_subImpulseStep {n_p : ℕ} (α : Fin n_p → ℝ) :
    ∑ j : Fin (n_p + 1), subImpulseStep α j = 1 := by
  have h := sum_subImpulseStep_lt α (Fin.last (n_p + 1))
  have hf : Finset.univ.filter (fun j : Fin (n_p + 1) ↦ j.val < (Fin.last (n_p + 1)).val) =
      Finset.univ := by ext j; simp; omega
  rwa [hf, extendedAlpha_last] at h

/-- Vector telescoping identity $\sum_{j=0}^{n_p} \Delta \bm{v}_j = \Delta \bm{v}$. -/
@[simp, grind =] theorem sum_subImpulseVec {n_p : ℕ} (α : Fin n_p → ℝ)
    (dv : EuclideanSpace ℝ (Fin 3)) : ∑ j : Fin (n_p + 1), subImpulseVec α dv j = dv := by
  simp_rw [subImpulseVec_def, ← Finset.sum_smul, sum_subImpulseStep, one_smul]

/-- Cumulative sub-impulse identity $\sum_{j \le k} \Delta \bm{v}_j = \alpha_k \Delta \bm{v}$. -/
theorem sum_subImpulseVec_le_eq_smul {n_p : ℕ} (α : Fin n_p → ℝ)
    (dv : EuclideanSpace ℝ (Fin 3)) (k : Fin n_p) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n_p + 1) ↦ j.val ≤ k.val), subImpulseVec α dv j =
      α k • dv := by
  have hf : Finset.univ.filter (fun j : Fin (n_p + 1) ↦ j.val ≤ k.val) =
      Finset.univ.filter (fun j : Fin (n_p + 1) ↦ j.val < (k.succ.castSucc).val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
      Fin.val_succ]; omega
  simp_rw [subImpulseVec_def, ← Finset.sum_smul, hf, sum_subImpulseStep_lt,
    extendedAlpha_succ_castSucc]

/-- **Exact norm preservation of collinear sub-impulses** along any valid chain `α`. -/
theorem IsValidAlphaChain.sum_norm_subImpulseVec {n_p : ℕ} {α : Fin n_p → ℝ}
    (h : IsValidAlphaChain α) (dv : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin (n_p + 1), ‖subImpulseVec α dv j‖ = ‖dv‖ := by
  have hterm : ∀ j : Fin (n_p + 1), ‖subImpulseVec α dv j‖ = subImpulseStep α j * ‖dv‖ := fun j ↦ by
    rw [subImpulseVec_def, norm_smul, Real.norm_of_nonneg (h.subImpulseStep_pos j).le]
  simp_rw [hterm, ← Finset.sum_mul, sum_subImpulseStep, one_mul]

/-- Uniformly spaced impulse-ratio chain $\alpha_k = (k + 1) / (n_p + 1)$. -/
noncomputable def uniformAlphaChain (n_p : ℕ) (k : Fin n_p) : ℝ :=
  ((k.val : ℝ) + 1) / ((n_p : ℝ) + 1)
lemma uniformAlphaChain_def (n_p : ℕ) (k : Fin n_p) :
    uniformAlphaChain n_p k = ((k.val : ℝ) + 1) / ((n_p : ℝ) + 1) := by rfl

/-- Validity of `uniformAlphaChain n_p` on the open simplex for every `n_p : ℕ`. -/
theorem isValidAlphaChain_uniformAlphaChain (n_p : ℕ) :
    IsValidAlphaChain (uniformAlphaChain n_p) := by
  have hden : (0 : ℝ) < (n_p : ℝ) + 1 := by positivity
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [uniformAlphaChain_def, uniformAlphaChain_def]
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hab 1) hden
  · rw [uniformAlphaChain_def]; exact div_pos (by positivity) hden
  · rw [uniformAlphaChain_def, div_lt_one hden]; exact_mod_cast Nat.add_lt_add_right k.isLt 1

private lemma subImpulseStep_uniformAlphaChain (n_p : ℕ) (j : Fin (n_p + 1)) :
    subImpulseStep (uniformAlphaChain n_p) j = 1 / ((n_p : ℝ) + 1) := by
  have hext : ∀ m : Fin (n_p + 2),
      extendedAlpha (uniformAlphaChain n_p) m = (m.val : ℝ) / ((n_p : ℝ) + 1) := fun m ↦ by
    have hden : ((n_p : ℝ) + 1) ≠ 0 := by positivity
    rw [extendedAlpha_def]; split_ifs with h0 h1
    · simp [h0]
    · rw [h1]; push_cast; exact (div_self hden).symm
    · rw [uniformAlphaChain_def]; congr 1; exact_mod_cast Nat.sub_add_cancel (by omega)
  rw [subImpulseStep_def, hext, hext, Fin.val_succ, Fin.val_castSucc]; push_cast; ring

/-- Sub-impulse magnitude $\|\Delta \bm{v}\| / (n_p + 1)$ under `uniformAlphaChain n_p`. -/
theorem norm_subImpulseVec_uniformAlphaChain (n_p : ℕ) (dv : EuclideanSpace ℝ (Fin 3))
    (j : Fin (n_p + 1)) :
    ‖subImpulseVec (uniformAlphaChain n_p) dv j‖ = ‖dv‖ / ((n_p : ℝ) + 1) := by
  rw [subImpulseVec_def, subImpulseStep_uniformAlphaChain, norm_smul,
    Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]

/-- Existence of a uniform chain with $\|\Delta \bm{v}_j\| \le \Delta v_{\max}$ for `dvMax > 0`. -/
theorem exists_uniformAlphaChain_norm_le {dvMax : ℝ} (hdv : 0 < dvMax)
    (dv : EuclideanSpace ℝ (Fin 3)) : ∃ n_p : ℕ, IsValidAlphaChain (uniformAlphaChain n_p) ∧
      ∀ j : Fin (n_p + 1), ‖subImpulseVec (uniformAlphaChain n_p) dv j‖ ≤ dvMax := by
  obtain ⟨n_p, hn_p⟩ := exists_nat_gt (‖dv‖ / dvMax)
  refine ⟨n_p, isValidAlphaChain_uniformAlphaChain n_p, fun j ↦ ?_⟩
  rw [norm_subImpulseVec_uniformAlphaChain, div_le_iff₀ (by positivity)]
  nlinarith [(div_lt_iff₀ hdv).mp hn_p]

/-! ### Prograde and retrograde anchor period monotonicity and quadratic inversion -/

/-- Prograde impulse condition: $\Delta \bm{v}_i \ne 0$ and
$\langle \bm{v}_{\mathrm{in},i}, \Delta \bm{v}_i\rangle \ge 0$. -/
def IsProgradeAnchor {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) : Prop :=
  chain.anchorDeltaV i ≠ 0 ∧ 0 ≤ ⟪chain.velIn i, chain.anchorDeltaV i⟫_ℝ
lemma isProgradeAnchor_def {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    IsProgradeAnchor chain i =
      (chain.anchorDeltaV i ≠ 0 ∧ 0 ≤ ⟪chain.velIn i, chain.anchorDeltaV i⟫_ℝ) := by rfl
@[simp, grind =] lemma isProgradeAnchor_iff {n_i : ℕ} {chain : BaseAnchorChain n_i} {i : Fin n_i} :
    IsProgradeAnchor chain i ↔
      chain.anchorDeltaV i ≠ 0 ∧ 0 ≤ ⟪chain.velIn i, chain.anchorDeltaV i⟫_ℝ := by rfl

/-- Retrograde impulse condition: $\Delta \bm{v}_i \ne 0$ and
$\langle \bm{v}_{\mathrm{out},i}, \Delta \bm{v}_i\rangle \le 0$. -/
def IsRetrogradeAnchor {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) : Prop :=
  chain.anchorDeltaV i ≠ 0 ∧ ⟪chain.velOut i, chain.anchorDeltaV i⟫_ℝ ≤ 0
lemma isRetrogradeAnchor_def {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    IsRetrogradeAnchor chain i =
      (chain.anchorDeltaV i ≠ 0 ∧ ⟪chain.velOut i, chain.anchorDeltaV i⟫_ℝ ≤ 0) := by rfl
@[simp, grind =] lemma isRetrogradeAnchor_iff {n_i : ℕ} {chain : BaseAnchorChain n_i}
    {i : Fin n_i} : IsRetrogradeAnchor chain i ↔
      chain.anchorDeltaV i ≠ 0 ∧ ⟪chain.velOut i, chain.anchorDeltaV i⟫_ℝ ≤ 0 := by rfl

namespace IsBoundKeplerChain
section Monotonicity
variable {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}

private lemma visVivaEnergy_velIn_add_anchorDeltaV_neg (h : IsBoundKeplerChain mu chain)
    (i : Fin n_i) :
    Dynamics.visVivaEnergy mu (chain.anchorPos i) (chain.velIn i + chain.anchorDeltaV i) < 0 := by
  rw [velIn_add_anchorDeltaV]; exact h.visVivaEnergy_velOut_neg i

private lemma inner_velIn_add_anchorDeltaV_nonpos {i : Fin n_i} (hr : IsRetrogradeAnchor chain i) :
    ⟪chain.velIn i + chain.anchorDeltaV i, chain.anchorDeltaV i⟫_ℝ ≤ 0 := by
  rw [velIn_add_anchorDeltaV]; exact hr.2

/-- **Target-period quadratic equation at anchor `i`** for `T > 0` along a bound chain. -/
theorem anchorPeriodAt_eq_iff_quadratic (h : IsBoundKeplerChain mu chain) (i : Fin n_i) {T : ℝ}
    (hT : 0 < T) (α : ℝ) : chain.anchorPeriodAt mu i α = T ↔
      ‖chain.velIn i‖ ^ 2 + 2 * α * ⟪chain.velIn i, chain.anchorDeltaV i⟫_ℝ +
        α ^ 2 * ‖chain.anchorDeltaV i‖ ^ 2 +
        2 * (mu ^ 2 * Real.pi ^ 2 / (2 * T ^ 2)) ^ (1 / 3 : ℝ) -
        2 * mu / ‖chain.anchorPos i‖ = 0 := by
  rw [anchorPeriodAt_def]
  exact Dynamics.keplerStatePeriod_add_smul_eq_iff h.mu_pos hT (chain.anchorPos i)
    (chain.velIn i) (chain.anchorDeltaV i) α

/-- **Prograde strict monotonicity of `anchorPeriodAt`** on `[0, 1]` along a bound chain. -/
theorem strictMonoOn_anchorPeriodAt_of_prograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hp : IsProgradeAnchor chain i) : StrictMonoOn (chain.anchorPeriodAt mu i) (Set.Icc 0 1) := by
  simpa only [← anchorPeriodAt_def] using
    Dynamics.strictMonoOn_keplerStatePeriod_add_smul_of_inner_nonneg h.mu_pos hp.1
      (h.visVivaEnergy_velIn_neg i) (h.visVivaEnergy_velIn_add_anchorDeltaV_neg i) hp.2

/-- Strict period increase $T_i(0) < T_i(1)$ at a prograde anchor of a bound chain. -/
theorem anchorPeriodZero_lt_anchorPeriodOne_of_prograde (h : IsBoundKeplerChain mu chain)
    {i : Fin n_i} (hp : IsProgradeAnchor chain i) :
    chain.anchorPeriodZero mu i < chain.anchorPeriodOne mu i := by
  rw [← anchorPeriodAt_zero, ← anchorPeriodAt_one]
  exact h.strictMonoOn_anchorPeriodAt_of_prograde hp ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_lt_one

/-- At a prograde anchor, `anchorPeriodMin` equals `anchorPeriodZero`. -/
theorem anchorPeriodMin_eq_of_prograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hp : IsProgradeAnchor chain i) : chain.anchorPeriodMin mu i = chain.anchorPeriodZero mu i := by
  rw [anchorPeriodMin_def]
  exact min_eq_left (h.anchorPeriodZero_lt_anchorPeriodOne_of_prograde hp).le

/-- At a prograde anchor, `anchorPeriodMax` equals `anchorPeriodOne`. -/
theorem anchorPeriodMax_eq_of_prograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hp : IsProgradeAnchor chain i) : chain.anchorPeriodMax mu i = chain.anchorPeriodOne mu i := by
  rw [anchorPeriodMax_def]
  exact max_eq_right (h.anchorPeriodZero_lt_anchorPeriodOne_of_prograde hp).le

/-- **Prograde open-interval bijection** of `anchorPeriodAt` onto `(T_i(0), T_i(1))`. -/
theorem bijOn_anchorPeriodAt_Ioo_of_prograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hp : IsProgradeAnchor chain i) : Set.BijOn (chain.anchorPeriodAt mu i) (Set.Ioo 0 1)
      (Set.Ioo (chain.anchorPeriodZero mu i) (chain.anchorPeriodOne mu i)) := by
  have hbij := Dynamics.bijOn_keplerStatePeriod_add_smul_Ioo_of_inner_nonneg h.mu_pos hp.1
    (h.visVivaEnergy_velIn_neg i) (h.visVivaEnergy_velIn_add_anchorDeltaV_neg i) hp.2
  rwa [← funext (anchorPeriodAt_def mu chain i), velIn_add_anchorDeltaV, ← anchorPeriodZero_def,
    ← anchorPeriodOne_def] at hbij

/-- **Unique prograde impulse ratio** $\alpha \in (0, 1)$ for $T \in (T_i(0), T_i(1))$. -/
theorem existsUnique_alpha_of_prograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hp : IsProgradeAnchor chain i) {T : ℝ}
    (hT : T ∈ Set.Ioo (chain.anchorPeriodZero mu i) (chain.anchorPeriodOne mu i)) :
    ∃! α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ chain.anchorPeriodAt mu i α = T := by
  have hT' : T ∈ Set.Ioo (Dynamics.keplerStatePeriod mu (chain.anchorPos i) (chain.velIn i))
      (Dynamics.keplerStatePeriod mu (chain.anchorPos i) (chain.velIn i + chain.anchorDeltaV i)) :=
    by rwa [velIn_add_anchorDeltaV, ← anchorPeriodZero_def, ← anchorPeriodOne_def]
  simpa only [← anchorPeriodAt_def] using
    Dynamics.existsUnique_mem_Ioo_keplerStatePeriod_eq_of_inner_nonneg h.mu_pos hp.1
      (h.visVivaEnergy_velIn_neg i) (h.visVivaEnergy_velIn_add_anchorDeltaV_neg i) hp.2 hT'

/-- **Unique valid prograde impulse-ratio chain** inverting strictly increasing target periods. -/
theorem existsUnique_validAlphaChain_of_prograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hp : IsProgradeAnchor chain i) (n_p : ℕ) {T : Fin n_p → ℝ} (hTmono : StrictMono T)
    (hTmem : ∀ k, T k ∈ Set.Ioo (chain.anchorPeriodZero mu i) (chain.anchorPeriodOne mu i)) :
    ∃! α : Fin n_p → ℝ, IsValidAlphaChain α ∧ ∀ k, chain.anchorPeriodAt mu i (α k) = T k := by
  have hex := fun k ↦ h.existsUnique_alpha_of_prograde hp (hTmem k)
  let α₀ : Fin n_p → ℝ := fun k ↦ Classical.choose (hex k).exists
  have hα₀ := fun k ↦ Classical.choose_spec (hex k).exists
  have hmono := h.strictMonoOn_anchorPeriodAt_of_prograde hp
  have hvalid : IsValidAlphaChain α₀ := ⟨fun k₁ k₂ hk ↦ by
    by_contra hle; push Not at hle
    have hq := hmono.monotoneOn (Set.Ioo_subset_Icc_self (hα₀ k₂).1)
      (Set.Ioo_subset_Icc_self (hα₀ k₁).1) hle
    rw [(hα₀ k₁).2, (hα₀ k₂).2] at hq; exact not_lt_of_ge hq (hTmono hk), fun k ↦ (hα₀ k).1⟩
  exact ⟨α₀, ⟨hvalid, fun k ↦ (hα₀ k).2⟩, fun α' ⟨hα', hT'⟩ ↦
    funext fun k ↦ (hex k).unique ⟨hα'.mem_Ioo k, hT' k⟩ (hα₀ k)⟩

/-- **Retrograde strict antitonicity of `anchorPeriodAt`** on `[0, 1]` along a bound chain. -/
theorem strictAntiOn_anchorPeriodAt_of_retrograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hr : IsRetrogradeAnchor chain i) : StrictAntiOn (chain.anchorPeriodAt mu i) (Set.Icc 0 1) := by
  simpa only [← anchorPeriodAt_def] using
    Dynamics.strictAntiOn_keplerStatePeriod_add_smul_of_inner_add_nonpos h.mu_pos hr.1
      (h.visVivaEnergy_velIn_neg i) (h.visVivaEnergy_velIn_add_anchorDeltaV_neg i)
      (inner_velIn_add_anchorDeltaV_nonpos hr)

/-- Strict period decrease $T_i(1) < T_i(0)$ at a retrograde anchor of a bound chain. -/
theorem anchorPeriodOne_lt_anchorPeriodZero_of_retrograde (h : IsBoundKeplerChain mu chain)
    {i : Fin n_i} (hr : IsRetrogradeAnchor chain i) :
    chain.anchorPeriodOne mu i < chain.anchorPeriodZero mu i := by
  rw [← anchorPeriodAt_one, ← anchorPeriodAt_zero]
  exact h.strictAntiOn_anchorPeriodAt_of_retrograde hr ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_lt_one

/-- At a retrograde anchor, `anchorPeriodMin` equals `anchorPeriodOne`. -/
theorem anchorPeriodMin_eq_of_retrograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hr : IsRetrogradeAnchor chain i) :
    chain.anchorPeriodMin mu i = chain.anchorPeriodOne mu i := by
  rw [anchorPeriodMin_def]
  exact min_eq_right (h.anchorPeriodOne_lt_anchorPeriodZero_of_retrograde hr).le

/-- At a retrograde anchor, `anchorPeriodMax` equals `anchorPeriodZero`. -/
theorem anchorPeriodMax_eq_of_retrograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hr : IsRetrogradeAnchor chain i) :
    chain.anchorPeriodMax mu i = chain.anchorPeriodZero mu i := by
  rw [anchorPeriodMax_def]
  exact max_eq_left (h.anchorPeriodOne_lt_anchorPeriodZero_of_retrograde hr).le

/-- **Retrograde open-interval bijection** of `anchorPeriodAt` onto `(T_i(1), T_i(0))`. -/
theorem bijOn_anchorPeriodAt_Ioo_of_retrograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hr : IsRetrogradeAnchor chain i) : Set.BijOn (chain.anchorPeriodAt mu i) (Set.Ioo 0 1)
      (Set.Ioo (chain.anchorPeriodOne mu i) (chain.anchorPeriodZero mu i)) := by
  have hbij := Dynamics.bijOn_keplerStatePeriod_add_smul_Ioo_of_inner_add_nonpos h.mu_pos hr.1
    (h.visVivaEnergy_velIn_neg i) (h.visVivaEnergy_velIn_add_anchorDeltaV_neg i)
    (inner_velIn_add_anchorDeltaV_nonpos hr)
  rwa [← funext (anchorPeriodAt_def mu chain i), velIn_add_anchorDeltaV, ← anchorPeriodZero_def,
    ← anchorPeriodOne_def] at hbij

/-- **Unique retrograde impulse ratio** $\alpha \in (0, 1)$ for $T \in (T_i(1), T_i(0))$. -/
theorem existsUnique_alpha_of_retrograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hr : IsRetrogradeAnchor chain i) {T : ℝ}
    (hT : T ∈ Set.Ioo (chain.anchorPeriodOne mu i) (chain.anchorPeriodZero mu i)) :
    ∃! α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ chain.anchorPeriodAt mu i α = T := by
  have hT' : T ∈ Set.Ioo
      (Dynamics.keplerStatePeriod mu (chain.anchorPos i) (chain.velIn i + chain.anchorDeltaV i))
      (Dynamics.keplerStatePeriod mu (chain.anchorPos i) (chain.velIn i)) := by
    rwa [velIn_add_anchorDeltaV, ← anchorPeriodZero_def, ← anchorPeriodOne_def]
  simpa only [← anchorPeriodAt_def] using
    Dynamics.existsUnique_mem_Ioo_keplerStatePeriod_eq_of_inner_add_nonpos h.mu_pos hr.1
      (h.visVivaEnergy_velIn_neg i) (h.visVivaEnergy_velIn_add_anchorDeltaV_neg i)
      (inner_velIn_add_anchorDeltaV_nonpos hr) hT'

/-- **Unique valid retrograde impulse-ratio chain** inverting target periods in reverse order. -/
theorem existsUnique_validAlphaChain_of_retrograde (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hr : IsRetrogradeAnchor chain i) (n_p : ℕ) {T : Fin n_p → ℝ} (hTmono : StrictMono T)
    (hTmem : ∀ k, T k ∈ Set.Ioo (chain.anchorPeriodOne mu i) (chain.anchorPeriodZero mu i)) :
    ∃! α : Fin n_p → ℝ, IsValidAlphaChain α ∧ ∀ k, chain.anchorPeriodAt mu i (α k) = T k.rev := by
  have hex := fun k : Fin n_p ↦ h.existsUnique_alpha_of_retrograde hr (hTmem k.rev)
  let α₀ : Fin n_p → ℝ := fun k ↦ Classical.choose (hex k).exists
  have hα₀ := fun k ↦ Classical.choose_spec (hex k).exists
  have hanti := h.strictAntiOn_anchorPeriodAt_of_retrograde hr
  have hvalid : IsValidAlphaChain α₀ := ⟨fun k₁ k₂ hk ↦ by
    by_contra hle; push Not at hle
    have hq := hanti.antitoneOn (Set.Ioo_subset_Icc_self (hα₀ k₂).1)
      (Set.Ioo_subset_Icc_self (hα₀ k₁).1) hle
    rw [(hα₀ k₁).2, (hα₀ k₂).2] at hq
    exact not_lt_of_ge hq (hTmono (Fin.rev_lt_rev.mpr hk)), fun k ↦ (hα₀ k).1⟩
  exact ⟨α₀, ⟨hvalid, fun k ↦ (hα₀ k).2⟩, fun α' ⟨hα', hT'⟩ ↦
    funext fun k ↦ (hex k).unique ⟨hα'.mem_Ioo k, hT' k⟩ (hα₀ k)⟩

end Monotonicity
end IsBoundKeplerChain

/-! ### Non-opposing 3D angular momentum and multi-anchor phasing trajectory synthesis -/

/-- Three-dimensional non-opposing angular-momentum condition at anchor `i`. -/
def IsNonOpposingAnchor {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) : Prop :=
  -‖Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velIn i)‖ *
      ‖Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velOut i)‖ <
    ⟪Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velIn i),
      Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velOut i)⟫_ℝ
lemma isNonOpposingAnchor_def {n_i : ℕ} (chain : BaseAnchorChain n_i) (i : Fin n_i) :
    IsNonOpposingAnchor chain i =
      (-‖Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velIn i)‖ *
          ‖Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velOut i)‖ <
        ⟪Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velIn i),
          Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velOut i)⟫_ℝ) := by rfl
@[simp, grind =] lemma isNonOpposingAnchor_iff {n_i : ℕ} {chain : BaseAnchorChain n_i}
    {i : Fin n_i} : IsNonOpposingAnchor chain i ↔
      -‖Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velIn i)‖ *
          ‖Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velOut i)‖ <
        ⟪Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velIn i),
          Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velOut i)⟫_ℝ := by rfl

/-- Along a bound chain, `IsNonOpposingAnchor` holds whenever `0 ≤ ⟪h_in, h_out⟫_ℝ`. -/
theorem IsBoundKeplerChain.isNonOpposingAnchor_of_inner_nonneg {mu : ℝ} {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain) {i : Fin n_i}
    (hinner : 0 ≤ ⟪Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velIn i),
      Dynamics.keplerAngularMomentum3D (chain.anchorPos i) (chain.velOut i)⟫_ℝ) :
    IsNonOpposingAnchor chain i := by
  rw [isNonOpposingAnchor_iff]
  nlinarith [norm_pos_iff.mpr (h.keplerAngularMomentum3D_velIn_ne_zero i),
    norm_pos_iff.mpr (h.keplerAngularMomentum3D_velOut_ne_zero i)]

/-- Base anchor chain augmented by `extraRevs s` full Keplerian revolutions on each segment `s`. -/
noncomputable def extendBaseRevs (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (extraRevs : Fin (n_i + 1) → ℕ) : BaseAnchorChain n_i where
  baseArcs := chain.baseArcs
  segDurations s := chain.segDurations s + (extraRevs s : ℝ) * chain.segPeriod mu s

@[simp, grind =] lemma baseArcs_extendBaseRevs (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (extraRevs : Fin (n_i + 1) → ℕ) :
    (extendBaseRevs mu chain extraRevs).baseArcs = chain.baseArcs := by rfl
@[simp, grind =] lemma segDurations_extendBaseRevs (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (extraRevs : Fin (n_i + 1) → ℕ) (s : Fin (n_i + 1)) :
    (extendBaseRevs mu chain extraRevs).segDurations s =
      chain.segDurations s + (extraRevs s : ℝ) * chain.segPeriod mu s := by rfl
@[simp, grind =] lemma segPeriod_extendBaseRevs (mu mu' : ℝ) {n_i : ℕ}
    (chain : BaseAnchorChain n_i) (extraRevs : Fin (n_i + 1) → ℕ) (s : Fin (n_i + 1)) :
    (extendBaseRevs mu chain extraRevs).segPeriod mu' s = chain.segPeriod mu' s := by
  rw [segPeriod_def, segPeriod_def, baseArcs_extendBaseRevs]
@[simp, grind =] lemma velOut_extendBaseRevs (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (extraRevs : Fin (n_i + 1) → ℕ) (i : Fin n_i) :
    (extendBaseRevs mu chain extraRevs).velOut i = chain.velOut i := by
  rw [velOut_def, velOut_def, baseArcs_extendBaseRevs]

/-- Total coast duration of `extendBaseRevs` equals `chain.baseCoastTime` plus added revolutions. -/
theorem baseCoastTime_extendBaseRevs (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (extraRevs : Fin (n_i + 1) → ℕ) : (extendBaseRevs mu chain extraRevs).baseCoastTime =
      chain.baseCoastTime + ∑ s : Fin (n_i + 1), (extraRevs s : ℝ) * chain.segPeriod mu s := by
  simp only [baseCoastTime_def, segDurations_extendBaseRevs, Finset.sum_add_distrib]

namespace IsBoundKeplerChain
section ExtendBaseRevs
variable {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}

private lemma baseArcs_segDurations_extend (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) (s : Fin (n_i + 1)) :
    chain.baseArcs s ((extendBaseRevs mu chain extraRevs).segDurations s) =
        chain.baseArcs s (chain.segDurations s) ∧
      deriv (chain.baseArcs s) ((extendBaseRevs mu chain extraRevs).segDurations s) =
        deriv (chain.baseArcs s) (chain.segDurations s) := by
  rw [segDurations_extendBaseRevs, show (extraRevs s : ℝ) = ((extraRevs s : ℤ) : ℝ) by simp]
  exact h.periodic s (extraRevs s : ℤ) (chain.segDurations s)

/-- Preservation of `anchorPos` under `extendBaseRevs` along a bound chain. -/
theorem anchorPos_extendBaseRevs (h : IsBoundKeplerChain mu chain) (extraRevs : Fin (n_i + 1) → ℕ)
    (i : Fin n_i) : (extendBaseRevs mu chain extraRevs).anchorPos i = chain.anchorPos i := by
  rw [anchorPos_def, anchorPos_def, baseArcs_extendBaseRevs,
    (h.baseArcs_segDurations_extend extraRevs i.castSucc).1]

/-- Preservation of `velIn` under `extendBaseRevs` along a bound chain. -/
theorem velIn_extendBaseRevs (h : IsBoundKeplerChain mu chain) (extraRevs : Fin (n_i + 1) → ℕ)
    (i : Fin n_i) : (extendBaseRevs mu chain extraRevs).velIn i = chain.velIn i := by
  rw [velIn_def, velIn_def, baseArcs_extendBaseRevs,
    (h.baseArcs_segDurations_extend extraRevs i.castSucc).2]

/-- Preservation of `anchorDeltaV` under `extendBaseRevs` along a bound chain. -/
theorem anchorDeltaV_extendBaseRevs (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) (i : Fin n_i) :
    (extendBaseRevs mu chain extraRevs).anchorDeltaV i = chain.anchorDeltaV i := by
  rw [anchorDeltaV_def, anchorDeltaV_def, velOut_extendBaseRevs, h.velIn_extendBaseRevs]

/-- Preservation of `chainTotalImpulse` under `extendBaseRevs` along a bound chain. -/
theorem chainTotalImpulse_extendBaseRevs (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) :
    (extendBaseRevs mu chain extraRevs).chainTotalImpulse = chain.chainTotalImpulse := by
  simp only [chainTotalImpulse_def, h.anchorDeltaV_extendBaseRevs]

/-- Preservation of `anchorPeriodAt` under `extendBaseRevs` along a bound chain. -/
theorem anchorPeriodAt_extendBaseRevs (h : IsBoundKeplerChain mu chain) (mu' : ℝ)
    (extraRevs : Fin (n_i + 1) → ℕ) (i : Fin n_i) (α : ℝ) :
    (extendBaseRevs mu chain extraRevs).anchorPeriodAt mu' i α = chain.anchorPeriodAt mu' i α := by
  rw [anchorPeriodAt_def, anchorPeriodAt_def, h.anchorPos_extendBaseRevs,
    h.velIn_extendBaseRevs, h.anchorDeltaV_extendBaseRevs]

/-- Preservation of `IsNonOpposingAnchor` under `extendBaseRevs` along a bound chain. -/
theorem isNonOpposingAnchor_extendBaseRevs (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) (i : Fin n_i) :
    IsNonOpposingAnchor (extendBaseRevs mu chain extraRevs) i ↔ IsNonOpposingAnchor chain i := by
  simp only [isNonOpposingAnchor_iff, h.anchorPos_extendBaseRevs, h.velIn_extendBaseRevs,
    velOut_extendBaseRevs]

/-- Preservation of terminal arrival position under `extendBaseRevs` along a bound chain. -/
theorem arrivalPos_extendBaseRevs (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) : (extendBaseRevs mu chain extraRevs).baseArcs (Fin.last n_i)
      ((extendBaseRevs mu chain extraRevs).segDurations (Fin.last n_i)) =
      chain.baseArcs (Fin.last n_i) (chain.segDurations (Fin.last n_i)) :=
  (h.baseArcs_segDurations_extend extraRevs (Fin.last n_i)).1

/-- Preservation of terminal arrival velocity under `extendBaseRevs` along a bound chain. -/
theorem arrivalVel_extendBaseRevs (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) :
    deriv ((extendBaseRevs mu chain extraRevs).baseArcs (Fin.last n_i))
      ((extendBaseRevs mu chain extraRevs).segDurations (Fin.last n_i)) =
      deriv (chain.baseArcs (Fin.last n_i)) (chain.segDurations (Fin.last n_i)) :=
  (h.baseArcs_segDurations_extend extraRevs (Fin.last n_i)).2

/-- Preservation of `IsBoundKeplerChain` under `extendBaseRevs`. -/
theorem extendBaseRevs (h : IsBoundKeplerChain mu chain) (extraRevs : Fin (n_i + 1) → ℕ) :
    IsBoundKeplerChain mu (Papers.arxiv_2501_01583.extendBaseRevs mu chain extraRevs) := by
  refine isBoundKeplerChain_iff.mpr ⟨h.mu_pos, fun s ↦ ?_, fun s ↦ h.isKeplerSolutionOn s,
    fun s ↦ h.visVivaEnergy_zero_neg s, fun s ↦ h.linearIndependent_zero s, fun s k t ↦ ?_,
    fun i ↦ ?_⟩
  · rw [segDurations_extendBaseRevs]
    exact add_nonneg (h.segDurations_nonneg s)
      (mul_nonneg (Nat.cast_nonneg _) (h.segPeriod_pos s).le)
  · rw [segPeriod_extendBaseRevs, baseArcs_extendBaseRevs]; exact h.periodic s k t
  · rw [baseArcs_extendBaseRevs, (h.baseArcs_segDurations_extend extraRevs i.castSucc).1]
    exact h.junction_eq i

end ExtendBaseRevs
end IsBoundKeplerChain

/-! ### Recursive multi-anchor phasing chain expansion -/

private def chainEndPos {M : ℕ} (c : BaseAnchorChain M) : EuclideanSpace ℝ (Fin 3) :=
  c.baseArcs (Fin.last M) (c.segDurations (Fin.last M))
private noncomputable def chainEndVel {M : ℕ} (c : BaseAnchorChain M) : EuclideanSpace ℝ (Fin 3) :=
  deriv (c.baseArcs (Fin.last M)) (c.segDurations (Fin.last M))

private def castChain {m₁ m₂ : ℕ} (hm : m₁ = m₂) (c : BaseAnchorChain m₁) : BaseAnchorChain m₂ where
  baseArcs s := c.baseArcs (s.cast (congrArg (· + 1) hm.symm))
  segDurations s := c.segDurations (s.cast (congrArg (· + 1) hm.symm))

section CastChain
variable {m₁ m₂ : ℕ} (hm : m₁ = m₂) (c : BaseAnchorChain m₁)
private lemma isBoundKeplerChain_cast {mu : ℝ} :
    IsBoundKeplerChain mu (castChain hm c) ↔ IsBoundKeplerChain mu c := by subst hm; rfl
private lemma chainTotalImpulse_cast :
    (castChain hm c).chainTotalImpulse = c.chainTotalImpulse := by subst hm; rfl
private lemma baseCoastTime_cast :
    (castChain hm c).baseCoastTime = c.baseCoastTime := by subst hm; rfl
private lemma baseArcs_zero_cast : (castChain hm c).baseArcs 0 = c.baseArcs 0 := by subst hm; rfl
private lemma baseArcs_last_cast :
    (castChain hm c).baseArcs (Fin.last m₂) = c.baseArcs (Fin.last m₁) := by subst hm; rfl
private lemma segDurations_last_cast :
    (castChain hm c).segDurations (Fin.last m₂) = c.segDurations (Fin.last m₁) := by subst hm; rfl
private lemma anchorDeltaV_cast (x : Fin m₁) :
    (castChain hm c).anchorDeltaV (x.cast hm) = c.anchorDeltaV x := by subst hm; rfl
end CastChain

private def chainInit {m : ℕ} (chain : BaseAnchorChain (m + 1)) : BaseAnchorChain m where
  baseArcs s := chain.baseArcs s.castSucc
  segDurations s := chain.segDurations s.castSucc

private lemma isBoundKeplerChain_chainInit {mu : ℝ} {m : ℕ} {chain : BaseAnchorChain (m + 1)}
    (h : IsBoundKeplerChain mu chain) : IsBoundKeplerChain mu (chainInit chain) :=
  isBoundKeplerChain_iff.mpr ⟨h.mu_pos, fun s ↦ h.segDurations_nonneg s.castSucc,
    fun s ↦ h.isKeplerSolutionOn s.castSucc, fun s ↦ h.visVivaEnergy_zero_neg s.castSucc,
    fun s ↦ h.linearIndependent_zero s.castSucc,
    fun s k t ↦ by simpa only [segPeriod_def, chainInit] using h.periodic s.castSucc k t,
    fun i ↦ by simpa only [chainInit, Fin.succ_castSucc] using h.junction_eq i.castSucc⟩

private lemma anchorDeltaV_chainInit {m : ℕ} (c : BaseAnchorChain (m + 1)) (i : Fin m) :
    (chainInit c).anchorDeltaV i = c.anchorDeltaV i.castSucc := by
  simp only [anchorDeltaV_def, velOut_def, velIn_def, chainInit, Fin.succ_castSucc]
private lemma anchorPeriodAt_chainInit (mu : ℝ) {m : ℕ} (c : BaseAnchorChain (m + 1))
    (i : Fin m) (α : ℝ) : (chainInit c).anchorPeriodAt mu i α = c.anchorPeriodAt mu i.castSucc α :=
  by rw [anchorPeriodAt_def, anchorPeriodAt_def, anchorDeltaV_chainInit, anchorPos_def,
    anchorPos_def, velIn_def, velIn_def]; rfl
private lemma isNonOpposingAnchor_chainInit {m : ℕ} (c : BaseAnchorChain (m + 1)) (i : Fin m) :
    IsNonOpposingAnchor (chainInit c) i ↔ IsNonOpposingAnchor c i.castSucc := by
  simp only [isNonOpposingAnchor_iff, anchorPos_def, velIn_def, velOut_def, chainInit,
    Fin.succ_castSucc]

private lemma anchor_phasing_invariants {mu : ℝ} {n_i : ℕ} {c : BaseAnchorChain n_i}
    (hc : IsBoundKeplerChain mu c) {i : Fin n_i} {p : ℕ} {α : Fin p → ℝ}
    (hα : IsValidAlphaChain α) (hopp : 0 < p → IsNonOpposingAnchor c i) (k : Fin p) :
    Dynamics.visVivaEnergy mu (c.anchorPos i) (c.velIn i + α k • c.anchorDeltaV i) < 0 ∧
      LinearIndependent ℝ ![c.anchorPos i, c.velIn i + α k • c.anchorDeltaV i] := by
  refine ⟨hc.visVivaEnergy_anchor_add_smul_neg i (hα.mem_Icc k), ?_⟩
  have hopp' := isNonOpposingAnchor_iff.mp (hopp (Nat.zero_lt_of_lt k.isLt))
  have hh_out := hc.keplerAngularMomentum3D_velOut_ne_zero i
  rw [← velIn_add_anchorDeltaV] at hopp' hh_out
  exact Dynamics.linearIndependent_add_smul_of_keplerAngularMomentum3D
    (hc.keplerAngularMomentum3D_velIn_ne_zero i) hh_out hopp' (hα.mem_Icc k)

private noncomputable def appendLastAnchor (mu : ℝ) {m M : ℕ} (c : BaseAnchorChain (m + 1))
    (c₀ : BaseAnchorChain M) {p : ℕ} (N : Fin p → ℕ) (α : Fin p → ℝ) :
    BaseAnchorChain (M + (p + 1)) where
  baseArcs s :=
    if hs1 : s.val ≤ M then c₀.baseArcs ⟨s.val, by omega⟩
    else if hs2 : s.val ≤ M + p then
      Dynamics.boundKeplerOrbit mu (c.anchorPos (Fin.last m))
        (c.velIn (Fin.last m) + α ⟨s.val - (M + 1), by omega⟩ • c.anchorDeltaV (Fin.last m))
    else c.baseArcs (Fin.last (m + 1))
  segDurations s :=
    if hs1 : s.val ≤ M then c₀.segDurations ⟨s.val, by omega⟩
    else if hs2 : s.val ≤ M + p then
      let k : Fin p := ⟨s.val - (M + 1), by omega⟩
      (N k : ℝ) * c.anchorPeriodAt mu (Fin.last m) (α k)
    else c.segDurations (Fin.last (m + 1))

section AppendLast
variable (mu : ℝ) {m M : ℕ} (c : BaseAnchorChain (m + 1)) (c₀ : BaseAnchorChain M)
  {p : ℕ} (N : Fin p → ℕ) (α : Fin p → ℝ)

private lemma append_le (u : Fin (M + 1)) :
    (appendLastAnchor mu c c₀ N α).baseArcs ⟨u.val, by omega⟩ = c₀.baseArcs u ∧
      (appendLastAnchor mu c c₀ N α).segDurations ⟨u.val, by omega⟩ = c₀.segDurations u := by
  simp [appendLastAnchor, Nat.lt_succ_iff.mp u.isLt]

private lemma append_mid (k : Fin p) :
    (appendLastAnchor mu c c₀ N α).baseArcs ⟨M + 1 + k.val, by omega⟩ =
        Dynamics.boundKeplerOrbit mu (c.anchorPos (Fin.last m))
          (c.velIn (Fin.last m) + α k • c.anchorDeltaV (Fin.last m)) ∧
      (appendLastAnchor mu c c₀ N α).segDurations ⟨M + 1 + k.val, by omega⟩ =
        (N k : ℝ) * c.anchorPeriodAt mu (Fin.last m) (α k) := by
  simp [appendLastAnchor, show ¬ M + 1 + k.val ≤ M by omega, show M + 1 + k.val ≤ M + p by omega]

private lemma append_last :
    (appendLastAnchor mu c c₀ N α).baseArcs (Fin.last (M + (p + 1))) =
        c.baseArcs (Fin.last (m + 1)) ∧
      (appendLastAnchor mu c c₀ N α).segDurations (Fin.last (M + (p + 1))) =
        c.segDurations (Fin.last (m + 1)) := by
  simp [appendLastAnchor, show ¬ M + (p + 1) ≤ M by omega, show ¬ M + (p + 1) ≤ M + p by omega]

private lemma baseCoastTime_append : (appendLastAnchor mu c c₀ N α).baseCoastTime =
    c₀.baseCoastTime + (∑ k : Fin p, (N k : ℝ) * c.anchorPeriodAt mu (Fin.last m) (α k)) +
      c.segDurations (Fin.last (m + 1)) := by
  let c' := appendLastAnchor mu c c₀ N α
  rw [baseCoastTime_def, Fin.sum_univ_castSucc, (append_last mu c c₀ N α).2]
  have hcast : ∑ s : Fin (M + (p + 1)), c'.segDurations s.castSucc =
      ∑ s : Fin ((M + 1) + p), c'.segDurations ⟨s.val, by omega⟩ :=
    Finset.sum_bij (fun s _ ↦ ⟨s.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hcast, Fin.sum_univ_add]; congr 1; congr 1
  · rw [baseCoastTime_def]; exact Finset.sum_congr rfl fun u _ ↦ (append_le mu c c₀ N α u).2
  · exact Finset.sum_congr rfl fun k _ ↦ (append_mid mu c c₀ N α k).2

private lemma anchorDeltaV_append_castAdd (u : Fin M) :
    (appendLastAnchor mu c c₀ N α).anchorDeltaV (Fin.castAdd (p + 1) u) = c₀.anchorDeltaV u := by
  rw [anchorDeltaV_def, anchorDeltaV_def, velOut_def, velOut_def, velIn_def, velIn_def,
    show (Fin.castAdd (p + 1) u).castSucc = ⟨u.castSucc.val, by omega⟩ from Fin.ext rfl,
    show (Fin.castAdd (p + 1) u).succ = ⟨u.succ.val, by omega⟩ from Fin.ext rfl,
    (append_le mu c c₀ N α _).1, (append_le mu c c₀ N α _).1, (append_le mu c c₀ N α _).2]
end AppendLast

section AppendProofs
variable {mu : ℝ} {m M : ℕ} {c : BaseAnchorChain (m + 1)} {c₀ : BaseAnchorChain M} {p : ℕ}

private lemma append_junction_and_vel (hc : IsBoundKeplerChain mu c)
    (hend : chainEndPos c₀ = c.anchorPos (Fin.last m) ∧ chainEndVel c₀ = c.velIn (Fin.last m))
    (N : Fin p → ℕ) {α : Fin p → ℝ} (hα : IsValidAlphaChain α)
    (hopp : 0 < p → IsNonOpposingAnchor c (Fin.last m)) (j : Fin (p + 1)) :
    let c' := appendLastAnchor mu c c₀ N α
    let idx : Fin (M + (p + 1)) := Fin.natAdd M j
    c'.baseArcs idx.castSucc (c'.segDurations idx.castSucc) = c.anchorPos (Fin.last m) ∧
      c'.baseArcs idx.succ 0 = c.anchorPos (Fin.last m) ∧
      c'.velIn idx = c.velIn (Fin.last m) + extendedAlpha α j.castSucc • c.anchorDeltaV (Fin.last m)
      ∧ c'.velOut idx =
        c.velIn (Fin.last m) + extendedAlpha α j.succ • c.anchorDeltaV (Fin.last m) := by
  intro c' idx
  have hin : c'.baseArcs idx.castSucc (c'.segDurations idx.castSucc) = c.anchorPos (Fin.last m) ∧
      c'.velIn idx =
        c.velIn (Fin.last m) + extendedAlpha α j.castSucc • c.anchorDeltaV (Fin.last m) := by
    rw [velIn_def]
    by_cases hj0 : j.val = 0
    · rw [show idx.castSucc = ⟨(Fin.last M).val, by omega⟩ from Fin.ext (by simp [idx, hj0]),
        (append_le mu c c₀ N α _).1, (append_le mu c c₀ N α _).2,
        show j.castSucc = 0 from Fin.ext hj0, extendedAlpha_zero, zero_smul, add_zero]
      exact hend
    · let k : Fin p := ⟨j.val - 1, by omega⟩
      obtain ⟨hEk, hlik⟩ := anchor_phasing_invariants hc hα hopp k
      rw [show idx.castSucc = ⟨M + 1 + k.val, by omega⟩ from Fin.ext (by simp [idx, k]; omega),
        (append_mid mu c c₀ N α k).1, (append_mid mu c c₀ N α k).2,
        show j.castSucc = k.succ.castSucc from Fin.ext (by simp [k]; omega),
        extendedAlpha_succ_castSucc, anchorPeriodAt_def]
      set v_k := c.velIn (Fin.last m) + α k • c.anchorDeltaV (Fin.last m)
      set T_k := Dynamics.keplerStatePeriod mu (c.anchorPos (Fin.last m)) v_k
      rw [show (N k : ℝ) * T_k = 0 + ((N k : ℤ) : ℝ) * T_k by simp,
        Dynamics.boundKeplerOrbit_add_int_mul_period hc.mu_pos hlik hEk 0 (N k),
        Dynamics.deriv_boundKeplerOrbit_add_int_mul_period hc.mu_pos hlik hEk 0 (N k),
        Dynamics.boundKeplerOrbit_zero, Dynamics.deriv_boundKeplerOrbit_zero hc.mu_pos hlik hEk]
      exact ⟨rfl, rfl⟩
  have hout : c'.baseArcs idx.succ 0 = c.anchorPos (Fin.last m) ∧
      c'.velOut idx =
        c.velIn (Fin.last m) + extendedAlpha α j.succ • c.anchorDeltaV (Fin.last m) := by
    rw [velOut_def]
    by_cases hjp : j.val = p
    · have hj_eq : j = Fin.last p := Fin.ext hjp; subst hj_eq
      rw [show idx.succ = Fin.last (M + (p + 1)) from Fin.ext (by simp [idx]; omega),
        (append_last mu c c₀ N α).1, Fin.succ_last, extendedAlpha_last, one_smul,
        velIn_add_anchorDeltaV]
      exact ⟨by
        rw [anchorPos_def]; simpa only [Fin.succ_last] using (hc.junction_eq (Fin.last m)).symm,
        by rw [velOut_def, Fin.succ_last]⟩
    · let k : Fin p := ⟨j.val, by omega⟩
      obtain ⟨hEk, hlik⟩ := anchor_phasing_invariants hc hα hopp k
      rw [show idx.succ = ⟨M + 1 + k.val, by omega⟩ from Fin.ext (by simp [idx, k]; omega),
        (append_mid mu c c₀ N α k).1, show j.succ = k.succ.castSucc from Fin.ext (by simp [k]),
        extendedAlpha_succ_castSucc, Dynamics.boundKeplerOrbit_zero,
        Dynamics.deriv_boundKeplerOrbit_zero hc.mu_pos hlik hEk]
      exact ⟨rfl, rfl⟩
  exact ⟨hin.1, hout.1, hin.2, hout.2⟩

private lemma anchorDeltaV_append_natAdd (hc : IsBoundKeplerChain mu c)
    (hend : chainEndPos c₀ = c.anchorPos (Fin.last m) ∧ chainEndVel c₀ = c.velIn (Fin.last m))
    (N : Fin p → ℕ) {α : Fin p → ℝ} (hα : IsValidAlphaChain α)
    (hopp : 0 < p → IsNonOpposingAnchor c (Fin.last m)) (j : Fin (p + 1)) :
    (appendLastAnchor mu c c₀ N α).anchorDeltaV (Fin.natAdd M j) =
      subImpulseVec α (c.anchorDeltaV (Fin.last m)) j := by
  obtain ⟨_, _, hvin, hvout⟩ := append_junction_and_vel hc hend N hα hopp j
  rw [anchorDeltaV_def, hvin, hvout, subImpulseVec_def, subImpulseStep_def]; module

private lemma isBoundKeplerChain_append (hc : IsBoundKeplerChain mu c)
    (hc₀ : IsBoundKeplerChain mu c₀)
    (hend : chainEndPos c₀ = c.anchorPos (Fin.last m) ∧ chainEndVel c₀ = c.velIn (Fin.last m))
    (N : Fin p → ℕ) {α : Fin p → ℝ} (hα : IsValidAlphaChain α)
    (hopp : 0 < p → IsNonOpposingAnchor c (Fin.last m)) :
    IsBoundKeplerChain mu (appendLastAnchor mu c c₀ N α) := by
  let c' := appendLastAnchor mu c c₀ N α
  have hseg : ∀ s : Fin (M + (p + 1) + 1),
      0 ≤ c'.segDurations s ∧ Dynamics.IsKeplerSolutionOn mu (c'.baseArcs s) Set.univ ∧
        Dynamics.visVivaEnergy mu (c'.baseArcs s 0) (deriv (c'.baseArcs s) 0) < 0 ∧
        LinearIndependent ℝ ![c'.baseArcs s 0, deriv (c'.baseArcs s) 0] ∧
        ∀ (q : ℤ) (t : ℝ), c'.baseArcs s (t + q * c'.segPeriod mu s) = c'.baseArcs s t ∧
          deriv (c'.baseArcs s) (t + q * c'.segPeriod mu s) = deriv (c'.baseArcs s) t := fun s ↦
    if hs1 : s.val ≤ M then by
      let u : Fin (M + 1) := ⟨s.val, by omega⟩
      rw [show s = ⟨u.val, by omega⟩ from Fin.ext rfl, segPeriod_def, (append_le mu c c₀ N α u).1,
        (append_le mu c c₀ N α u).2, ← segPeriod_def]
      exact ⟨hc₀.segDurations_nonneg u, hc₀.isKeplerSolutionOn u, hc₀.visVivaEnergy_zero_neg u,
        hc₀.linearIndependent_zero u, hc₀.periodic u⟩
    else if hs2 : s.val ≤ M + p then by
      let k : Fin p := ⟨s.val - (M + 1), by omega⟩
      obtain ⟨hEk, hlik⟩ := anchor_phasing_invariants hc hα hopp k
      rw [show s = ⟨M + 1 + k.val, by omega⟩ from Fin.ext (by simp [k]; omega), segPeriod_def,
        (append_mid mu c c₀ N α k).1, (append_mid mu c c₀ N α k).2, anchorPeriodAt_def,
        Dynamics.boundKeplerOrbit_zero, Dynamics.deriv_boundKeplerOrbit_zero hc.mu_pos hlik hEk]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (Dynamics.keplerStatePeriod_pos hc.mu_pos hEk).le,
        Dynamics.isKeplerSolutionOn_boundKeplerOrbit hc.mu_pos hlik hEk, hEk, hlik,
        fun q t ↦ ⟨Dynamics.boundKeplerOrbit_add_int_mul_period hc.mu_pos hlik hEk t q,
          Dynamics.deriv_boundKeplerOrbit_add_int_mul_period hc.mu_pos hlik hEk t q⟩⟩
    else by
      rw [show s = Fin.last (M + (p + 1)) from Fin.ext (by simp; omega), segPeriod_def,
        (append_last mu c c₀ N α).1, (append_last mu c c₀ N α).2, ← segPeriod_def]
      exact ⟨hc.segDurations_nonneg _, hc.isKeplerSolutionOn _, hc.visVivaEnergy_zero_neg _,
        hc.linearIndependent_zero _, hc.periodic _⟩
  refine isBoundKeplerChain_iff.mpr ⟨hc.mu_pos, fun s ↦ (hseg s).1, fun s ↦ (hseg s).2.1,
    fun s ↦ (hseg s).2.2.1, fun s ↦ (hseg s).2.2.2.1, fun s q t ↦ (hseg s).2.2.2.2 q t,
    fun idx ↦ ?_⟩
  by_cases hlt : idx.val < M
  · let u : Fin M := ⟨idx.val, hlt⟩
    rw [show idx.castSucc = ⟨u.castSucc.val, by omega⟩ from Fin.ext rfl,
      show idx.succ = ⟨u.succ.val, by omega⟩ from Fin.ext rfl, (append_le mu c c₀ N α _).1,
      (append_le mu c c₀ N α _).1, (append_le mu c c₀ N α _).2]
    exact hc₀.junction_eq u
  · let j : Fin (p + 1) := ⟨idx.val - M, by omega⟩
    rw [show idx = Fin.natAdd M j from Fin.ext (by simp [j]; omega)]
    obtain ⟨hj1, hj2, _, _⟩ := append_junction_and_vel hc hend N hα hopp j
    exact hj1.trans hj2.symm
end AppendProofs

private noncomputable def expandCore (mu : ℝ) :
    {n_i : ℕ} → (chain : BaseAnchorChain n_i) → (n_p : Fin n_i → ℕ) →
      ((i : Fin n_i) → Fin (n_p i) → ℕ) → ((i : Fin n_i) → Fin (n_p i) → ℝ) →
      BaseAnchorChain (n_i + ∑ i : Fin n_i, n_p i)
  | 0, chain, _, _, _ => castChain (by simp) chain
  | _ + 1, chain, n_p, N, α =>
      castChain (by rw [Fin.sum_univ_castSucc]; omega)
        (appendLastAnchor mu chain
          (expandCore mu (chainInit chain) (fun i ↦ n_p i.castSucc)
            (fun i ↦ N i.castSucc) (fun i ↦ α i.castSucc))
          (N (Fin.last _)) (α (Fin.last _)))

private lemma endpoints_expandCore (mu : ℝ) {n_i : ℕ} (c : BaseAnchorChain n_i)
    (n_p : Fin n_i → ℕ) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    (α : (i : Fin n_i) → Fin (n_p i) → ℝ) :
    (expandCore mu c n_p N α).baseArcs 0 = c.baseArcs 0 ∧
      (expandCore mu c n_p N α).baseArcs (Fin.last (n_i + ∑ i, n_p i)) =
        c.baseArcs (Fin.last n_i) ∧
      (expandCore mu c n_p N α).segDurations (Fin.last (n_i + ∑ i, n_p i)) =
        c.segDurations (Fin.last n_i) := by
  induction n_i with
  | zero => exact ⟨baseArcs_zero_cast _ c, baseArcs_last_cast _ c, segDurations_last_cast _ c⟩
  | succ m ih =>
      dsimp [expandCore]
      refine ⟨?_, by rw [baseArcs_last_cast, (append_last _ _ _ _ _).1],
        by rw [segDurations_last_cast, (append_last _ _ _ _ _).2]⟩
      rw [baseArcs_zero_cast]
      have h0 : (0 : Fin ((m + ∑ i : Fin m, n_p i.castSucc) + (n_p (Fin.last m) + 1) + 1)) =
          ⟨(0 : Fin (m + ∑ i : Fin m, n_p i.castSucc + 1)).val, by omega⟩ := rfl
      rw [h0, (append_le _ _ _ _ _ _).1, (ih _ _ _ _).1]; rfl

private lemma chainEnd_expandCore_init (mu : ℝ) {m : ℕ} (c : BaseAnchorChain (m + 1))
    (n_p : Fin (m + 1) → ℕ) (N : (i : Fin (m + 1)) → Fin (n_p i) → ℕ)
    (α : (i : Fin (m + 1)) → Fin (n_p i) → ℝ) :
    let c₀ := expandCore mu (chainInit c) (fun i ↦ n_p i.castSucc) (fun i ↦ N i.castSucc)
      (fun i ↦ α i.castSucc)
    chainEndPos c₀ = c.anchorPos (Fin.last m) ∧ chainEndVel c₀ = c.velIn (Fin.last m) := by
  have he := endpoints_expandCore mu (chainInit c) (fun i ↦ n_p i.castSucc)
    (fun i ↦ N i.castSucc) (fun i ↦ α i.castSucc)
  exact ⟨by simp only [chainEndPos, he.2.1, he.2.2, anchorPos_def]; rfl,
    by simp only [chainEndVel, he.2.1, he.2.2, velIn_def]; rfl⟩

private lemma baseCoastTime_expandCore (mu : ℝ) {n_i : ℕ} (c : BaseAnchorChain n_i)
    (n_p : Fin n_i → ℕ) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    (α : (i : Fin n_i) → Fin (n_p i) → ℝ) :
    (expandCore mu c n_p N α).baseCoastTime = c.baseCoastTime +
      ∑ i : Fin n_i, ∑ k : Fin (n_p i), (N i k : ℝ) * c.anchorPeriodAt mu i (α i k) := by
  induction n_i with
  | zero => simp [expandCore, baseCoastTime_cast]
  | succ m ih =>
      dsimp [expandCore]; rw [baseCoastTime_cast, baseCoastTime_append, ih]
      have hinit : c.baseCoastTime = (chainInit c).baseCoastTime + c.segDurations (Fin.last _) := by
        rw [baseCoastTime_def, baseCoastTime_def, Fin.sum_univ_castSucc]; rfl
      simp_rw [anchorPeriodAt_chainInit]; rw [hinit, Fin.sum_univ_castSucc]; ring

private lemma hopp_chainInit {m : ℕ} {c : BaseAnchorChain (m + 1)} {n_p : Fin (m + 1) → ℕ}
    (hopp : ∀ i : Fin (m + 1), 0 < n_p i → IsNonOpposingAnchor c i) :
    ∀ k : Fin m, 0 < n_p k.castSucc → IsNonOpposingAnchor (chainInit c) k :=
  fun k hk ↦ (isNonOpposingAnchor_chainInit c k).mpr (hopp k.castSucc hk)

private lemma isBoundKeplerChain_expandCore {mu : ℝ} {n_i : ℕ} {c : BaseAnchorChain n_i}
    (hc : IsBoundKeplerChain mu c) {n_p : Fin n_i → ℕ}
    (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor c i) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    {α : (i : Fin n_i) → Fin (n_p i) → ℝ} (hα : ∀ i, IsValidAlphaChain (α i)) :
    IsBoundKeplerChain mu (expandCore mu c n_p N α) := by
  induction n_i with
  | zero => exact (isBoundKeplerChain_cast _ c).mpr hc
  | succ m ih =>
      dsimp [expandCore]; rw [isBoundKeplerChain_cast]
      exact isBoundKeplerChain_append hc
        (ih (isBoundKeplerChain_chainInit hc) (hopp_chainInit hopp)
          (fun i ↦ N i.castSucc) (fun i ↦ hα i.castSucc))
        (chainEnd_expandCore_init mu c n_p N α) (N (Fin.last m)) (hα (Fin.last m))
        (hopp (Fin.last m))

private def subImpulseIndex : {n_i : ℕ} → (n_p : Fin n_i → ℕ) → (i : Fin n_i) →
    Fin (n_p i + 1) → Fin (n_i + ∑ k : Fin n_i, n_p k)
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, n_p, i, j => Fin.cast (by rw [Fin.sum_univ_castSucc]; omega)
      (Fin.lastCases (motive := fun i : Fin (m + 1) ↦ Fin (n_p i + 1) →
          Fin ((m + ∑ k : Fin m, n_p k.castSucc) + (n_p (Fin.last m) + 1)))
        (fun j ↦ Fin.natAdd (m + ∑ k : Fin m, n_p k.castSucc) j)
        (fun i₀ j ↦ Fin.castAdd (n_p (Fin.last m) + 1)
          (subImpulseIndex (fun k ↦ n_p k.castSucc) i₀ j)) i j)

private lemma subImpulseIndex_surjective {n_i : ℕ} (n_p : Fin n_i → ℕ)
    (idx : Fin (n_i + ∑ k : Fin n_i, n_p k)) :
    ∃ (i : Fin n_i) (j : Fin (n_p i + 1)), subImpulseIndex n_p i j = idx := by
  induction n_i with
  | zero => exact Fin.elim0 (idx.cast (by simp))
  | succ m ih =>
      have hsum : (m + ∑ k : Fin m, n_p k.castSucc) + (n_p (Fin.last m) + 1) =
          m + 1 + ∑ k : Fin (m + 1), n_p k := by rw [Fin.sum_univ_castSucc]; omega
      let idx' := idx.cast hsum.symm
      by_cases hlt : idx'.val < m + ∑ k : Fin m, n_p k.castSucc
      · obtain ⟨i₀, j, hij⟩ := ih (fun k : Fin m ↦ n_p k.castSucc) ⟨idx'.val, hlt⟩
        exact ⟨i₀.castSucc, j, by dsimp [subImpulseIndex]; rw [Fin.lastCases_castSucc, hij]; rfl⟩
      · let j : Fin (n_p (Fin.last m) + 1) :=
          ⟨idx'.val - (m + ∑ k : Fin m, n_p k.castSucc), by omega⟩
        have hval : idx'.val = idx.val := rfl
        refine ⟨Fin.last m, j, ?_⟩
        dsimp [subImpulseIndex]; rw [Fin.lastCases_last]; exact Fin.ext (by simp [j, hval]; omega)

private lemma anchorDeltaV_expandCore_subImpulseIndex {mu : ℝ} {n_i : ℕ} {c : BaseAnchorChain n_i}
    (hc : IsBoundKeplerChain mu c) {n_p : Fin n_i → ℕ}
    (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor c i) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    {α : (i : Fin n_i) → Fin (n_p i) → ℝ} (hα : ∀ i, IsValidAlphaChain (α i))
    (i : Fin n_i) (j : Fin (n_p i + 1)) :
    (expandCore mu c n_p N α).anchorDeltaV (subImpulseIndex n_p i j) =
      subImpulseVec (α i) (c.anchorDeltaV i) j := by
  induction n_i with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      dsimp [expandCore, subImpulseIndex]; rw [anchorDeltaV_cast]
      induction i using Fin.lastCases with
      | last =>
          rw [Fin.lastCases_last, anchorDeltaV_append_natAdd hc
            (chainEnd_expandCore_init mu c n_p N α) (N (Fin.last m)) (hα (Fin.last m))
            (hopp (Fin.last m))]
      | cast i₀ =>
          rw [Fin.lastCases_castSucc, anchorDeltaV_append_castAdd,
            ih (isBoundKeplerChain_chainInit hc) (hopp_chainInit hopp)
              (fun k ↦ N k.castSucc) (fun k ↦ hα k.castSucc) i₀ j, anchorDeltaV_chainInit]

private lemma chainTotalImpulse_expandCore {mu : ℝ} {n_i : ℕ} {c : BaseAnchorChain n_i}
    (hc : IsBoundKeplerChain mu c) {n_p : Fin n_i → ℕ}
    (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor c i) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    {α : (i : Fin n_i) → Fin (n_p i) → ℝ} (hα : ∀ i, IsValidAlphaChain (α i)) :
    (expandCore mu c n_p N α).chainTotalImpulse = c.chainTotalImpulse := by
  induction n_i with
  | zero => exact chainTotalImpulse_cast _ c
  | succ m ih =>
      dsimp [expandCore]; rw [chainTotalImpulse_cast, chainTotalImpulse_def, Fin.sum_univ_add]
      simp_rw [anchorDeltaV_append_castAdd, ← chainTotalImpulse_def,
        ih (isBoundKeplerChain_chainInit hc) (hopp_chainInit hopp)
          (fun k ↦ N k.castSucc) (fun k ↦ hα k.castSucc),
        anchorDeltaV_append_natAdd hc (chainEnd_expandCore_init mu c n_p N α) (N (Fin.last m))
          (hα (Fin.last m)) (hopp (Fin.last m)), (hα (Fin.last m)).sum_norm_subImpulseVec]
      rw [chainTotalImpulse_def, chainTotalImpulse_def, Fin.sum_univ_castSucc]
      simp_rw [anchorDeltaV_chainInit]

/-- Multi-anchor base chain expanded by `extraRevs` and `n_p i` 3D phasing orbits per anchor. -/
noncomputable def expandPhasingChain (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (extraRevs : Fin (n_i + 1) → ℕ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (α : (i : Fin n_i) → Fin (n_p i) → ℝ) :
    BaseAnchorChain (n_i + ∑ i : Fin n_i, n_p i) :=
  expandCore mu (extendBaseRevs mu chain extraRevs) n_p N α

private lemma expandPhasingChain_eq (mu : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (extraRevs : Fin (n_i + 1) → ℕ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (α : (i : Fin n_i) → Fin (n_p i) → ℝ) :
    expandPhasingChain mu chain extraRevs n_p N α =
      expandCore mu (extendBaseRevs mu chain extraRevs) n_p N α := rfl

/-- Global-time 3D multi-impulse Keplerian trajectory synthesized from `expandPhasingChain`. -/
noncomputable def synthesizeMultiAPTrajectory (mu t₀ : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (extraRevs : Fin (n_i + 1) → ℕ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (α : (i : Fin n_i) → Fin (n_p i) → ℝ) :
    ImpulsiveKeplerTrajectory (n_i + ∑ i : Fin n_i, n_p i) :=
  (expandPhasingChain mu chain extraRevs n_p N α).toImpulsiveTrajectory t₀

lemma synthesizeMultiAPTrajectory_def (mu t₀ : ℝ) {n_i : ℕ} (chain : BaseAnchorChain n_i)
    (extraRevs : Fin (n_i + 1) → ℕ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (α : (i : Fin n_i) → Fin (n_p i) → ℝ) :
    synthesizeMultiAPTrajectory mu t₀ chain extraRevs n_p N α =
      (expandPhasingChain mu chain extraRevs n_p N α).toImpulsiveTrajectory t₀ := by rfl

/-- Preservation of `IsBoundKeplerChain` for `expandPhasingChain` on non-opposing anchors. -/
theorem IsBoundKeplerChain.expandPhasingChain {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (h : IsBoundKeplerChain mu chain) (extraRevs : Fin (n_i + 1) → ℕ) {n_p : Fin n_i → ℕ}
    (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor chain i) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    {α : (i : Fin n_i) → Fin (n_p i) → ℝ} (hα : ∀ i, IsValidAlphaChain (α i)) :
    IsBoundKeplerChain mu
      (Papers.arxiv_2501_01583.expandPhasingChain mu chain extraRevs n_p N α) :=
  isBoundKeplerChain_expandCore (h.extendBaseRevs extraRevs)
    (fun i hi ↦ (h.isNonOpposingAnchor_extendBaseRevs extraRevs i).mpr (hopp i hi)) N hα

/-- **Physical 3D Keplerian trajectory validity** of `synthesizeMultiAPTrajectory`. -/
theorem isImpulsiveKeplerTrajectory_synthesizeMultiAPTrajectory {mu : ℝ} (t₀ : ℝ) {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) {n_p : Fin n_i → ℕ}
    (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor chain i) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    {α : (i : Fin n_i) → Fin (n_p i) → ℝ} (hα : ∀ i, IsValidAlphaChain (α i)) :
    IsImpulsiveKeplerTrajectory mu (synthesizeMultiAPTrajectory mu t₀ chain extraRevs n_p N α) :=
  (h.expandPhasingChain extraRevs hopp N hα).isImpulsiveKeplerTrajectory_toImpulsiveTrajectory t₀

/-- **Exact iso-impulse optimality** of `synthesizeMultiAPTrajectory`. -/
theorem totalImpulse_synthesizeMultiAPTrajectory {mu : ℝ} (t₀ : ℝ) {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) {n_p : Fin n_i → ℕ}
    (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor chain i) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    {α : (i : Fin n_i) → Fin (n_p i) → ℝ} (hα : ∀ i, IsValidAlphaChain (α i)) :
    (synthesizeMultiAPTrajectory mu t₀ chain extraRevs n_p N α).totalImpulse =
      chain.chainTotalImpulse := by
  rw [synthesizeMultiAPTrajectory_def, totalImpulse_toImpulsiveTrajectory, expandPhasingChain_eq,
    chainTotalImpulse_expandCore (h.extendBaseRevs extraRevs)
      (fun i hi ↦ (h.isNonOpposingAnchor_extendBaseRevs extraRevs i).mpr (hopp i hi)) N hα,
    h.chainTotalImpulse_extendBaseRevs]

/-- **Total mission duration** of `synthesizeMultiAPTrajectory`. -/
theorem missionDuration_synthesizeMultiAPTrajectory {mu : ℝ} (t₀ : ℝ) {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) (n_p : Fin n_i → ℕ)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) (α : (i : Fin n_i) → Fin (n_p i) → ℝ) :
    (synthesizeMultiAPTrajectory mu t₀ chain extraRevs n_p N α).missionDuration =
      chain.baseCoastTime + (∑ s : Fin (n_i + 1), (extraRevs s : ℝ) * chain.segPeriod mu s) +
        ∑ i : Fin n_i, ∑ k : Fin (n_p i), (N i k : ℝ) * chain.anchorPeriodAt mu i (α i k) := by
  rw [synthesizeMultiAPTrajectory_def, missionDuration_toImpulsiveTrajectory,
    expandPhasingChain_eq, baseCoastTime_expandCore, baseCoastTime_extendBaseRevs]
  simp_rw [h.anchorPeriodAt_extendBaseRevs]

/-- **Time-fixed 3D rendezvous synthesis** when base and phasing revolutions match `availableTOF`.
-/
theorem isTimeFixedRendezvous_synthesizeMultiAPTrajectory {mu : ℝ} {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain)
    {r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f : ℝ} (extraRevs : Fin (n_i + 1) → ℕ)
    {n_p : Fin n_i → ℕ} (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor chain i)
    (N : (i : Fin n_i) → Fin (n_p i) → ℕ) {α : (i : Fin n_i) → Fin (n_p i) → ℝ}
    (hα : ∀ i, IsValidAlphaChain (α i))
    (htof : (∑ s : Fin (n_i + 1), (extraRevs s : ℝ) * chain.segPeriod mu s) +
        (∑ i : Fin n_i, ∑ k : Fin (n_p i), (N i k : ℝ) * chain.anchorPeriodAt mu i (α i k)) =
      chain.availableTOF (t_f - t₀))
    (hr₀ : chain.baseArcs 0 0 = r₀ t₀) (hv₀ : deriv (chain.baseArcs 0) 0 = deriv r₀ t₀)
    (hrf : chain.baseArcs (Fin.last n_i) (chain.segDurations (Fin.last n_i)) = r_f t_f)
    (hvf : deriv (chain.baseArcs (Fin.last n_i)) (chain.segDurations (Fin.last n_i)) =
      deriv r_f t_f) :
    IsTimeFixedRendezvous mu r₀ r_f t₀ t_f
      (synthesizeMultiAPTrajectory mu t₀ chain extraRevs n_p N α) := by
  have hend := endpoints_expandCore mu (extendBaseRevs mu chain extraRevs) n_p N α
  rw [synthesizeMultiAPTrajectory_def]
  refine (h.expandPhasingChain extraRevs hopp N hα).isTimeFixedRendezvous_toImpulsiveTrajectory
    ?_ ?_ ?_ ?_ ?_
  · rw [expandPhasingChain_eq, baseCoastTime_expandCore, baseCoastTime_extendBaseRevs]
    simp_rw [h.anchorPeriodAt_extendBaseRevs]; rw [availableTOF_def] at htof; linarith
  · rw [expandPhasingChain_eq, hend.1, baseArcs_extendBaseRevs, hr₀]
  · rw [expandPhasingChain_eq, hend.1, baseArcs_extendBaseRevs, hv₀]
  · rw [expandPhasingChain_eq, hend.2.1, hend.2.2, h.arrivalPos_extendBaseRevs, hrf]
  · rw [expandPhasingChain_eq, hend.2.1, hend.2.2, h.arrivalVel_extendBaseRevs, hvf]

/-- **Single-impulse thruster compliance** of `synthesizeMultiAPTrajectory` under `dvMax`. -/
theorem isWithinImpulseBound_synthesizeMultiAPTrajectory {mu dvMax : ℝ} (t₀ : ℝ) {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) {n_p : Fin n_i → ℕ}
    (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor chain i) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    {α : (i : Fin n_i) → Fin (n_p i) → ℝ} (hα : ∀ i, IsValidAlphaChain (α i))
    (hbnd : ∀ (i : Fin n_i) (j : Fin (n_p i + 1)),
      ‖subImpulseVec (α i) (chain.anchorDeltaV i) j‖ ≤ dvMax) :
    IsWithinImpulseBound dvMax (synthesizeMultiAPTrajectory mu t₀ chain extraRevs n_p N α) := by
  rw [isWithinImpulseBound_iff]; intro idx
  obtain ⟨i, j, rfl⟩ := subImpulseIndex_surjective n_p idx
  rw [synthesizeMultiAPTrajectory_def, impulseVector_toImpulsiveTrajectory, expandPhasingChain_eq,
    anchorDeltaV_expandCore_subImpulseIndex (h.extendBaseRevs extraRevs)
      (fun k hk ↦ (h.isNonOpposingAnchor_extendBaseRevs extraRevs k).mpr (hopp k hk)) N hα i j,
    h.anchorDeltaV_extendBaseRevs]; exact hbnd i j

/-- **Injectivity of `synthesizeMultiAPTrajectory`** on valid impulse-ratio families. -/
theorem injOn_synthesizeMultiAPTrajectory {mu : ℝ} (t₀ : ℝ) {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) {n_p : Fin n_i → ℕ}
    (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor chain i)
    (hdv : ∀ i, 0 < n_p i → chain.anchorDeltaV i ≠ 0) (N : (i : Fin n_i) → Fin (n_p i) → ℕ) :
    Set.InjOn (synthesizeMultiAPTrajectory mu t₀ chain extraRevs n_p N)
      {α | ∀ i : Fin n_i, IsValidAlphaChain (α i)} := by
  intro α₁ hα₁ α₂ hα₂ htraj; funext i k
  have hopp' := fun m hm ↦ (h.isNonOpposingAnchor_extendBaseRevs extraRevs m).mpr (hopp m hm)
  have hsub_eq : ∀ j : Fin (n_p i + 1), subImpulseVec (α₁ i) (chain.anchorDeltaV i) j =
      subImpulseVec (α₂ i) (chain.anchorDeltaV i) j := fun j ↦ by
    have himp := congrArg (fun tr ↦ tr.impulseVector (subImpulseIndex n_p i j)) htraj
    rw [synthesizeMultiAPTrajectory_def, synthesizeMultiAPTrajectory_def,
      impulseVector_toImpulsiveTrajectory, impulseVector_toImpulsiveTrajectory,
      expandPhasingChain_eq, expandPhasingChain_eq,
      anchorDeltaV_expandCore_subImpulseIndex (h.extendBaseRevs extraRevs) hopp' N hα₁ i j,
      anchorDeltaV_expandCore_subImpulseIndex (h.extendBaseRevs extraRevs) hopp' N hα₂ i j,
      h.anchorDeltaV_extendBaseRevs] at himp; exact himp
  have hcum : α₁ i k • chain.anchorDeltaV i = α₂ i k • chain.anchorDeltaV i := by
    rw [← sum_subImpulseVec_le_eq_smul (α₁ i) (chain.anchorDeltaV i) k,
      ← sum_subImpulseVec_le_eq_smul (α₂ i) (chain.anchorDeltaV i) k]
    exact Finset.sum_congr rfl fun j _ ↦ hsub_eq j
  exact smul_left_injective ℝ (hdv i (Nat.zero_lt_of_lt k.isLt)) hcum

/-- Distinct valid impulse-ratio chains `α₁ ≠ α₂` synthesize distinct global 3D trajectories. -/
theorem synthesizeMultiAPTrajectory_injective {mu : ℝ} (t₀ : ℝ) {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (h : IsBoundKeplerChain mu chain)
    (extraRevs : Fin (n_i + 1) → ℕ) {n_p : Fin n_i → ℕ}
    (hopp : ∀ i, 0 < n_p i → IsNonOpposingAnchor chain i)
    (hdv : ∀ i, 0 < n_p i → chain.anchorDeltaV i ≠ 0) (N : (i : Fin n_i) → Fin (n_p i) → ℕ)
    {α₁ α₂ : (i : Fin n_i) → Fin (n_p i) → ℝ} (hα₁ : ∀ i, IsValidAlphaChain (α₁ i))
    (hα₂ : ∀ i, IsValidAlphaChain (α₂ i)) (hne : α₁ ≠ α₂) :
    synthesizeMultiAPTrajectory mu t₀ chain extraRevs n_p N α₁ ≠
      synthesizeMultiAPTrajectory mu t₀ chain extraRevs n_p N α₂ :=
  fun heq ↦ hne (injOn_synthesizeMultiAPTrajectory t₀ h extraRevs hopp hdv N hα₁ hα₂ heq)

/-! ### Three-dimensional inclination-change period non-monotonicity counterexample -/

private def eX3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
private def eY3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
private def eZ3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

private lemma inner_euclidean3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]
private lemma norm_sq_euclidean3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean3]; ring

private lemma norm_eX3 : ‖eX3‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_euclidean3]; norm_num [eX3])
private lemma norm_eY3 : ‖eY3‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_euclidean3]; norm_num [eY3])
private lemma norm_eZ3 : ‖eZ3‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_euclidean3]; norm_num [eZ3])
private lemma inner_eX3_eY3 : ⟪eX3, eY3⟫_ℝ = 0 := by rw [inner_euclidean3]; norm_num [eX3, eY3]
private lemma inner_eX3_eZ3 : ⟪eX3, eZ3⟫_ℝ = 0 := by rw [inner_euclidean3]; norm_num [eX3, eZ3]

private noncomputable def disc2CircArc : ℝ → EuclideanSpace ℝ (Fin 3) :=
  Dynamics.circularKeplerOrbit 1 1 eX3 eY3
private noncomputable def disc2EllArc : ℝ → EuclideanSpace ℝ (Fin 3) :=
  Dynamics.perifocalKeplerOrbit 1 (100 / 79) (21 / 100) 0 eX3 eZ3
private noncomputable def disc2TargetArc : ℝ → EuclideanSpace ℝ (Fin 3) :=
  Dynamics.circularKeplerOrbit 1 (121 / 79) (-eX3) (-eZ3)
private noncomputable def disc2HalfPeriod : ℝ :=
  Dynamics.keplerPeriodOfSma 1 (100 / 79) / 2

/-- Explicit non-degenerate 3D `TwoImpulseBaseTrajectory` (`mu = 1`) transferring from the
$x$-$y$ unit circle at `(1, 0, 0)` (`v_in = (0, 1, 0)`) along an $x$-$z$ transfer ellipse for
half a period (`t_pf > 0`) to apoapsis `(-121 / 79, 0, 0)` and circularizing into an $x$-$z$
circle of radius `121 / 79` (`Δv₀ ≠ 0`, `Δv₁ ≠ 0`). -/
noncomputable def discrepancy2Chain : TwoImpulseBaseTrajectory :=
  mkTwoImpulseBase disc2CircArc disc2EllArc disc2TargetArc 0 disc2HalfPeriod 0

private lemma discrepancy2Chain_eq : discrepancy2Chain =
    mkTwoImpulseBase disc2CircArc disc2EllArc disc2TargetArc 0 disc2HalfPeriod 0 := rfl
private lemma discrepancy2Chain_baseArcs_zero :
    discrepancy2Chain.baseArcs 0 = disc2CircArc := by simp [discrepancy2Chain_eq]
private lemma discrepancy2Chain_baseArcs_one :
    discrepancy2Chain.baseArcs 1 = disc2EllArc := by simp [discrepancy2Chain_eq]
private lemma discrepancy2Chain_baseArcs_two :
    discrepancy2Chain.baseArcs 2 = disc2TargetArc := by simp [discrepancy2Chain_eq]
private lemma discrepancy2Chain_segDurations_zero :
    discrepancy2Chain.segDurations 0 = 0 := by simp [discrepancy2Chain_eq]
private lemma discrepancy2Chain_segDurations_one :
    discrepancy2Chain.segDurations 1 = disc2HalfPeriod := by simp [discrepancy2Chain_eq]
private lemma discrepancy2Chain_segDurations_two :
    discrepancy2Chain.segDurations 2 = 0 := by simp [discrepancy2Chain_eq]

private lemma disc2HalfPeriod_pos : 0 < disc2HalfPeriod :=
  div_pos (Dynamics.keplerPeriodOfSma_pos zero_lt_one (by norm_num)) two_pos
private lemma disc2CircArc_zero : disc2CircArc 0 = eX3 := by
  dsimp [disc2CircArc]; rw [Dynamics.circularKeplerOrbit_zero, one_smul]
private lemma deriv_disc2CircArc_zero : deriv disc2CircArc 0 = eY3 := by
  dsimp [disc2CircArc]; rw [Dynamics.deriv_circularKeplerOrbit]; norm_num
private lemma disc2TargetArc_zero : disc2TargetArc 0 = (-121 / 79 : ℝ) • eX3 := by
  dsimp [disc2TargetArc]; rw [Dynamics.circularKeplerOrbit_zero, smul_neg, ← neg_smul]; norm_num
private lemma deriv_disc2TargetArc_zero :
    deriv disc2TargetArc 0 = (-Real.sqrt (79 / 121)) • eZ3 := by
  dsimp [disc2TargetArc]; rw [Dynamics.deriv_circularKeplerOrbit]
  rw [mul_zero, Real.sin_zero, Real.cos_zero, mul_zero, neg_zero, zero_smul, zero_add,
    mul_one, smul_neg, ← neg_smul]; congr 1
  have hnn : 0 ≤ (121 / 79 : ℝ) * Real.sqrt (1 / (121 / 79 : ℝ) ^ 3) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have heq : (121 / 79 : ℝ) * Real.sqrt (1 / (121 / 79 : ℝ) ^ 3) = Real.sqrt (79 / 121) :=
    (sq_eq_sq₀ hnn (Real.sqrt_nonneg _)).mp
      (by rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
  rw [heq]
private lemma disc2EllArc_zero : disc2EllArc 0 = eX3 := by
  dsimp [disc2EllArc]
  rw [Dynamics.perifocalKeplerOrbit_def, mul_zero, add_zero,
    Dynamics.keplerEccentricAnomaly_zero_right, Real.cos_zero, Real.sin_zero]; norm_num
private lemma disc2Mean_half :
    Dynamics.keplerMeanMotion 1 (100 / 79) * disc2HalfPeriod = Real.pi := by
  dsimp [disc2HalfPeriod]; rw [← mul_div_assoc,
    Dynamics.keplerMeanMotion_mul_keplerPeriodOfSma zero_lt_one (by norm_num)]; ring
private lemma disc2EllArc_half : disc2EllArc disc2HalfPeriod = (-121 / 79 : ℝ) • eX3 := by
  dsimp [disc2EllArc]
  rw [Dynamics.perifocalKeplerOrbit_def, disc2Mean_half, add_zero,
    Dynamics.keplerEccentricAnomaly_pi, Real.cos_pi, Real.sin_pi]; norm_num
private lemma deriv_disc2EllArc_zero : deriv disc2EllArc 0 = (11 / 10 : ℝ) • eZ3 := by
  dsimp [disc2EllArc]
  rw [Dynamics.deriv_perifocalKeplerOrbit (by norm_num) (by norm_num), mul_zero, add_zero,
    Dynamics.keplerEccentricAnomaly_zero_right, Real.cos_zero, Real.sin_zero, neg_zero, zero_smul,
    zero_add, mul_one, mul_one, smul_smul]; congr 1
  have hnn : 0 ≤ (100 / 79 : ℝ) * Dynamics.keplerMeanMotion 1 (100 / 79) /
      (1 - 21 / 100) * Real.sqrt (1 - (21 / 100 : ℝ) ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (Dynamics.keplerMeanMotion_pos zero_lt_one (by norm_num)).le) (by norm_num)) (by positivity)
  refine (sq_eq_sq₀ hnn (show (0 : ℝ) ≤ 11 / 10 by norm_num)).mp ?_
  rw [mul_pow, div_pow, mul_pow, Dynamics.keplerMeanMotion_sq zero_le_one (by norm_num),
    Real.sq_sqrt (by norm_num)]; norm_num
private lemma deriv_disc2EllArc_half :
    deriv disc2EllArc disc2HalfPeriod = (-79 / 110 : ℝ) • eZ3 := by
  dsimp [disc2EllArc]
  rw [Dynamics.deriv_perifocalKeplerOrbit (by norm_num) (by norm_num), disc2Mean_half, add_zero,
    Dynamics.keplerEccentricAnomaly_pi, Real.cos_pi, Real.sin_pi, neg_zero, zero_smul, zero_add,
    smul_smul]; congr 1
  have hnn : 0 ≤ (100 / 79 : ℝ) * Dynamics.keplerMeanMotion 1 (100 / 79) /
      (1 + 21 / 100) * Real.sqrt (1 - (21 / 100 : ℝ) ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (Dynamics.keplerMeanMotion_pos zero_lt_one (by norm_num)).le) (by norm_num)) (by positivity)
  have hsq : (100 / 79 : ℝ) * Dynamics.keplerMeanMotion 1 (100 / 79) /
      (1 + 21 / 100) * Real.sqrt (1 - (21 / 100 : ℝ) ^ 2) = 79 / 110 :=
    (sq_eq_sq₀ hnn (by norm_num)).mp (by
      rw [mul_pow, div_pow, mul_pow, Dynamics.keplerMeanMotion_sq zero_le_one (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num)
  have halg : (100 / 79 : ℝ) * Dynamics.keplerMeanMotion 1 (100 / 79) / (1 - 21 / 100 * -1) *
      (Real.sqrt (1 - (21 / 100 : ℝ) ^ 2) * -1) = -((100 / 79 : ℝ) *
      Dynamics.keplerMeanMotion 1 (100 / 79) / (1 + 21 / 100) *
      Real.sqrt (1 - (21 / 100 : ℝ) ^ 2)) := by ring
  rw [halg, hsq]; norm_num

/-- `discrepancy2Chain` is a valid bound non-collinear 3D Keplerian base chain for `mu = 1`. -/
theorem isBoundKeplerChain_discrepancy2Chain : IsBoundKeplerChain 1 discrepancy2Chain := by
  have hcirc0 : disc2CircArc = Dynamics.perifocalKeplerOrbit 1 1 0 0 eX3 eY3 :=
    funext fun t ↦ (Dynamics.perifocalKeplerOrbit_zero_ecc_zero_phase 1 1 eX3 eY3 t).symm
  have hcirc2 : disc2TargetArc = Dynamics.perifocalKeplerOrbit 1 (121 / 79) 0 0 (-eX3) (-eZ3) :=
    funext fun t ↦ (Dynamics.perifocalKeplerOrbit_zero_ecc_zero_phase 1 (121 / 79)
      (-eX3) (-eZ3) t).symm
  have hnx : ‖-eX3‖ = 1 := by rw [norm_neg, norm_eX3]
  have hnz : ‖-eZ3‖ = 1 := by rw [norm_neg, norm_eZ3]
  have hxz : ⟪-eX3, -eZ3⟫_ℝ = 0 := by rw [inner_neg_neg, inner_eX3_eZ3]
  have hseg : ∀ s : Fin 3, Dynamics.IsKeplerSolutionOn 1 (discrepancy2Chain.baseArcs s) Set.univ ∧
      Dynamics.visVivaEnergy 1 (discrepancy2Chain.baseArcs s 0)
        (deriv (discrepancy2Chain.baseArcs s) 0) < 0 ∧
      LinearIndependent ℝ ![discrepancy2Chain.baseArcs s 0,
        deriv (discrepancy2Chain.baseArcs s) 0] ∧
      ∀ (k : ℤ) (t : ℝ),
        discrepancy2Chain.baseArcs s (t + k * discrepancy2Chain.segPeriod 1 s) =
          discrepancy2Chain.baseArcs s t ∧
        deriv (discrepancy2Chain.baseArcs s) (t + k * discrepancy2Chain.segPeriod 1 s) =
          deriv (discrepancy2Chain.baseArcs s) t := fun s ↦ by
    fin_cases s <;> dsimp
    · rw [segPeriod_def, discrepancy2Chain_baseArcs_zero]
      refine ⟨Dynamics.isKeplerSolutionOn_circularKeplerOrbit norm_eX3 norm_eY3 inner_eX3_eY3
        zero_lt_one zero_lt_one, ?_, ?_, fun k t ↦ ?_⟩
      · dsimp [disc2CircArc]
        rw [Dynamics.visVivaEnergy_circularKeplerOrbit norm_eX3 norm_eY3 inner_eX3_eY3 zero_lt_one
          zero_lt_one 0]; norm_num
      · rw [disc2CircArc_zero, deriv_disc2CircArc_zero,
          ← Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent,
          Dynamics.keplerAngularMomentumSq_def, norm_eX3, norm_eY3, inner_eX3_eY3]; norm_num
      · rw [hcirc0, Dynamics.keplerStatePeriod_perifocalKeplerOrbit norm_eX3 norm_eY3
          inner_eX3_eY3 zero_lt_one zero_lt_one le_rfl zero_lt_one 0 0]
        exact ⟨Dynamics.perifocalKeplerOrbit_periodic zero_lt_one zero_lt_one le_rfl zero_lt_one 0
          eX3 eY3 t k, Dynamics.deriv_perifocalKeplerOrbit_periodic zero_lt_one zero_lt_one le_rfl
          zero_lt_one 0 eX3 eY3 t k⟩
    · rw [segPeriod_def, discrepancy2Chain_baseArcs_one]
      refine ⟨Dynamics.isKeplerSolutionOn_perifocalKeplerOrbit norm_eX3 norm_eZ3 inner_eX3_eZ3
        zero_lt_one (a := 100 / 79) (e := 21 / 100) (by norm_num) (by norm_num) (by norm_num) 0, ?_,
        ?_, fun k t ↦ ?_⟩
      · dsimp [disc2EllArc]
        rw [Dynamics.visVivaEnergy_perifocalKeplerOrbit norm_eX3 norm_eZ3 inner_eX3_eZ3
          zero_lt_one (a := 100 / 79) (e := 21 / 100) (by norm_num) (by norm_num) (by norm_num) 0
          0]; norm_num
      · rw [disc2EllArc_zero, deriv_disc2EllArc_zero,
          ← Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent,
          Dynamics.keplerAngularMomentumSq_def, norm_eX3, norm_smul, norm_eZ3,
          real_inner_smul_right, inner_eX3_eZ3]; norm_num
      · dsimp [disc2EllArc]
        rw [Dynamics.keplerStatePeriod_perifocalKeplerOrbit norm_eX3 norm_eZ3 inner_eX3_eZ3
          zero_lt_one (a := 100 / 79) (e := 21 / 100) (by norm_num) (by norm_num) (by norm_num) 0 0]
        exact ⟨Dynamics.perifocalKeplerOrbit_periodic zero_lt_one (by norm_num) (by norm_num)
          (by norm_num) 0 eX3 eZ3 t k, Dynamics.deriv_perifocalKeplerOrbit_periodic zero_lt_one
          (by norm_num) (by norm_num) (by norm_num) 0 eX3 eZ3 t k⟩
    · rw [segPeriod_def, discrepancy2Chain_baseArcs_two]
      refine ⟨Dynamics.isKeplerSolutionOn_circularKeplerOrbit hnx hnz hxz
        (by norm_num) zero_lt_one, ?_, ?_, fun k t ↦ ?_⟩
      · dsimp [disc2TargetArc]
        rw [Dynamics.visVivaEnergy_circularKeplerOrbit hnx hnz hxz (by norm_num) zero_lt_one 0]
        norm_num
      · rw [disc2TargetArc_zero, deriv_disc2TargetArc_zero,
          ← Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent,
          Dynamics.keplerAngularMomentumSq_def, norm_smul, norm_smul, norm_eX3, norm_eZ3,
          real_inner_smul_left, real_inner_smul_right, inner_eX3_eZ3, mul_zero, mul_zero,
          zero_pow (by decide), sub_zero, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        exact mul_pos (sq_pos_of_ne_zero (by norm_num))
          (sq_pos_of_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
      · rw [hcirc2, Dynamics.keplerStatePeriod_perifocalKeplerOrbit hnx hnz hxz zero_lt_one
          (by norm_num) le_rfl zero_lt_one 0 0]
        exact ⟨Dynamics.perifocalKeplerOrbit_periodic zero_lt_one (by norm_num) le_rfl zero_lt_one
          0 (-eX3) (-eZ3) t k, Dynamics.deriv_perifocalKeplerOrbit_periodic zero_lt_one
          (by norm_num) le_rfl zero_lt_one 0 (-eX3) (-eZ3) t k⟩
  refine isBoundKeplerChain_iff.mpr ⟨zero_lt_one, fun s ↦ by
    fin_cases s <;> dsimp
    · rw [discrepancy2Chain_segDurations_zero]
    · rw [discrepancy2Chain_segDurations_one]; exact disc2HalfPeriod_pos.le
    · rw [discrepancy2Chain_segDurations_two],
    fun s ↦ (hseg s).1, fun s ↦ (hseg s).2.1, fun s ↦ (hseg s).2.2.1,
    fun s k t ↦ (hseg s).2.2.2 k t, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · rw [discrepancy2Chain_segDurations_zero, discrepancy2Chain_baseArcs_zero,
      discrepancy2Chain_baseArcs_one, disc2CircArc_zero, disc2EllArc_zero]
  · rw [discrepancy2Chain_segDurations_one, discrepancy2Chain_baseArcs_one,
      discrepancy2Chain_baseArcs_two, disc2EllArc_half, disc2TargetArc_zero]

/-- Strict positivity of the connecting phase-free duration $t_{\mathrm{pf}} > 0$ on
`discrepancy2Chain`. -/
theorem segDurations_one_pos_discrepancy2Chain : 0 < discrepancy2Chain.segDurations 1 := by
  rw [discrepancy2Chain_segDurations_one]; exact disc2HalfPeriod_pos

/-- On `discrepancy2Chain`, the initial period $T_0$ is strictly smaller than $T_f$. -/
theorem initialPeriod_lt_targetPeriod_discrepancy2Chain :
    discrepancy2Chain.initialPeriod 1 < discrepancy2Chain.targetPeriod 1 := by
  rw [initialPeriod_def, targetPeriod_def, segPeriod_def, segPeriod_def]
  have hE₀ : Dynamics.visVivaEnergy 1 (discrepancy2Chain.baseArcs 0 0)
      (deriv (discrepancy2Chain.baseArcs 0) 0) = -1 / 2 := by
    rw [discrepancy2Chain_baseArcs_zero]; dsimp [disc2CircArc]
    simpa using Dynamics.visVivaEnergy_circularKeplerOrbit norm_eX3 norm_eY3 inner_eX3_eY3
      zero_lt_one zero_lt_one 0
  have hE₂ : Dynamics.visVivaEnergy 1 (discrepancy2Chain.baseArcs (Fin.last 2) 0)
      (deriv (discrepancy2Chain.baseArcs (Fin.last 2)) 0) = -79 / 242 := by
    change Dynamics.visVivaEnergy 1 (discrepancy2Chain.baseArcs 2 0)
      (deriv (discrepancy2Chain.baseArcs 2) 0) = -79 / 242
    rw [discrepancy2Chain_baseArcs_two]; dsimp [disc2TargetArc]
    rw [Dynamics.visVivaEnergy_circularKeplerOrbit (by rw [norm_neg, norm_eX3])
      (by rw [norm_neg, norm_eZ3]) (by rw [inner_neg_neg, inner_eX3_eZ3]) (by norm_num)
      zero_lt_one 0]; norm_num
  exact Dynamics.keplerStatePeriod_lt_of_visVivaEnergy_lt zero_lt_one (by linarith) (by linarith)

private lemma anchorPos_zero_disc2 : discrepancy2Chain.anchorPos 0 = eX3 := by
  rw [anchorPos_def, Fin.castSucc_zero, discrepancy2Chain_baseArcs_zero,
    discrepancy2Chain_segDurations_zero]; exact disc2CircArc_zero
private lemma velIn_zero_disc2 : discrepancy2Chain.velIn 0 = eY3 := by
  rw [velIn_def, Fin.castSucc_zero, discrepancy2Chain_baseArcs_zero,
    discrepancy2Chain_segDurations_zero]; exact deriv_disc2CircArc_zero
private lemma velOut_zero_disc2 : discrepancy2Chain.velOut 0 = (11 / 10 : ℝ) • eZ3 := by
  rw [velOut_def, Fin.succ_zero_eq_one, discrepancy2Chain_baseArcs_one]
  exact deriv_disc2EllArc_zero
private lemma velIn_one_disc2 :
    discrepancy2Chain.velIn 1 = (-79 / 110 : ℝ) • eZ3 := by
  rw [velIn_def, show (1 : Fin 2).castSucc = 1 by rfl, discrepancy2Chain_baseArcs_one,
    discrepancy2Chain_segDurations_one]; exact deriv_disc2EllArc_half
private lemma velOut_one_disc2 :
    discrepancy2Chain.velOut 1 = (-Real.sqrt (79 / 121)) • eZ3 := by
  rw [velOut_def, show (1 : Fin 2).succ = 2 by rfl, discrepancy2Chain_baseArcs_two]
  exact deriv_disc2TargetArc_zero

private lemma disc2_lt_sqrt : (79 / 110 : ℝ) < Real.sqrt (79 / 121) := by
  refine (Real.lt_sqrt (by norm_num)).mpr ?_; norm_num

/-- Both impulse anchors of `discrepancy2Chain` apply strictly nonzero $\Delta \bm{v}$. -/
theorem anchorDeltaV_ne_zero_discrepancy2Chain :
    ∀ i : Fin 2, discrepancy2Chain.anchorDeltaV i ≠ 0 := fun i ↦ by
  fin_cases i <;> dsimp
  · intro h
    have hz := congrArg (fun v ↦ v.ofLp 1) h
    rw [anchorDeltaV_def, velOut_zero_disc2, velIn_zero_disc2] at hz
    norm_num [eY3, eZ3] at hz
  · intro h
    have hz := congrArg (fun v ↦ v.ofLp 2) h
    rw [anchorDeltaV_def, velOut_one_disc2, velIn_one_disc2] at hz
    change -Real.sqrt (79 / 121) * 1 - (-79 / 110 : ℝ) * 1 = 0 at hz
    linarith [disc2_lt_sqrt]

/-- Both impulse anchors of `discrepancy2Chain` satisfy `IsNonOpposingAnchor`. -/
theorem isNonOpposingAnchor_discrepancy2Chain :
    ∀ i : Fin 2, IsNonOpposingAnchor discrepancy2Chain i := fun i ↦ by
  refine isBoundKeplerChain_discrepancy2Chain.isNonOpposingAnchor_of_inner_nonneg ?_
  fin_cases i <;> dsimp
  · rw [anchorPos_zero_disc2, velIn_zero_disc2, velOut_zero_disc2, inner_euclidean3]
    simp [Dynamics.ofLp_keplerAngularMomentum3D, crossProduct, eX3, eY3, eZ3]
  · have hpos : discrepancy2Chain.anchorPos 1 = (-121 / 79 : ℝ) • eX3 := by
      rw [anchorPos_def, show (1 : Fin 2).castSucc = 1 by rfl, discrepancy2Chain_baseArcs_one,
        discrepancy2Chain_segDurations_one, disc2EllArc_half]
    rw [hpos, velIn_one_disc2, velOut_one_disc2, inner_euclidean3]
    simp only [Dynamics.ofLp_keplerAngularMomentum3D, crossProduct, eX3, eZ3]
    norm_num [Matrix.vecHead, Matrix.vecTail]
    positivity

/-- Both impulse anchors of `discrepancy2Chain` satisfy $T_i(0) < T_i(1)$ (strict non-trivial
endpoint period windows). -/
theorem anchorPeriodZero_lt_anchorPeriodOne_discrepancy2Chain :
    ∀ i : Fin 2, discrepancy2Chain.anchorPeriodZero 1 i < discrepancy2Chain.anchorPeriodOne 1 i :=
  fun i ↦ by
  fin_cases i <;> dsimp
  · have hb := isBoundKeplerChain_discrepancy2Chain
    rw [anchorPeriodZero_def, anchorPeriodOne_def]
    refine Dynamics.keplerStatePeriod_lt_of_visVivaEnergy_lt zero_lt_one ?_
      (hb.visVivaEnergy_velOut_neg 0)
    rw [anchorPos_zero_disc2, velIn_zero_disc2, velOut_zero_disc2, Dynamics.visVivaEnergy_def,
      Dynamics.visVivaEnergy_def, norm_eY3, norm_smul, norm_eZ3, Real.norm_eq_abs]; norm_num
  · refine isBoundKeplerChain_discrepancy2Chain.anchorPeriodZero_lt_anchorPeriodOne_of_prograde ?_
    refine (isProgradeAnchor_iff).mpr ⟨anchorDeltaV_ne_zero_discrepancy2Chain 1, ?_⟩
    rw [anchorDeltaV_def, velIn_one_disc2, velOut_one_disc2, inner_euclidean3]
    change 0 ≤ (-79 / 110 : ℝ) * 0 * (-Real.sqrt (79 / 121) * 0 - (-79 / 110 : ℝ) * 0) +
      (-79 / 110 : ℝ) * 0 * (-Real.sqrt (79 / 121) * 0 - (-79 / 110 : ℝ) * 0) +
      (-79 / 110 : ℝ) * 1 * (-Real.sqrt (79 / 121) * 1 - (-79 / 110 : ℝ) * 1)
    nlinarith [disc2_lt_sqrt]

private lemma disc2_inner_in :
    ⟪discrepancy2Chain.velIn 0, discrepancy2Chain.anchorDeltaV 0⟫_ℝ < 0 := by
  rw [anchorDeltaV_def, velIn_zero_disc2, velOut_zero_disc2, inner_euclidean3]; norm_num [eY3, eZ3]
private lemma disc2_inner_out :
    0 < ⟪discrepancy2Chain.velIn 0 + discrepancy2Chain.anchorDeltaV 0,
      discrepancy2Chain.anchorDeltaV 0⟫_ℝ := by
  rw [velIn_add_anchorDeltaV, anchorDeltaV_def, velIn_zero_disc2, velOut_zero_disc2,
    inner_euclidean3]; norm_num [eY3, eZ3]
private lemma disc2_hE_in :
    Dynamics.visVivaEnergy 1 (discrepancy2Chain.anchorPos 0) (discrepancy2Chain.velIn 0) < 0 :=
  isBoundKeplerChain_discrepancy2Chain.visVivaEnergy_velIn_neg 0
private lemma disc2_hE_out :
    Dynamics.visVivaEnergy 1 (discrepancy2Chain.anchorPos 0)
      (discrepancy2Chain.velIn 0 + discrepancy2Chain.anchorDeltaV 0) < 0 :=
  isBoundKeplerChain_discrepancy2Chain.visVivaEnergy_velIn_add_anchorDeltaV_neg 0

/-- **Interior period drop below both endpoints** at $\alpha^* = 100 / 221 \in (0, 1)$ on
`discrepancy2Chain`, despite $T_0 < T_f$, $t_{\mathrm{pf}} > 0$, and $T_i(0) < T_i(1)$ at both
anchors. -/
theorem anchorPeriodAt_lt_min_discrepancy2Chain :
    (100 / 221 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      discrepancy2Chain.anchorPeriodAt 1 0 (100 / 221) <
        min (discrepancy2Chain.anchorPeriodZero 1 0) (discrepancy2Chain.anchorPeriodOne 1 0) := by
  refine ⟨by constructor <;> norm_num, ?_⟩
  have hα_eq : (100 / 221 : ℝ) = -⟪discrepancy2Chain.velIn 0, discrepancy2Chain.anchorDeltaV 0⟫_ℝ /
      ‖discrepancy2Chain.anchorDeltaV 0‖ ^ 2 := by
    rw [anchorDeltaV_def, velIn_zero_disc2, velOut_zero_disc2, inner_euclidean3,
      norm_sq_euclidean3]; norm_num [eY3, eZ3]
  rw [anchorPeriodAt_def, anchorPeriodZero_def, anchorPeriodOne_def, ← velIn_add_anchorDeltaV,
    hα_eq]
  exact Dynamics.keplerStatePeriod_add_smul_lt_min_endpoints zero_lt_one disc2_hE_in disc2_hE_out
    disc2_inner_in disc2_inner_out

/-- Failure of `MonotoneOn` for `discrepancy2Chain.anchorPeriodAt 1 0` on `[0, 1]`. -/
theorem not_monotoneOn_anchorPeriodAt_discrepancy2Chain :
    ¬ MonotoneOn (discrepancy2Chain.anchorPeriodAt 1 0) (Set.Icc 0 1) := by
  rw [funext (anchorPeriodAt_def 1 discrepancy2Chain 0)]
  exact Dynamics.not_monotoneOn_keplerStatePeriod_add_smul zero_lt_one disc2_hE_in disc2_hE_out
    disc2_inner_in disc2_inner_out

/-- Failure of `AntitoneOn` for `discrepancy2Chain.anchorPeriodAt 1 0` on `[0, 1]`. -/
theorem not_antitoneOn_anchorPeriodAt_discrepancy2Chain :
    ¬ AntitoneOn (discrepancy2Chain.anchorPeriodAt 1 0) (Set.Icc 0 1) := by
  rw [funext (anchorPeriodAt_def 1 discrepancy2Chain 0)]
  exact Dynamics.not_antitoneOn_keplerStatePeriod_add_smul zero_lt_one disc2_hE_in disc2_hE_out
    disc2_inner_in disc2_inner_out

end Papers.arxiv_2501_01583
