module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcello Guarro and Ricardo G. Sanfelice,
   "An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock Synchronization",
   arXiv:2210.10185 (v1), https://arxiv.org/abs/2210.10185. Original paper copyright (c) 2022
   Marcello Guarro and Ricardo G. Sanfelice, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_10185.HybridModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Completeness, Closed-Form Hybrid Trajectories, and Forward Invariance of the Initialization Set

Lean 4 formalization of Section 4.3 (, compiled lines 1201–1549) of
Marcello Guarro and Ricardo G. Sanfelice, *An Adaptive Hybrid Control Algorithm for Sender-Receiver
Clock Synchronization* (`arXiv:2210.10185v1`, staged at
`HySendRec_ClockSync.tex`), proved under standard Lean axioms.

## Main declarations & source correspondence

* Lemma 4.2: `flowUnionJump_eq_stateSet_of_eq`,
  `flowUnionJump_ne_stateSet_of_lt`, `flowUnionJump_eq_stateSet_iff`, `twoAgentErrorFlowStep`,
  `twoAgentErrorDetJump`, `twoAgentErrorSeq`, `twoAgentErrorSched`, `twoAgentErrorTraj`,
  `isCompleteSolution_twoAgentErrorTraj`, `eq_twoAgentErrorTraj_of_isSolution`,
  `exists_nontrivialSolution_twoAgentError`, `isComplete_of_isMaximalSolution_twoAgentError`,
  `exists_isMaximalSolution_twoAgent`, `isComplete_of_isMaximalSolution_twoAgent`.
* Initialization set $\mathcal{M}$ (`\eqref{set:M}`), Lemma 4.3, and
  Lemma 4.4: `rhoI`, `rhoK`, `initSetPiece`, `initSet`,
  `isForwardInvariant_initSet`, `isForwardInvariant_isErrorConsistent`,
  `errVec_jump6_eq_jumpGainMat`, `exists_shifted_maximalSolution_mem_initSet`,
  `eventually_mem_initSet_of_isMaximalSolution`.

## Formalization Notes

* In Lemma 4.2 (, `arXiv:2210.10185v1`, line 1202), $C_\varepsilon \cup
  D_\varepsilon = \mathcal{X}_\varepsilon$ holds iff $c = d$ (`flowUnionJump_eq_stateSet_iff`); for
  $0 \le c < d$, states with $q = 0$ and $\tau \in (c, d]$ witness $C_\varepsilon \cup D_\varepsilon
  \ne \mathcal{X}_\varepsilon$ (`flowUnionJump_ne_stateSet_of_lt`).
-/

@[expose] public section
namespace Papers.arxiv_2210_10185
open scoped Matrix

/-! ### 1. Domain Inclusion vs. Strict Subset -/
section DomainInclusion
/-- For `0 ≤ c` and `0 ≤ d`, `twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d` equals
`twoAgentErrorFlowSet c d`. -/
theorem flowUnionJump_eq_flowSet {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d = twoAgentErrorFlowSet c d := by
  refine Set.union_eq_self_of_subset_right fun _ hx ↦ ?_
  obtain ⟨_, hxS, hτ0, _⟩ :=
    mem_twoAgentJumpSet_iff.mp (mem_twoAgentErrorJumpSet_iff_baseState.mp hx)
  exact mem_twoAgentErrorFlowSet_iff_baseState.mpr <| (mem_modeSet_iff.mp hxS.2.2).imp
    (fun hq0 ↦ ⟨hxS, hq0, hτ0.symm ▸ ⟨le_rfl, hc⟩⟩) (fun hq1 ↦ ⟨hxS, hq1, hτ0.symm ▸ ⟨le_rfl, hd⟩⟩)
/-- When `c = d`, `twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d = twoAgentErrorStateSet d`. -/
theorem flowUnionJump_eq_stateSet_of_eq {c d : ℝ} (hcd : c = d) :
    twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d = twoAgentErrorStateSet d :=
  Set.Subset.antisymm
    (Set.union_subset (twoAgentErrorFlowSet_subset_stateSet c d)
      (twoAgentErrorJumpSet_subset_stateSet d))
    fun _ hx ↦ Or.inl <| (mem_modeSet_iff.mp hx.2.2).imp (fun hq0 ↦ ⟨hx, hq0, hcd ▸ hx.1⟩)
      (fun hq1 ↦ ⟨hx, hq1, hx.1⟩)
/-- When `0 ≤ c < d`, `twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d ≠ twoAgentErrorStateSet d`,
witnessed at `q = 0`, `p = 0`, `τ = (c + d) / 2`. -/
theorem flowUnionJump_ne_stateSet_of_lt {c d : ℝ} (hc : 0 ≤ c) (hlt : c < d) :
    twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d ≠ twoAgentErrorStateSet d := by
  intro heq; let x_ε := mkErrorState 0 (mkTwoAgentState 0 0 0 0 ((c + d) / 2) 0 0 0 0)
  have hxS : x_ε ∈ twoAgentErrorStateSet d :=
    ⟨⟨by simp [x_ε]; linarith, by simp [x_ε]; linarith⟩, by simp [x_ε], by simp [x_ε]⟩
  rcases heq ▸ hxS with (hC1 | hC2) | hD
  · linarith [show (c + d) / 2 ≤ c by simpa [x_ε] using hC1.2.2.2]
  · exact absurd (by simpa [x_ε] using hC2.2.1 : (0 : ℝ) = 1) zero_ne_one
  · obtain ⟨_, _, hτ0, _⟩ := mem_twoAgentErrorJumpSet_iff.mp hD
    linarith [show (c + d) / 2 = 0 by simpa [x_ε] using hτ0]
/-- For `0 ≤ c ≤ d`, `twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d = twoAgentErrorStateSet d`
holds if and only if `c = d`. -/
theorem flowUnionJump_eq_stateSet_iff {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d = twoAgentErrorStateSet d ↔ c = d :=
  ⟨fun heq ↦ hcd.lt_or_eq.resolve_left fun hlt ↦ flowUnionJump_ne_stateSet_of_lt hc hlt heq,
    flowUnionJump_eq_stateSet_of_eq⟩
end DomainInclusion

/-! ### 2. Closed-Form Trajectory, Truncation Uniqueness, and Completeness -/
section ClosedFormTrajectory
/-- Exact continuous-time flow advance `x_ε + t • twoAgentErrorFlowMap x_ε` over elapsed `t : ℝ`. -/
def twoAgentErrorFlowStep (x_ε : TwoAgentErrorSpace) (t : ℝ) : TwoAgentErrorSpace :=
  x_ε + t • twoAgentErrorFlowMap x_ε
theorem twoAgentErrorFlowStep_def (x_ε : TwoAgentErrorSpace) (t : ℝ) :
    twoAgentErrorFlowStep x_ε t = x_ε + t • twoAgentErrorFlowMap x_ε := rfl
section FlowStepCoords
variable (x_ε : TwoAgentErrorSpace) (t : ℝ)
@[simp, grind =] theorem errVec_twoAgentErrorFlowStep_zero :
    errVec (twoAgentErrorFlowStep x_ε t) 0 = errVec x_ε 0 + errVec x_ε 1 * t := by
  change errVec x_ε 0 + t * errVec (twoAgentErrorFlowMap x_ε) 0 = _; simp; ring
@[simp, grind =] theorem errVec_twoAgentErrorFlowStep_one :
    errVec (twoAgentErrorFlowStep x_ε t) 1 = errVec x_ε 1 := by
  change errVec x_ε 1 + t * errVec (twoAgentErrorFlowMap x_ε) 1 = _; simp
@[simp, grind =] theorem tauICoord_twoAgentErrorFlowStep :
    tauICoord (baseState (twoAgentErrorFlowStep x_ε t)) =
      tauICoord (baseState x_ε) + aICoord (baseState x_ε) * t := by
  change tauICoord (baseState x_ε) + t * tauICoord (twoAgentFlowMap (baseState x_ε)) = _
  rw [twoAgentFlowMap_def, tauICoord_mkTwoAgentState]; ring
@[simp, grind =] theorem tauKCoord_twoAgentErrorFlowStep :
    tauKCoord (baseState (twoAgentErrorFlowStep x_ε t)) =
      tauKCoord (baseState x_ε) + aKCoord (baseState x_ε) * t := by
  change tauKCoord (baseState x_ε) + t * tauKCoord (twoAgentFlowMap (baseState x_ε)) = _
  rw [twoAgentFlowMap_def, tauKCoord_mkTwoAgentState]; ring
@[simp, grind =] theorem aICoord_twoAgentErrorFlowStep :
    aICoord (baseState (twoAgentErrorFlowStep x_ε t)) = aICoord (baseState x_ε) := by
  change aICoord (baseState x_ε) + t * aICoord (twoAgentFlowMap (baseState x_ε)) = _
  rw [twoAgentFlowMap_def, aICoord_mkTwoAgentState]; ring
@[simp, grind =] theorem aKCoord_twoAgentErrorFlowStep :
    aKCoord (baseState (twoAgentErrorFlowStep x_ε t)) = aKCoord (baseState x_ε) := by
  change aKCoord (baseState x_ε) + t * aKCoord (twoAgentFlowMap (baseState x_ε)) = _
  rw [twoAgentFlowMap_def, aKCoord_mkTwoAgentState]; ring
@[simp, grind =] theorem timerCoord_twoAgentErrorFlowStep :
    timerCoord (baseState (twoAgentErrorFlowStep x_ε t)) = timerCoord (baseState x_ε) - t := by
  change timerCoord (baseState x_ε) + t * timerCoord (twoAgentFlowMap (baseState x_ε)) = _
  rw [twoAgentFlowMap_def, timerCoord_mkTwoAgentState]; ring
@[simp, grind =] theorem memICoord_twoAgentErrorFlowStep (j : Fin 6) :
    memICoord (baseState (twoAgentErrorFlowStep x_ε t)) j = memICoord (baseState x_ε) j := by
  change memICoord (baseState x_ε) j + t * memICoord (twoAgentFlowMap (baseState x_ε)) j = _
  rw [twoAgentFlowMap_def, memICoord_mkTwoAgentState, Pi.zero_apply]; ring
@[simp, grind =] theorem memKCoord_twoAgentErrorFlowStep (j : Fin 6) :
    memKCoord (baseState (twoAgentErrorFlowStep x_ε t)) j = memKCoord (baseState x_ε) j := by
  change memKCoord (baseState x_ε) j + t * memKCoord (twoAgentFlowMap (baseState x_ε)) j = _
  rw [twoAgentFlowMap_def, memKCoord_mkTwoAgentState, Pi.zero_apply]; ring
@[simp, grind =] theorem pCoord_twoAgentErrorFlowStep :
    pCoord (baseState (twoAgentErrorFlowStep x_ε t)) = pCoord (baseState x_ε) := by
  change pCoord (baseState x_ε) + t * pCoord (twoAgentFlowMap (baseState x_ε)) = _
  rw [twoAgentFlowMap_def, pCoord_mkTwoAgentState]; ring
@[simp, grind =] theorem qCoord_twoAgentErrorFlowStep :
    qCoord (baseState (twoAgentErrorFlowStep x_ε t)) = qCoord (baseState x_ε) := by
  change qCoord (baseState x_ε) + t * qCoord (twoAgentFlowMap (baseState x_ε)) = _
  rw [twoAgentFlowMap_def, qCoord_mkTwoAgentState]; ring
end FlowStepCoords
@[simp] theorem twoAgentErrorFlowStep_zero (x_ε : TwoAgentErrorSpace) :
    twoAgentErrorFlowStep x_ε 0 = x_ε := by simp [twoAgentErrorFlowStep_def]
@[simp] theorem twoAgentErrorFlowMap_flowStep (x_ε : TwoAgentErrorSpace) (t : ℝ) :
    twoAgentErrorFlowMap (twoAgentErrorFlowStep x_ε t) = twoAgentErrorFlowMap x_ε :=
  twoAgentErrorSpace_ext (by ext i; fin_cases i <;> simp) (by simp [twoAgentFlowMap_def])
/-- Continuity of `twoAgentErrorFlowStep x_ε` in elapsed time. -/
theorem continuous_twoAgentErrorFlowStep (x_ε : TwoAgentErrorSpace) :
    Continuous (twoAgentErrorFlowStep x_ε) :=
  continuous_const.add (continuous_id.smul continuous_const)
/-- Time derivative of `s ↦ twoAgentErrorFlowStep x_ε (s - t₀)` at `t`. -/
theorem hasDerivAt_twoAgentErrorFlowStep (x_ε : TwoAgentErrorSpace) (t₀ t : ℝ) :
    HasDerivAt (fun s ↦ twoAgentErrorFlowStep x_ε (s - t₀))
      (twoAgentErrorFlowMap (twoAgentErrorFlowStep x_ε (t - t₀))) t := by
  rw [twoAgentErrorFlowMap_flowStep]
  simpa [twoAgentErrorFlowStep_def] using
    (((hasDerivAt_id t).sub_const t₀).smul_const (twoAgentErrorFlowMap x_ε)).const_add x_ε
private lemma eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt f 0 s) {t : ℝ} (ht : t ∈ Set.Icc a b) : f t = f a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · obtain ⟨_, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (hf.mono (Set.Icc_subset_Icc_right ht.2)) fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
private noncomputable def errProjL (i : Fin 2) : TwoAgentErrorSpace →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).comp
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) TwoAgentSpace)
private noncomputable def baseProjL (k : Fin 19) : TwoAgentErrorSpace →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 19 ↦ ℝ) k).comp
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) TwoAgentSpace)
/-- On any slice `[a, b]` with `(a, j), (b, j) ∈ E_dom`, every solution of
`twoAgentErrorHybridSystem c d μ` equals `twoAgentErrorFlowStep (φ (a, j)) (t - a)`. -/
theorem eq_twoAgentErrorFlowStep_of_isSolution {c d μ : ℝ} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → TwoAgentErrorSpace} (hsol : (twoAgentErrorHybridSystem c d μ).IsSolution E_dom φ)
    {j : ℕ} {a b : ℝ} (ha : (a, j) ∈ E_dom) (hb : (b, j) ∈ E_dom)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : φ (t, j) = twoAgentErrorFlowStep (φ (a, j)) (t - a) := by
  have hcont := hsol.isHybridArc.continuousOn_Icc_of_mem ha hb
  have hcont_step : ContinuousOn (fun s ↦ twoAgentErrorFlowStep (φ (a, j)) (s - a)) (Set.Icc a b) :=
    ((continuous_twoAgentErrorFlowStep (φ (a, j))).comp
      (continuous_id.sub (continuous_const (y := a)))).continuousOn
  have hslice_deriv : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ φ (u, j)) (twoAgentErrorFlowMap (φ (s, j))) s := fun s hs ↦ by
    obtain ⟨v, hv, hd⟩ := hsol.exists_hasDerivAt
      (hsol.isHybridTimeDomain.Ioo_subset_interior_hybridTimeSlice ha hb (hs.1.trans hs.2) hs)
    rw [twoAgentErrorHybridSystem_flowMap, Set.mem_singleton_iff] at hv; exact hv ▸ hd
  have hproj : ∀ L : TwoAgentErrorSpace →L[ℝ] ℝ, (∀ y, L (twoAgentErrorFlowMap y) = 0) →
      ∀ s ∈ Set.Icc a b, L (φ (s, j)) = L (φ (a, j)) := fun L hL s hs ↦
    eq_of_hasDerivAt_zero_on_Icc (L.continuous.comp_continuousOn hcont)
      (fun u hu ↦ by simpa [hL] using L.hasFDerivAt.comp_hasDerivAt u (hslice_deriv u hu)) hs
  have hF_const : ∀ s ∈ Set.Ioo a b,
      twoAgentErrorFlowMap (φ (s, j)) = twoAgentErrorFlowMap (φ (a, j)) := fun s hs ↦ by
    have hs' : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le⟩
    have he1 : errVec (φ (s, j)) 1 = errVec (φ (a, j)) 1 :=
      hproj (errProjL 1) errVec_twoAgentErrorFlowMap_one s hs'
    have hai : aICoord (baseState (φ (s, j))) = aICoord (baseState (φ (a, j))) :=
      hproj (baseProjL 2) (fun _ ↦ rfl) s hs'
    have hak : aKCoord (baseState (φ (s, j))) = aKCoord (baseState (φ (a, j))) :=
      hproj (baseProjL 3) (fun _ ↦ rfl) s hs'
    exact twoAgentErrorSpace_ext (by ext i; fin_cases i <;> [simp [he1]; simp])
      (by simp [twoAgentFlowMap_def, hai, hak])
  have hclm : ∀ L : TwoAgentErrorSpace →L[ℝ] ℝ,
      L (φ (t, j)) = L (twoAgentErrorFlowStep (φ (a, j)) (t - a)) := fun L ↦ by
    let g := (fun u ↦ φ (u, j)) - fun u ↦ twoAgentErrorFlowStep (φ (a, j)) (u - a)
    have hd : ∀ s ∈ Set.Ioo a b, HasDerivAt (L ∘ g) 0 s := fun s hs ↦ by
      have hcomp := L.hasFDerivAt.comp_hasDerivAt s
        ((hslice_deriv s hs).sub (hasDerivAt_twoAgentErrorFlowStep (φ (a, j)) a s))
      rwa [hF_const s hs, twoAgentErrorFlowMap_flowStep, sub_self, map_zero] at hcomp
    have heq := eq_of_hasDerivAt_zero_on_Icc (L.continuous.comp_continuousOn (hcont.sub hcont_step))
      hd ht
    dsimp only [g, Function.comp_def, Pi.sub_apply] at heq
    rw [sub_self, twoAgentErrorFlowStep_zero, sub_self, map_zero, map_sub] at heq
    exact sub_eq_zero.mp heq
  exact twoAgentErrorSpace_ext (by ext i; exact hclm (errProjL i))
    (by ext k; exact hclm (baseProjL k))
/-- Deterministic jump selector matching `twoAgentErrorJumpMapPiece c d μ ℓ` when `p = ℓ.1`. -/
noncomputable def twoAgentErrorDetJump (c d μ : ℝ) (x_ε : TwoAgentErrorSpace) :
    TwoAgentErrorSpace :=
  let p := pCoord (baseState x_ε); let g (ℓ : Fin 6) := twoAgentErrorJumpMapPiece c d μ ℓ x_ε
  if p = 0 then g 0 else if p = 1 then g 1 else if p = 2 then g 2 else if p = 3 then g 3
  else if p = 4 then g 4 else g 5
/-- `twoAgentErrorDetJump` agrees with `twoAgentErrorJumpMapPiece c d μ ℓ` when `p = ℓ.1`. -/
theorem twoAgentErrorDetJump_of_pCoord_eq (c d μ : ℝ) {x_ε : TwoAgentErrorSpace} {ℓ : Fin 6}
    (hp : pCoord (baseState x_ε) = (ℓ.1 : ℝ)) :
    twoAgentErrorDetJump c d μ x_ε = twoAgentErrorJumpMapPiece c d μ ℓ x_ε := by
  fin_cases ℓ <;> norm_num [twoAgentErrorDetJump, hp]
/-- Post-jump state sequence starting from `ξ` for `twoAgentErrorHybridSystem c d μ`. -/
noncomputable def twoAgentErrorSeq (c d μ : ℝ) (ξ : TwoAgentErrorSpace) : ℕ → TwoAgentErrorSpace
  | 0 => ξ
  | j + 1 => twoAgentErrorDetJump c d μ (twoAgentErrorFlowStep (twoAgentErrorSeq c d μ ξ j)
      (timerCoord (baseState (twoAgentErrorSeq c d μ ξ j))))
@[simp, grind =] theorem twoAgentErrorSeq_zero (c d μ : ℝ) (ξ : TwoAgentErrorSpace) :
    twoAgentErrorSeq c d μ ξ 0 = ξ := rfl
@[simp, grind =] theorem twoAgentErrorSeq_succ (c d μ : ℝ) (ξ : TwoAgentErrorSpace) (j : ℕ) :
    twoAgentErrorSeq c d μ ξ (j + 1) = twoAgentErrorDetJump c d μ
      (twoAgentErrorFlowStep (twoAgentErrorSeq c d μ ξ j)
        (timerCoord (baseState (twoAgentErrorSeq c d μ ξ j)))) := rfl
/-- Semigroup property of `twoAgentErrorSeq` under discrete index addition. -/
theorem twoAgentErrorSeq_add (c d μ : ℝ) (ξ : TwoAgentErrorSpace) (j₀ k : ℕ) :
    twoAgentErrorSeq c d μ (twoAgentErrorSeq c d μ ξ j₀) k = twoAgentErrorSeq c d μ ξ (j₀ + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, twoAgentErrorSeq_succ, twoAgentErrorSeq_succ, ih]
/-- Event-time schedule of discrete protocol jumps starting from `ξ`. -/
noncomputable def twoAgentErrorSched (c d μ : ℝ) (ξ : TwoAgentErrorSpace) : ℕ → ℝ
  | 0 => 0
  | j + 1 => twoAgentErrorSched c d μ ξ j + timerCoord (baseState (twoAgentErrorSeq c d μ ξ j))
@[simp, grind =] theorem twoAgentErrorSched_zero (c d μ : ℝ) (ξ : TwoAgentErrorSpace) :
    twoAgentErrorSched c d μ ξ 0 = 0 := rfl
@[simp, grind =] theorem twoAgentErrorSched_succ (c d μ : ℝ) (ξ : TwoAgentErrorSpace) (j : ℕ) :
    twoAgentErrorSched c d μ ξ (j + 1) =
      twoAgentErrorSched c d μ ξ j + timerCoord (baseState (twoAgentErrorSeq c d μ ξ j)) := rfl
/-- Shift identity for `twoAgentErrorSched` along `twoAgentErrorSeq`. -/
theorem twoAgentErrorSched_add (c d μ : ℝ) (ξ : TwoAgentErrorSpace) (j₀ k : ℕ) :
    twoAgentErrorSched c d μ (twoAgentErrorSeq c d μ ξ j₀) k =
      twoAgentErrorSched c d μ ξ (j₀ + k) - twoAgentErrorSched c d μ ξ j₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, twoAgentErrorSched_succ, twoAgentErrorSched_succ, ih, twoAgentErrorSeq_add]
    ring
/-- Closed-form hybrid trajectory of `twoAgentErrorHybridSystem c d μ` from initial state `ξ`. -/
noncomputable def twoAgentErrorTraj (c d μ : ℝ) (ξ : TwoAgentErrorSpace) (p : ℝ × ℕ) :
    TwoAgentErrorSpace :=
  twoAgentErrorFlowStep (twoAgentErrorSeq c d μ ξ p.2) (p.1 - twoAgentErrorSched c d μ ξ p.2)
theorem twoAgentErrorTraj_def (c d μ : ℝ) (ξ : TwoAgentErrorSpace) (p : ℝ × ℕ) :
    twoAgentErrorTraj c d μ ξ p = twoAgentErrorFlowStep (twoAgentErrorSeq c d μ ξ p.2)
      (p.1 - twoAgentErrorSched c d μ ξ p.2) := rfl
@[simp] theorem twoAgentErrorTraj_zero (c d μ : ℝ) (ξ : TwoAgentErrorSpace) :
    twoAgentErrorTraj c d μ ξ (0, 0) = ξ := by simp [twoAgentErrorTraj]
private lemma exists_fin6_of_mem_protocolStages {p : ℝ} (hp : p ∈ protocolStages) :
    ∃ ℓ : Fin 6, p = (ℓ.1 : ℝ) := by
  rcases mem_protocolStages_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩,
    ⟨4, by norm_num⟩, ⟨5, by norm_num⟩]
private lemma jumpMapPiece_mem_flowSet_and_timer_ge {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    (ℓ : Fin 6) {y : TwoAgentErrorSpace} (hp : pCoord (baseState y) = (ℓ.1 : ℝ)) :
    twoAgentErrorJumpMapPiece c d μ ℓ y ∈ twoAgentErrorFlowSet c d ∧
      c ≤ timerCoord (baseState (twoAgentErrorJumpMapPiece c d μ ℓ y)) := by
  have hd : 0 ≤ d := hc.trans hcd
  fin_cases ℓ <;> [exact ⟨Or.inr ⟨⟨⟨hd, le_rfl⟩, by simp [hp], by simp⟩, by simp, hd, le_rfl⟩,
      by simpa using hcd⟩;
    exact ⟨Or.inl ⟨⟨⟨hc, hcd⟩, by simp [hp]; norm_num, by simp⟩, by simp, hc, le_rfl⟩, by simp⟩;
    exact ⟨Or.inr ⟨⟨⟨hd, le_rfl⟩, by simp [hp]; norm_num, by simp⟩, by simp, hd, le_rfl⟩,
      by simpa using hcd⟩;
    exact ⟨Or.inl ⟨⟨⟨hc, hcd⟩, by simp [hp]; norm_num, by simp⟩, by simp, hc, le_rfl⟩, by simp⟩;
    exact ⟨Or.inr ⟨⟨⟨hd, le_rfl⟩, by simp [hp]; norm_num, by simp⟩, by simp, hd, le_rfl⟩,
      by simpa using hcd⟩;
    exact ⟨Or.inl ⟨⟨⟨hc, hcd⟩, by simp, by simp⟩, by simp, hc, le_rfl⟩, by simp⟩]
private lemma seq_succ_mem_and_timer_ge {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentErrorSpace} {j : ℕ} (hz : twoAgentErrorSeq c d μ ξ j ∈ twoAgentErrorFlowSet c d) :
    twoAgentErrorSeq c d μ ξ (j + 1) ∈ twoAgentErrorFlowSet c d ∧
      c ≤ timerCoord (baseState (twoAgentErrorSeq c d μ ξ (j + 1))) := by
  obtain ⟨ℓ, hℓ⟩ := exists_fin6_of_mem_protocolStages
    (twoAgentErrorFlowSet_subset_stateSet c d hz).2.1
  have hy_p : pCoord (baseState (twoAgentErrorFlowStep (twoAgentErrorSeq c d μ ξ j)
      (timerCoord (baseState (twoAgentErrorSeq c d μ ξ j))))) = (ℓ.1 : ℝ) := by simpa using hℓ
  rw [twoAgentErrorSeq_succ, twoAgentErrorDetJump_of_pCoord_eq c d μ hy_p]
  exact jumpMapPiece_mem_flowSet_and_timer_ge hc hcd μ ℓ hy_p
/-- Every iterate `twoAgentErrorSeq c d μ ξ j` remains in `twoAgentErrorFlowSet c d`. -/
theorem twoAgentErrorSeq_mem_flowSet {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) :
    ∀ j : ℕ, twoAgentErrorSeq c d μ ξ j ∈ twoAgentErrorFlowSet c d
  | 0 => (flowUnionJump_eq_flowSet hc (hc.trans hcd)).subset hξ
  | j + 1 => (seq_succ_mem_and_timer_ge hc hcd μ (twoAgentErrorSeq_mem_flowSet hc hcd μ hξ j)).1
/-- For `0 < c ≤ d` and `ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d`,
`twoAgentErrorSched c d μ ξ` is an event schedule. -/
theorem isEventSchedule_twoAgentErrorSched {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) :
    Dynamics.IsEventSchedule (twoAgentErrorSched c d μ ξ) :=
  ⟨rfl, monotone_nat_of_le_succ fun j ↦ by
    rw [twoAgentErrorSched_succ]; linarith [(twoAgentErrorFlowSet_subset_stateSet c d
      (twoAgentErrorSeq_mem_flowSet hc.le hcd μ hξ j)).1.1]⟩
/-- For `0 < c ≤ d` and `ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d`,
`twoAgentErrorSched c d μ ξ` diverges to `+∞`. -/
theorem tendsto_twoAgentErrorSched_atTop {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) :
    Filter.Tendsto (twoAgentErrorSched c d μ ξ) Filter.atTop Filter.atTop := by
  have hsched := isEventSchedule_twoAgentErrorSched hc hcd μ hξ
  have hlower : ∀ k : ℕ, (k : ℝ) * c ≤ twoAgentErrorSched c d μ ξ (k + 1) := fun k ↦ by
    induction k with
    | zero => simpa using hsched.nonneg 1
    | succ k ih =>
      have hstep := (seq_succ_mem_and_timer_ge hc.le hcd μ
        (twoAgentErrorSeq_mem_flowSet hc.le hcd μ hξ k)).2
      rw [twoAgentErrorSched_succ]; push_cast; linarith
  rw [Filter.tendsto_atTop_atTop]; intro B; obtain ⟨N, hN⟩ := exists_nat_ge (max 0 B / c)
  exact ⟨N + 1, fun j hj ↦ ((le_max_right 0 B).trans ((div_le_iff₀ hc).mp hN)).trans
    ((hlower N).trans (hsched.monotone hj))⟩
private lemma flowStep_mem_flowSet_of_mem {c d : ℝ} {z : TwoAgentErrorSpace}
    (hz : z ∈ twoAgentErrorFlowSet c d) {s : ℝ} (hs : s ∈ Set.Icc 0 (timerCoord (baseState z))) :
    twoAgentErrorFlowStep z s ∈ twoAgentErrorFlowSet c d := by
  rcases hz with ⟨⟨hτd, hp, hq⟩, hq0, hτc⟩ | ⟨⟨hτd, hp, hq⟩, hq1, _⟩
  · exact Or.inl ⟨⟨⟨by simp; linarith [hs.2], by simp; linarith [hs.1, hτd.2]⟩,
      by simpa using hp, by simpa using hq⟩, by simpa using hq0,
      by simp; linarith [hs.2], by simp; linarith [hs.1, hτc.2]⟩
  · exact Or.inr ⟨⟨⟨by simp; linarith [hs.2], by simp; linarith [hs.1, hτd.2]⟩,
      by simpa using hp, by simpa using hq⟩, by simpa using hq1,
      by simp; linarith [hs.2], by simp; linarith [hs.1, hτd.2]⟩
/-- For `0 < c ≤ d` and `ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d`,
`twoAgentErrorTraj c d μ ξ` is a complete solution on `eventTimeDomain (twoAgentErrorSched ..)`. -/
theorem isCompleteSolution_twoAgentErrorTraj {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) :
    (twoAgentErrorHybridSystem c d μ).IsCompleteSolution
      (Dynamics.eventTimeDomain (twoAgentErrorSched c d μ ξ)) (twoAgentErrorTraj c d μ ξ) := by
  set σ := twoAgentErrorSched c d μ ξ; set z := twoAgentErrorSeq c d μ ξ
  have hsched := isEventSchedule_twoAgentErrorSched hc hcd μ hξ
  refine ⟨⟨⟨hsched.isHybridTimeDomain_eventTimeDomain, fun j ↦
      ((continuous_twoAgentErrorFlowStep (z j)).comp
        (continuous_id.sub (continuous_const (y := σ j)))).continuousOn⟩,
      fun j _ t ht ↦ ?_, fun t j htj htj1 ↦ ?_⟩, hsched.isCompleteHybridTimeDomain_eventTimeDomain⟩
  · rw [Dynamics.hybridTimeSlice_eventTimeDomain, interior_Icc] at ht
    have hsucc : σ (j + 1) = σ j + timerCoord (baseState (z j)) := twoAgentErrorSched_succ ..
    exact ⟨flowStep_mem_flowSet_of_mem (twoAgentErrorSeq_mem_flowSet hc.le hcd μ hξ j)
        ⟨by linarith [ht.1], by linarith [ht.2, hsucc]⟩,
      twoAgentErrorFlowMap (twoAgentErrorTraj c d μ ξ (t, j)), rfl,
      hasDerivAt_twoAgentErrorFlowStep (z j) (σ j) t⟩
  · have ht_eq : t = σ (j + 1) := le_antisymm htj.2 htj1.1; subst ht_eq
    have hS := twoAgentErrorFlowSet_subset_stateSet c d
      (twoAgentErrorSeq_mem_flowSet hc.le hcd μ hξ j)
    set y := twoAgentErrorFlowStep (z j) (timerCoord (baseState (z j)))
    have hpre : twoAgentErrorTraj c d μ ξ (σ (j + 1), j) = y := by
      rw [twoAgentErrorTraj_def]; dsimp only
      rw [show σ (j + 1) = σ j + timerCoord (baseState (z j)) from twoAgentErrorSched_succ ..,
        add_sub_cancel_left]
    have hpost : twoAgentErrorTraj c d μ ξ (σ (j + 1), j + 1) = z (j + 1) := by
      rw [twoAgentErrorTraj_def]; dsimp only; rw [sub_self, twoAgentErrorFlowStep_zero]
    obtain ⟨ℓ, hℓ⟩ := exists_fin6_of_mem_protocolStages hS.2.1
    have hty : timerCoord (baseState y) = 0 := by simp [y]
    have hy_piece : y ∈ twoAgentErrorJumpSetPiece d ℓ := ⟨⟨⟨hty.symm.le,
      hty.symm ▸ (hc.trans_le hcd).le⟩, by simpa [y] using hS.2.1, by simpa [y] using hS.2.2⟩,
      hty, by simpa [y] using hℓ⟩
    exact ⟨hpre ▸ Set.mem_iUnion.mpr ⟨ℓ, hy_piece⟩, ℓ, hpre ▸ hy_piece,
      by rw [hpre, hpost]; exact twoAgentErrorDetJump_of_pCoord_eq c d μ hy_piece.2.2⟩
/-- Truncation uniqueness: every hybrid solution `(E_dom, φ)` of `twoAgentErrorHybridSystem c d μ`
with `φ (0, 0) = ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d` (`0 < c ≤ d`) has domain
in `eventTimeDomain (twoAgentErrorSched c d μ ξ)` and agrees with `twoAgentErrorTraj c d μ ξ`. -/
theorem eq_twoAgentErrorTraj_of_isSolution {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d)
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → TwoAgentErrorSpace}
    (hsol : (twoAgentErrorHybridSystem c d μ).IsSolution E_dom φ) (hφ0 : φ (0, 0) = ξ) :
    E_dom ⊆ Dynamics.eventTimeDomain (twoAgentErrorSched c d μ ξ) ∧
      ∀ p ∈ E_dom, φ p = twoAgentErrorTraj c d μ ξ p := by
  let σ := twoAgentErrorSched c d μ ξ; let z := twoAgentErrorSeq c d μ ξ
  suffices hall : ∀ ⦃p : ℝ × ℕ⦄, p ∈ E_dom →
      p ∈ Dynamics.eventTimeDomain σ ∧ φ p = twoAgentErrorTraj c d μ ξ p from
    ⟨fun p hp ↦ (hall hp).1, fun p hp ↦ (hall hp).2⟩
  rintro ⟨T, J⟩ hTJ
  obtain ⟨τ, hτ0, hτJ, hstep, htrunc⟩ := hsol.isHybridTimeDomain.exists_truncation_of_mem hTJ
  have hmem_Icc : ∀ j ≤ J, ∀ t ∈ Set.Icc (τ j) (τ (j + 1)), (t, j) ∈ E_dom := fun j hj t ht ↦ by
    have hm : (t, j) ∈ ⋃ i ≤ J, Set.Icc (τ i) (τ (i + 1)) ×ˢ {i} :=
      Set.mem_iUnion₂.mpr ⟨j, hj, ht, rfl⟩
    rw [← htrunc] at hm; exact hm.1
  have hupper : ∀ j ≤ J, τ j = σ j → φ (τ j, j) = z j → τ (j + 1) ≤ σ (j + 1) := by
    intro j hj hτ_eq hφ_eq; by_contra! hgt
    have hz_nn := (twoAgentErrorFlowSet_subset_stateSet c d
      (twoAgentErrorSeq_mem_flowSet hc.le hcd μ hξ j)).1.1
    have hsucc : σ (j + 1) = σ j + timerCoord (baseState (z j)) := twoAgentErrorSched_succ ..
    let t_mid := (σ (j + 1) + τ (j + 1)) / 2
    have ht_oo : t_mid ∈ Set.Ioo (τ j) (τ (j + 1)) :=
      ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
    have ha := hmem_Icc j hj (τ j) ⟨le_rfl, hstep j hj⟩
    have hb := hmem_Icc j hj (τ (j + 1)) ⟨hstep j hj, le_rfl⟩
    have htimer_nn := (twoAgentErrorFlowSet_subset_stateSet c d <| hsol.mem_flowSet <|
      hsol.isHybridTimeDomain.Ioo_subset_interior_hybridTimeSlice ha hb
        (ht_oo.1.trans ht_oo.2) ht_oo).1.1
    rw [eq_twoAgentErrorFlowStep_of_isSolution hsol ha hb ⟨ht_oo.1.le, ht_oo.2.le⟩,
      hφ_eq, hτ_eq, timerCoord_twoAgentErrorFlowStep] at htimer_nn
    dsimp only [t_mid] at htimer_nn; linarith
  have hind : ∀ j ≤ J, τ j = σ j ∧ φ (τ j, j) = z j := fun j hj ↦ by
    induction j with
    | zero => exact ⟨hτ0, by rw [hτ0, hφ0]; rfl⟩
    | succ k ih =>
      have hk : k ≤ J := Nat.le_of_succ_le hj; obtain ⟨hτk, hφk⟩ := ih hk
      have ha := hmem_Icc k hk (τ k) ⟨le_rfl, hstep k hk⟩
      have hb := hmem_Icc k hk (τ (k + 1)) ⟨hstep k hk, le_rfl⟩
      have hflow_end : φ (τ (k + 1), k) = twoAgentErrorFlowStep (z k) (τ (k + 1) - σ k) := by
        have h := eq_twoAgentErrorFlowStep_of_isSolution hsol ha hb ⟨hstep k hk, le_rfl⟩
        rwa [hφk, hτk] at h
      obtain ⟨ℓ, hpiece, hG⟩ := mem_twoAgentErrorJumpMap_iff.mp
        (hsol.mem_jumpMap hb (hmem_Icc (k + 1) hj (τ (k + 1)) ⟨le_rfl, hstep (k + 1) hj⟩))
      have hτ_zero : timerCoord (baseState (φ (τ (k + 1), k))) = 0 := hpiece.2.1
      rw [hflow_end, timerCoord_twoAgentErrorFlowStep] at hτ_zero
      have hsucc : σ (k + 1) = σ k + timerCoord (baseState (z k)) := twoAgentErrorSched_succ ..
      have hτ_succ : τ (k + 1) = σ (k + 1) := by linarith
      exact ⟨hτ_succ, by rw [hG, ← twoAgentErrorDetJump_of_pCoord_eq c d μ hpiece.2.2, hflow_end,
        hτ_succ, show σ (k + 1) - σ k = timerCoord (baseState (z k)) by linarith]; rfl⟩
  obtain ⟨hτJ_eq, hφJ_eq⟩ := hind J le_rfl
  have hlo_top : σ J ≤ T := hτJ_eq ▸ hτJ ▸ hstep J le_rfl
  have hflowJ := eq_twoAgentErrorFlowStep_of_isSolution hsol
    (hmem_Icc J le_rfl (τ J) ⟨le_rfl, hstep J le_rfl⟩) hTJ ⟨hτJ_eq ▸ hlo_top, le_rfl⟩
  rw [hφJ_eq, hτJ_eq] at hflowJ
  exact ⟨⟨hlo_top, hτJ ▸ hupper J le_rfl hτJ_eq hφJ_eq⟩, hflowJ⟩
/-- For `0 < c ≤ d` and `ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d`,
`(eventTimeDomain (twoAgentErrorSched c d μ ξ), twoAgentErrorTraj c d μ ξ)` is maximal. -/
theorem isMaximalSolution_twoAgentErrorTraj {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) :
    IsMaximalSolution (twoAgentErrorHybridSystem c d μ)
      (Dynamics.eventTimeDomain (twoAgentErrorSched c d μ ξ)) (twoAgentErrorTraj c d μ ξ) := by
  have h0 := (isEventSchedule_twoAgentErrorSched hc hcd μ hξ).zero_mem_eventTimeDomain
  refine ⟨(isCompleteSolution_twoAgentErrorTraj hc hcd μ hξ).isSolution, h0, by simpa using hξ,
    fun E' ψ hsol' hsub heq ↦ Set.Subset.antisymm (eq_twoAgentErrorTraj_of_isSolution hc hcd μ hξ
      hsol' (by rw [heq (0, 0) h0, twoAgentErrorTraj_zero])).1 hsub⟩
/-- For `0 < c ≤ d` and every `ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d`, there exists
a nontrivial hybrid solution `φ` to `twoAgentErrorHybridSystem c d μ` with `φ (0, 0) = ξ`. -/
theorem exists_nontrivialSolution_twoAgentError {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) :
    ∃ E_dom φ, IsNontrivialSolution (twoAgentErrorHybridSystem c d μ) E_dom φ ∧ φ (0, 0) = ξ := by
  let σ := twoAgentErrorSched c d μ ξ; have hsched := isEventSchedule_twoAgentErrorSched hc hcd μ hξ
  exact ⟨Dynamics.eventTimeDomain σ, twoAgentErrorTraj c d μ ξ,
    ⟨(isCompleteSolution_twoAgentErrorTraj hc hcd μ hξ).isSolution,
      hsched.zero_mem_eventTimeDomain, (0, 0), hsched.zero_mem_eventTimeDomain, (σ 1, 1),
      ⟨le_rfl, hsched.monotone (Nat.le_succ 1)⟩, fun h ↦ by simpa using congrArg Prod.snd h⟩,
    twoAgentErrorTraj_zero c d μ ξ⟩
/-- Every maximal solution `(E_dom, φ)` of `twoAgentErrorHybridSystem c d μ` (`0 < c ≤ d`) has
domain `eventTimeDomain (twoAgentErrorSched c d μ (φ (0, 0)))`, coincides with
`twoAgentErrorTraj c d μ (φ (0, 0))` on `E_dom`, and is complete. -/
theorem isComplete_of_isMaximalSolution_twoAgentError {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → TwoAgentErrorSpace}
    (hmax : IsMaximalSolution (twoAgentErrorHybridSystem c d μ) E_dom φ) :
    E_dom = Dynamics.eventTimeDomain (twoAgentErrorSched c d μ (φ (0, 0))) ∧
      (∀ p ∈ E_dom, φ p = twoAgentErrorTraj c d μ (φ (0, 0)) p) ∧
      Dynamics.IsCompleteHybridTimeDomain E_dom := by
  obtain ⟨hsol, _, hξ, hmax_ext⟩ := hmax
  obtain ⟨hsub, heq⟩ := eq_twoAgentErrorTraj_of_isSolution hc hcd μ hξ hsol rfl
  have hcomp := isCompleteSolution_twoAgentErrorTraj hc hcd μ hξ
  have hdom_eq := hmax_ext hcomp.isSolution hsub fun p hp ↦ (heq p hp).symm
  exact ⟨hdom_eq.symm, heq, hdom_eq ▸ hcomp.isCompleteHybridTimeDomain⟩
/-- Every initial state `ξ ∈ twoAgentFlowSet c d ∪ twoAgentJumpSet d` (`0 < c ≤ d`) of
`twoAgentHybridSystem c d μ` admits a maximal solution starting at `ξ`. -/
theorem exists_isMaximalSolution_twoAgent {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentSpace} (hξ : ξ ∈ twoAgentFlowSet c d ∪ twoAgentJumpSet d) :
    ∃ E_dom ψ, IsMaximalSolution (twoAgentHybridSystem c d μ) E_dom ψ ∧ ψ (0, 0) = ξ := by
  have hξ_err : liftToErrorState ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d :=
    hξ.imp mem_twoAgentErrorFlowSet_iff_baseState.mpr mem_twoAgentErrorJumpSet_iff_baseState.mpr
  have hmax_err := isMaximalSolution_twoAgentErrorTraj hc hcd μ hξ_err
  exact ⟨Dynamics.eventTimeDomain (twoAgentErrorSched c d μ (liftToErrorState ξ)),
    baseState ∘ twoAgentErrorTraj c d μ (liftToErrorState ξ),
    ⟨isSolution_baseState hmax_err.1, hmax_err.2.1, by simpa using hξ,
      fun E' ψ' hsol' hsub heq ↦ Set.Subset.antisymm (eq_twoAgentErrorTraj_of_isSolution hc hcd μ
        hξ_err (isSolution_liftToErrorState hsol') (by simp [heq (0, 0) hmax_err.2.1])).1 hsub⟩,
    by simp⟩
/-- Every maximal solution of `twoAgentHybridSystem c d μ` (`0 < c ≤ d`) is complete. -/
theorem isComplete_of_isMaximalSolution_twoAgent {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {E_dom : Set (ℝ × ℕ)} {ψ : ℝ × ℕ → TwoAgentSpace}
    (hmax : IsMaximalSolution (twoAgentHybridSystem c d μ) E_dom ψ) :
    Dynamics.IsCompleteHybridTimeDomain E_dom :=
  (isComplete_of_isMaximalSolution_twoAgentError hc hcd μ
    (isMaximalSolution_liftToErrorState hmax)).2.2
end ClosedFormTrajectory

/-! ### 3. Memory Initialization Set, Feedback Reduction, and Finite-Time Entry -/
section InitializationSet
/-- Reference-node timestamp invariant functional `ρ_i(x_ε, β)` with delay parameters `c, d`. -/
def rhoI (c d : ℝ) (x_ε : TwoAgentErrorSpace) (β : ℝ) : ℝ :=
  let x := baseState x_ε
  tauICoord x - aICoord x * ((1 - qCoord x) * c + qCoord x * d - timerCoord x) - aICoord x * β
theorem rhoI_def (c d : ℝ) (x_ε : TwoAgentErrorSpace) (β : ℝ) : rhoI c d x_ε β =
    let x := baseState x_ε
    tauICoord x - aICoord x * ((1 - qCoord x) * c + qCoord x * d - timerCoord x) -
      aICoord x * β := rfl
/-- Client-node timestamp invariant functional `ρ_k(x_ε, β)` with delay parameters `c, d`. -/
def rhoK (c d : ℝ) (x_ε : TwoAgentErrorSpace) (β : ℝ) : ℝ :=
  let x := baseState x_ε
  tauKCoord x - aKCoord x * ((1 - qCoord x) * c + qCoord x * d - timerCoord x) - aKCoord x * β
theorem rhoK_def (c d : ℝ) (x_ε : TwoAgentErrorSpace) (β : ℝ) : rhoK c d x_ε β =
    let x := baseState x_ε
    tauKCoord x - aKCoord x * ((1 - qCoord x) * c + qCoord x * d - timerCoord x) -
      aKCoord x * β := rfl
@[simp] theorem rhoI_twoAgentErrorFlowStep (c d : ℝ) (x_ε : TwoAgentErrorSpace) (t β : ℝ) :
    rhoI c d (twoAgentErrorFlowStep x_ε t) β = rhoI c d x_ε β := by simp [rhoI_def]; ring
@[simp] theorem rhoK_twoAgentErrorFlowStep (c d : ℝ) (x_ε : TwoAgentErrorSpace) (t β : ℝ) :
    rhoK c d (twoAgentErrorFlowStep x_ε t) β = rhoK c d x_ε β := by simp [rhoK_def]; ring
/-- Stage-indexed memory initialization subset for protocol stage `ℓ : Fin 6`. -/
def initSetPiece (c d : ℝ) (ℓ : Fin 6) : Set TwoAgentErrorSpace :=
  match ℓ.1 with
  | 0 => {x_ε ∈ twoAgentErrorStateSet d | pCoord (baseState x_ε) = 0 ∧ qCoord (baseState x_ε) = 0}
  | 1 => {x_ε ∈ twoAgentErrorStateSet d | pCoord (baseState x_ε) = 1 ∧ qCoord (baseState x_ε) = 1 ∧
      memICoord (baseState x_ε) 0 - rhoI c d x_ε 0 = 0}
  | 2 => {x_ε ∈ twoAgentErrorStateSet d | pCoord (baseState x_ε) = 2 ∧ qCoord (baseState x_ε) = 0 ∧
      memKCoord (baseState x_ε) 0 - rhoK c d x_ε 0 = 0 ∧
      memKCoord (baseState x_ε) 1 - rhoI c d x_ε d = 0}
  | 3 => {x_ε ∈ twoAgentErrorStateSet d | pCoord (baseState x_ε) = 3 ∧ qCoord (baseState x_ε) = 1 ∧
      memKCoord (baseState x_ε) 0 - rhoK c d x_ε 0 = 0 ∧
      memKCoord (baseState x_ε) 1 - rhoK c d x_ε c = 0 ∧
      memKCoord (baseState x_ε) 2 - rhoI c d x_ε (c + d) = 0}
  | 4 => {x_ε ∈ twoAgentErrorStateSet d | pCoord (baseState x_ε) = 4 ∧ qCoord (baseState x_ε) = 0 ∧
      memICoord (baseState x_ε) 0 - rhoI c d x_ε 0 = 0 ∧
      memICoord (baseState x_ε) 1 - rhoK c d x_ε d = 0 ∧
      memICoord (baseState x_ε) 2 - rhoK c d x_ε (c + d) = 0 ∧
      memICoord (baseState x_ε) 3 - rhoI c d x_ε (2 * d + c) = 0}
  | _ => {x_ε ∈ twoAgentErrorStateSet d | pCoord (baseState x_ε) = 5 ∧ qCoord (baseState x_ε) = 1 ∧
      memICoord (baseState x_ε) 0 - rhoI c d x_ε 0 = 0 ∧
      memICoord (baseState x_ε) 1 - rhoI c d x_ε c = 0 ∧
      memICoord (baseState x_ε) 2 - rhoK c d x_ε (c + d) = 0 ∧
      memICoord (baseState x_ε) 3 - rhoK c d x_ε (2 * c + d) = 0 ∧
      memICoord (baseState x_ε) 4 - rhoI c d x_ε (2 * c + 2 * d) = 0}
@[simp, grind =] theorem mem_initSetPiece_zero_iff {c d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ initSetPiece c d 0 ↔
      x_ε ∈ twoAgentErrorStateSet d ∧ pCoord (baseState x_ε) = 0 ∧ qCoord (baseState x_ε) = 0 :=
  Iff.rfl
@[simp, grind =] theorem mem_initSetPiece_five_iff {c d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ initSetPiece c d 5 ↔
      x_ε ∈ twoAgentErrorStateSet d ∧ pCoord (baseState x_ε) = 5 ∧ qCoord (baseState x_ε) = 1 ∧
        memICoord (baseState x_ε) 0 - rhoI c d x_ε 0 = 0 ∧
        memICoord (baseState x_ε) 1 - rhoI c d x_ε c = 0 ∧
        memICoord (baseState x_ε) 2 - rhoK c d x_ε (c + d) = 0 ∧
        memICoord (baseState x_ε) 3 - rhoK c d x_ε (2 * c + d) = 0 ∧
        memICoord (baseState x_ε) 4 - rhoI c d x_ε (2 * c + 2 * d) = 0 := Iff.rfl
/-- Every state in `initSetPiece c d ℓ` has protocol stage `pCoord (baseState x_ε) = ℓ.1`. -/
theorem pCoord_of_mem_initSetPiece {c d : ℝ} {ℓ : Fin 6} {x_ε : TwoAgentErrorSpace}
    (hx : x_ε ∈ initSetPiece c d ℓ) : pCoord (baseState x_ε) = (ℓ.1 : ℝ) := by
  fin_cases ℓ <;> simpa [initSetPiece] using hx.2.1
/-- Combined memory initialization set `⋃ ℓ : Fin 6, initSetPiece c d ℓ`. -/
def initSet (c d : ℝ) : Set TwoAgentErrorSpace := ⋃ ℓ : Fin 6, initSetPiece c d ℓ
theorem initSet_def (c d : ℝ) : initSet c d = ⋃ ℓ : Fin 6, initSetPiece c d ℓ := rfl
@[simp, grind =] theorem mem_initSet_iff {c d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ initSet c d ↔ ∃ ℓ : Fin 6, x_ε ∈ initSetPiece c d ℓ := Set.mem_iUnion
/-- Inclusion `initSet c d ⊆ twoAgentErrorStateSet d`. -/
theorem initSet_subset_stateSet (c d : ℝ) : initSet c d ⊆ twoAgentErrorStateSet d := by
  intro x_ε hx; obtain ⟨ℓ, hℓ⟩ := mem_initSet_iff.mp hx; fin_cases ℓ <;> exact hℓ.1
/-- Any `x_ε ∈ initSet c d` with `pCoord (baseState x_ε) = ℓ.1` belongs to `initSetPiece c d ℓ`. -/
theorem mem_initSetPiece_of_mem_initSet {c d : ℝ} {ℓ : Fin 6} {x_ε : TwoAgentErrorSpace}
    (hM : x_ε ∈ initSet c d) (hp : pCoord (baseState x_ε) = (ℓ.1 : ℝ)) :
    x_ε ∈ initSetPiece c d ℓ := by
  obtain ⟨k, hk⟩ := mem_initSet_iff.mp hM
  exact (Fin.ext <| Nat.cast_injective (R := ℝ)
    ((pCoord_of_mem_initSetPiece hk).symm.trans hp)) ▸ hk
private lemma flowStep_mem_initSetPiece {c d : ℝ} {ℓ : Fin 6} {x_ε : TwoAgentErrorSpace}
    (hx : x_ε ∈ initSetPiece c d ℓ) {t : ℝ}
    (hS : twoAgentErrorFlowStep x_ε t ∈ twoAgentErrorStateSet d) :
    twoAgentErrorFlowStep x_ε t ∈ initSetPiece c d ℓ := by fin_cases ℓ <;> simp_all [initSetPiece]
private lemma jumpMapPiece_mem_initSet {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) (ℓ : Fin 6)
    {x_ε : TwoAgentErrorSpace} (hM : x_ε ∈ initSetPiece c d ℓ)
    (hD : x_ε ∈ twoAgentErrorJumpSetPiece d ℓ) :
    twoAgentErrorJumpMapPiece c d μ ℓ x_ε ∈ initSet c d := by
  have hS := twoAgentErrorFlowSet_subset_stateSet c d
    (jumpMapPiece_mem_flowSet_and_timer_ge hc hcd μ ℓ hD.2.2).1
  fin_cases ℓ
  · exact Set.mem_iUnion.mpr ⟨1, hS, by simp [hM.2.1], by simp, by simp [rhoI_def]⟩
  · rcases hM with ⟨_, hp, hq, hm0⟩; simp only [rhoI_def, hD.2.1, hq] at hm0
    exact Set.mem_iUnion.mpr ⟨2, hS, by simp [hp]; norm_num, by simp,
      by simp [rhoK_def], by simp [rhoI_def]; linarith⟩
  · rcases hM with ⟨_, hp, hq, hm0, hm1⟩; simp only [rhoI_def, rhoK_def, hD.2.1, hq] at hm0 hm1
    exact Set.mem_iUnion.mpr ⟨3, hS, by simp [hp]; norm_num, by simp,
      by simp [rhoK_def], by simp [rhoK_def]; linarith, by simp [rhoI_def]; linarith⟩
  · rcases hM with ⟨_, hp, hq, hm0, hm1, hm2⟩
    simp only [rhoI_def, rhoK_def, hD.2.1, hq] at hm0 hm1 hm2
    exact Set.mem_iUnion.mpr ⟨4, hS, by simp [hp]; norm_num, by simp,
      by simp [rhoI_def], by simp [rhoK_def]; linarith, by simp [rhoK_def]; linarith,
      by simp [rhoI_def]; linarith⟩
  · rcases hM with ⟨_, hp, hq, hm0, hm1, hm2, hm3⟩
    simp only [rhoI_def, rhoK_def, hD.2.1, hq] at hm0 hm1 hm2 hm3
    exact Set.mem_iUnion.mpr ⟨5, hS, by simp [hp]; norm_num, by simp, by simp [rhoI_def],
      by simp [rhoI_def]; linarith, by simp [rhoK_def]; linarith, by simp [rhoK_def]; linarith,
      by simp [rhoI_def]; linarith⟩
  · exact Set.mem_iUnion.mpr ⟨0, hS, by simp, by simp⟩
/-- For `0 ≤ c ≤ d`, the memory initialization set `initSet c d` is forward invariant for
`twoAgentErrorHybridSystem c d μ`. -/
theorem isForwardInvariant_initSet {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) :
    (twoAgentErrorHybridSystem c d μ).IsForwardInvariant (initSet c d) := by
  refine Dynamics.HybridInclusion.isForwardInvariant_of_step
    (fun E_dom φ hsol j a b hab ha hb hMa ↦ ?_) (fun x_ε hM _ y_ε hy ↦ ?_)
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hMa
    · obtain ⟨ℓ, hℓa⟩ := mem_initSet_iff.mp hMa
      have hb_cl : b ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hlt.ne]; exact ⟨hab, le_rfl⟩
      have hcont : ContinuousOn (fun s ↦ φ (s, j)) (closure (Set.Ioo a b)) := by
        rw [closure_Ioo hlt.ne]; exact hsol.isHybridArc.continuousOn_Icc_of_mem ha hb
      have hS_b : φ (b, j) ∈ twoAgentErrorStateSet d :=
        (isClosed_twoAgentErrorStateSet d).closure_subset_iff.mpr
          (by rintro _ ⟨s, hs, rfl⟩; exact twoAgentErrorFlowSet_subset_stateSet c d <|
            hsol.mem_flowSet <|
              hsol.isHybridTimeDomain.Ioo_subset_interior_hybridTimeSlice ha hb hlt hs)
          (hcont.image_closure (Set.mem_image_of_mem _ hb_cl))
      rw [eq_twoAgentErrorFlowStep_of_isSolution hsol ha hb ⟨hab, le_rfl⟩] at hS_b ⊢
      exact Set.mem_iUnion.mpr ⟨ℓ, flowStep_mem_initSetPiece hℓa hS_b⟩
  · obtain ⟨ℓ, hpiece, rfl⟩ := mem_twoAgentErrorJumpMap_iff.mp hy
    exact jumpMapPiece_mem_initSet hc hcd μ ℓ
      (mem_initSetPiece_of_mem_initSet hM hpiece.2.2) hpiece
/-- The error-consistency subspace `{x_ε | IsErrorConsistent x_ε}` is forward invariant for
`twoAgentErrorHybridSystem c d μ` for all `c, d, μ : ℝ`. -/
theorem isForwardInvariant_isErrorConsistent (c d μ : ℝ) :
    (twoAgentErrorHybridSystem c d μ).IsForwardInvariant {x_ε | IsErrorConsistent x_ε} := by
  refine Dynamics.HybridInclusion.isForwardInvariant_of_step
    (fun E_dom φ hsol j a b hab ha hb hca ↦ ?_) (fun x_ε hc_x _ y_ε hy ↦ ?_)
  · rw [eq_twoAgentErrorFlowStep_of_isSolution hsol ha hb ⟨hab, le_rfl⟩]
    exact ⟨by simp [hca.1, hca.2]; ring, by simp [hca.2]⟩
  · obtain ⟨ℓ, _, rfl⟩ := mem_twoAgentErrorJumpMap_iff.mp hy
    exact ⟨by fin_cases ℓ <;> simp [hc_x.1]; ring, by fin_cases ℓ <;> simp [hc_x.2]; ring⟩
/-- On `initSet c d ∩ twoAgentErrorJumpSetPiece d 5` with `IsErrorConsistent x_ε`,
`offsetFeedback (memICoord (baseState x_ε)) = -errVec x_ε 0 + gamma1 c d * errVec x_ε 1`. -/
theorem offsetFeedback_of_mem_initSet_jump6 {c d : ℝ} {x_ε : TwoAgentErrorSpace}
    (hM : x_ε ∈ initSet c d ∩ twoAgentErrorJumpSetPiece d 5) (hcons : IsErrorConsistent x_ε) :
    offsetFeedback (memICoord (baseState x_ε)) = -errVec x_ε 0 + gamma1 c d * errVec x_ε 1 := by
  obtain ⟨_, _, hq, _, hm1, hm2, hm3, hm4⟩ :=
    mem_initSetPiece_five_iff.mp (mem_initSetPiece_of_mem_initSet hM.1 hM.2.2.2)
  simp only [rhoI_def, rhoK_def, hq, hM.2.2.1] at hm1 hm2 hm3 hm4
  rw [offsetFeedback_def, gamma1_def, hcons.1, hcons.2]; linarith
/-- On `initSet c d ∩ twoAgentErrorJumpSetPiece d 5` with `IsErrorConsistent x_ε`,
`rateFeedback μ (memICoord (baseState x_ε)) (tauKCoord (baseState x_ε))` equals
`μ * gamma2 c d * errVec x_ε 1`. -/
theorem rateFeedback_of_mem_initSet_jump6 {c d : ℝ} (μ : ℝ) {x_ε : TwoAgentErrorSpace}
    (hM : x_ε ∈ initSet c d ∩ twoAgentErrorJumpSetPiece d 5) (hcons : IsErrorConsistent x_ε) :
    rateFeedback μ (memICoord (baseState x_ε)) (tauKCoord (baseState x_ε)) =
      μ * gamma2 c d * errVec x_ε 1 := by
  obtain ⟨_, _, hq, hm0, _, _, hm3, hm4⟩ :=
    mem_initSetPiece_five_iff.mp (mem_initSetPiece_of_mem_initSet hM.1 hM.2.2.2)
  simp only [rhoI_def, rhoK_def, hq, hM.2.2.1] at hm0 hm3 hm4
  rw [rateFeedback_def, show (memICoord (baseState x_ε) 0 - memICoord (baseState x_ε) 4) -
      (tauKCoord (baseState x_ε) - memICoord (baseState x_ε) 3) = gamma2 c d * errVec x_ε 1 by
    rw [gamma2_def, hcons.2]; linarith, mul_assoc]
/-- On `initSet c d ∩ twoAgentErrorJumpSetPiece d 5` with `IsErrorConsistent x_ε`, the `ℓ = 5`
error reset equals `jumpGainMat (gamma1 c d) (gamma2 c d) μ *ᵥ (errVec x_ε).ofLp`. -/
theorem errVec_jump6_eq_jumpGainMat {c d : ℝ} (μ : ℝ) {x_ε : TwoAgentErrorSpace}
    (hM : x_ε ∈ initSet c d ∩ twoAgentErrorJumpSetPiece d 5) (hcons : IsErrorConsistent x_ε) :
    errVec (twoAgentErrorJumpMapPiece c d μ 5 x_ε) =
      WithLp.toLp 2 (jumpGainMat (gamma1 c d) (gamma2 c d) μ *ᵥ (errVec x_ε).ofLp) := by
  ext i; fin_cases i <;> simp [offsetFeedback_of_mem_initSet_jump6 hM hcons,
    rateFeedback_of_mem_initSet_jump6 μ hM hcons, jumpGainMat_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring
private lemma pCoord_jumpMapPiece_of_lt_five (c d μ : ℝ) {ℓ : Fin 6} (hℓ : ℓ.1 < 5)
    (y : TwoAgentErrorSpace) :
    pCoord (baseState (twoAgentErrorJumpMapPiece c d μ ℓ y)) = pCoord (baseState y) + 1 := by
  fin_cases ℓ <;> [simp; simp; simp; simp; simp; simp at hℓ]
private lemma twoAgentErrorSeq_reaches_initSet {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : TwoAgentErrorSpace} (hξ : ξ ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) :
    ∃ jstar : ℕ, twoAgentErrorSeq c d μ ξ jstar ∈ initSet c d := by
  let z := twoAgentErrorSeq c d μ ξ
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_fin6_of_mem_protocolStages
    (twoAgentErrorFlowSet_subset_stateSet c d (twoAgentErrorSeq_mem_flowSet hc hcd μ hξ 0)).2.1
  have hp_step : ∀ k ≤ 5 - ℓ₀.1, pCoord (baseState (z k)) = ((ℓ₀.1 + k : ℕ) : ℝ) := fun k hk ↦ by
    induction k with
    | zero => simpa [z] using hℓ₀
    | succ m ih =>
      let ℓm : Fin 6 := ⟨ℓ₀.1 + m, by omega⟩
      have hy_p : pCoord (baseState (twoAgentErrorFlowStep (z m)
          (timerCoord (baseState (z m))))) = (ℓm.1 : ℝ) := by
        simpa [ℓm] using ih (Nat.le_of_succ_le hk)
      dsimp only [z]; rw [twoAgentErrorSeq_succ, twoAgentErrorDetJump_of_pCoord_eq c d μ hy_p,
        pCoord_jumpMapPiece_of_lt_five c d μ (by dsimp [ℓm]; omega), hy_p]
      dsimp [ℓm]; push_cast; ring
  have hy_p : pCoord (baseState (twoAgentErrorFlowStep (z (5 - ℓ₀.1))
      (timerCoord (baseState (z (5 - ℓ₀.1)))))) = ((5 : Fin 6).1 : ℝ) := by
    simpa [show ℓ₀.1 + (5 - ℓ₀.1) = 5 by omega] using hp_step (5 - ℓ₀.1) le_rfl
  refine ⟨(5 - ℓ₀.1) + 1, ?_⟩
  rw [twoAgentErrorSeq_succ, twoAgentErrorDetJump_of_pCoord_eq c d μ hy_p]
  exact Set.mem_iUnion.mpr ⟨0, ⟨⟨hc, hcd⟩, by simp, by simp⟩, by simp, by simp⟩
/-- Every maximal solution `(E_dom, φ)` of `twoAgentErrorHybridSystem c d μ` (`0 < c ≤ d`) enters
`initSet c d` at `(tstar, jstar) ∈ E_dom` where the shifted tail trajectory is a maximal solution
`(E_shift, ψ)` starting in `initSet c d`. -/
theorem exists_shifted_maximalSolution_mem_initSet {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → TwoAgentErrorSpace}
    (hmax : IsMaximalSolution (twoAgentErrorHybridSystem c d μ) E_dom φ) :
    ∃ (tstar : ℝ) (jstar : ℕ) (E_shift : Set (ℝ × ℕ)) (ψ : ℝ × ℕ → TwoAgentErrorSpace),
      0 ≤ tstar ∧ (tstar, jstar) ∈ E_dom ∧
      IsMaximalSolution (twoAgentErrorHybridSystem c d μ) E_shift ψ ∧
      ψ (0, 0) = φ (tstar, jstar) ∧ ψ (0, 0) ∈ initSet c d ∧
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → tstar + (jstar : ℝ) ≤ t + (j : ℝ) →
        tstar ≤ t ∧ jstar ≤ j ∧ (t - tstar, j - jstar) ∈ E_shift ∧
          φ (t, j) = ψ (t - tstar, j - jstar) := by
  let ξ := φ (0, 0); have hξ := hmax.2.2.1
  obtain ⟨hdom_eq, hφ_eq, _⟩ := isComplete_of_isMaximalSolution_twoAgentError hc hcd μ hmax
  let σ := twoAgentErrorSched c d μ ξ; let z := twoAgentErrorSeq c d μ ξ
  have hsched := isEventSchedule_twoAgentErrorSched hc hcd μ hξ
  obtain ⟨jstar, hjstar_M⟩ := twoAgentErrorSeq_reaches_initSet hc.le hcd μ hξ
  let tstar := σ jstar
  have htstar_mem : (tstar, jstar) ∈ E_dom :=
    hdom_eq.symm ▸ ⟨le_rfl, hsched.monotone (Nat.le_succ jstar)⟩
  have hφ_star : φ (tstar, jstar) = z jstar := by
    rw [hφ_eq (tstar, jstar) htstar_mem]; simp [twoAgentErrorTraj_def, z, tstar, σ, ξ]
  let E_shift := Dynamics.eventTimeDomain (twoAgentErrorSched c d μ (z jstar))
  let ψ := twoAgentErrorTraj c d μ (z jstar); have hψ0 : ψ (0, 0) = z jstar := by simp [ψ]
  refine ⟨tstar, jstar, E_shift, ψ, hsched.nonneg jstar, htstar_mem,
    isMaximalSolution_twoAgentErrorTraj hc hcd μ
      (Or.inl (twoAgentErrorSeq_mem_flowSet hc.le hcd μ hξ jstar)),
    hψ0.trans hφ_star.symm, hψ0 ▸ hjstar_M, fun t j htj hge ↦ ?_⟩
  have htj_ev : (t, j) ∈ Dynamics.eventTimeDomain σ := hdom_eq ▸ htj
  have hj_ge : jstar ≤ j := by
    by_contra! hlt
    linarith [htj_ev.2.trans (hsched.monotone hlt), (Nat.cast_lt.mpr hlt : (j : ℝ) < (jstar : ℝ))]
  have hadd_j : jstar + (j - jstar) = j := Nat.add_sub_of_le hj_ge
  have hmem_shift : (t - tstar, j - jstar) ∈ E_shift := by
    dsimp only [E_shift, z, tstar, σ]; rw [Dynamics.mem_eventTimeDomain_iff]; dsimp only
    rw [twoAgentErrorSched_add, twoAgentErrorSched_add, hadd_j,
      show jstar + (j - jstar + 1) = j + 1 by omega]
    exact ⟨sub_le_sub_right htj_ev.1 _, sub_le_sub_right htj_ev.2 _⟩
  refine ⟨(hsched.monotone hj_ge).trans htj_ev.1, hj_ge, hmem_shift, ?_⟩
  rw [hφ_eq (t, j) htj]; dsimp only [ψ, twoAgentErrorTraj, z, tstar, σ, ξ]
  rw [twoAgentErrorSeq_add, twoAgentErrorSched_add, hadd_j]; congr 1; ring
/-- For `0 < c ≤ d` and every maximal solution `(E_dom, φ)` of `twoAgentErrorHybridSystem c d μ`,
there exists `Tstar ≥ 0` realized at `(tstar, jstar) ∈ E_dom` with `φ (tstar, jstar) ∈ initSet c d`
such that `φ (t, j) ∈ initSet c d` whenever `(t, j) ∈ E_dom` and `Tstar ≤ t + j`. -/
theorem eventually_mem_initSet_of_isMaximalSolution {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → TwoAgentErrorSpace}
    (hmax : IsMaximalSolution (twoAgentErrorHybridSystem c d μ) E_dom φ) :
    ∃ Tstar ≥ (0 : ℝ), (∃ tstar jstar, (tstar, jstar) ∈ E_dom ∧ Tstar = tstar + (jstar : ℝ) ∧
        φ (tstar, jstar) ∈ initSet c d) ∧
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → Tstar ≤ t + (j : ℝ) → φ (t, j) ∈ initSet c d := by
  obtain ⟨tstar, jstar, _, ψ, _, hmem_dom, hmax_shift, hψ0_eq, hψ0_M, htail⟩ :=
    exists_shifted_maximalSolution_mem_initSet hc hcd μ hmax
  refine ⟨tstar + (jstar : ℝ), by positivity, ⟨tstar, jstar, hmem_dom, rfl, hψ0_eq ▸ hψ0_M⟩,
    fun t j htj hge ↦ ?_⟩
  obtain ⟨_, _, hmem_shift, heq⟩ := htail htj hge
  exact heq ▸ isForwardInvariant_initSet hc.le hcd μ hmax_shift.1 hmax_shift.2.1 hψ0_M hmem_shift
end InitializationSet

end Papers.arxiv_2210_10185
