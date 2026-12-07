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

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import Papers.arxiv_2210_10185.MatrixLyapunov

/-!
# Two-Agent Clock Synchronization Hybrid System, Error Model, and Hybrid Basic Conditions

Lean 4 formalization of Section 3, Section 4.1, Section 4.2, and Lemma 4.1 of Marcello Guarro and
Ricardo G. Sanfelice, *An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock
Synchronization* (`arXiv:2210.10185v1`, `HySendRec_ClockSync.tex`,
compiled lines 690–1200 with `conf` false and `HSLreport` true).

## Main declarations & source correspondence

* Section 3 (, `\eqref{eqn:Hy}`): `IsNontrivialSolution`, `IsMaximalSolution`,
  `IsAttractiveFor`, `IsGloballyAttractiveOn`, `IsGloballyAttractiveOn.isAttractiveFor`.
* Section 4.1 (, `\eqref{eqn:timer_dyn}`, `\eqref{eqn:Hy_f}`, `\eqref{eqn:Hy_g}`,
  `\eqref{eqn:G_i's}`, `\eqref{eqn:offset_law2}`, `\eqref{eqn:skew_law2}`): `TwoAgentSpace`,
  `mkTwoAgentState`, `protocolStages`, `modeSet`, `twoAgentStateSet`, `twoAgentFlowSet`,
  `twoAgentFlowMap`, `shiftBuffer`, `offsetFeedback`, `rateFeedback`, `twoAgentJumpSet`,
  `twoAgentJumpMap`, `twoAgentHybridSystem`.
* Section 4.2–4.3 (`\eqref{eqn:HyEps_fx}`, `\eqref{eqn:Hy2_G}`, `\eqref{eqn:Hy2}`,
  `\eqref{eqn:set}`, ): `TwoAgentErrorSpace`, `errVec`, `baseState`,
  `mkErrorState`, `IsErrorConsistent`, `twoAgentErrorHybridSystem`, `liftToErrorState`,
  `isSolution_liftToErrorState`, `isMaximalSolution_liftToErrorState`, `syncSet`,
  `infDist_syncSet_eq_norm`, `satisfiesBasicConditions_twoAgentHybridSystem`,
  `satisfiesBasicConditions_twoAgentErrorHybridSystem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_10185

open scoped Matrix

/-! ### 1. Hybrid Solution and Set-Attractivity Predicates -/

section HybridSystemPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A hybrid solution `(E_dom, φ)` to `H` is *nontrivial* if it is defined at `(0, 0)` and `E_dom`
contains at least two distinct hybrid instants. -/
def IsNontrivialSolution (H : Dynamics.HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) : Prop := H.IsSolution E_dom φ ∧ (0, 0) ∈ E_dom ∧ E_dom.Nontrivial
theorem isNontrivialSolution_def (H : Dynamics.HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) : IsNontrivialSolution H E_dom φ =
      (H.IsSolution E_dom φ ∧ (0, 0) ∈ E_dom ∧ E_dom.Nontrivial) := rfl
@[simp, grind =] theorem isNontrivialSolution_iff {H : Dynamics.HybridInclusion E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} : IsNontrivialSolution H E_dom φ ↔
      H.IsSolution E_dom φ ∧ (0, 0) ∈ E_dom ∧ E_dom.Nontrivial := Iff.rfl

/-- A hybrid solution `(E_dom, φ)` to `H` is *maximal* if it starts at `(0, 0) ∈ E_dom` with
`φ (0, 0) ∈ H.flowSet ∪ H.jumpSet` and admits no proper hybrid-solution extension. -/
def IsMaximalSolution (H : Dynamics.HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) : Prop :=
  H.IsSolution E_dom φ ∧ (0, 0) ∈ E_dom ∧ φ (0, 0) ∈ H.flowSet ∪ H.jumpSet ∧
    ∀ ⦃E' : Set (ℝ × ℕ)⦄ ⦃ψ : ℝ × ℕ → E⦄,
      H.IsSolution E' ψ → E_dom ⊆ E' → (∀ p ∈ E_dom, ψ p = φ p) → E' = E_dom
theorem isMaximalSolution_def (H : Dynamics.HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) : IsMaximalSolution H E_dom φ =
      (H.IsSolution E_dom φ ∧ (0, 0) ∈ E_dom ∧ φ (0, 0) ∈ H.flowSet ∪ H.jumpSet ∧
        ∀ ⦃E' : Set (ℝ × ℕ)⦄ ⦃ψ : ℝ × ℕ → E⦄,
          H.IsSolution E' ψ → E_dom ⊆ E' → (∀ p ∈ E_dom, ψ p = φ p) → E' = E_dom) := rfl
@[simp, grind =] theorem isMaximalSolution_iff {H : Dynamics.HybridInclusion E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} : IsMaximalSolution H E_dom φ ↔
      H.IsSolution E_dom φ ∧ (0, 0) ∈ E_dom ∧ φ (0, 0) ∈ H.flowSet ∪ H.jumpSet ∧
        ∀ ⦃E' : Set (ℝ × ℕ)⦄ ⦃ψ : ℝ × ℕ → E⦄,
          H.IsSolution E' ψ → E_dom ⊆ E' → (∀ p ∈ E_dom, ψ p = φ p) → E' = E_dom := Iff.rfl

/-- A set `A ⊆ E` is *attractive* for `H` if there exists `μ > 0` such that every maximal solution
`(E_dom, φ)` with `Metric.infDist (φ (0, 0)) A ≤ μ` is complete and converges to `A` as
`t + j → ∞`. -/
def IsAttractiveFor (H : Dynamics.HybridInclusion E) (A : Set E) : Prop :=
  ∃ μ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
    IsMaximalSolution H E_dom φ → Metric.infDist (φ (0, 0)) A ≤ μ →
      Dynamics.IsCompleteHybridTimeDomain E_dom ∧ ∀ ε > (0 : ℝ), ∃ T : ℝ,
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε
theorem isAttractiveFor_def (H : Dynamics.HybridInclusion E) (A : Set E) :
    IsAttractiveFor H A = (∃ μ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      IsMaximalSolution H E_dom φ → Metric.infDist (φ (0, 0)) A ≤ μ →
        Dynamics.IsCompleteHybridTimeDomain E_dom ∧ ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
          (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε) := rfl
@[simp, grind =] theorem isAttractiveFor_iff {H : Dynamics.HybridInclusion E} {A : Set E} :
    IsAttractiveFor H A ↔ ∃ μ > (0 : ℝ), ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      IsMaximalSolution H E_dom φ → Metric.infDist (φ (0, 0)) A ≤ μ →
        Dynamics.IsCompleteHybridTimeDomain E_dom ∧ ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
          (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε := Iff.rfl

/-- A set `A ⊆ E` is *globally attractive on `B ⊆ E`* for `H` if every maximal solution `(E_dom, φ)`
starting in `B` is complete and satisfies `Metric.infDist (φ (t, j)) A → 0` as `t + j → ∞`. -/
def IsGloballyAttractiveOn (H : Dynamics.HybridInclusion E) (A B : Set E) : Prop :=
  ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, IsMaximalSolution H E_dom φ → φ (0, 0) ∈ B →
    Dynamics.IsCompleteHybridTimeDomain E_dom ∧ ∀ ε > (0 : ℝ), ∃ T : ℝ,
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε
theorem isGloballyAttractiveOn_def (H : Dynamics.HybridInclusion E) (A B : Set E) :
    IsGloballyAttractiveOn H A B = (∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      IsMaximalSolution H E_dom φ → φ (0, 0) ∈ B → Dynamics.IsCompleteHybridTimeDomain E_dom ∧
        ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
          (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε) := rfl
@[simp, grind =] theorem isGloballyAttractiveOn_iff {H : Dynamics.HybridInclusion E}
    {A B : Set E} : IsGloballyAttractiveOn H A B ↔ ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      IsMaximalSolution H E_dom φ → φ (0, 0) ∈ B → Dynamics.IsCompleteHybridTimeDomain E_dom ∧
        ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
          (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε := Iff.rfl

/-- Global attractivity on `B ⊇ H.flowSet ∪ H.jumpSet` implies attractivity for `H`. -/
theorem IsGloballyAttractiveOn.isAttractiveFor {H : Dynamics.HybridInclusion E} {A B : Set E}
    (hsub : H.flowSet ∪ H.jumpSet ⊆ B) (hglob : IsGloballyAttractiveOn H A B) :
    IsAttractiveFor H A := ⟨1, zero_lt_one, fun _ _ hmax _ ↦ hglob hmax (hsub hmax.2.2.1)⟩

end HybridSystemPredicates

/-! ### 2. Two-Agent Hybrid System Model -/

section TwoAgentModel

/-- Ambient `19`-dimensional Euclidean state space `ℝ¹⁹` for `x = (τ_i, τ_k, a_i, a_k, τ, m^i,
m^k, p, q)`. -/
abbrev TwoAgentSpace : Type := EuclideanSpace ℝ (Fin 19)

/-- Reference clock coordinate `τ_i` (`x 0`). -/
def tauICoord (x : TwoAgentSpace) : ℝ := x 0
/-- Client clock coordinate `τ_k` (`x 1`). -/
def tauKCoord (x : TwoAgentSpace) : ℝ := x 1
/-- Reference clock rate `a_i` (`x 2`). -/
def aICoord (x : TwoAgentSpace) : ℝ := x 2
/-- Client clock rate `a_k` (`x 3`). -/
def aKCoord (x : TwoAgentSpace) : ℝ := x 3
/-- Global countdown timer coordinate `τ` (`x 4`). -/
def timerCoord (x : TwoAgentSpace) : ℝ := x 4
/-- Timestamp memory buffer entry `m^i_j` (`0`-indexed `j : Fin 6`, at `x (5 + j)`). -/
def memICoord (x : TwoAgentSpace) (j : Fin 6) : ℝ := x ⟨5 + j.1, by omega⟩
/-- Timestamp memory buffer entry `m^k_j` (`0`-indexed `j : Fin 6`, at `x (11 + j)`). -/
def memKCoord (x : TwoAgentSpace) (j : Fin 6) : ℝ := x ⟨11 + j.1, by omega⟩
/-- Discrete protocol stage coordinate `p` (`x 17`). -/
def pCoord (x : TwoAgentSpace) : ℝ := x 17
/-- Discrete residence/transmission mode coordinate `q` (`x 18`). -/
def qCoord (x : TwoAgentSpace) : ℝ := x 18

/-- Assemble a `TwoAgentSpace` state `(τi, τk, ai, ak, τ, mi, mk, p, q) ∈ ℝ¹⁹`. -/
def mkTwoAgentState (τi τk ai ak τ : ℝ) (mi mk : Fin 6 → ℝ) (p q : ℝ) : TwoAgentSpace :=
  WithLp.toLp 2 fun i : Fin 19 ↦
    if i.1 = 0 then τi else if i.1 = 1 then τk else if i.1 = 2 then ai else if i.1 = 3 then ak
    else if i.1 = 4 then τ else if h1 : i.1 < 11 then mi ⟨i.1 - 5, by omega⟩
    else if h2 : i.1 < 17 then mk ⟨i.1 - 11, by omega⟩ else if i.1 = 17 then p else q

section MkCoords
variable (τi τk ai ak τ : ℝ) (mi mk : Fin 6 → ℝ) (p q : ℝ)
@[simp, grind =] theorem tauICoord_mkTwoAgentState :
    tauICoord (mkTwoAgentState τi τk ai ak τ mi mk p q) = τi := rfl
@[simp, grind =] theorem tauKCoord_mkTwoAgentState :
    tauKCoord (mkTwoAgentState τi τk ai ak τ mi mk p q) = τk := rfl
@[simp, grind =] theorem aICoord_mkTwoAgentState :
    aICoord (mkTwoAgentState τi τk ai ak τ mi mk p q) = ai := rfl
@[simp, grind =] theorem aKCoord_mkTwoAgentState :
    aKCoord (mkTwoAgentState τi τk ai ak τ mi mk p q) = ak := rfl
@[simp, grind =] theorem timerCoord_mkTwoAgentState :
    timerCoord (mkTwoAgentState τi τk ai ak τ mi mk p q) = τ := rfl
@[simp, grind =] theorem memICoord_mkTwoAgentState (j : Fin 6) :
    memICoord (mkTwoAgentState τi τk ai ak τ mi mk p q) j = mi j := by fin_cases j <;> rfl
@[simp, grind =] theorem memKCoord_mkTwoAgentState (j : Fin 6) :
    memKCoord (mkTwoAgentState τi τk ai ak τ mi mk p q) j = mk j := by fin_cases j <;> rfl
@[simp, grind =] theorem pCoord_mkTwoAgentState :
    pCoord (mkTwoAgentState τi τk ai ak τ mi mk p q) = p := rfl
@[simp, grind =] theorem qCoord_mkTwoAgentState :
    qCoord (mkTwoAgentState τi τk ai ak τ mi mk p q) = q := rfl
end MkCoords

@[simp] theorem mkTwoAgentState_eta (x : TwoAgentSpace) :
    mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x) (aKCoord x) (timerCoord x)
      (memICoord x) (memKCoord x) (pCoord x) (qCoord x) = x := by ext i; fin_cases i <;> rfl

theorem twoAgentSpace_ext {x y : TwoAgentSpace}
    (hτi : tauICoord x = tauICoord y) (hτk : tauKCoord x = tauKCoord y)
    (hai : aICoord x = aICoord y) (hak : aKCoord x = aKCoord y) (hτ : timerCoord x = timerCoord y)
    (hmi : memICoord x = memICoord y) (hmk : memKCoord x = memKCoord y) (hp : pCoord x = pCoord y)
    (hq : qCoord x = qCoord y) : x = y := by
  rw [← mkTwoAgentState_eta x, ← mkTwoAgentState_eta y, hτi, hτk, hai, hak, hτ, hmi, hmk, hp, hq]

theorem continuous_tauICoord : Continuous tauICoord := PiLp.continuous_apply 2 _ 0
theorem continuous_tauKCoord : Continuous tauKCoord := PiLp.continuous_apply 2 _ 1
theorem continuous_aICoord : Continuous aICoord := PiLp.continuous_apply 2 _ 2
theorem continuous_aKCoord : Continuous aKCoord := PiLp.continuous_apply 2 _ 3
theorem continuous_timerCoord : Continuous timerCoord := PiLp.continuous_apply 2 _ 4
theorem continuous_memICoord (j : Fin 6) : Continuous fun x ↦ memICoord x j :=
  PiLp.continuous_apply 2 (fun _ : Fin 19 ↦ ℝ) ⟨5 + j.1, by omega⟩
theorem continuous_memKCoord (j : Fin 6) : Continuous fun x ↦ memKCoord x j :=
  PiLp.continuous_apply 2 (fun _ : Fin 19 ↦ ℝ) ⟨11 + j.1, by omega⟩
theorem continuous_pCoord : Continuous pCoord := PiLp.continuous_apply 2 _ 17
theorem continuous_qCoord : Continuous qCoord := PiLp.continuous_apply 2 _ 18

theorem Continuous.mkTwoAgentState {X : Type*} [TopologicalSpace X]
    {τi τk ai ak τ : X → ℝ} {mi mk : X → Fin 6 → ℝ} {p q : X → ℝ}
    (hτi : Continuous τi) (hτk : Continuous τk) (hai : Continuous ai) (hak : Continuous ak)
    (hτ : Continuous τ) (hmi : ∀ j, Continuous fun z ↦ mi z j)
    (hmk : ∀ j, Continuous fun z ↦ mk z j) (hp : Continuous p) (hq : Continuous q) :
    Continuous fun z ↦
      mkTwoAgentState (τi z) (τk z) (ai z) (ak z) (τ z) (mi z) (mk z) (p z) (q z) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> [exact hτi; exact hτk; exact hai; exact hak; exact hτ; exact hmi 0; exact hmi 1;
    exact hmi 2; exact hmi 3; exact hmi 4; exact hmi 5; exact hmk 0; exact hmk 1; exact hmk 2;
    exact hmk 3; exact hmk 4; exact hmk 5; exact hp; exact hq]

/-- Set of discrete protocol stages `{0, 1, 2, 3, 4, 5} ⊆ ℝ`. -/
def protocolStages : Set ℝ := {0, 1, 2, 3, 4, 5}
@[simp, grind =] theorem mem_protocolStages_iff {p : ℝ} :
    p ∈ protocolStages ↔ p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by simp [protocolStages]
theorem natCast_fin_mem_protocolStages (ℓ : Fin 6) : (ℓ.1 : ℝ) ∈ protocolStages := by
  fin_cases ℓ <;> simp
theorem isClosed_protocolStages : IsClosed protocolStages :=
  (Set.Finite.insert 0 <| Set.Finite.insert 1 <| Set.Finite.insert 2 <|
    Set.Finite.insert 3 <| Set.Finite.insert 4 <| Set.finite_singleton 5).isClosed

/-- Set of discrete residence/transmission modes `{0, 1} ⊆ ℝ`. -/
def modeSet : Set ℝ := {0, 1}
@[simp, grind =] theorem mem_modeSet_iff {q : ℝ} : q ∈ modeSet ↔ q = 0 ∨ q = 1 := by simp [modeSet]
theorem isClosed_modeSet : IsClosed modeSet :=
  (Set.Finite.insert 0 <| Set.finite_singleton 1).isClosed

/-- Constrained state set `𝒳 = ℝ⁴ × [0, d] × ℝ⁶ × ℝ⁶ × protocolStages × modeSet`. -/
def twoAgentStateSet (d : ℝ) : Set TwoAgentSpace :=
  {x | timerCoord x ∈ Set.Icc 0 d ∧ pCoord x ∈ protocolStages ∧ qCoord x ∈ modeSet}
@[simp, grind =] theorem mem_twoAgentStateSet_iff {d : ℝ} {x : TwoAgentSpace} :
    x ∈ twoAgentStateSet d ↔
      timerCoord x ∈ Set.Icc 0 d ∧ pCoord x ∈ protocolStages ∧ qCoord x ∈ modeSet := Iff.rfl
theorem isClosed_twoAgentStateSet (d : ℝ) : IsClosed (twoAgentStateSet d) :=
  (isClosed_Icc.preimage continuous_timerCoord).inter <|
    (isClosed_protocolStages.preimage continuous_pCoord).inter
      (isClosed_modeSet.preimage continuous_qCoord)

/-- Residence flow set `C₁ = {x ∈ twoAgentStateSet d | q = 0 ∧ τ ∈ [0, c]}`. -/
def twoAgentFlowSet1 (c d : ℝ) : Set TwoAgentSpace :=
  {x | x ∈ twoAgentStateSet d ∧ qCoord x = 0 ∧ timerCoord x ∈ Set.Icc 0 c}
@[simp, grind =] theorem mem_twoAgentFlowSet1_iff {c d : ℝ} {x : TwoAgentSpace} :
    x ∈ twoAgentFlowSet1 c d ↔
      x ∈ twoAgentStateSet d ∧ qCoord x = 0 ∧ timerCoord x ∈ Set.Icc 0 c := Iff.rfl

/-- Transmission flow set `C₂ = {x ∈ twoAgentStateSet d | q = 1 ∧ τ ∈ [0, d]}`. -/
def twoAgentFlowSet2 (d : ℝ) : Set TwoAgentSpace :=
  {x | x ∈ twoAgentStateSet d ∧ qCoord x = 1 ∧ timerCoord x ∈ Set.Icc 0 d}
@[simp, grind =] theorem mem_twoAgentFlowSet2_iff {d : ℝ} {x : TwoAgentSpace} :
    x ∈ twoAgentFlowSet2 d ↔
      x ∈ twoAgentStateSet d ∧ qCoord x = 1 ∧ timerCoord x ∈ Set.Icc 0 d := Iff.rfl

/-- Combined flow set `C = C₁ ∪ C₂` of the two-agent hybrid system. -/
def twoAgentFlowSet (c d : ℝ) : Set TwoAgentSpace := twoAgentFlowSet1 c d ∪ twoAgentFlowSet2 d
@[simp, grind =] theorem mem_twoAgentFlowSet_iff {c d : ℝ} {x : TwoAgentSpace} :
    x ∈ twoAgentFlowSet c d ↔ x ∈ twoAgentFlowSet1 c d ∨ x ∈ twoAgentFlowSet2 d := Iff.rfl
theorem twoAgentFlowSet_subset_stateSet (c d : ℝ) :
    twoAgentFlowSet c d ⊆ twoAgentStateSet d := by rintro x (hx | hx) <;> exact hx.1
theorem isClosed_twoAgentFlowSet (c d : ℝ) : IsClosed (twoAgentFlowSet c d) :=
  ((isClosed_twoAgentStateSet d).inter ((isClosed_eq continuous_qCoord continuous_const).inter
    (isClosed_Icc.preimage continuous_timerCoord))).union
  ((isClosed_twoAgentStateSet d).inter ((isClosed_eq continuous_qCoord continuous_const).inter
    (isClosed_Icc.preimage continuous_timerCoord)))

/-- Continuous-time vector field `F(x) = (a_i, a_k, 0, 0, -1, 0, 0, 0, 0)`. -/
def twoAgentFlowMap (x : TwoAgentSpace) : TwoAgentSpace :=
  mkTwoAgentState (aICoord x) (aKCoord x) 0 0 (-1) 0 0 0 0
theorem twoAgentFlowMap_def (x : TwoAgentSpace) :
    twoAgentFlowMap x = mkTwoAgentState (aICoord x) (aKCoord x) 0 0 (-1) 0 0 0 0 := rfl
theorem continuous_twoAgentFlowMap : Continuous twoAgentFlowMap :=
  Continuous.mkTwoAgentState continuous_aICoord continuous_aKCoord continuous_const
    continuous_const continuous_const (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
    continuous_const continuous_const

/-- Shift a six-slot timestamp buffer right by one position, inserting `v` at index `0`. -/
def shiftBuffer (v : ℝ) (m : Fin 6 → ℝ) : Fin 6 → ℝ := Fin.cons v (Fin.init m)
theorem shiftBuffer_def (v : ℝ) (m : Fin 6 → ℝ) : shiftBuffer v m = Fin.cons v (Fin.init m) := rfl
@[simp, grind =] theorem shiftBuffer_zero (v : ℝ) (m : Fin 6 → ℝ) : shiftBuffer v m 0 = v := rfl
@[simp, grind =] theorem shiftBuffer_one (v : ℝ) (m : Fin 6 → ℝ) : shiftBuffer v m 1 = m 0 := rfl
@[simp, grind =] theorem shiftBuffer_two (v : ℝ) (m : Fin 6 → ℝ) : shiftBuffer v m 2 = m 1 := rfl
@[simp, grind =] theorem shiftBuffer_three (v : ℝ) (m : Fin 6 → ℝ) : shiftBuffer v m 3 = m 2 := rfl
@[simp, grind =] theorem shiftBuffer_four (v : ℝ) (m : Fin 6 → ℝ) : shiftBuffer v m 4 = m 3 := rfl
@[simp, grind =] theorem shiftBuffer_five (v : ℝ) (m : Fin 6 → ℝ) : shiftBuffer v m 5 = m 4 := rfl

/-- Two-way timestamp offset feedback law `(1 / 2) * (mi 3 - mi 4 - mi 1 + mi 2)`. -/
noncomputable def offsetFeedback (mi : Fin 6 → ℝ) : ℝ := (1 / 2 : ℝ) * (mi 3 - mi 4 - mi 1 + mi 2)
theorem offsetFeedback_def (mi : Fin 6 → ℝ) :
    offsetFeedback mi = (1 / 2 : ℝ) * (mi 3 - mi 4 - mi 1 + mi 2) := rfl

/-- Adaptive clock-rate feedback law `μ * ((mi 0 - mi 4) - (τk - mi 3))`. -/
def rateFeedback (μ : ℝ) (mi : Fin 6 → ℝ) (τk : ℝ) : ℝ := μ * ((mi 0 - mi 4) - (τk - mi 3))
theorem rateFeedback_def (μ : ℝ) (mi : Fin 6 → ℝ) (τk : ℝ) :
    rateFeedback μ mi τk = μ * ((mi 0 - mi 4) - (τk - mi 3)) := rfl

/-- Jump guard `D_{ℓ+1} = {x ∈ twoAgentStateSet d | τ = 0 ∧ p = ℓ}` for stage `ℓ : Fin 6`. -/
def twoAgentJumpSetPiece (d : ℝ) (ℓ : Fin 6) : Set TwoAgentSpace :=
  {x ∈ twoAgentStateSet d | timerCoord x = 0 ∧ pCoord x = (ℓ.1 : ℝ)}
@[simp, grind =] theorem mem_twoAgentJumpSetPiece_iff {d : ℝ} {ℓ : Fin 6} {x : TwoAgentSpace} :
    x ∈ twoAgentJumpSetPiece d ℓ ↔
      x ∈ twoAgentStateSet d ∧ timerCoord x = 0 ∧ pCoord x = (ℓ.1 : ℝ) := Iff.rfl
theorem isClosed_twoAgentJumpSetPiece (d : ℝ) (ℓ : Fin 6) :
    IsClosed (twoAgentJumpSetPiece d ℓ) :=
  (isClosed_twoAgentStateSet d).inter ((isClosed_eq continuous_timerCoord continuous_const).inter
    (isClosed_eq continuous_pCoord continuous_const))

/-- Combined jump set `D = ⋃ ℓ : Fin 6, D_{ℓ+1}` of the two-agent hybrid system. -/
def twoAgentJumpSet (d : ℝ) : Set TwoAgentSpace := ⋃ ℓ : Fin 6, twoAgentJumpSetPiece d ℓ
@[simp, grind =] theorem mem_twoAgentJumpSet_iff {d : ℝ} {x : TwoAgentSpace} :
    x ∈ twoAgentJumpSet d ↔ ∃ ℓ : Fin 6, x ∈ twoAgentJumpSetPiece d ℓ := Set.mem_iUnion
theorem twoAgentJumpSet_subset_stateSet (d : ℝ) : twoAgentJumpSet d ⊆ twoAgentStateSet d := by
  intro x hx; obtain ⟨_, hx⟩ := mem_twoAgentJumpSet_iff.mp hx; exact hx.1
theorem isClosed_twoAgentJumpSet (d : ℝ) : IsClosed (twoAgentJumpSet d) :=
  isClosed_iUnion_of_finite (isClosed_twoAgentJumpSetPiece d)
theorem disjoint_twoAgentJumpSetPiece {d : ℝ} {ℓ₁ ℓ₂ : Fin 6} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (twoAgentJumpSetPiece d ℓ₁) (twoAgentJumpSetPiece d ℓ₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <| Fin.ext <| Nat.cast_injective (R := ℝ)
    (hx₁.2.2.symm.trans hx₂.2.2)

/-- Reset branch `G_{ℓ+1}` (`ℓ : Fin 6`) of the two-agent sender-receiver protocol. -/
noncomputable def twoAgentJumpMapPiece (c d μ : ℝ) (ℓ : Fin 6) (x : TwoAgentSpace) :
    TwoAgentSpace :=
  match ℓ.1 with
  | 0 => mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x) (aKCoord x) d
      (shiftBuffer (tauICoord x) (memICoord x)) (memKCoord x) (pCoord x + 1) 1
  | 1 => mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x) (aKCoord x) c
      (memICoord x) (shiftBuffer (tauKCoord x) (memICoord x)) (pCoord x + 1) 0
  | 2 => mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x) (aKCoord x) d
      (memICoord x) (shiftBuffer (tauKCoord x) (memKCoord x)) (pCoord x + 1) 1
  | 3 => mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x) (aKCoord x) c
      (shiftBuffer (tauICoord x) (memKCoord x)) (memKCoord x) (pCoord x + 1) 0
  | 4 => mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x) (aKCoord x) d
      (shiftBuffer (tauICoord x) (memICoord x)) (memKCoord x) (pCoord x + 1) 1
  | _ => mkTwoAgentState (tauICoord x) (tauKCoord x - offsetFeedback (memICoord x))
      (aICoord x) (aKCoord x + rateFeedback μ (memICoord x) (tauKCoord x)) c
      (memICoord x) (shiftBuffer (tauKCoord x) (memICoord x)) 0 0

@[simp, grind =] theorem twoAgentJumpMapPiece_zero (c d μ : ℝ) (x : TwoAgentSpace) :
    twoAgentJumpMapPiece c d μ 0 x = mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x)
      (aKCoord x) d (shiftBuffer (tauICoord x) (memICoord x)) (memKCoord x) (pCoord x + 1) 1 := rfl
@[simp, grind =] theorem twoAgentJumpMapPiece_one (c d μ : ℝ) (x : TwoAgentSpace) :
    twoAgentJumpMapPiece c d μ 1 x = mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x)
      (aKCoord x) c (memICoord x) (shiftBuffer (tauKCoord x) (memICoord x)) (pCoord x + 1) 0 := rfl
@[simp, grind =] theorem twoAgentJumpMapPiece_two (c d μ : ℝ) (x : TwoAgentSpace) :
    twoAgentJumpMapPiece c d μ 2 x = mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x)
      (aKCoord x) d (memICoord x) (shiftBuffer (tauKCoord x) (memKCoord x)) (pCoord x + 1) 1 := rfl
@[simp, grind =] theorem twoAgentJumpMapPiece_three (c d μ : ℝ) (x : TwoAgentSpace) :
    twoAgentJumpMapPiece c d μ 3 x = mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x)
      (aKCoord x) c (shiftBuffer (tauICoord x) (memKCoord x)) (memKCoord x) (pCoord x + 1) 0 := rfl
@[simp, grind =] theorem twoAgentJumpMapPiece_four (c d μ : ℝ) (x : TwoAgentSpace) :
    twoAgentJumpMapPiece c d μ 4 x = mkTwoAgentState (tauICoord x) (tauKCoord x) (aICoord x)
      (aKCoord x) d (shiftBuffer (tauICoord x) (memICoord x)) (memKCoord x) (pCoord x + 1) 1 := rfl
@[simp, grind =] theorem twoAgentJumpMapPiece_five (c d μ : ℝ) (x : TwoAgentSpace) :
    twoAgentJumpMapPiece c d μ 5 x = mkTwoAgentState (tauICoord x)
      (tauKCoord x - offsetFeedback (memICoord x)) (aICoord x)
      (aKCoord x + rateFeedback μ (memICoord x) (tauKCoord x)) c
      (memICoord x) (shiftBuffer (tauKCoord x) (memICoord x)) 0 0 := rfl

private lemma continuous_shiftBuffer_comp {X : Type*} [TopologicalSpace X] {v : X → ℝ}
    {m : X → Fin 6 → ℝ} (hv : Continuous v) (hm : ∀ j, Continuous fun z ↦ m z j) (j : Fin 6) :
    Continuous fun z ↦ shiftBuffer (v z) (m z) j := by
  fin_cases j <;> first | exact hv | exact hm _

private lemma continuous_offsetFeedback_memI :
    Continuous fun x : TwoAgentSpace ↦ offsetFeedback (memICoord x) :=
  continuous_const.mul ((((continuous_memICoord 3).sub (continuous_memICoord 4)).sub
    (continuous_memICoord 1)).add (continuous_memICoord 2))

private lemma continuous_rateFeedback_memI (μ : ℝ) :
    Continuous fun x : TwoAgentSpace ↦ rateFeedback μ (memICoord x) (tauKCoord x) :=
  continuous_const.mul (((continuous_memICoord 0).sub (continuous_memICoord 4)).sub
    (continuous_tauKCoord.sub (continuous_memICoord 3)))

theorem continuous_twoAgentJumpMapPiece (c d μ : ℝ) (ℓ : Fin 6) :
    Continuous (twoAgentJumpMapPiece c d μ ℓ) := by
  fin_cases ℓ <;> refine Continuous.mkTwoAgentState continuous_tauICoord ?_ continuous_aICoord
    ?_ continuous_const ?_ ?_ ?_ continuous_const
  all_goals first
    | exact continuous_tauKCoord | exact continuous_tauKCoord.sub continuous_offsetFeedback_memI
    | exact continuous_aKCoord | exact continuous_aKCoord.add (continuous_rateFeedback_memI μ)
    | exact continuous_memICoord | exact continuous_memKCoord
    | exact continuous_shiftBuffer_comp continuous_tauICoord continuous_memICoord
    | exact continuous_shiftBuffer_comp continuous_tauKCoord continuous_memICoord
    | exact continuous_shiftBuffer_comp continuous_tauKCoord continuous_memKCoord
    | exact continuous_shiftBuffer_comp continuous_tauICoord continuous_memKCoord
    | exact continuous_pCoord.add continuous_const | exact continuous_const

/-- Set-valued jump map `G(x) = {y | ∃ ℓ, x ∈ D_{ℓ+1} ∧ y = G_{ℓ+1}(x)}`. -/
def twoAgentJumpMap (c d μ : ℝ) (x : TwoAgentSpace) : Set TwoAgentSpace :=
  {y | ∃ ℓ : Fin 6, x ∈ twoAgentJumpSetPiece d ℓ ∧ y = twoAgentJumpMapPiece c d μ ℓ x}
@[simp, grind =] theorem mem_twoAgentJumpMap_iff {c d μ : ℝ} {x y : TwoAgentSpace} :
    y ∈ twoAgentJumpMap c d μ x ↔
      ∃ ℓ : Fin 6, x ∈ twoAgentJumpSetPiece d ℓ ∧ y = twoAgentJumpMapPiece c d μ ℓ x := Iff.rfl

/-- On `twoAgentJumpSetPiece d ℓ`, `twoAgentJumpMap c d μ` reduces to a singleton. -/
theorem twoAgentJumpMap_eq_singleton_of_mem_piece {c d μ : ℝ} {ℓ : Fin 6} {x : TwoAgentSpace}
    (hx : x ∈ twoAgentJumpSetPiece d ℓ) :
    twoAgentJumpMap c d μ x = {twoAgentJumpMapPiece c d μ ℓ x} := by
  ext y; simp only [mem_twoAgentJumpMap_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx', hy⟩ ↦ (Fin.ext <| Nat.cast_injective (hx'.2.2.symm.trans hx.2.2)) ▸ hy,
    fun hy ↦ ⟨ℓ, hx, hy⟩⟩

/-- Complete two-agent sender-receiver clock synchronization hybrid system `ℋ = (C, F, D, G)`. -/
def twoAgentHybridSystem (c d μ : ℝ) : Dynamics.HybridInclusion TwoAgentSpace :=
  ⟨twoAgentFlowSet c d, fun x ↦ {twoAgentFlowMap x}, twoAgentJumpSet d, twoAgentJumpMap c d μ⟩
@[simp, grind =] theorem twoAgentHybridSystem_flowSet (c d μ : ℝ) :
    (twoAgentHybridSystem c d μ).flowSet = twoAgentFlowSet c d := rfl
@[simp, grind =] theorem twoAgentHybridSystem_flowMap (c d μ : ℝ) (x : TwoAgentSpace) :
    (twoAgentHybridSystem c d μ).flowMap x = {twoAgentFlowMap x} := rfl
@[simp, grind =] theorem twoAgentHybridSystem_jumpSet (c d μ : ℝ) :
    (twoAgentHybridSystem c d μ).jumpSet = twoAgentJumpSet d := rfl
@[simp, grind =] theorem twoAgentHybridSystem_jumpMap (c d μ : ℝ) (x : TwoAgentSpace) :
    (twoAgentHybridSystem c d μ).jumpMap x = twoAgentJumpMap c d μ x := rfl

end TwoAgentModel

/-! ### 3. Augmented Error Hybrid System Model -/

section ErrorModel

/-- Augmented `21`-dimensional Euclidean error state space `ℝ² × ℝ¹⁹` carrying `(ε, x)`. -/
abbrev TwoAgentErrorSpace : Type := WithLp 2 (EuclideanSpace ℝ (Fin 2) × TwoAgentSpace)

/-- Clock and clock-rate error component `ε = (ε_τ, ε_a) ∈ ℝ²` of `x_ε`. -/
def errVec (x_ε : TwoAgentErrorSpace) : EuclideanSpace ℝ (Fin 2) := x_ε.ofLp.1
/-- Underlying two-agent state component `x ∈ TwoAgentSpace` of `x_ε`. -/
def baseState (x_ε : TwoAgentErrorSpace) : TwoAgentSpace := x_ε.ofLp.2
/-- Pair an error vector `ε ∈ ℝ²` and a base state `x ∈ TwoAgentSpace` in `TwoAgentErrorSpace`. -/
def mkErrorState (ε : EuclideanSpace ℝ (Fin 2)) (x : TwoAgentSpace) : TwoAgentErrorSpace :=
  WithLp.toLp 2 (ε, x)
@[simp, grind =] theorem errVec_mkErrorState (ε : EuclideanSpace ℝ (Fin 2)) (x : TwoAgentSpace) :
    errVec (mkErrorState ε x) = ε := rfl
@[simp, grind =] theorem baseState_mkErrorState (ε : EuclideanSpace ℝ (Fin 2))
    (x : TwoAgentSpace) : baseState (mkErrorState ε x) = x := rfl
@[simp] theorem mkErrorState_eta (x_ε : TwoAgentErrorSpace) :
    mkErrorState (errVec x_ε) (baseState x_ε) = x_ε := rfl
theorem twoAgentErrorSpace_ext {x_ε y_ε : TwoAgentErrorSpace}
    (hε : errVec x_ε = errVec y_ε) (hx : baseState x_ε = baseState y_ε) : x_ε = y_ε := by
  rw [← mkErrorState_eta x_ε, ← mkErrorState_eta y_ε, hε, hx]
theorem continuous_errVec : Continuous errVec :=
  (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) TwoAgentSpace).continuous
theorem continuous_baseState : Continuous baseState :=
  (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) TwoAgentSpace).continuous
theorem Continuous.mkErrorState {X : Type*} [TopologicalSpace X]
    {ε : X → EuclideanSpace ℝ (Fin 2)} {x : X → TwoAgentSpace}
    (hε : Continuous ε) (hx : Continuous x) : Continuous fun z ↦ mkErrorState (ε z) (x z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
    TwoAgentSpace).symm.continuous.comp (hε.prodMk hx)

/-- Constrained error state space `𝒳_ε = ℝ² × twoAgentStateSet d`. -/
def twoAgentErrorStateSet (d : ℝ) : Set TwoAgentErrorSpace :=
  {x_ε | baseState x_ε ∈ twoAgentStateSet d}
@[simp, grind =] theorem mem_twoAgentErrorStateSet_iff {d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ twoAgentErrorStateSet d ↔ baseState x_ε ∈ twoAgentStateSet d := Iff.rfl
theorem isClosed_twoAgentErrorStateSet (d : ℝ) : IsClosed (twoAgentErrorStateSet d) :=
  (isClosed_twoAgentStateSet d).preimage continuous_baseState

/-- Error-coordinate consistency `ε = (τ_i - τ_k, a_i - a_k)`. -/
def IsErrorConsistent (x_ε : TwoAgentErrorSpace) : Prop :=
  errVec x_ε 0 = tauICoord (baseState x_ε) - tauKCoord (baseState x_ε) ∧
    errVec x_ε 1 = aICoord (baseState x_ε) - aKCoord (baseState x_ε)
theorem isErrorConsistent_def (x_ε : TwoAgentErrorSpace) : IsErrorConsistent x_ε =
    (errVec x_ε 0 = tauICoord (baseState x_ε) - tauKCoord (baseState x_ε) ∧
      errVec x_ε 1 = aICoord (baseState x_ε) - aKCoord (baseState x_ε)) := rfl
@[simp, grind =] theorem isErrorConsistent_iff {x_ε : TwoAgentErrorSpace} : IsErrorConsistent x_ε ↔
    errVec x_ε 0 = tauICoord (baseState x_ε) - tauKCoord (baseState x_ε) ∧
      errVec x_ε 1 = aICoord (baseState x_ε) - aKCoord (baseState x_ε) := Iff.rfl

/-- Residence flow set `C_{ε,1}` of the error hybrid system. -/
def twoAgentErrorFlowSet1 (c d : ℝ) : Set TwoAgentErrorSpace :=
  {x_ε | x_ε ∈ twoAgentErrorStateSet d ∧ qCoord (baseState x_ε) = 0 ∧
    timerCoord (baseState x_ε) ∈ Set.Icc 0 c}
@[simp, grind =] theorem mem_twoAgentErrorFlowSet1_iff {c d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ twoAgentErrorFlowSet1 c d ↔ x_ε ∈ twoAgentErrorStateSet d ∧ qCoord (baseState x_ε) = 0 ∧
      timerCoord (baseState x_ε) ∈ Set.Icc 0 c := Iff.rfl
/-- Transmission flow set `C_{ε,2}` of the error hybrid system. -/
def twoAgentErrorFlowSet2 (d : ℝ) : Set TwoAgentErrorSpace :=
  {x_ε | x_ε ∈ twoAgentErrorStateSet d ∧ qCoord (baseState x_ε) = 1 ∧
    timerCoord (baseState x_ε) ∈ Set.Icc 0 d}
@[simp, grind =] theorem mem_twoAgentErrorFlowSet2_iff {d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ twoAgentErrorFlowSet2 d ↔ x_ε ∈ twoAgentErrorStateSet d ∧ qCoord (baseState x_ε) = 1 ∧
      timerCoord (baseState x_ε) ∈ Set.Icc 0 d := Iff.rfl
/-- Combined flow set `C_ε = C_{ε,1} ∪ C_{ε,2}` of the error hybrid system. -/
def twoAgentErrorFlowSet (c d : ℝ) : Set TwoAgentErrorSpace :=
  twoAgentErrorFlowSet1 c d ∪ twoAgentErrorFlowSet2 d
@[simp, grind =] theorem mem_twoAgentErrorFlowSet_iff {c d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ twoAgentErrorFlowSet c d ↔
      x_ε ∈ twoAgentErrorFlowSet1 c d ∨ x_ε ∈ twoAgentErrorFlowSet2 d := Iff.rfl
theorem mem_twoAgentErrorFlowSet_iff_baseState {c d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ twoAgentErrorFlowSet c d ↔ baseState x_ε ∈ twoAgentFlowSet c d := Iff.rfl
theorem twoAgentErrorFlowSet_subset_stateSet (c d : ℝ) :
    twoAgentErrorFlowSet c d ⊆ twoAgentErrorStateSet d :=
  fun _ hx ↦ twoAgentFlowSet_subset_stateSet c d hx
theorem isClosed_twoAgentErrorFlowSet (c d : ℝ) : IsClosed (twoAgentErrorFlowSet c d) :=
  (isClosed_twoAgentFlowSet c d).preimage continuous_baseState

/-- Continuous-time vector field `F_ε(x_ε) = (driftMat *ᵥ ε, F(x))` of the error hybrid system. -/
def twoAgentErrorFlowMap (x_ε : TwoAgentErrorSpace) : TwoAgentErrorSpace :=
  mkErrorState (WithLp.toLp 2 (driftMat *ᵥ (errVec x_ε).ofLp)) (twoAgentFlowMap (baseState x_ε))
theorem twoAgentErrorFlowMap_def (x_ε : TwoAgentErrorSpace) : twoAgentErrorFlowMap x_ε =
    mkErrorState (WithLp.toLp 2 (driftMat *ᵥ (errVec x_ε).ofLp))
      (twoAgentFlowMap (baseState x_ε)) := rfl
@[simp, grind =] theorem baseState_twoAgentErrorFlowMap (x_ε : TwoAgentErrorSpace) :
    baseState (twoAgentErrorFlowMap x_ε) = twoAgentFlowMap (baseState x_ε) := rfl
@[simp, grind =] theorem errVec_twoAgentErrorFlowMap_zero (x_ε : TwoAgentErrorSpace) :
    errVec (twoAgentErrorFlowMap x_ε) 0 = errVec x_ε 1 := by
  simp [twoAgentErrorFlowMap_def, driftMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem errVec_twoAgentErrorFlowMap_one (x_ε : TwoAgentErrorSpace) :
    errVec (twoAgentErrorFlowMap x_ε) 1 = 0 := by
  simp [twoAgentErrorFlowMap_def, driftMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem continuous_twoAgentErrorFlowMap : Continuous twoAgentErrorFlowMap := by
  refine Continuous.mkErrorState ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
    (continuous_twoAgentFlowMap.comp continuous_baseState)
  fin_cases i
  · simpa [Function.comp_def, driftMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_errVec
  · simpa [driftMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (continuous_const : Continuous fun _ : TwoAgentErrorSpace ↦ (0 : ℝ))

/-- Jump guard `D_{ε,ℓ+1} = {x_ε ∈ twoAgentErrorStateSet d | τ = 0 ∧ p = ℓ}` for `ℓ : Fin 6`. -/
def twoAgentErrorJumpSetPiece (d : ℝ) (ℓ : Fin 6) : Set TwoAgentErrorSpace :=
  {x_ε ∈ twoAgentErrorStateSet d |
    timerCoord (baseState x_ε) = 0 ∧ pCoord (baseState x_ε) = (ℓ.1 : ℝ)}
@[simp, grind =] theorem mem_twoAgentErrorJumpSetPiece_iff {d : ℝ} {ℓ : Fin 6}
    {x_ε : TwoAgentErrorSpace} : x_ε ∈ twoAgentErrorJumpSetPiece d ℓ ↔
      x_ε ∈ twoAgentErrorStateSet d ∧ timerCoord (baseState x_ε) = 0 ∧
        pCoord (baseState x_ε) = (ℓ.1 : ℝ) := Iff.rfl
theorem isClosed_twoAgentErrorJumpSetPiece (d : ℝ) (ℓ : Fin 6) :
    IsClosed (twoAgentErrorJumpSetPiece d ℓ) :=
  (isClosed_twoAgentJumpSetPiece d ℓ).preimage continuous_baseState
/-- Combined jump set `D_ε = ⋃ ℓ : Fin 6, D_{ε,ℓ+1}` of the error hybrid system. -/
def twoAgentErrorJumpSet (d : ℝ) : Set TwoAgentErrorSpace :=
  ⋃ ℓ : Fin 6, twoAgentErrorJumpSetPiece d ℓ
@[simp, grind =] theorem mem_twoAgentErrorJumpSet_iff {d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ twoAgentErrorJumpSet d ↔ ∃ ℓ : Fin 6, x_ε ∈ twoAgentErrorJumpSetPiece d ℓ :=
  Set.mem_iUnion
theorem mem_twoAgentErrorJumpSet_iff_baseState {d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ twoAgentErrorJumpSet d ↔ baseState x_ε ∈ twoAgentJumpSet d := by
  simp only [mem_twoAgentErrorJumpSet_iff, mem_twoAgentJumpSet_iff]; rfl
theorem twoAgentErrorJumpSet_subset_stateSet (d : ℝ) :
    twoAgentErrorJumpSet d ⊆ twoAgentErrorStateSet d :=
  fun _ hx ↦ twoAgentJumpSet_subset_stateSet d (mem_twoAgentErrorJumpSet_iff_baseState.mp hx)
theorem isClosed_twoAgentErrorJumpSet (d : ℝ) : IsClosed (twoAgentErrorJumpSet d) :=
  isClosed_iUnion_of_finite (isClosed_twoAgentErrorJumpSetPiece d)
theorem disjoint_twoAgentErrorJumpSetPiece {d : ℝ} {ℓ₁ ℓ₂ : Fin 6} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (twoAgentErrorJumpSetPiece d ℓ₁) (twoAgentErrorJumpSetPiece d ℓ₂) :=
  (disjoint_twoAgentJumpSetPiece hne).preimage baseState

/-- Reset branch `G_{ε,ℓ+1}` (`ℓ : Fin 6`) of the error hybrid system. -/
noncomputable def twoAgentErrorJumpMapPiece (c d μ : ℝ) (ℓ : Fin 6)
    (x_ε : TwoAgentErrorSpace) : TwoAgentErrorSpace :=
  match ℓ.1 with
  | 0 | 1 | 2 | 3 | 4 => mkErrorState (errVec x_ε) (twoAgentJumpMapPiece c d μ ℓ (baseState x_ε))
  | _ => mkErrorState (errVec x_ε + WithLp.toLp 2 ![offsetFeedback (memICoord (baseState x_ε)),
      -rateFeedback μ (memICoord (baseState x_ε)) (tauKCoord (baseState x_ε))])
      (twoAgentJumpMapPiece c d μ ℓ (baseState x_ε))

section ErrJumpPiece
variable (c d μ : ℝ) (x_ε : TwoAgentErrorSpace)
@[simp, grind =] theorem baseState_twoAgentErrorJumpMapPiece (ℓ : Fin 6) :
    baseState (twoAgentErrorJumpMapPiece c d μ ℓ x_ε) =
      twoAgentJumpMapPiece c d μ ℓ (baseState x_ε) := by fin_cases ℓ <;> rfl
theorem errVec_twoAgentErrorJumpMapPiece_of_lt_five {ℓ : Fin 6} (hℓ : ℓ.1 < 5) :
    errVec (twoAgentErrorJumpMapPiece c d μ ℓ x_ε) = errVec x_ε := by
  fin_cases ℓ <;> [rfl; rfl; rfl; rfl; rfl; simp at hℓ]
@[simp, grind =] theorem errVec_twoAgentErrorJumpMapPiece_five :
    errVec (twoAgentErrorJumpMapPiece c d μ 5 x_ε) =
      errVec x_ε + WithLp.toLp 2 ![offsetFeedback (memICoord (baseState x_ε)),
        -rateFeedback μ (memICoord (baseState x_ε)) (tauKCoord (baseState x_ε))] := rfl
@[simp, grind =] theorem twoAgentErrorJumpMapPiece_zero : twoAgentErrorJumpMapPiece c d μ 0 x_ε =
    mkErrorState (errVec x_ε) (twoAgentJumpMapPiece c d μ 0 (baseState x_ε)) := rfl
@[simp, grind =] theorem twoAgentErrorJumpMapPiece_one : twoAgentErrorJumpMapPiece c d μ 1 x_ε =
    mkErrorState (errVec x_ε) (twoAgentJumpMapPiece c d μ 1 (baseState x_ε)) := rfl
@[simp, grind =] theorem twoAgentErrorJumpMapPiece_two : twoAgentErrorJumpMapPiece c d μ 2 x_ε =
    mkErrorState (errVec x_ε) (twoAgentJumpMapPiece c d μ 2 (baseState x_ε)) := rfl
@[simp, grind =] theorem twoAgentErrorJumpMapPiece_three : twoAgentErrorJumpMapPiece c d μ 3 x_ε =
    mkErrorState (errVec x_ε) (twoAgentJumpMapPiece c d μ 3 (baseState x_ε)) := rfl
@[simp, grind =] theorem twoAgentErrorJumpMapPiece_four : twoAgentErrorJumpMapPiece c d μ 4 x_ε =
    mkErrorState (errVec x_ε) (twoAgentJumpMapPiece c d μ 4 (baseState x_ε)) := rfl
@[simp, grind =] theorem twoAgentErrorJumpMapPiece_five : twoAgentErrorJumpMapPiece c d μ 5 x_ε =
    mkErrorState (errVec x_ε + WithLp.toLp 2 ![offsetFeedback (memICoord (baseState x_ε)),
      -rateFeedback μ (memICoord (baseState x_ε)) (tauKCoord (baseState x_ε))])
      (twoAgentJumpMapPiece c d μ 5 (baseState x_ε)) := rfl
end ErrJumpPiece

theorem continuous_twoAgentErrorJumpMapPiece (c d μ : ℝ) (ℓ : Fin 6) :
    Continuous (twoAgentErrorJumpMapPiece c d μ ℓ) := by
  fin_cases ℓ <;> first
    | exact Continuous.mkErrorState continuous_errVec
        ((continuous_twoAgentJumpMapPiece c d μ _).comp continuous_baseState)
    | refine Continuous.mkErrorState
        (continuous_errVec.add <| (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦ ?_)
        ((continuous_twoAgentJumpMapPiece c d μ 5).comp continuous_baseState)
      fin_cases j
      · exact continuous_offsetFeedback_memI.comp continuous_baseState
      · exact (continuous_rateFeedback_memI μ).neg.comp continuous_baseState

/-- Set-valued jump map `G_ε(x_ε) = {y_ε | ∃ ℓ, x_ε ∈ D_{ε,ℓ+1} ∧ y_ε = G_{ε,ℓ+1}(x_ε)}`. -/
def twoAgentErrorJumpMap (c d μ : ℝ) (x_ε : TwoAgentErrorSpace) : Set TwoAgentErrorSpace :=
  {y_ε | ∃ ℓ : Fin 6, x_ε ∈ twoAgentErrorJumpSetPiece d ℓ ∧
    y_ε = twoAgentErrorJumpMapPiece c d μ ℓ x_ε}
@[simp, grind =] theorem mem_twoAgentErrorJumpMap_iff {c d μ : ℝ} {x_ε y_ε : TwoAgentErrorSpace} :
    y_ε ∈ twoAgentErrorJumpMap c d μ x_ε ↔ ∃ ℓ : Fin 6, x_ε ∈ twoAgentErrorJumpSetPiece d ℓ ∧
      y_ε = twoAgentErrorJumpMapPiece c d μ ℓ x_ε := Iff.rfl

/-- On `twoAgentErrorJumpSetPiece d ℓ`, `twoAgentErrorJumpMap c d μ` reduces to a singleton. -/
theorem twoAgentErrorJumpMap_eq_singleton_of_mem_piece {c d μ : ℝ} {ℓ : Fin 6}
    {x_ε : TwoAgentErrorSpace} (hx : x_ε ∈ twoAgentErrorJumpSetPiece d ℓ) :
    twoAgentErrorJumpMap c d μ x_ε = {twoAgentErrorJumpMapPiece c d μ ℓ x_ε} := by
  ext y_ε; simp only [mem_twoAgentErrorJumpMap_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx', hy⟩ ↦ (Fin.ext <| Nat.cast_injective (hx'.2.2.symm.trans hx.2.2)) ▸ hy,
    fun hy ↦ ⟨ℓ, hx, hy⟩⟩

/-- Augmented error hybrid system `ℋ_ε = (C_ε, F_ε, D_ε, G_ε)` on `TwoAgentErrorSpace`. -/
def twoAgentErrorHybridSystem (c d μ : ℝ) : Dynamics.HybridInclusion TwoAgentErrorSpace :=
  ⟨twoAgentErrorFlowSet c d, fun x_ε ↦ {twoAgentErrorFlowMap x_ε}, twoAgentErrorJumpSet d,
    twoAgentErrorJumpMap c d μ⟩
@[simp, grind =] theorem twoAgentErrorHybridSystem_flowSet (c d μ : ℝ) :
    (twoAgentErrorHybridSystem c d μ).flowSet = twoAgentErrorFlowSet c d := rfl
@[simp, grind =] theorem twoAgentErrorHybridSystem_flowMap (c d μ : ℝ) (x_ε : TwoAgentErrorSpace) :
    (twoAgentErrorHybridSystem c d μ).flowMap x_ε = {twoAgentErrorFlowMap x_ε} := rfl
@[simp, grind =] theorem twoAgentErrorHybridSystem_jumpSet (c d μ : ℝ) :
    (twoAgentErrorHybridSystem c d μ).jumpSet = twoAgentErrorJumpSet d := rfl
@[simp, grind =] theorem twoAgentErrorHybridSystem_jumpMap (c d μ : ℝ) (x_ε : TwoAgentErrorSpace) :
    (twoAgentErrorHybridSystem c d μ).jumpMap x_ε = twoAgentErrorJumpMap c d μ x_ε := rfl

/-- Canonical embedding `x ↦ ((τ_i - τ_k, a_i - a_k), x)` into `TwoAgentErrorSpace`. -/
def liftToErrorState (x : TwoAgentSpace) : TwoAgentErrorSpace :=
  mkErrorState (WithLp.toLp 2 ![tauICoord x - tauKCoord x, aICoord x - aKCoord x]) x
theorem liftToErrorState_def (x : TwoAgentSpace) : liftToErrorState x =
    mkErrorState (WithLp.toLp 2 ![tauICoord x - tauKCoord x, aICoord x - aKCoord x]) x := rfl
@[simp, grind =] theorem baseState_liftToErrorState (x : TwoAgentSpace) :
    baseState (liftToErrorState x) = x := rfl
@[simp, grind =] theorem errVec_liftToErrorState_zero (x : TwoAgentSpace) :
    errVec (liftToErrorState x) 0 = tauICoord x - tauKCoord x := rfl
@[simp, grind =] theorem errVec_liftToErrorState_one (x : TwoAgentSpace) :
    errVec (liftToErrorState x) 1 = aICoord x - aKCoord x := rfl
theorem isErrorConsistent_liftToErrorState (x : TwoAgentSpace) :
    IsErrorConsistent (liftToErrorState x) := ⟨rfl, rfl⟩

private def liftToErrorStateCLM : TwoAgentSpace →L[ℝ] TwoAgentErrorSpace :=
  let proj := fun i : Fin 19 ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 19 ↦ ℝ) i
  let errCLM := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 2 ↦ if j.1 = 0 then proj 0 - proj 1 else proj 2 - proj 3)
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
    TwoAgentSpace).symm.toContinuousLinearMap.comp (errCLM.prod (ContinuousLinearMap.id ℝ _))

private lemma coe_liftToErrorStateCLM :
    (liftToErrorStateCLM : TwoAgentSpace → TwoAgentErrorSpace) = liftToErrorState := by
  funext x; refine twoAgentErrorSpace_ext ?_ rfl; ext j; fin_cases j <;> rfl

theorem continuous_liftToErrorState : Continuous liftToErrorState :=
  coe_liftToErrorStateCLM ▸ liftToErrorStateCLM.continuous
theorem liftToErrorState_twoAgentFlowMap (x : TwoAgentSpace) :
    liftToErrorState (twoAgentFlowMap x) = twoAgentErrorFlowMap (liftToErrorState x) := by
  refine twoAgentErrorSpace_ext ?_ rfl; ext j; fin_cases j <;> simp [twoAgentFlowMap_def]
theorem liftToErrorState_twoAgentJumpMapPiece (c d μ : ℝ) (ℓ : Fin 6) (x : TwoAgentSpace) :
    liftToErrorState (twoAgentJumpMapPiece c d μ ℓ x) =
      twoAgentErrorJumpMapPiece c d μ ℓ (liftToErrorState x) := by
  refine twoAgentErrorSpace_ext ?_ (by simp); ext j; fin_cases ℓ <;> fin_cases j <;> simp <;> ring

/-- Every solution `(E_dom, ψ)` of `twoAgentHybridSystem c d μ` lifts via `liftToErrorState ∘ ψ`
to a solution of `twoAgentErrorHybridSystem c d μ`. -/
theorem isSolution_liftToErrorState {c d μ : ℝ} {E_dom : Set (ℝ × ℕ)}
    {ψ : ℝ × ℕ → TwoAgentSpace} (hsol : (twoAgentHybridSystem c d μ).IsSolution E_dom ψ) :
    (twoAgentErrorHybridSystem c d μ).IsSolution E_dom (liftToErrorState ∘ ψ) := by
  refine ⟨hsol.isHybridArc.comp_continuous continuous_liftToErrorState, fun j hnt t ht ↦ ?_,
    fun t j htj htj1 ↦ ?_⟩
  · obtain ⟨hC, v, hv, hderiv⟩ := hsol.2.1 j hnt t ht
    rw [twoAgentHybridSystem_flowMap, Set.mem_singleton_iff] at hv; subst hv
    refine ⟨mem_twoAgentErrorFlowSet_iff_baseState.mpr hC,
      twoAgentErrorFlowMap (liftToErrorState (ψ (t, j))), rfl, ?_⟩
    rw [← liftToErrorState_twoAgentFlowMap]
    simpa only [Function.comp_def, coe_liftToErrorStateCLM] using
      liftToErrorStateCLM.hasFDerivAt.comp_hasDerivAt t hderiv
  · obtain ⟨hD, ℓ, hpiece, hG⟩ := hsol.2.2 htj htj1
    exact ⟨mem_twoAgentErrorJumpSet_iff_baseState.mpr hD, ℓ, hpiece,
      by simp [hG, liftToErrorState_twoAgentJumpMapPiece]⟩

/-- Every solution `(E_dom, φ)` of `twoAgentErrorHybridSystem c d μ` projects via `baseState ∘ φ`
to a solution of `twoAgentHybridSystem c d μ`. -/
theorem isSolution_baseState {c d μ : ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → TwoAgentErrorSpace}
    (hsol : (twoAgentErrorHybridSystem c d μ).IsSolution E_dom φ) :
    (twoAgentHybridSystem c d μ).IsSolution E_dom (baseState ∘ φ) := by
  refine ⟨hsol.isHybridArc.comp_continuous continuous_baseState, fun j hnt t ht ↦ ?_,
    fun t j htj htj1 ↦ ?_⟩
  · obtain ⟨hC, v, hv, hderiv⟩ := hsol.2.1 j hnt t ht
    rw [twoAgentErrorHybridSystem_flowMap, Set.mem_singleton_iff] at hv; subst hv
    exact ⟨mem_twoAgentErrorFlowSet_iff_baseState.mp hC, _, rfl,
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) TwoAgentSpace).hasFDerivAt.comp_hasDerivAt
        t hderiv⟩
  · obtain ⟨hD, ℓ, hpiece, hG⟩ := hsol.2.2 htj htj1
    exact ⟨mem_twoAgentErrorJumpSet_iff_baseState.mp hD, ℓ, hpiece, by simp [hG]⟩

/-- Every maximal solution of `twoAgentHybridSystem c d μ` lifts via `liftToErrorState` to a
maximal solution of `twoAgentErrorHybridSystem c d μ`. -/
theorem isMaximalSolution_liftToErrorState {c d μ : ℝ} {E_dom : Set (ℝ × ℕ)}
    {ψ : ℝ × ℕ → TwoAgentSpace}
    (hmax : IsMaximalSolution (twoAgentHybridSystem c d μ) E_dom ψ) :
    IsMaximalSolution (twoAgentErrorHybridSystem c d μ) E_dom (liftToErrorState ∘ ψ) :=
  ⟨isSolution_liftToErrorState hmax.1, hmax.2.1,
    hmax.2.2.1.imp mem_twoAgentErrorFlowSet_iff_baseState.mpr
      mem_twoAgentErrorJumpSet_iff_baseState.mpr,
    fun _ _ hsol' hsub heq ↦ hmax.2.2.2 (isSolution_baseState hsol') hsub fun p hp ↦
      by simp [heq p hp]⟩

/-- Target synchronization set `𝒜_ε = {x_ε ∈ twoAgentErrorStateSet d | errVec x_ε = 0}`. -/
def syncSet (d : ℝ) : Set TwoAgentErrorSpace := {x_ε ∈ twoAgentErrorStateSet d | errVec x_ε = 0}
@[simp, grind =] theorem mem_syncSet_iff {d : ℝ} {x_ε : TwoAgentErrorSpace} :
    x_ε ∈ syncSet d ↔ x_ε ∈ twoAgentErrorStateSet d ∧ errVec x_ε = 0 := Iff.rfl
theorem isClosed_syncSet (d : ℝ) : IsClosed (syncSet d) :=
  (isClosed_twoAgentErrorStateSet d).inter (isClosed_singleton.preimage continuous_errVec)
theorem syncSet_nonempty {d : ℝ} (hd : 0 ≤ d) : (syncSet d).Nonempty :=
  ⟨mkErrorState 0 0, ⟨⟨le_rfl, hd⟩, by simp [protocolStages, pCoord], by simp [modeSet, qCoord]⟩,
    rfl⟩

/-- For `0 ≤ d` and `x_ε ∈ twoAgentErrorStateSet d`,
`Metric.infDist x_ε (syncSet d) = ‖errVec x_ε‖`. -/
theorem infDist_syncSet_eq_norm {d : ℝ} (hd : 0 ≤ d) {x_ε : TwoAgentErrorSpace}
    (hx : x_ε ∈ twoAgentErrorStateSet d) : Metric.infDist x_ε (syncSet d) = ‖errVec x_ε‖ := by
  refine le_antisymm ?_ ((Metric.le_infDist (syncSet_nonempty hd)).mpr fun z_ε hz ↦ ?_)
  · refine (Metric.infDist_le_dist_of_mem (⟨hx, rfl⟩ : mkErrorState 0 (baseState x_ε) ∈ syncSet d)
      ).trans_eq ?_
    have hsub : x_ε - mkErrorState 0 (baseState x_ε) =
        WithLp.toLp 2 (errVec x_ε, (0 : TwoAgentSpace)) :=
      twoAgentErrorSpace_ext (sub_zero _) (sub_self _)
    rw [dist_eq_norm, hsub, WithLp.norm_toLp_fst]
  · have hfst : (x_ε - z_ε).fst = errVec x_ε := by
      change errVec x_ε - errVec z_ε = errVec x_ε; rw [hz.2, sub_zero]
    rw [dist_eq_norm, ← hfst]
    exact WithLp.norm_fst_le (p := 2) (α := EuclideanSpace ℝ (Fin 2)) (β := TwoAgentSpace)
      (x_ε - z_ε)

end ErrorModel

/-! ### 4. Hybrid Basic Conditions -/

section HybridBasicConditions

private lemma satisfiesBasicConditions_of_piecewise {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [Finite ι] {C : Set E} {f : E → E} {D : ι → Set E}
    {g : ι → E → E} (hC : IsClosed C) (hD : ∀ i, IsClosed (D i)) (hf : Continuous f)
    (hg : ∀ i, Continuous (g i)) :
    (Dynamics.HybridInclusion.mk C (fun x ↦ {f x}) (⋃ i, D i)
      (fun x ↦ {y | ∃ i, x ∈ D i ∧ y = g i x})).SatisfiesBasicConditions := by
  refine ⟨hC, isClosed_iUnion_of_finite hD,
    Dynamics.isOuterSemicontinuousOn_singleton hf.continuousOn,
    Dynamics.isLocallyBoundedSetValuedOn_singleton hf.continuousOn,
    fun x _ ↦ Set.singleton_nonempty (f x), fun x _ ↦ convex_singleton (f x), ?_, ?_, ?_⟩
  · refine Dynamics.isOuterSemicontinuousOn_of_isClosed_graph ?_
    suffices hcl : IsClosed (⋃ i, {p : E × E | p.1 ∈ D i ∧ p.2 = g i p.1}) by
      convert hcl using 1; ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨_, i, hi, hy⟩ ↦ ⟨i, hi, hy⟩, fun ⟨i, hi, hy⟩ ↦ ⟨⟨i, hi⟩, i, hi, hy⟩⟩
    exact isClosed_iUnion_of_finite fun i ↦ ((hD i).preimage continuous_fst).inter
      (isClosed_eq continuous_snd ((hg i).comp continuous_fst))
  · intro x _
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    have hbdd : Bornology.IsBounded (⋃ i, g i '' Metric.closedBall x 1) :=
      Bornology.isBounded_iUnion.mpr fun i ↦ ((isCompact_closedBall x 1).image (hg i)).isBounded
    refine hbdd.subset (Set.iUnion₂_subset fun z hz y hy ↦ ?_)
    obtain ⟨i, _, rfl⟩ := hy; exact Set.mem_iUnion.mpr ⟨i, z, hz.1, rfl⟩
  · intro x hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; exact ⟨g i x, i, hxi, rfl⟩

/-- The two-agent hybrid system `twoAgentHybridSystem c d μ` satisfies the Hybrid Basic
Conditions for all parameters `c, d, μ : ℝ`. -/
theorem satisfiesBasicConditions_twoAgentHybridSystem (c d μ : ℝ) :
    (twoAgentHybridSystem c d μ).SatisfiesBasicConditions :=
  satisfiesBasicConditions_of_piecewise (isClosed_twoAgentFlowSet c d)
    (isClosed_twoAgentJumpSetPiece d) continuous_twoAgentFlowMap
    (continuous_twoAgentJumpMapPiece c d μ)

/-- The augmented error hybrid system `twoAgentErrorHybridSystem c d μ` satisfies the Hybrid Basic
Conditions for all parameters `c, d, μ : ℝ`. -/
theorem satisfiesBasicConditions_twoAgentErrorHybridSystem (c d μ : ℝ) :
    (twoAgentErrorHybridSystem c d μ).SatisfiesBasicConditions :=
  satisfiesBasicConditions_of_piecewise (isClosed_twoAgentErrorFlowSet c d)
    (isClosed_twoAgentErrorJumpSetPiece d) continuous_twoAgentErrorFlowMap
    (continuous_twoAgentErrorJumpMapPiece c d μ)

end HybridBasicConditions

end Papers.arxiv_2210_10185
