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
# Multi-Agent Clock Synchronization Hybrid System, Completeness, and Memory Invariance
Sections 6.1–6.2 (`arXiv:2210.10185v1`, lines 2073–2473): `multiAgentHybridSystem`,
`multiAgentErrorHybridSystem`, `multiSyncSet`, Basic Conditions, Lemmas 6.1–6.2, and errata.
-/
@[expose] public section
namespace Papers.arxiv_2210_10185
open scoped Matrix
variable {N : ℕ} {c d μ H_timer : ℝ}
/-! ### 1. Multi-Agent Ambient Spaces, Hybrid Systems, and Basic Conditions -/
/-- Ambient `(3N + 18)`-dimensional Euclidean state space for `x̃`. -/
abbrev MultiAgentSpace (N : ℕ) : Type := EuclideanSpace ℝ ((Fin N × Fin 3) ⊕ Fin 18)
/-- Child clock coordinate `τ_{S_i}` (`i : Fin N`). -/
def tauSCoord (x : MultiAgentSpace N) (i : Fin N) : ℝ := x (Sum.inl (i, 0))
/-- Child clock rate coordinate `a_i` (`i : Fin N`). -/
def aSCoord (x : MultiAgentSpace N) (i : Fin N) : ℝ := x (Sum.inl (i, 1))
/-- Per-agent synchronization cycle timer `τ̃_i` (`i : Fin N`). -/
def agentTimerCoord (x : MultiAgentSpace N) (i : Fin N) : ℝ := x (Sum.inl (i, 2))
/-- Reference node clock coordinate `τ_R`. -/
def tauRCoord (x : MultiAgentSpace N) : ℝ := x (Sum.inr 0)
/-- Reference node clock rate `a_R`. -/
def aRCoord (x : MultiAgentSpace N) : ℝ := x (Sum.inr 1)
/-- Protocol event countdown timer `τ`. -/
def multiTimerCoord (x : MultiAgentSpace N) : ℝ := x (Sum.inr 2)
/-- Reference node timestamp memory buffer entry `m^R_j` (`0`-indexed `j : Fin 6`). -/
def memRCoord (x : MultiAgentSpace N) (j : Fin 6) : ℝ := x (Sum.inr ⟨3 + j.1, by omega⟩)
/-- Synchronizing child timestamp memory buffer entry `m^S_j` (`0`-indexed `j : Fin 6`). -/
def memSCoord (x : MultiAgentSpace N) (j : Fin 6) : ℝ := x (Sum.inr ⟨9 + j.1, by omega⟩)
/-- Active child-node index coordinate `ℓ ∈ {1, …, N}`. -/
def agentIdxCoord (x : MultiAgentSpace N) : ℝ := x (Sum.inr 15)
/-- Discrete protocol stage coordinate `p ∈ {0, …, 5}`. -/
def multiPCoord (x : MultiAgentSpace N) : ℝ := x (Sum.inr 16)
/-- Discrete residence/transmission mode coordinate `q ∈ {0, 1}`. -/
def multiQCoord (x : MultiAgentSpace N) : ℝ := x (Sum.inr 17)
/-- Assemble a `MultiAgentSpace N` state `(τR, τS, aR, aS, τ, τtilde, mR, mS, ℓ, p, q)`. -/
def mkMultiAgentState (τR : ℝ) (τS : Fin N → ℝ) (aR : ℝ) (aS : Fin N → ℝ) (τ : ℝ)
    (τtilde : Fin N → ℝ) (mR mS : Fin 6 → ℝ) (ℓ p q : ℝ) : MultiAgentSpace N := WithLp.toLp 2 fun
  | Sum.inl (i, k) => if k.1 = 0 then τS i else if k.1 = 1 then aS i else τtilde i
  | Sum.inr r => if r.1 = 0 then τR else if r.1 = 1 then aR else if r.1 = 2 then τ
      else if h1 : r.1 < 9 then mR ⟨r.1 - 3, by omega⟩
      else if h2 : r.1 < 15 then mS ⟨r.1 - 9, by omega⟩
      else if r.1 = 15 then ℓ else if r.1 = 16 then p else q
section MkCoords
variable (r : ℝ) (s : Fin N → ℝ) (ar : ℝ) (as : Fin N → ℝ) (τ : ℝ) (τt : Fin N → ℝ)
  (mR mS : Fin 6 → ℝ) (ℓ p q : ℝ)
local notation "M" => mkMultiAgentState r s ar as τ τt mR mS ℓ p q
@[simp, grind =] theorem tauRCoord_mkMultiAgentState : tauRCoord M = r := rfl
@[simp, grind =] theorem tauSCoord_mkMultiAgentState (i) : tauSCoord M i = s i := rfl
@[simp, grind =] theorem aRCoord_mkMultiAgentState : aRCoord M = ar := rfl
@[simp, grind =] theorem aSCoord_mkMultiAgentState (i) : aSCoord M i = as i := rfl
@[simp, grind =] theorem multiTimerCoord_mkMultiAgentState : multiTimerCoord M = τ := rfl
@[simp, grind =] theorem agentTimerCoord_mkMultiAgentState (i) : agentTimerCoord M i = τt i := rfl
@[simp, grind =] theorem memRCoord_mkMultiAgentState (j : Fin 6) : memRCoord M j = mR j := by
  fin_cases j <;> rfl
@[simp, grind =] theorem memSCoord_mkMultiAgentState (j : Fin 6) : memSCoord M j = mS j := by
  fin_cases j <;> rfl
@[simp, grind =] theorem agentIdxCoord_mkMultiAgentState : agentIdxCoord M = ℓ := rfl
@[simp, grind =] theorem multiPCoord_mkMultiAgentState : multiPCoord M = p := rfl
@[simp, grind =] theorem multiQCoord_mkMultiAgentState : multiQCoord M = q := rfl
end MkCoords
@[simp] theorem mkMultiAgentState_eta (x : MultiAgentSpace N) :
    mkMultiAgentState (tauRCoord x) (tauSCoord x) (aRCoord x) (aSCoord x) (multiTimerCoord x)
      (agentTimerCoord x) (memRCoord x) (memSCoord x) (agentIdxCoord x) (multiPCoord x)
      (multiQCoord x) = x := by
  ext idx; rcases idx with ⟨i, k⟩ | r <;> [fin_cases k <;> rfl; fin_cases r <;> rfl]
@[local fun_prop] private lemma cont_coord (idx : (Fin N × Fin 3) ⊕ Fin 18) :
    Continuous fun x : MultiAgentSpace N ↦ (x idx : ℝ) := PiLp.continuous_apply 2 _ idx
/-- Set of 1-indexed child-agent identifiers `{1, …, N} ⊆ ℝ`. -/
def agentSet (N : ℕ) : Set ℝ := Set.range fun i : Fin N ↦ ((i.1 + 1 : ℕ) : ℝ)
/-- Augmented Euclidean error state space `(ℝ²)^N × MultiAgentSpace N` carrying `(ε, x̃)`. -/
abbrev MultiAgentErrorSpace (N : ℕ) : Type :=
  WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) × MultiAgentSpace N)
/-- Clock and clock-rate error vector `ε_i ∈ ℝ²` of child agent `i : Fin N`. -/
def multiErrVec (z : MultiAgentErrorSpace N) (i : Fin N) : EuclideanSpace ℝ (Fin 2) := z.ofLp.1 i
/-- Underlying multi-agent base state `x̃ ∈ MultiAgentSpace N` of `x̃_ε`. -/
def multiBaseState (z : MultiAgentErrorSpace N) : MultiAgentSpace N := z.ofLp.2
/-- Pair an `N`-tuple of error vectors `ε` with a base state `x` in `MultiAgentErrorSpace N`. -/
def mkMultiErrorState (ε : Fin N → EuclideanSpace ℝ (Fin 2)) (x : MultiAgentSpace N) :
    MultiAgentErrorSpace N := WithLp.toLp 2 (WithLp.toLp 2 ε, x)
@[simp, grind =] theorem multiErrVec_mkMultiErrorState (ε : Fin N → EuclideanSpace ℝ (Fin 2))
    (x : MultiAgentSpace N) (i : Fin N) : multiErrVec (mkMultiErrorState ε x) i = ε i := rfl
@[simp, grind =] theorem multiBaseState_mkMultiErrorState (ε : Fin N → EuclideanSpace ℝ (Fin 2))
    (x : MultiAgentSpace N) : multiBaseState (mkMultiErrorState ε x) = x := rfl
@[simp] theorem mkMultiErrorState_eta (z : MultiAgentErrorSpace N) :
    mkMultiErrorState (multiErrVec z) (multiBaseState z) = z := rfl
theorem multiAgentErrorSpace_ext {z w : MultiAgentErrorSpace N}
    (hε : ∀ i, multiErrVec z i = multiErrVec w i) (hx : multiBaseState z = multiBaseState w) :
    z = w := by rw [← mkMultiErrorState_eta z, ← mkMultiErrorState_eta w, funext hε, hx]
local notation "MA" => MultiAgentSpace
local notation "ME" => MultiAgentErrorSpace
local notation "mBS" => multiBaseState
local notation "mEV" => multiErrVec
local notation "mTC" => multiTimerCoord
local notation "aTC" => agentTimerCoord
private noncomputable def eCLM (N : ℕ) (i : Fin N) : ME N →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.proj 2 _ i).comp (WithLp.fstL 2 ℝ _ _)
private noncomputable def bCLM (N : ℕ) : ME N →L[ℝ] MA N := WithLp.sndL 2 ℝ _ _
@[local fun_prop] private lemma cont_ev (m : Fin N) (r : Fin 2) :
    Continuous fun z : ME N ↦ mEV z m r :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) r).comp (eCLM N m).continuous
private lemma cont_mkM {X : Type*} [TopologicalSpace X] {a0 a2 a4 a8 a9 a10 : X → ℝ}
    {a1 a3 a5 : X → Fin N → ℝ} {a6 a7 : X → Fin 6 → ℝ} (h0 : Continuous a0)
    (h1 : ∀ m, Continuous (a1 · m)) (h2 : Continuous a2) (h3 : ∀ m, Continuous (a3 · m))
    (h4 : Continuous a4) (h5 : ∀ m, Continuous (a5 · m)) (h6 : ∀ j, Continuous (a6 · j))
    (h7 : ∀ j, Continuous (a7 · j)) (h8 : Continuous a8) (h9 : Continuous a9)
    (h10 : Continuous a10) : Continuous fun z ↦ mkMultiAgentState (a0 z) (a1 z) (a2 z) (a3 z)
      (a4 z) (a5 z) (a6 z) (a7 z) (a8 z) (a9 z) (a10 z) := by
  refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun | .inl (m, s) => ?_ | .inr r => ?_
  · fin_cases s <;> [exact h1 m; exact h3 m; exact h5 m]
  · fin_cases r <;> (first
      | exact h0 | exact h2 | exact h4 | exact h8 | exact h9 | exact h10 | exact h6 _ | exact h7 _)
private lemma cont_mkE {fε : ME N → Fin N → EuclideanSpace ℝ (Fin 2)} {fx : ME N → MA N}
    (hε : ∀ m r, Continuous fun z ↦ fε z m r) (hx : Continuous fx) :
    Continuous fun z ↦ mkMultiErrorState (fε z) (fx z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp (((PiLp.continuous_toLp 2 _).comp
    <| continuous_pi fun m ↦ (PiLp.continuous_toLp 2 _).comp <| continuous_pi (hε m)).prodMk hx)
/-- Multi-agent error-coordinate consistency `∀ i, ε_i = (τ_R - τ_{S_i}, a_R - a_i)`. -/
def IsMultiErrorConsistent (z : MultiAgentErrorSpace N) : Prop :=
  ∀ i : Fin N, multiErrVec z i 0 = tauRCoord (multiBaseState z) - tauSCoord (multiBaseState z) i ∧
    multiErrVec z i 1 = aRCoord (multiBaseState z) - aSCoord (multiBaseState z) i
/-- Canonical embedding `x̃ ↦ ((τ_R - τ_{S_i}, a_R - a_i)_i, x̃)` into `MultiAgentErrorSpace N`. -/
def liftMultiToErrorState (x : MultiAgentSpace N) : MultiAgentErrorSpace N := mkMultiErrorState
  (fun i ↦ WithLp.toLp 2 ![tauRCoord x - tauSCoord x i, aRCoord x - aSCoord x i]) x
@[simp, grind =] theorem multiBaseState_liftMultiToErrorState (x : MultiAgentSpace N) :
    multiBaseState (liftMultiToErrorState x) = x := rfl
@[simp, grind =] theorem multiErrVec_liftMultiToErrorState_zero (x : MultiAgentSpace N)
    (i : Fin N) : multiErrVec (liftMultiToErrorState x) i 0 = tauRCoord x - tauSCoord x i := rfl
@[simp, grind =] theorem multiErrVec_liftMultiToErrorState_one (x : MultiAgentSpace N)
    (i : Fin N) : multiErrVec (liftMultiToErrorState x) i 1 = aRCoord x - aSCoord x i := rfl
theorem isMultiErrorConsistent_liftMultiToErrorState (x : MultiAgentSpace N) :
    IsMultiErrorConsistent (liftMultiToErrorState x) := fun _ ↦ ⟨rfl, rfl⟩
private noncomputable def liftMultiCLM (N : ℕ) : MA N →L[ℝ] ME N :=
  let pr idx := PiLp.proj (𝕜 := ℝ) 2 (fun _ : (Fin N × Fin 3) ⊕ Fin 18 ↦ ℝ) idx
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp <|
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦
      EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.comp (.pi fun i ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (.pi ![pr (.inr 0) - pr (.inl (i, 0)), pr (.inr 1) - pr (.inl (i, 1))]))).prod (.id ℝ _)
private lemma coe_liftMultiCLM (N : ℕ) : (liftMultiCLM N : MA N → ME N) = liftMultiToErrorState :=
  funext fun _ ↦ multiAgentErrorSpace_ext (fun _ ↦ by ext r; fin_cases r <;> rfl) rfl
/-- Constrained multi-agent state set `X̃` parameterized by `d` and per-agent horizon `H_timer`. -/
def multiStateSetWithHorizon (N : ℕ) (d H_timer : ℝ) : Set (MultiAgentSpace N) :=
  {x | multiTimerCoord x ∈ Set.Icc 0 d ∧ (∀ i : Fin N, agentTimerCoord x i ∈ Set.Icc 0 H_timer) ∧
    agentIdxCoord x ∈ agentSet N ∧ multiPCoord x ∈ protocolStages ∧ multiQCoord x ∈ modeSet}
/-- Constrained multi-agent error state set `X̃_ε` with per-agent timer horizon `H_timer`. -/
def multiErrorStateSetWithHorizon (N : ℕ) (d H_timer : ℝ) : Set (MultiAgentErrorSpace N) :=
  {z | multiBaseState z ∈ multiStateSetWithHorizon N d H_timer}
private lemma isClosed_multiStateSetWithHorizon (N : ℕ) (d H : ℝ) :
    IsClosed (multiStateSetWithHorizon N d H) := by
  have hi : {x : MA N | ∀ i, aTC x i ∈ Set.Icc 0 H} = ⋂ i, (aTC · i) ⁻¹' Set.Icc 0 H := by ext; simp
  have ha : IsClosed (agentSet N) := (Set.finite_range _).isClosed
  exact (isClosed_Icc.preimage (cont_coord (.inr 2))).inter <| (hi.symm ▸ isClosed_iInter fun i ↦
    isClosed_Icc.preimage (cont_coord (.inl (i, 2)))).inter <| (ha.preimage (cont_coord (.inr
    15))).inter <| (isClosed_protocolStages.preimage (cont_coord (.inr 16))).inter
    (isClosed_modeSet.preimage (cont_coord (.inr 17)))
/-- Continuous-time vector field `F̃(x̃) = (a_R, a, 0, 0, -1, -1_N, 0, 0, 0, 0, 0)`. -/
def multiFlowMap (N : ℕ) (x : MultiAgentSpace N) : MultiAgentSpace N :=
  mkMultiAgentState (aRCoord x) (aSCoord x) 0 0 (-1) (fun _ ↦ -1) 0 0 0 0 0
/-- Continuous-time error vector field `F̃_ε(x̃_ε) = ((driftMat *ᵥ ε_i)_i, F̃(x̃))`. -/
def multiErrorFlowMap (N : ℕ) (z : MultiAgentErrorSpace N) : MultiAgentErrorSpace N :=
  mkMultiErrorState (fun i ↦ WithLp.toLp 2 (driftMat *ᵥ (multiErrVec z i).ofLp))
    (multiFlowMap N (multiBaseState z))
@[simp, grind =] theorem multiBaseState_multiErrorFlowMap (z : MultiAgentErrorSpace N) :
    multiBaseState (multiErrorFlowMap N z) = multiFlowMap N (multiBaseState z) := rfl
@[simp, grind =] theorem multiErrVec_multiErrorFlowMap_zero (z : MultiAgentErrorSpace N)
    (i : Fin N) : multiErrVec (multiErrorFlowMap N z) i 0 = multiErrVec z i 1 := by
  simp [multiErrorFlowMap, driftMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem multiErrVec_multiErrorFlowMap_one (z : MultiAgentErrorSpace N)
    (i : Fin N) : multiErrVec (multiErrorFlowMap N z) i 1 = 0 := by
  simp [multiErrorFlowMap, driftMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Jump guard `D̃_{k+1}^i` for child `i : Fin N` and stage `k : Fin 6` with horizon `H_timer`. -/
def mJumpSetH (N : ℕ) (d H_timer : ℝ) (i : Fin N) (k : Fin 6) : Set (MultiAgentSpace N) :=
  {x ∈ multiStateSetWithHorizon N d H_timer | multiTimerCoord x = 0 ∧ multiPCoord x = (k.1 : ℝ) ∧
    agentIdxCoord x = ((i.1 + 1 : ℕ) : ℝ) ∧ (k = 5 → agentTimerCoord x i = 0)}
/-- Reset branch `G̃_{k+1}^i` (`i : Fin N`, `k : Fin 6`) with timer reset horizon `H_timer`. -/
noncomputable def mJumpMapH (N : ℕ) (c d μ H_timer : ℝ) (i : Fin N) (k : Fin 6)
    (x : MultiAgentSpace N) : MultiAgentSpace N :=
  let st a b f g := mkMultiAgentState (tauRCoord x) (tauSCoord x) (aRCoord x) (aSCoord x) a
    (agentTimerCoord x) f g (agentIdxCoord x) (multiPCoord x + 1) b; match k.1 with
  | 0 => st d 1 (shiftBuffer (tauRCoord x) (memRCoord x)) (memSCoord x)
  | 1 => st c 0 (memRCoord x) (shiftBuffer (tauSCoord x i) (memRCoord x))
  | 2 => st d 1 (memRCoord x) (shiftBuffer (tauSCoord x i) (memSCoord x))
  | 3 => st c 0 (shiftBuffer (tauRCoord x) (memSCoord x)) (memSCoord x)
  | 4 => st d 1 (shiftBuffer (tauRCoord x) (memRCoord x)) (memSCoord x)
  | _ => mkMultiAgentState (tauRCoord x)
      (Function.update (tauSCoord x) i (tauSCoord x i - offsetFeedback (memRCoord x))) (aRCoord x)
      (Function.update (aSCoord x) i (aSCoord x i + rateFeedback μ (memRCoord x) (tauSCoord x i)))
      c (Function.update (agentTimerCoord x) i H_timer) (memRCoord x)
      (shiftBuffer (tauSCoord x i) (memRCoord x)) (((i.1 + 1) % N + 1 : ℕ) : ℝ) 0 0
/-- Error reset branch `G̃_{ε,k+1}^i` (`i : Fin N`, `k : Fin 6`) parameterized by `H_timer`. -/
noncomputable def mErrJumpMapH (N : ℕ) (c d μ H_timer : ℝ) (i : Fin N) (k : Fin 6)
    (z : MultiAgentErrorSpace N) : MultiAgentErrorSpace N :=
  let y := mJumpMapH N c d μ H_timer i k (multiBaseState z); match k.1 with
  | 0 | 1 | 2 | 3 | 4 => mkMultiErrorState (multiErrVec z) y
  | _ => mkMultiErrorState (Function.update (multiErrVec z) i
      (multiErrVec (liftMultiToErrorState y) i)) y
@[simp, grind =] theorem multiBaseState_mErrJumpMapH (c d μ H_timer : ℝ) (i : Fin N) (k : Fin 6)
    (z : MultiAgentErrorSpace N) : multiBaseState (mErrJumpMapH N c d μ H_timer i k z) =
      mJumpMapH N c d μ H_timer i k (multiBaseState z) := by fin_cases k <;> rfl
/-- Augmented multi-agent error hybrid system `H̃_ε` parameterized by horizon `H_timer`. -/
def multiErrorHybridSystemWithHorizon (N : ℕ) (c d μ H_timer : ℝ) :
    Dynamics.HybridInclusion (MultiAgentErrorSpace N) :=
  ⟨multiErrorStateSetWithHorizon N d H_timer, fun z ↦ {multiErrorFlowMap N z},
    ⋃ p : Fin N × Fin 6, {z | multiBaseState z ∈ mJumpSetH N d H_timer p.1 p.2},
    fun z ↦ {w | ∃ p : Fin N × Fin 6, multiBaseState z ∈ mJumpSetH N d H_timer p.1 p.2 ∧
      w = mErrJumpMapH N c d μ H_timer p.1 p.2 z}⟩
theorem multiErrorJumpMap_eq_singleton {i : Fin N} {k : Fin 6} {z : MultiAgentErrorSpace N}
    (hx : multiBaseState z ∈ mJumpSetH N d H_timer i k) :
    (multiErrorHybridSystemWithHorizon N c d μ H_timer).jumpMap z =
      {mErrJumpMapH N c d μ H_timer i k z} := by
  ext w; simp only [multiErrorHybridSystemWithHorizon, Dynamics.HybridInclusion.mk_jumpMap,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.exists]
  refine ⟨fun ⟨i', k', hx', hy⟩ ↦ ?_, fun hy ↦ ⟨i, k, hx, hy⟩⟩
  obtain rfl : i' = i := Fin.ext <| Nat.succ.inj <| Nat.cast_injective (hx'.2.2.2.1.symm.trans
    hx.2.2.2.1); exact (Fin.ext <| Nat.cast_injective (hx'.2.2.1.symm.trans hx.2.2.1)) ▸ hy
/-- Single-exchange horizon `3 * c + 3 * d`. -/
def paperMultiHorizon (c d : ℝ) : ℝ := 3 * c + 3 * d
/-- Full `N`-agent round-robin cycle horizon `N * (3 * c + 3 * d)`. -/
def multiHorizon (N : ℕ) (c d : ℝ) : ℝ := (N : ℝ) * (3 * c + 3 * d)
/-- Repaired multi-agent state set `X̃` with cycle horizon `multiHorizon N c d`. -/
abbrev multiStateSet (N : ℕ) (c d : ℝ) : Set (MultiAgentSpace N) :=
  multiStateSetWithHorizon N d (multiHorizon N c d)
/-- Repaired multi-agent error state set `X̃_ε` with cycle horizon `multiHorizon N c d`. -/
abbrev multiErrorStateSet (N : ℕ) (c d : ℝ) : Set (MultiAgentErrorSpace N) :=
  multiErrorStateSetWithHorizon N d (multiHorizon N c d)
/-- Repaired reset branch `G̃_{k+1}^i` with cycle horizon `multiHorizon N c d`. -/
noncomputable abbrev multiJumpMapPiece (N : ℕ) (c d μ : ℝ) (i : Fin N) (k : Fin 6)
    (x : MultiAgentSpace N) : MultiAgentSpace N := mJumpMapH N c d μ (multiHorizon N c d) i k x
/-- Repaired error jump guard `D̃_{ε,k+1}^i` with cycle horizon `multiHorizon N c d`. -/
abbrev multiErrorJumpSetPiece (N : ℕ) (c d : ℝ) (i : Fin N) (k : Fin 6) :
    Set (MultiAgentErrorSpace N) := {z | multiBaseState z ∈ mJumpSetH N d (multiHorizon N c d) i k}
/-- Repaired error reset branch `G̃_{ε,k+1}^i` with cycle horizon `multiHorizon N c d`. -/
noncomputable abbrev multiErrorJumpMapPiece (N : ℕ) (c d μ : ℝ) (i : Fin N) (k : Fin 6)
    (z : MultiAgentErrorSpace N) : MultiAgentErrorSpace N :=
  mErrJumpMapH N c d μ (multiHorizon N c d) i k z
theorem agentTimerCoord_multiJumpMapPiece_five (i m : Fin N) (x : MultiAgentSpace N) :
    agentTimerCoord (multiJumpMapPiece N c d μ i 5 x) m =
      if m = i then multiHorizon N c d else agentTimerCoord x m := by
  classical by_cases hm : m = i <;> simp [multiJumpMapPiece, mJumpMapH, hm]
/-- Multi-agent clock synchronization hybrid system `H̃` with horizon `multiHorizon N c d`. -/
def multiAgentHybridSystem (N : ℕ) (c d μ : ℝ) : Dynamics.HybridInclusion (MultiAgentSpace N) :=
  ⟨multiStateSet N c d, ({multiFlowMap N ·}), ⋃ p : Fin N × Fin 6, mJumpSetH N d
    (multiHorizon N c d) p.1 p.2, fun x ↦ {y | ∃ p : Fin N × Fin 6, x ∈ mJumpSetH N d
      (multiHorizon N c d) p.1 p.2 ∧ y = multiJumpMapPiece N c d μ p.1 p.2 x}⟩
/-- Augmented multi-agent error hybrid system `H̃_ε` with horizon `multiHorizon N c d`. -/
def multiAgentErrorHybridSystem (N : ℕ) (c d μ : ℝ) :
    Dynamics.HybridInclusion (MultiAgentErrorSpace N) :=
  multiErrorHybridSystemWithHorizon N c d μ (multiHorizon N c d)
/-- Multi-agent synchronization target set `Ã_ε = {x̃_ε ∈ X̃_ε | ∀ i, ε_i = 0}`. -/
def multiSyncSet (N : ℕ) (c d : ℝ) : Set (MultiAgentErrorSpace N) :=
  {z ∈ multiErrorStateSet N c d | ∀ i : Fin N, multiErrVec z i = 0}
theorem infDist_multiSyncSet_sq_eq_sum {z : MultiAgentErrorSpace N}
    (hx : z ∈ multiErrorStateSet N c d) :
    (Metric.infDist z (multiSyncSet N c d)) ^ 2 = ∑ i : Fin N, ‖multiErrVec z i‖ ^ 2 := by
  have h0 : mkMultiErrorState 0 (mBS z) ∈ multiSyncSet N c d := ⟨hx, fun _ ↦ rfl⟩
  suffices Metric.infDist z (multiSyncSet N c d) = ‖z.ofLp.1‖ by
    rw [this, PiLp.norm_sq_eq_of_L2]; rfl
  refine le_antisymm ((Metric.infDist_le_dist_of_mem h0).trans_eq ?_)
    ((Metric.le_infDist ⟨_, h0⟩).mpr fun w hw ↦ ?_)
  · rw [dist_eq_norm, show z - mkMultiErrorState 0 (mBS z) = WithLp.toLp 2 (z.ofLp.1, (0 : MA N))
      from multiAgentErrorSpace_ext (fun _ ↦ sub_zero _) (sub_self _), WithLp.norm_toLp_fst]
  · have hfst : (z - w).ofLp.1 = z.ofLp.1 := by
      ext i j; change mEV z i j - mEV w i j = mEV z i j; rw [hw.2 i]; simp
    rw [dist_eq_norm, ← hfst]; exact WithLp.norm_fst_le (p := 2) (α := _) (β := _) (z - w)
private lemma mem_errJumpSet {H : ℝ} {z : ME N} :
    z ∈ (⋃ p : Fin N × Fin 6, {w : ME N | mBS w ∈ mJumpSetH N d H p.1 p.2}) ↔
      mBS z ∈ ⋃ p : Fin N × Fin 6, mJumpSetH N d H p.1 p.2 := by simp only [Set.mem_iUnion]; rfl
theorem isSolution_liftMultiToErrorState {E_dom : Set (ℝ × ℕ)} {ψ : ℝ × ℕ → MultiAgentSpace N}
    (hsol : (multiAgentHybridSystem N c d μ).IsSolution E_dom ψ) :
    (multiAgentErrorHybridSystem N c d μ).IsSolution E_dom (liftMultiToErrorState ∘ ψ) := by
  refine ⟨hsol.isHybridArc.comp_continuous (coe_liftMultiCLM N ▸ (liftMultiCLM N).continuous),
    fun j hnt t ht ↦ ?_, fun t j htj htj1 ↦ ?_⟩
  · obtain ⟨hC, v, hv, hd⟩ := hsol.2.1 j hnt t ht; obtain rfl := Set.mem_singleton_iff.mp hv
    have hfl : liftMultiToErrorState (multiFlowMap N (ψ (t, j))) =
        multiErrorFlowMap N (liftMultiToErrorState (ψ (t, j))) :=
      multiAgentErrorSpace_ext (fun _ ↦ by ext r; fin_cases r <;> simp [multiFlowMap]) rfl
    exact ⟨hC, _, rfl, hfl ▸ by simpa only [Function.comp_def, coe_liftMultiCLM] using
      (liftMultiCLM N).hasFDerivAt.comp_hasDerivAt t hd⟩
  · obtain ⟨hD, ⟨i, k⟩, hp, hG⟩ := hsol.2.2 htj htj1; classical
    refine ⟨mem_errJumpSet.mpr hD, ⟨i, k⟩, hp, by
      simp only [Function.comp_def, hG]; refine multiAgentErrorSpace_ext (fun m ↦ ?_) (by simp)
      ext r; fin_cases k <;> fin_cases r <;> simp [mJumpMapH, mErrJumpMapH]
      all_goals by_cases hm : m = i <;> simp [hm]⟩
theorem isSolution_multiBaseState {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → MultiAgentErrorSpace N}
    (hsol : (multiAgentErrorHybridSystem N c d μ).IsSolution E_dom φ) :
    (multiAgentHybridSystem N c d μ).IsSolution E_dom (multiBaseState ∘ φ) :=
  ⟨hsol.isHybridArc.comp_continuous (bCLM N).continuous, fun j hnt t ht ↦ by
    obtain ⟨hC, v, hv, hd⟩ := hsol.2.1 j hnt t ht; obtain rfl := Set.mem_singleton_iff.mp hv
    exact ⟨hC, _, rfl, (bCLM N).hasFDerivAt.comp_hasDerivAt t hd⟩,
    fun _ _ htj htj1 ↦ by obtain ⟨hD, ⟨i, k⟩, hp, hG⟩ := hsol.2.2 htj htj1; exact
      ⟨mem_errJumpSet.mp hD, ⟨i, k⟩, hp, by simp [hG]⟩⟩
theorem isMaximalSolution_liftMultiToErrorState {E_dom : Set (ℝ × ℕ)}
    {ψ : ℝ × ℕ → MultiAgentSpace N} (hmax : IsMaximalSolution (multiAgentHybridSystem N c d μ)
    E_dom ψ) : IsMaximalSolution (multiAgentErrorHybridSystem N c d μ) E_dom
      (liftMultiToErrorState ∘ ψ) :=
  ⟨isSolution_liftMultiToErrorState hmax.1, hmax.2.1, hmax.2.2.1.imp id mem_errJumpSet.mpr,
    fun _ _ h1 h2 h3 ↦ hmax.2.2.2 (isSolution_multiBaseState h1) h2 fun p hp ↦ by simp [h3 p hp]⟩
private lemma cont_mJump (c d μ H : ℝ) (i : Fin N) (k : Fin 6) :
    Continuous (mJumpMapH N c d μ H i k) := by
  let cc {y : ℝ} := continuous_const (X := MA N) (y := y); let c0 := cont_coord (N := N)
  let cS m := c0 (.inl (m, 0)); let caS m := c0 (.inl (m, 1)); let cτt m := c0 (.inl (m, 2))
  let cmR (j : Fin 6) := c0 (.inr ⟨3 + j.1, by omega⟩)
  let cmS (j : Fin 6) := c0 (.inr ⟨9 + j.1, by omega⟩)
  have hsb {fv : MA N → ℝ} {fm : MA N → Fin 6 → ℝ} (hv : Continuous fv)
      (hm : ∀ j, Continuous (fm · j)) (j : Fin 6) :
      Continuous fun x ↦ shiftBuffer (fv x) (fm x) j := by
    fin_cases j <;> [exact hv; exact hm 0; exact hm 1; exact hm 2; exact hm 3; exact hm 4]
  have hst {y1 y2 : ℝ} {fmR fmS : MA N → Fin 6 → ℝ} (hmR : ∀ j, Continuous (fmR · j))
      (hmS : ∀ j, Continuous (fmS · j)) := cont_mkM (c0 (.inr 0)) cS (c0 (.inr 1)) caS
    (cc (y := y1)) cτt hmR hmS (c0 (.inr 15)) ((c0 (.inr 16)).add (cc (y := 1))) (cc (y := y2))
  fin_cases k <;> [exact hst (hsb (c0 (.inr 0)) cmR) cmS; exact hst cmR (hsb (cS i) cmR);
    exact hst cmR (hsb (cS i) cmS); exact hst (hsb (c0 (.inr 0)) cmS) cmS;
    exact hst (hsb (c0 (.inr 0)) cmR) cmS; skip]
  have hup {f : MA N → Fin N → ℝ} {g : MA N → ℝ} (hf0 : ∀ m, Continuous (f · m))
      (hg0 : Continuous g) (m : Fin N) : Continuous fun x ↦ Function.update (f x) i (g x) m := by
    by_cases hm : m = i; · subst hm; simpa only [Function.update_self] using hg0
    · simpa only [Function.update_of_ne hm] using hf0 m
  have hoff : Continuous fun x : MA N ↦ offsetFeedback (memRCoord x) := by
    simp_rw [offsetFeedback_def, memRCoord]; fun_prop
  have hrt : Continuous fun x : MA N ↦ rateFeedback μ (memRCoord x) (tauSCoord x i) := by
    simp_rw [rateFeedback_def, memRCoord, tauSCoord]; fun_prop
  exact cont_mkM (c0 (.inr 0)) (hup cS ((cS i).sub hoff)) (c0 (.inr 1))
    (hup caS ((caS i).add hrt)) cc (hup cτt cc) cmR (hsb (cS i) cmR) cc cc cc
theorem satisfiesBasicConditions_multiAgentErrorHybridSystem (N : ℕ) (c d μ : ℝ) :
    (multiAgentErrorHybridSystem N c d μ).SatisfiesBasicConditions := by
  let bC := (bCLM N).continuous; let cc {y : ℝ} := continuous_const (X := MA N) (y := y)
  have hf : Continuous (multiErrorFlowMap N) := cont_mkE (fun m r ↦ by
      change Continuous fun z ↦ mEV (multiErrorFlowMap N z) m r; fin_cases r <;> simp only [
        Fin.zero_eta, Fin.mk_one, Fin.isValue, multiErrVec_multiErrorFlowMap_zero,
        multiErrVec_multiErrorFlowMap_one] <;> fun_prop)
    ((cont_mkM (cont_coord (.inr 1)) (fun m ↦ cont_coord (.inl (m, 1))) cc (fun _ ↦ cc) cc
      (fun _ ↦ cc) (fun _ ↦ cc) (fun _ ↦ cc) cc cc cc).comp bC)
  have hD (p : Fin N × Fin 6) : IsClosed (multiErrorJumpSetPiece N c d p.1 p.2) := by
    rcases p with ⟨i, k⟩; refine IsClosed.preimage bC ?_
    change IsClosed (multiStateSet N c d ∩ ({x | mTC x = 0} ∩ ({x | multiPCoord x = (k.1 : ℝ)} ∩
      ({x | agentIdxCoord x = ((i.1 + 1 : ℕ) : ℝ)} ∩ {x | k = 5 → aTC x i = 0}))))
    refine (isClosed_multiStateSetWithHorizon N d (multiHorizon N c d)).inter <|
      (isClosed_eq (cont_coord (.inr 2)) cc).inter <| (isClosed_eq (cont_coord (.inr 16)) cc).inter
      <| (isClosed_eq (cont_coord (.inr 15)) cc).inter ?_
    by_cases hk : k = 5 <;> [simpa [hk] using isClosed_eq (f := fun x ↦ aTC x i)
      (cont_coord (.inl (i, 2))) cc; simp [hk]]
  have hg (p : Fin N × Fin 6) : Continuous (multiErrorJumpMapPiece N c d μ p.1 p.2) := by
    rcases p with ⟨i, k⟩; have hy := (cont_mJump c d μ (multiHorizon N c d) i k).comp bC
    fin_cases k <;> try exact cont_mkE cont_ev hy
    refine cont_mkE (fun m r ↦ ?_) hy; by_cases hm : m = i
    · subst hm; simpa only [Function.update_self, Function.comp_def] using
        (cont_ev m r).comp ((coe_liftMultiCLM N ▸ (liftMultiCLM N).continuous).comp hy)
    · simpa only [Function.update_of_ne hm] using cont_ev m r
  refine ⟨(isClosed_multiStateSetWithHorizon N d (multiHorizon N c d)).preimage bC,
    isClosed_iUnion_of_finite hD, Dynamics.isOuterSemicontinuousOn_singleton hf.continuousOn,
    Dynamics.isLocallyBoundedSetValuedOn_singleton hf.continuousOn, fun _ _ ↦ ⟨_, rfl⟩,
    fun _ _ ↦ convex_singleton _, Dynamics.isOuterSemicontinuousOn_of_isClosed_graph ?_, fun x _ ↦
      ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, (Bornology.isBounded_iUnion
        |>.mpr fun p : Fin N × Fin 6 ↦ ((isCompact_closedBall x 1).image (hg p)).isBounded).subset
        (Set.iUnion₂_subset fun z hz _ ⟨p, _, hy⟩ ↦ Set.mem_iUnion.mpr ⟨p, z, hz.1, hy.symm⟩)⟩,
    fun _ hx ↦ let ⟨p, hxp⟩ := Set.mem_iUnion.mp hx; ⟨_, p, hxp, rfl⟩⟩
  convert isClosed_iUnion_of_finite (fun p : Fin N × Fin 6 ↦ ((hD p).preimage continuous_fst).inter
    (isClosed_eq continuous_snd ((hg p).comp continuous_fst))) using 1; ext q
  simp only [multiAgentErrorHybridSystem, multiErrorHybridSystemWithHorizon, Set.mem_iUnion,
    Dynamics.HybridInclusion.mk_jumpSet, Dynamics.HybridInclusion.mk_jumpMap, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, p, hp, hy⟩ ↦ ⟨p, hp, hy⟩, fun ⟨p, hp, hy⟩ ↦ ⟨⟨p, hp⟩, p, hp, hy⟩⟩
/-! ### 2. Flow-Slice Integration, Timer Synchronization, and Trajectory Completeness -/
/-- Closed-form continuous-time evolution of `MultiAgentErrorSpace N` over elapsed duration `t`. -/
def multiErrorFlowStep (z : MultiAgentErrorSpace N) (t : ℝ) : MultiAgentErrorSpace N :=
  let x := multiBaseState z
  mkMultiErrorState (fun i ↦ WithLp.toLp 2 ![multiErrVec z i 0 + multiErrVec z i 1 * t,
    multiErrVec z i 1]) (mkMultiAgentState (tauRCoord x + aRCoord x * t)
    (fun i ↦ tauSCoord x i + aSCoord x i * t) (aRCoord x) (aSCoord x) (multiTimerCoord x - t)
    (fun i ↦ agentTimerCoord x i - t) (memRCoord x) (memSCoord x) (agentIdxCoord x)
    (multiPCoord x) (multiQCoord x))
private lemma multiErrorFlowStep_eq_add_smul (z : ME N) (t : ℝ) :
    multiErrorFlowStep z t = z + t • multiErrorFlowMap N z := by
  refine multiAgentErrorSpace_ext (fun i ↦ by
    ext r; fin_cases r
    · change mEV z i 0 + mEV z i 1 * t = mEV z i 0 + t * mEV (multiErrorFlowMap N z) i 0
      rw [multiErrVec_multiErrorFlowMap_zero]; ring
    · change mEV z i 1 = mEV z i 1 + t * mEV (multiErrorFlowMap N z) i 1
      rw [multiErrVec_multiErrorFlowMap_one]; ring) ?_
  ext idx; change mBS (multiErrorFlowStep z t) idx = mBS z idx + t * multiFlowMap N (mBS z) idx
  rcases idx with ⟨i, k⟩ | r <;> [fin_cases k; fin_cases r] <;> dsimp [multiErrorFlowStep,
    multiFlowMap, tauSCoord, aSCoord, agentTimerCoord, tauRCoord, aRCoord, multiTimerCoord,
    memRCoord, memSCoord, agentIdxCoord, multiPCoord, multiQCoord, mkMultiAgentState] <;> ring
@[simp] theorem multiErrorFlowStep_zero (z : MultiAgentErrorSpace N) :
    multiErrorFlowStep z 0 = z := by simp [multiErrorFlowStep_eq_add_smul]
private lemma multiErrorFlowMap_flowStep (z : ME N) (t : ℝ) :
    multiErrorFlowMap N (multiErrorFlowStep z t) = multiErrorFlowMap N z :=
  multiAgentErrorSpace_ext (fun i ↦ by ext r; fin_cases r <;> [simp [multiErrorFlowStep]; simp])
    (by ext idx; rcases idx with ⟨i, k⟩ | r <;> [fin_cases k; fin_cases r] <;> rfl)
private lemma multiErrorFlowStep_add (z : ME N) (s u : ℝ) :
    multiErrorFlowStep (multiErrorFlowStep z s) u = multiErrorFlowStep z (s + u) := by
  rw [multiErrorFlowStep_eq_add_smul _ u, multiErrorFlowMap_flowStep,
    multiErrorFlowStep_eq_add_smul, multiErrorFlowStep_eq_add_smul, add_smul, add_assoc]
private lemma hasDerivAt_multiErrorFlowStep (z : ME N) (t₀ t : ℝ) : HasDerivAt (fun s ↦
    multiErrorFlowStep z (s - t₀)) (multiErrorFlowMap N (multiErrorFlowStep z (t - t₀))) t := by
  rw [multiErrorFlowMap_flowStep]; simp_rw [multiErrorFlowStep_eq_add_smul]
  simpa using (((hasDerivAt_id t).sub_const t₀).smul_const (multiErrorFlowMap N z)).const_add z
private lemma eq_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ s ∈ Set.Ioo a b, HasDerivAt f 0 s) {t : ℝ} (ht : t ∈ Set.Icc a b) : f t = f a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt; · rfl
  obtain ⟨_, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
    (hf.mono (Set.Icc_subset_Icc_right ht.2)) fun s hs ↦ hd s ⟨hs.1, hs.2.trans_le ht.2⟩
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
theorem slice_eq_multiErrorFlowStep {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → MultiAgentErrorSpace N}
    (hsol : (multiErrorHybridSystemWithHorizon N c d μ H_timer).IsSolution E_dom φ) {j : ℕ}
    {a b : ℝ} (ha : (a, j) ∈ E_dom) (hb : (b, j) ∈ E_dom) :
    (∀ t ∈ Set.Icc a b, φ (t, j) = multiErrorFlowStep (φ (a, j)) (t - a)) ∧
      (a < b → ∀ t ∈ Set.Icc a b, φ (t, j) ∈ multiErrorStateSetWithHorizon N d H_timer) := by
  have hc := hsol.isHybridArc.continuousOn_Icc_of_mem ha hb
  have hi (t : ℝ) (ht : t ∈ Set.Ioo a b) : φ (t, j) ∈ multiErrorStateSetWithHorizon N d H_timer ∧
      HasDerivAt (fun s ↦ φ (s, j)) (multiErrorFlowMap N (φ (t, j))) t := by
    obtain ⟨hC, v, hv, hd⟩ := hsol.2.1 j (hsol.isHybridTimeDomain.nontrivial_hybridTimeSlice_of_lt
      ha hb (ht.1.trans ht.2)) t (hsol.isHybridTimeDomain.Ioo_subset_interior_hybridTimeSlice ha hb
      (ht.1.trans ht.2) ht); exact Set.mem_singleton_iff.mp hv ▸ ⟨hC, hd⟩
  let eP i r := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) r).comp (eCLM N i)
  let bP idx := (PiLp.proj (𝕜 := ℝ) 2 _ idx).comp (bCLM N)
  have hcl (L : ME N →L[ℝ] ℝ) (hL : ∀ z, L (multiErrorFlowMap N z) = 0) {t : ℝ}
      (ht : t ∈ Set.Icc a b) : L (φ (t, j)) = L (φ (a, j)) := eq_of_deriv_zero
    (L.continuous.comp_continuousOn hc) (fun s hs ↦ by
      simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt s (hi s hs).2) ht
  have hm {s : ℝ} (hs : s ∈ Set.Ioo a b) :
      multiErrorFlowMap N (φ (s, j)) = multiErrorFlowMap N (φ (a, j)) := by
    have he (i : Fin N) : mEV (φ (s, j)) i 1 = mEV (φ (a, j)) i 1 := hcl (eP i 1)
      (fun z ↦ multiErrVec_multiErrorFlowMap_one z i) (Set.Ioo_subset_Icc_self hs)
    refine multiAgentErrorSpace_ext (fun i ↦ by ext r; fin_cases r <;> simp [he i]) ?_
    dsimp only [multiBaseState_multiErrorFlowMap, multiFlowMap]
    rw [show aRCoord (mBS (φ (s, j))) = aRCoord (mBS (φ (a, j))) from hcl (bP (.inr 1))
      (fun _ ↦ rfl) (Set.Ioo_subset_Icc_self hs), show aSCoord (mBS (φ (s, j))) = aSCoord (mBS
      (φ (a, j))) from funext fun i ↦ hcl (bP (.inl (i, 1))) (fun _ ↦ rfl)
        (Set.Ioo_subset_Icc_self hs)]
  refine ⟨fun t ht ↦ ?_, fun hlt t ht ↦ ?_⟩
  · have hgc : ContinuousOn (fun s ↦ φ (s, j) - multiErrorFlowStep (φ (a, j)) (s - a))
        (Set.Icc a b) := hc.sub <| by
      simp_rw [multiErrorFlowStep_eq_add_smul]; exact continuousOn_const.add
        ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)
    have h0 (L : ME N →L[ℝ] ℝ) : L (φ (t, j)) = L (multiErrorFlowStep (φ (a, j)) (t - a)) := by
      simpa [Function.comp_def, sub_eq_zero] using eq_of_deriv_zero (L.continuous.comp_continuousOn
        hgc) (fun s hs ↦ by have hd := L.hasFDerivAt.comp_hasDerivAt s ((hi s hs).2.sub
                              (hasDerivAt_multiErrorFlowStep (φ (a, j)) a s))
                            rwa [multiErrorFlowMap_flowStep, hm hs, sub_self, map_zero] at hd) ht
    exact multiAgentErrorSpace_ext (fun i ↦ by ext r; exact h0 (eP i r)) (by ext k; exact h0 (bP k))
  · have := mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hlt.ne ▸ ht)
    exact ((isClosed_multiStateSetWithHorizon N d H_timer).preimage
      (bCLM N).continuous).mem_of_tendsto ((hc t ht).mono Set.Ioo_subset_Icc_self |>.tendsto)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hi s hs).1)
/-- Remaining continuous time in the current 6-step sender-receiver exchange at `(p, τ)`. -/
def remExchange (c d : ℝ) (p : Fin 6) (τ : ℝ) : ℝ := match p.1 with
  | 0 => τ + 2 * c + 3 * d | 1 => τ + 2 * c + 2 * d | 2 => τ + c + 2 * d
  | 3 => τ + c + d | 4 => τ + d | _ => τ
/-- Cyclic round-robin queue distance `(m - ℓ) mod N` from active agent `ℓ` to agent `m`. -/
def cycDist (ℓ m : Fin N) : ℕ := (m.1 + N - ℓ.1) % N
@[simp] theorem cycDist_self (ℓ : Fin N) : cycDist ℓ ℓ = 0 := by simp [cycDist]
private def nextAgent (ℓ : Fin N) : Fin N := ⟨(ℓ.1 + 1) % N, Nat.mod_lt _ (by have := ℓ.2; omega)⟩
/-- Exact phase-synchronized timer value `τ̃_m` when child `ℓ` is at stage `p` with timer `τ`. -/
def expectedAgentTimer (N : ℕ) (c d : ℝ) (ℓ m : Fin N) (p : Fin 6) (τ : ℝ) : ℝ :=
  remExchange c d p τ + (cycDist ℓ m : ℝ) * (3 * c + 3 * d)
/-- Phase-synchronization of all `N` per-agent timers `τ̃_m` with explicit `(ℓ, p)`. -/
def IsTimerSyncedWith (N : ℕ) (c d : ℝ) (ℓ : Fin N) (p : Fin 6) (x : MultiAgentSpace N) : Prop :=
  agentIdxCoord x = ((ℓ.1 + 1 : ℕ) : ℝ) ∧ multiPCoord x = (p.1 : ℝ) ∧ multiQCoord x =
    (if p.1 % 2 = 0 then 0 else 1) ∧ multiTimerCoord x ∈ Set.Icc 0 (if p.1 % 2 = 0 then c else d) ∧
    ∀ m, agentTimerCoord x m = expectedAgentTimer N c d ℓ m p (multiTimerCoord x)
/-- Phase-synchronization invariant coupling all `N` per-agent timers `τ̃_m` with `(ℓ, p, q, τ)`. -/
def IsTimerSynced (N : ℕ) (c d : ℝ) (x : MultiAgentSpace N) : Prop :=
  ∃ (ℓ : Fin N) (p : Fin 6), IsTimerSyncedWith N c d ℓ p x
theorem IsTimerSynced.mem_multiStateSet (hc : 0 ≤ c) (hcd : c ≤ d) {x : MultiAgentSpace N}
    (hsync : IsTimerSynced N c d x) : x ∈ multiStateSet N c d := by
  obtain ⟨ℓ, p, hℓ, hp, hq, hτ, htim⟩ := hsync; have hN : 0 < N := by have := ℓ.2; omega
  refine ⟨⟨hτ.1, hτ.2.trans (by split_ifs <;> linarith)⟩, fun m ↦ ?_, ⟨ℓ, hℓ.symm⟩,
    hp ▸ natCast_fin_mem_protocolStages p, by rw [hq]; split_ifs <;> simp⟩
  rw [htim m, expectedAgentTimer, multiHorizon]; have hτ1 := hτ.1; have hτ2 := hτ.2
  have h1 : 0 ≤ remExchange c d p (mTC x) := by fin_cases p <;> simp [remExchange] <;> linarith
  have h2 : remExchange c d p (mTC x) ≤ 3 * c + 3 * d := by
    fin_cases p <;> simp only [remExchange] <;> simp at hτ2 <;> linarith
  have h3 : (cycDist ℓ m : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt _ hN)
  exact ⟨by have : 0 ≤ d := hc.trans hcd; positivity, by nlinarith⟩
private lemma isTimerSyncedWith_flowStep {ℓ : Fin N} {p : Fin 6} {z : ME N} {t : ℝ}
    (hs : IsTimerSyncedWith N c d ℓ p (mBS z)) (ht0 : 0 ≤ t) (ht : t ≤ mTC (mBS z)) :
    IsTimerSyncedWith N c d ℓ p (mBS (multiErrorFlowStep z t)) := by
  obtain ⟨hℓ, hp, hq, hτ, htim⟩ := hs; refine ⟨hℓ, hp, hq, ⟨by change 0 ≤ mTC (mBS z) - t; linarith,
    by change mTC (mBS z) - t ≤ _; linarith [hτ.2]⟩, fun m ↦ ?_⟩
  change aTC (mBS z) m - t = expectedAgentTimer N c d ℓ m p (mTC (mBS z) - t)
  rw [htim m, expectedAgentTimer, expectedAgentTimer]; fin_cases p <;> simp [remExchange] <;> ring
private lemma cycDist_succ_self (ℓ : Fin N) : cycDist (nextAgent ℓ) ℓ = N - 1 := by
  dsimp only [cycDist, nextAgent]; rcases eq_or_lt_of_le (Nat.succ_le_of_lt ℓ.2) with h | h
  · rw [Nat.succ_eq_add_one] at h; rw [h, Nat.mod_self, show ℓ.1 + N - 0 = N + (N - 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt h, show ℓ.1 + N - (ℓ.1 + 1) = N - 1 by omega, Nat.mod_eq_of_lt (by omega)]
private lemma cycDist_succ_ne {ℓ m : Fin N} (hne : m ≠ ℓ) :
    cycDist (nextAgent ℓ) m + 1 = cycDist ℓ m := by
  dsimp only [cycDist, nextAgent]; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hc1 : (m.1 + N - ℓ.1) % N = m.1 + N - ℓ.1 := Nat.mod_eq_of_lt (by omega)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt ℓ.2) with ht | hl
    · rw [Nat.succ_eq_add_one] at ht; simp [hc1, ht, Nat.mod_eq_of_lt m.2]; omega
    · rw [hc1, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : ℓ.1 + 1 < N), show m.1 + N - (ℓ.1 + 1) = N + (m.1 - ℓ.1 - 1)
      by omega, show m.1 + N - ℓ.1 = N + (m.1 - ℓ.1) by omega, Nat.add_mod_left, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
private lemma isTimerSynced_jumpPiece (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) {ℓ : Fin N} {p : Fin 6}
    {x : MA N} (hℓ : agentIdxCoord x = ((ℓ.1 + 1 : ℕ) : ℝ)) (hp : multiPCoord x = (p.1 : ℝ))
    (htim : ∀ m : Fin N, aTC x m = expectedAgentTimer N c d ℓ m p 0) : IsTimerSyncedWith N c d
      (if p.1 < 5 then ℓ else nextAgent ℓ) ⟨(p.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
      (multiJumpMapPiece N c d μ ℓ p x) := by
  classical have hd : 0 ≤ d := hc.trans hcd; by_cases hp5 : p.1 < 5
  · simp only [hp5, ↓reduceIte]; rcases p with ⟨pv, hpv⟩; change pv < 5 at hp5; interval_cases pv
    all_goals refine ⟨hℓ, by norm_num [multiJumpMapPiece, mJumpMapH, hp], by simp [mJumpMapH],
      ⟨by simp only [multiJumpMapPiece, mJumpMapH, multiTimerCoord_mkMultiAgentState]
          first | exact hd | exact hc, by simp [mJumpMapH]⟩, fun m ↦ ?_⟩
    all_goals simp only [multiJumpMapPiece, mJumpMapH, agentTimerCoord_mkMultiAgentState,
      multiTimerCoord_mkMultiAgentState, htim m, expectedAgentTimer, remExchange]; ring
  · obtain rfl : p = 5 := Fin.ext (by omega); simp only [hp5, ↓reduceIte]
    change IsTimerSyncedWith N c d (nextAgent ℓ) 0 (multiJumpMapPiece N c d μ ℓ 5 x)
    refine ⟨by simp [mJumpMapH, nextAgent], by simp [mJumpMapH], rfl, ⟨hc, le_rfl⟩, fun m ↦ ?_⟩
    rw [agentTimerCoord_multiJumpMapPiece_five]
    simp only [multiJumpMapPiece, mJumpMapH, multiTimerCoord_mkMultiAgentState,
      expectedAgentTimer, remExchange, Fin.val_zero]
    by_cases hm : m = ℓ
    · subst hm; simp only [↓reduceIte, multiHorizon, cycDist_succ_self m]; linarith [congrArg
        (· * (3 * c + 3 * d)) (show (1 : ℝ) + ((N - 1 : ℕ) : ℝ) = N by
          have := m.2; exact_mod_cast (show 1 + (N - 1) = N by omega))]
    · simp only [hm, ↓reduceIte, htim m, expectedAgentTimer, remExchange, Fin.isValue]; linarith
        [congrArg (· * (3 * c + 3 * d)) (show ((cycDist (nextAgent ℓ) m : ℕ) : ℝ) + 1 = cycDist ℓ m
          by exact_mod_cast cycDist_succ_ne hm)]
/-- Deterministic jump selector applying `multiErrorJumpMapPiece N c d μ i k` matching `(ℓ, p)`. -/
noncomputable def multiErrorDetJump (N : ℕ) (c d μ : ℝ) (z : MultiAgentErrorSpace N) :
    MultiAgentErrorSpace N := by
  classical exact if h : ∃ p : Fin N × Fin 6, agentIdxCoord (multiBaseState z) = ((p.1.1 + 1 : ℕ) :
      ℝ) ∧ multiPCoord (multiBaseState z) = (p.2.1 : ℝ)
    then multiErrorJumpMapPiece N c d μ h.choose.1 h.choose.2 z else z
private lemma multiErrorDetJump_eq_piece (c d μ : ℝ) {i : Fin N} {k : Fin 6} {z : ME N}
    (h1 : agentIdxCoord (mBS z) = ((i.1 + 1 : ℕ) : ℝ)) (h2 : multiPCoord (mBS z) = (k.1 : ℝ)) :
    multiErrorDetJump N c d μ z = multiErrorJumpMapPiece N c d μ i k z := by
  classical rw [multiErrorDetJump]; split_ifs with h
  · rw [show h.choose = (i, k) from Prod.ext (Fin.ext <| Nat.succ.inj <| Nat.cast_injective
      (h.choose_spec.1.symm.trans h1)) (Fin.ext <| Nat.cast_injective (h.choose_spec.2.symm.trans
      h2))]
  · exact (h ⟨(i, k), h1, h2⟩).elim
/-- Post-jump state sequence of `multiAgentErrorHybridSystem N c d μ` from initial state `ξ`. -/
noncomputable def multiErrorSeq (N : ℕ) (c d μ : ℝ) (ξ : MultiAgentErrorSpace N) :
    ℕ → MultiAgentErrorSpace N
  | 0 => ξ
  | j + 1 => let z := multiErrorSeq N c d μ ξ j
    multiErrorDetJump N c d μ (multiErrorFlowStep z (multiTimerCoord (multiBaseState z)))
/-- Event schedule of jump instants of `multiAgentErrorHybridSystem N c d μ` from `ξ`. -/
noncomputable def multiErrorSched (N : ℕ) (c d μ : ℝ) (ξ : MultiAgentErrorSpace N) : ℕ → ℝ
  | 0 => 0
  | j + 1 => multiErrorSched N c d μ ξ j +
      multiTimerCoord (multiBaseState (multiErrorSeq N c d μ ξ j))
/-- Closed-form hybrid trajectory `(t, j) ↦ multiErrorFlowStep (multiErrorSeq … j) (t - σ j)`. -/
noncomputable def multiErrorTraj (N : ℕ) (c d μ : ℝ) (ξ : MultiAgentErrorSpace N) (p : ℝ × ℕ) :
    MultiAgentErrorSpace N :=
  multiErrorFlowStep (multiErrorSeq N c d μ ξ p.2) (p.1 - multiErrorSched N c d μ ξ p.2)
/-- Active child-agent index at jump epoch `j` starting from `(ℓ₀, p₀)`. -/
def activeAgentIdx (ℓ₀ : Fin N) (p₀ : Fin 6) (j : ℕ) : Fin N :=
  ⟨(ℓ₀.1 + (p₀.1 + j) / 6) % N, Nat.mod_lt _ (by have := ℓ₀.2; omega)⟩
/-- Active protocol stage `(p₀ + j) mod 6` at jump epoch `j`. -/
def activeStage (p₀ : Fin 6) (j : ℕ) : Fin 6 := ⟨(p₀.1 + j) % 6, Nat.mod_lt _ (by omega)⟩
theorem exists_jump6_in_cycle (ℓ₀ : Fin N) (p₀ : Fin 6) (k₀ : ℕ) (i : Fin N) :
    ∃ j : ℕ, k₀ ≤ j ∧ j < k₀ + 6 * N ∧ activeAgentIdx ℓ₀ p₀ j = i ∧ activeStage p₀ j = 5 := by
  have hN : 0 < N := by have := ℓ₀.2; omega
  set q₀ := (p₀.1 + k₀) / 6; set ℓs : Fin N := ⟨(ℓ₀.1 + q₀) % N, Nat.mod_lt _ hN⟩
  set δ := cycDist ℓs i; have : δ < N := Nat.mod_lt _ hN; set m := 6 * (q₀ + δ) + 5
  refine ⟨m - p₀.1, by omega, by omega, Fin.ext ?_, Fin.ext <| show (_ + _) % 6 = 5 by omega⟩
  change (ℓ₀.1 + (p₀.1 + (m - p₀.1)) / 6) % N = i.1; rw [show p₀.1 + (m - p₀.1) = m by omega,
    show m / 6 = q₀ + δ by omega, ← Nat.add_assoc, ← Nat.mod_add_mod (ℓ₀.1 + q₀) N δ]
  have hi : ℓs.1 + (i.1 + N - ℓs.1) = i.1 + N := by have := ℓs.2; omega
  change (ℓs.1 + (i.1 + N - ℓs.1) % N) % N = i.1; simp [Nat.add_mod_mod, hi, Nat.mod_eq_of_lt i.2]
theorem multiErrorSeq_synced_step (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) {ξ : MultiAgentErrorSpace N}
    {ℓ₀ : Fin N} {p₀ : Fin 6} (hs₀ : IsTimerSyncedWith N c d ℓ₀ p₀ (multiBaseState ξ)) (j : ℕ) :
    let z := multiErrorSeq N c d μ ξ j; let ℓ := activeAgentIdx ℓ₀ p₀ j; let p := activeStage p₀ j
    let w := multiErrorFlowStep z (multiTimerCoord (multiBaseState z))
    IsTimerSyncedWith N c d ℓ p (multiBaseState z) ∧ w ∈ multiErrorJumpSetPiece N c d ℓ p ∧
      multiErrorSeq N c d μ ξ (j + 1) = multiErrorJumpMapPiece N c d μ ℓ p w := by
  let seq := multiErrorSeq N c d μ ξ
  have hm (k : ℕ) : IsTimerSyncedWith N c d (activeAgentIdx ℓ₀ p₀ k) (activeStage p₀ k)
      (mBS (seq k)) := by induction k with
    | zero => rwa [show activeAgentIdx ℓ₀ p₀ 0 = ℓ₀ from Fin.ext <| by simp [activeAgentIdx,
        Nat.div_eq_of_lt p₀.2, Nat.mod_eq_of_lt ℓ₀.2], show activeStage p₀ 0 = p₀ from Fin.ext <|
        by simp [activeStage, Nat.mod_eq_of_lt p₀.2]]
    | succ k hsk =>
      set ℓ := activeAgentIdx ℓ₀ p₀ k; set p := activeStage p₀ k
      let w := multiErrorFlowStep (seq k) (mTC (mBS (seq k)))
      have hsw := isTimerSyncedWith_flowStep hsk hsk.2.2.2.1.1 le_rfl
      have hsy := isTimerSynced_jumpPiece hc hcd μ hsw.1 hsw.2.1 fun m ↦ by
        simpa [multiErrorFlowStep] using hsw.2.2.2.2 m
      have hℓs : (if p.1 < 5 then ℓ else nextAgent ℓ) = activeAgentIdx ℓ₀ p₀ (k + 1) := by
        apply Fin.ext; by_cases hlt : p.1 < 5 <;> (have hp' : p.1 = (p₀.1 + k) % 6 := rfl)
        · simp [hlt, ℓ, activeAgentIdx, show (p₀.1 + (k + 1)) / 6 = (p₀.1 + k) / 6 by omega]
        · simp only [hlt, ↓reduceIte, ℓ, nextAgent, activeAgentIdx,
            show (p₀.1 + (k + 1)) / 6 = (p₀.1 + k) / 6 + 1 by omega]
          rw [← Nat.add_assoc, Nat.mod_add_mod]
      rw [show mBS (seq (k + 1)) = multiJumpMapPiece N c d μ ℓ p (mBS w) by
        change mBS (multiErrorDetJump N c d μ w) = _; rw [multiErrorDetJump_eq_piece c d μ hsw.1
          hsw.2.1, multiBaseState_mErrJumpMapH]]
      rwa [show (⟨(p.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = activeStage p₀ (k + 1) from
        Fin.ext <| by simp [p, activeStage, Nat.add_assoc], hℓs] at hsy
  have hsj := hm j; have hsw := isTimerSyncedWith_flowStep hsj hsj.2.2.2.1.1 le_rfl
  refine ⟨hsj, ⟨IsTimerSynced.mem_multiStateSet hc hcd ⟨_, _, hsw⟩, by simp [multiErrorFlowStep],
    hsw.2.1, hsw.1, fun hp5 ↦ ?_⟩, multiErrorDetJump_eq_piece c d μ hsw.1 hsw.2.1⟩
  have ht := hsw.2.2.2.2 (activeAgentIdx ℓ₀ p₀ j); rw [hp5] at ht
  simpa [multiErrorFlowStep, expectedAgentTimer, remExchange] using ht
private lemma isEventSched (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) {ξ : ME N}
    (hs : IsTimerSynced N c d (mBS ξ)) : Dynamics.IsEventSchedule (multiErrorSched N c d μ ξ) := by
  obtain ⟨ℓ₀, p₀, hs₀⟩ := hs; refine ⟨rfl, monotone_nat_of_le_succ fun j ↦ ?_⟩
  simp only [multiErrorSched]; linarith [(multiErrorSeq_synced_step hc hcd μ hs₀ j).1.2.2.2.1.1]
private lemma isTimerSynced_traj (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) {ξ : ME N} {ℓ₀ : Fin N}
    {p₀ : Fin 6} (hs₀ : IsTimerSyncedWith N c d ℓ₀ p₀ (mBS ξ)) {t : ℝ} {j : ℕ}
    (ht : (t, j) ∈ Dynamics.eventTimeDomain (multiErrorSched N c d μ ξ)) :
    IsTimerSynced N c d (mBS (multiErrorTraj N c d μ ξ (t, j))) :=
  have : t ≤ multiErrorSched N c d μ ξ j + _ := ht.2
  ⟨_, _, isTimerSyncedWith_flowStep (multiErrorSeq_synced_step hc hcd μ hs₀ j).1
    (by linarith [ht.1]) (by linarith)⟩
theorem isCompleteSolution_multiErrorTraj (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : MultiAgentErrorSpace N} (hsync : IsTimerSynced N c d (multiBaseState ξ)) :
    (multiAgentErrorHybridSystem N c d μ).IsCompleteSolution
      (Dynamics.eventTimeDomain (multiErrorSched N c d μ ξ)) (multiErrorTraj N c d μ ξ) := by
  let σ := multiErrorSched N c d μ ξ; let seq := multiErrorSeq N c d μ ξ
  have hsc := isEventSched hc hcd μ hsync; obtain ⟨ℓ₀, p₀, hs₀⟩ := hsync
  refine ⟨⟨⟨hsc.isHybridTimeDomain_eventTimeDomain, fun j ↦ ?_⟩, fun j _ t ht ↦ ?_,
    fun t j htj htj1 ↦ ?_⟩, hsc.isCompleteHybridTimeDomain_eventTimeDomain⟩
  · simp_rw [multiErrorTraj, multiErrorFlowStep_eq_add_smul]
    exact continuousOn_const.add ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)
  · rw [Dynamics.hybridTimeSlice_eventTimeDomain, interior_Icc] at ht
    exact ⟨IsTimerSynced.mem_multiStateSet hc hcd (isTimerSynced_traj hc hcd μ hs₀ ⟨ht.1.le,
      ht.2.le⟩), _, rfl, hasDerivAt_multiErrorFlowStep (seq j) (σ j) t⟩
  · obtain rfl : t = σ (j + 1) := le_antisymm htj.2 htj1.1
    obtain ⟨_, hw, hzs⟩ := multiErrorSeq_synced_step hc hcd μ hs₀ j
    rw [show multiErrorTraj N c d μ ξ (σ (j + 1), j) = multiErrorFlowStep (seq j) (mTC (mBS
      (seq j))) by simp [multiErrorTraj, σ, seq, multiErrorSched], show multiErrorTraj N c d μ ξ
      (σ (j + 1), j + 1) = multiErrorSeq N c d μ ξ (j + 1) by simp [multiErrorTraj, σ], hzs]
    exact ⟨Set.mem_iUnion.mpr ⟨(_, _), hw⟩, ⟨_, _⟩, hw, rfl⟩
theorem eq_multiErrorTraj_of_isSolution (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {ξ : MultiAgentErrorSpace N} (hsync : IsTimerSynced N c d (multiBaseState ξ))
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → MultiAgentErrorSpace N}
    (hsol : (multiAgentErrorHybridSystem N c d μ).IsSolution E_dom φ) (hinit : φ (0, 0) = ξ) :
    E_dom ⊆ Dynamics.eventTimeDomain (multiErrorSched N c d μ ξ) ∧
      ∀ p ∈ E_dom, φ p = multiErrorTraj N c d μ ξ p := by
  let σ := multiErrorSched N c d μ ξ; let z := multiErrorSeq N c d μ ξ
  have hsc := isEventSched hc hcd μ hsync; obtain ⟨ℓ₀, p₀, hs₀⟩ := hsync
  suffices hpt : ∀ ⦃p : ℝ × ℕ⦄, p ∈ E_dom → p ∈ Dynamics.eventTimeDomain σ ∧
      φ p = multiErrorTraj N c d μ ξ p from ⟨fun p hp ↦ (hpt hp).1, fun p hp ↦ (hpt hp).2⟩
  refine hsol.isHybridTimeDomain.prop_of_mem
    (fun _ ↦ ⟨⟨le_rfl, by simp [σ, multiErrorSched, multiErrorSeq, hs₀.2.2.2.1.1]⟩,
      by simp [hinit, multiErrorTraj, multiErrorSched, multiErrorSeq]⟩)
    (fun j a b hab ha hb ⟨had, hae⟩ ↦ ?_) (fun t j htj htj1 ⟨_, hte⟩ ↦ ?_)
  · have hp := slice_eq_multiErrorFlowStep hsol ha hb
    have hbe : φ (b, j) = multiErrorTraj N c d μ ξ (b, j) := by rw [hp.1 b ⟨hab, le_rfl⟩, hae,
      multiErrorTraj, multiErrorFlowStep_add, show a - σ j + (b - a) = b - σ j by ring]; rfl
    refine ⟨⟨had.1.trans hab, ?_⟩, hbe⟩; rcases eq_or_lt_of_le hab with rfl | hlt; · exact had.2
    have hnn := (hp.2 hlt b ⟨hab, le_rfl⟩).1.1; rw [hbe] at hnn
    change 0 ≤ mTC (mBS (z j)) - (b - σ j) at hnn; change b ≤ σ j + mTC (mBS (z j)); linarith
  · obtain ⟨⟨_, _⟩, hpc⟩ := Set.mem_iUnion.mp (hsol.mem_jumpSet htj htj1)
    have hτ0 := hpc.2.1; rw [hte] at hτ0; change mTC (mBS (z j)) - (t - σ j) = 0 at hτ0
    have hts : t = σ (j + 1) := by change t = σ j + mTC (mBS (z j)); linarith
    obtain ⟨_, hw, hzs⟩ := multiErrorSeq_synced_step hc hcd μ hs₀ j
    have hG := hsol.mem_jumpMap htj htj1; rw [hte, hts] at hG
    simp only [multiErrorTraj, σ, multiErrorSched, add_sub_cancel_left] at hG
    rw [multiAgentErrorHybridSystem, multiErrorJumpMap_eq_singleton hw, Set.mem_singleton_iff] at hG
    exact ⟨⟨hts.ge, hts ▸ hsc.monotone (Nat.le_succ _)⟩,
      by rw [hts]; exact hG.trans (hzs.symm.trans (by simp [multiErrorTraj, σ]))⟩
theorem isComplete_of_isMaximalSolution_multiAgentError (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → MultiAgentErrorSpace N}
    (hmax : IsMaximalSolution (multiAgentErrorHybridSystem N c d μ) E_dom φ)
    (hsync : IsTimerSynced N c d (multiBaseState (φ (0, 0)))) :
    E_dom = Dynamics.eventTimeDomain (multiErrorSched N c d μ (φ (0, 0))) ∧
      (∀ p ∈ E_dom, φ p = multiErrorTraj N c d μ (φ (0, 0)) p) ∧
      Dynamics.IsCompleteHybridTimeDomain E_dom := by
  have hcomp := isCompleteSolution_multiErrorTraj hc hcd μ hsync
  obtain ⟨hsub, heq⟩ := eq_multiErrorTraj_of_isSolution hc hcd μ hsync hmax.1 rfl
  have hdom := hmax.2.2.2 hcomp.1 hsub fun p hp ↦ (heq p hp).symm
  exact ⟨hdom.symm, heq, hdom ▸ hcomp.2⟩
theorem exists_isMaximalSolution_multiAgent (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ)
    {x₀ : MultiAgentSpace N} (hsync : IsTimerSynced N c d x₀) :
    ∃ E_dom ψ, IsMaximalSolution (multiAgentHybridSystem N c d μ) E_dom ψ ∧ ψ (0, 0) = x₀ ∧
      Dynamics.IsCompleteHybridTimeDomain E_dom := by
  let ξ := liftMultiToErrorState x₀; let tr := multiErrorTraj N c d μ ξ
  have hcomp := isCompleteSolution_multiErrorTraj hc hcd μ (ξ := ξ) hsync
  have h0 : mBS (tr (0, 0)) = x₀ := by simp [tr, ξ, multiErrorTraj, multiErrorSched, multiErrorSeq]
  refine ⟨Dynamics.eventTimeDomain (multiErrorSched N c d μ ξ), mBS ∘ tr,
    ⟨isSolution_multiBaseState hcomp.1, hcomp.2.zero_mem, Or.inl (show mBS (tr (0, 0)) ∈
      multiStateSet N c d from h0.symm ▸ IsTimerSynced.mem_multiStateSet hc hcd hsync),
      fun E' ψ' hsol' hsub heq ↦ ?_⟩, h0, hcomp.2⟩
  exact Set.Subset.antisymm (eq_multiErrorTraj_of_isSolution hc hcd μ (ξ := ξ) hsync
    (isSolution_liftMultiToErrorState hsol')
    (congrArg liftMultiToErrorState ((heq (0, 0) hcomp.2.zero_mem).trans h0))).1 hsub
/-! ### 3. Memory Initialization Set `M̃`, Lemma 6.1, Lemma 6.2, and Section 6 Errata -/
/-- Reference-clock past-timestamp functional `ρ_R(x̃_ε, β)`. -/
def multiRhoR (c d : ℝ) (z : MultiAgentErrorSpace N) (β : ℝ) : ℝ :=
  let x := multiBaseState z; tauRCoord x - aRCoord x * ((1 - multiQCoord x) * c + multiQCoord x * d
    - multiTimerCoord x) - aRCoord x * β
/-- Child-clock past-timestamp functional `ρ_i(x̃_ε, β)` for node `i : Fin N`. -/
def multiRhoS (c d : ℝ) (z : MultiAgentErrorSpace N) (i : Fin N) (β : ℝ) : ℝ :=
  let x := multiBaseState z; tauSCoord x i - aSCoord x i * ((1 - multiQCoord x) * c + multiQCoord x
    * d - multiTimerCoord x) - aSCoord x i * β
/-- Repaired memory initialization set piece `M̃_{k + 1}` (`k : Fin 6`). -/
def multiInitSetPiece (N : ℕ) (c d : ℝ) (k : Fin 6) : Set (MultiAgentErrorSpace N) :=
  {z ∈ multiErrorStateSet N c d | let x := multiBaseState z; let rR := multiRhoR c d z
    ∃ i, let rS := multiRhoS c d z i; agentIdxCoord x = ((i.1 + 1 : ℕ) : ℝ) ∧ match k.1 with
      | 0 => multiPCoord x = 0 ∧ multiQCoord x = 0
      | 1 => multiPCoord x = 1 ∧ multiQCoord x = 1 ∧ memRCoord x 0 - rR 0 = 0
      | 2 => multiPCoord x = 2 ∧ multiQCoord x = 0 ∧ memSCoord x 0 - rS 0 = 0 ∧
          memSCoord x 1 - rR d = 0
      | 3 => multiPCoord x = 3 ∧ multiQCoord x = 1 ∧ memSCoord x 0 - rS 0 = 0 ∧
          memSCoord x 1 - rS c = 0 ∧ memSCoord x 2 - rR (c + d) = 0
      | 4 => multiPCoord x = 4 ∧ multiQCoord x = 0 ∧ memRCoord x 0 - rR 0 = 0 ∧ memRCoord x 1 -
          rS d = 0 ∧ memRCoord x 2 - rS (c + d) = 0 ∧ memRCoord x 3 - rR (2 * d + c) = 0
      | _ => multiPCoord x = 5 ∧ multiQCoord x = 1 ∧ memRCoord x 0 - rR 0 = 0 ∧ memRCoord x 1 -
          rR c = 0 ∧ memRCoord x 2 - rS (c + d) = 0 ∧ memRCoord x 3 - rS (2 * c + d) = 0 ∧
          memRCoord x 4 - rR (2 * c + 2 * d) = 0}
/-- Combined multi-agent memory initialization set `M̃ = ⋃ k : Fin 6, M̃_{k+1}`. -/
def multiInitSet (N : ℕ) (c d : ℝ) : Set (MultiAgentErrorSpace N) :=
  ⋃ k : Fin 6, multiInitSetPiece N c d k
private lemma multiInitSetPiece_flowStep {k : Fin 6} {z : ME N} {t : ℝ}
    (hx : z ∈ multiInitSetPiece N c d k) (hs : multiErrorFlowStep z t ∈ multiErrorStateSet N c d) :
    multiErrorFlowStep z t ∈ multiInitSetPiece N c d k := by
  have hR β : multiRhoR c d (multiErrorFlowStep z t) β = multiRhoR c d z β := by
    dsimp only [multiRhoR, multiErrorFlowStep]; simp; ring
  have hS i β : multiRhoS c d (multiErrorFlowStep z t) i β = multiRhoS c d z i β := by
    dsimp only [multiRhoS, multiErrorFlowStep]; simp; ring
  obtain ⟨_, i, hℓ, hmem⟩ := hx; refine ⟨hs, i, by simpa [multiErrorFlowStep] using hℓ, ?_⟩
  fin_cases k <;> simp only [hR, hS] <;> exact hmem
private lemma eq_idx_stage {i i' : Fin N} {k : Fin 6} (k' : Fin 6) {z : ME N}
    (h1 : agentIdxCoord (mBS z) = ((i'.1 + 1 : ℕ) : ℝ)) (h2 : multiPCoord (mBS z) = k'.1)
    (hD : z ∈ multiErrorJumpSetPiece N c d i k) : i' = i ∧ k' = k :=
  ⟨Fin.ext <| Nat.succ.inj <| Nat.cast_injective (h1.symm.trans hD.2.2.2.1),
    Fin.ext <| Nat.cast_injective (h2.symm.trans hD.2.2.1)⟩
private lemma multiInitSetPiece_jumpStep (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) {i : Fin N}
    {k : Fin 6} {z : ME N} (hxM : z ∈ multiInitSet N c d)
    (hxD : z ∈ multiErrorJumpSetPiece N c d i k) :
    multiErrorJumpMapPiece N c d μ i k z ∈ multiInitSet N c d := by
  classical have hd : 0 ≤ d := hc.trans hcd
  have hH : 0 ≤ multiHorizon N c d := mul_nonneg (Nat.cast_nonneg N) (by linarith)
  obtain ⟨k', _, i', hℓ', hM⟩ := Set.mem_iUnion.mp hxM; obtain ⟨_, htim, hℓs, _, _⟩ := hxD.1
  obtain ⟨rfl, rfl⟩ := eq_idx_stage k' hℓ' (by fin_cases k' <;> simpa using hM.1) hxD
  obtain ⟨hτ0, hpv, _⟩ := hxD.2; by_cases hk5 : k'.1 < 5
  · refine Set.mem_iUnion.mpr ⟨⟨k'.1 + 1, by omega⟩, ?_, i', ?_, ?_⟩
    · rcases k' with ⟨kv, hkv⟩; change kv < 5 at hk5; interval_cases kv <;> exact
        ⟨⟨by first | exact hd | exact hc, by first | exact le_rfl | exact hcd⟩, htim, hℓs, by
          norm_num [multiErrorJumpMapPiece, mErrJumpMapH, mJumpMapH, hpv, mem_protocolStages_iff],
          by simp [mErrJumpMapH, mJumpMapH]⟩
    · rcases k' with ⟨kv, hkv⟩; change kv < 5 at hk5; interval_cases kv <;> exact hℓ'
    · rcases k' with ⟨kv, hkv⟩; change kv < 5 at hk5; interval_cases kv <;> [
        grind [mErrJumpMapH, mJumpMapH, multiRhoR];
        (refine ⟨?_, ?_, ?_, ?_⟩ <;> grind [mErrJumpMapH, mJumpMapH, multiRhoR, multiRhoS]);
        (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind [mErrJumpMapH, mJumpMapH, multiRhoR, multiRhoS]);
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind [mErrJumpMapH, mJumpMapH, multiRhoR, multiRhoS]);
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          grind [mErrJumpMapH, mJumpMapH, multiRhoR, multiRhoS])]
  · obtain rfl : k' = 5 := Fin.ext (by omega)
    refine Set.mem_iUnion.mpr ⟨0, ⟨⟨⟨hc, hcd⟩, fun m ↦ ?_, ⟨nextAgent i', rfl⟩,
      by simp [mErrJumpMapH, mJumpMapH], by simp [mErrJumpMapH, mJumpMapH]⟩,
      nextAgent i', rfl, rfl, rfl⟩⟩
    change aTC (multiJumpMapPiece N c d μ i' 5 (mBS z)) m ∈ _
    rw [agentTimerCoord_multiJumpMapPiece_five]; by_cases hm : m = i' <;> simp [hm, hH, htim m]
private lemma fwdInv_multi {S : Set (ME N)} (hfl : ∀ z ∈ S, ∀ t > 0,
    multiErrorFlowStep z t ∈ multiErrorStateSet N c d → multiErrorFlowStep z t ∈ S) (hjp : ∀ i k z,
    z ∈ S → z ∈ multiErrorJumpSetPiece N c d i k → multiErrorJumpMapPiece N c d μ i k z ∈ S) :
    (multiAgentErrorHybridSystem N c d μ).IsForwardInvariant S :=
  Dynamics.HybridInclusion.isForwardInvariant_of_step (fun _ _ hsol _ a b hab ha hb hSa ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact hSa
    have hp := slice_eq_multiErrorFlowStep hsol ha hb; have hC := hp.2 hlt b ⟨hab, le_rfl⟩
    rw [hp.1 b ⟨hab, le_rfl⟩] at hC ⊢; exact hfl _ hSa _ (sub_pos.mpr hlt) hC)
    (fun _ hxS _ _ ⟨⟨i, k⟩, hp, hy⟩ ↦ hy ▸ hjp i k _ hxS hp)
theorem isForwardInvariant_multiInitSet (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) :
    (multiAgentErrorHybridSystem N c d μ).IsForwardInvariant (multiInitSet N c d) :=
  fwdInv_multi (fun _ hx _ _ hC ↦ let ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      Set.mem_iUnion.mpr ⟨k, multiInitSetPiece_flowStep hk hC⟩)
    (fun _ _ _ hx hp ↦ multiInitSetPiece_jumpStep hc hcd μ hx hp)
theorem isForwardInvariant_isTimerSynced (hc : 0 ≤ c) (hcd : c ≤ d) (μ : ℝ) :
    (multiAgentErrorHybridSystem N c d μ).IsForwardInvariant
      {z | IsTimerSynced N c d (multiBaseState z)} :=
  fwdInv_multi (fun z ⟨ℓ, p, hSa⟩ t ht hC ↦ ⟨ℓ, p, isTimerSyncedWith_flowStep hSa ht.le
      (by have : 0 ≤ mTC (mBS z) - t := hC.1.1; linarith)⟩)
    (fun i k z ⟨ℓ, p, hxS⟩ hp ↦ by
      obtain ⟨rfl, rfl⟩ := eq_idx_stage p hxS.1 hxS.2.1 hp
      change IsTimerSynced N c d (mBS (multiErrorJumpMapPiece N c d μ ℓ p z))
      rw [multiBaseState_mErrJumpMapH]; exact ⟨_, _, isTimerSynced_jumpPiece hc hcd μ hxS.1 hxS.2.1
        fun m ↦ by simpa [hp.2.1] using hxS.2.2.2.2 m⟩)
theorem isForwardInvariant_isMultiErrorConsistent (N : ℕ) (c d μ : ℝ) :
    (multiAgentErrorHybridSystem N c d μ).IsForwardInvariant {z | IsMultiErrorConsistent z} :=
  fwdInv_multi (fun z hCa t _ _ i ↦ by
      obtain ⟨h0, h1⟩ := hCa i; refine ⟨?_, h1⟩
      change mEV z i 0 + mEV z i 1 * t = (tauRCoord (mBS z) + aRCoord (mBS z) * t) -
        (tauSCoord (mBS z) i + aSCoord (mBS z) i * t); rw [h0, h1]; ring)
    (fun i k z hC _ m ↦ by
      classical obtain ⟨h0, h1⟩ := hC m; fin_cases k <;> first | exact ⟨h0, h1⟩ |
        (by_cases hm : m = i <;> [
          (subst hm; simp only [multiErrorJumpMapPiece, mErrJumpMapH, Function.update_self,
            multiBaseState_mkMultiErrorState, multiErrVec_mkMultiErrorState]; exact ⟨rfl, rfl⟩);
          simp [mErrJumpMapH, mJumpMapH, Function.update_of_ne hm, h0, h1]]))
theorem multiErrVec_jump6_eq_jumpGainMat {i : Fin N} {z : MultiAgentErrorSpace N}
    (hxM : z ∈ multiInitSet N c d) (hxD : z ∈ multiErrorJumpSetPiece N c d i 5)
    (hC : IsMultiErrorConsistent z) :
    offsetFeedback (memRCoord (multiBaseState z)) =
        -multiErrVec z i 0 + gamma1 c d * multiErrVec z i 1 ∧
      rateFeedback μ (memRCoord (multiBaseState z)) (tauSCoord (multiBaseState z) i) =
        μ * gamma2 c d * multiErrVec z i 1 ∧
      multiErrVec (multiErrorJumpMapPiece N c d μ i 5 z) i =
        WithLp.toLp 2 (jumpGainMat (gamma1 c d) (gamma2 c d) μ *ᵥ (multiErrVec z i).ofLp) ∧
      ∀ m ≠ i, multiErrVec (multiErrorJumpMapPiece N c d μ i 5 z) m = multiErrVec z m := by
  classical obtain ⟨k', _, i', hℓ', hM⟩ := Set.mem_iUnion.mp hxM
  obtain ⟨rfl, rfl⟩ := eq_idx_stage k' hℓ' (by fin_cases k' <;> simpa using hM.1) hxD
  obtain ⟨_, hq1, hm0, hm1, hm2, hm3, hm4⟩ := hM; obtain ⟨hε0, hε1⟩ := hC i'; let b := mBS z
  simp only [multiRhoR, multiRhoS, hq1, hxD.2.1] at hm0 hm1 hm2 hm3 hm4
  have hoff : offsetFeedback (memRCoord b) = -mEV z i' 0 + gamma1 c d * mEV z i' 1 := by
    rw [offsetFeedback_def, gamma1_def, hε0, hε1]; linarith
  have hrate : rateFeedback μ (memRCoord b) (tauSCoord b i') = μ * gamma2 c d * mEV z i' 1 := by
    rw [rateFeedback_def, gamma2_def, hε1, show memRCoord b 0 - memRCoord b 4 - (tauSCoord b i' -
      memRCoord b 3) = (2 * (c + d)) * (aRCoord b - aSCoord b i') by linarith]; ring
  refine ⟨hoff, hrate, ?_, fun m hm ↦ by simp [mErrJumpMapH, Function.update_of_ne hm]⟩
  simp only [multiErrorJumpMapPiece, mErrJumpMapH, mJumpMapH, liftMultiToErrorState,
    multiErrVec_mkMultiErrorState, Function.update_self, tauRCoord_mkMultiAgentState,
    tauSCoord_mkMultiAgentState, aRCoord_mkMultiAgentState, aSCoord_mkMultiAgentState]
  refine congrArg (WithLp.toLp 2) (funext fun r ↦ ?_); fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, jumpGainMat_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, mat2_zero_zero, mat2_zero_one]
    rw [hoff]; linarith [show tauRCoord b - tauSCoord b i' = (mEV z i').ofLp 0 from hε0.symm]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, jumpGainMat_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2_one_zero, mat2_one_one]
    rw [hrate, show aRCoord b = aSCoord b i' + (mEV z i').ofLp 1 by linarith [hε1]]; ring
theorem eventually_mem_multiInitSet_of_isMaximalSolution (hc : 0 < c) (hcd : c ≤ d) (μ : ℝ)
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → MultiAgentErrorSpace N}
    (hmax : IsMaximalSolution (multiAgentErrorHybridSystem N c d μ) E_dom φ)
    (hsync : IsTimerSynced N c d (multiBaseState (φ (0, 0)))) :
    ∃ Tstar ≥ (0 : ℝ), (∃ tstar jstar, (tstar, jstar) ∈ E_dom ∧ jstar ≤ 6 ∧
      Tstar = tstar + (jstar : ℝ) ∧ φ (tstar, jstar) ∈ multiInitSet N c d) ∧ ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
        (t, j) ∈ E_dom → Tstar ≤ t + (j : ℝ) → φ (t, j) ∈ multiInitSet N c d := by
  obtain ⟨hdom, heq, _⟩ := isComplete_of_isMaximalSolution_multiAgentError hc.le hcd μ hmax hsync
  set ξ := φ (0, 0); set σ := multiErrorSched N c d μ ξ
  have hsc := isEventSched hc.le hcd μ hsync; obtain ⟨ℓ₀, p₀, hs₀⟩ := hsync
  set js := 6 - p₀.1; have hpj : activeStage p₀ js = 0 := Fin.ext <| by
    have := p₀.2; simp [activeStage, js, show p₀.1 + (6 - p₀.1) = 6 by omega]
  have hsj := (multiErrorSeq_synced_step hc.le hcd μ hs₀ js).1
  have hmj : (σ js, js) ∈ E_dom := hdom ▸ ⟨le_rfl, hsc.monotone (Nat.le_succ js)⟩
  have hM0 : multiErrorSeq N c d μ ξ js ∈ multiInitSet N c d :=
    Set.mem_iUnion.mpr ⟨0, IsTimerSynced.mem_multiStateSet hc.le hcd ⟨_, _, hsj⟩, _, hsj.1,
      by simpa [hpj] using hsj.2.1, by simpa [hpj] using hsj.2.2.1⟩
  have hMg : ∀ m ≥ js, multiErrorSeq N c d μ ξ m ∈ multiInitSet N c d :=
    Nat.le_induction hM0 fun m _ ih ↦ by
      obtain ⟨_, hw, hzs⟩ := multiErrorSeq_synced_step hc.le hcd μ hs₀ m; rw [hzs]
      exact multiInitSetPiece_jumpStep hc.le hcd μ (let ⟨k, hk⟩ := Set.mem_iUnion.mp ih
        Set.mem_iUnion.mpr ⟨k, multiInitSetPiece_flowStep hk hw.1⟩) hw
  refine ⟨σ js + js, add_nonneg (hsc.nonneg js) (Nat.cast_nonneg js), ⟨σ js, js, hmj, by omega, rfl,
    by rw [heq _ hmj]; simpa [multiErrorTraj, σ] using hM0⟩, fun t j htj hge ↦ ?_⟩
  have hd : (t, j) ∈ Dynamics.eventTimeDomain σ := hdom ▸ htj
  have hjg : js ≤ j := not_lt.mp fun hlt ↦ by
    have := hd.2.trans (hsc.monotone hlt); have : (j : ℝ) < js := Nat.cast_lt.mpr hlt; linarith
  obtain ⟨k, hkm⟩ := Set.mem_iUnion.mp (hMg j hjg); rw [heq _ htj]
  exact Set.mem_iUnion.mpr ⟨k, multiInitSetPiece_flowStep hkm
    (IsTimerSynced.mem_multiStateSet hc.le hcd (isTimerSynced_traj hc.le hcd μ hs₀ hd))⟩
theorem multiAgent_paperHorizon_not_complete {ξ : MultiAgentErrorSpace 2}
    (hξ : ξ ∈ multiErrorStateSetWithHorizon 2 1 (paperMultiHorizon 1 1))
    (hℓ : agentIdxCoord (multiBaseState ξ) = 1) (hp : multiPCoord (multiBaseState ξ) = 0)
    (hτ : multiTimerCoord (multiBaseState ξ) = 1) {E : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → MultiAgentErrorSpace 2}
    (hsol : (multiErrorHybridSystemWithHorizon 2 1 1 (1 / 4) (paperMultiHorizon 1 1)).IsSolution E
      φ) (hinit : φ (0, 0) = ξ) : ¬ Dynamics.IsCompleteHybridTimeDomain E := by
  intro hcomp; have hinv : ∀ ⦃q : ℝ × ℕ⦄, q ∈ E → q.1 ≤ 6 ∧ q.2 ≤ 6 ∧
      aTC (mBS (φ q)) 1 = aTC (mBS ξ) 1 - q.1 ∧ mTC (mBS (φ q)) = (q.2 : ℝ) + 1 - q.1 ∧
      (q.2 < 6 → agentIdxCoord (mBS (φ q)) = 1 ∧ multiPCoord (mBS (φ q)) = q.2) := by
    refine hsol.isHybridTimeDomain.prop_of_mem
      (fun _ ↦ by dsimp only; rw [hinit]; exact ⟨by norm_num, by omega, by ring, by simp [hτ],
        fun _ ↦ ⟨hℓ, by simpa using hp⟩⟩) (fun j a b hab ha hb ⟨ha6, hj6, hat1, haτ, hlt⟩ ↦ ?_)
      (fun t j htj htj1 ⟨ht6, _, hat1, htτ, hlt⟩ ↦ ?_)
    · have hp := slice_eq_multiErrorFlowStep hsol ha hb; have hφb := hp.1 b ⟨hab, le_rfl⟩
      refine ⟨?_, hj6, by rw [hφb]; change aTC (mBS (φ (a, j))) 1 - (b - a) = _; linarith,
        by rw [hφb]; change mTC (mBS (φ (a, j))) - (b - a) = _; linarith,
        fun hjlt ↦ by rw [hφb]; exact hlt hjlt⟩
      rcases eq_or_lt_of_le hab with rfl | hlt_ab; · exact ha6
      have hnn := ((hp.2 hlt_ab b ⟨hab, le_rfl⟩).2.1 1).1; rw [hφb] at hnn
      change 0 ≤ aTC (mBS (φ (a, j))) 1 - (b - a) at hnn
      have := (hξ.2.1 1).2; rw [paperMultiHorizon] at this; linarith
    · obtain ⟨⟨i', k'⟩, hpc⟩ := Set.mem_iUnion.mp (hsol.mem_jumpSet htj htj1)
      have hte : t = (j : ℝ) + 1 := by dsimp only at htτ; linarith [hpc.2.1]
      obtain ⟨hℓt, hpt⟩ := hlt (by exact_mod_cast (show (j : ℝ) < 6 by dsimp only at ht6; linarith))
      obtain rfl : i' = 0 := by
        fin_cases i' <;> [rfl; (have := hpc.2.2.2.1.symm.trans hℓt; norm_num at this)]
      have hke : k'.1 = j := Nat.cast_injective (hpc.2.2.1.symm.trans hpt)
      have hG := hsol.mem_jumpMap htj htj1
      rw [multiErrorJumpMap_eq_singleton hpc, Set.mem_singleton_iff] at hG; rw [hG]
      fin_cases k' <;> refine ⟨ht6, by omega, by simp [mErrJumpMapH, mJumpMapH, hat1],
        by dsimp only; simp only [Nat.cast_add, Nat.cast_one, mErrJumpMapH, mJumpMapH,
          multiBaseState_mkMultiErrorState, multiTimerCoord_mkMultiAgentState]; linarith,
        fun hj1 ↦ ?_⟩
      all_goals try exact ⟨hℓt, by dsimp only at hke ⊢; simp [mErrJumpMapH, mJumpMapH]; linarith⟩
      dsimp only at hke hj1; omega
  rcases hcomp.2 with hT | hJ; · obtain ⟨p, hp, _⟩ := hT 7 (by norm_num); linarith [(hinv hp).1]
  · obtain ⟨t, ht⟩ := hJ 7; have := (hinv ht).2.1; omega
theorem multiAgent_unsyncedTimer_deadlock :
    let ξ : MultiAgentErrorSpace 1 :=
      mkMultiErrorState 0 (mkMultiAgentState 0 0 0 0 0 (fun _ ↦ 1) (fun _ ↦ 1) 0 1 5 1)
    ξ ∈ multiErrorStateSet 1 1 1 ∧
      IsMaximalSolution (multiAgentErrorHybridSystem 1 1 1 (1 / 4)) {((0 : ℝ), 0)} (fun _ ↦ ξ) ∧
      ¬ Dynamics.IsCompleteHybridTimeDomain {((0 : ℝ), 0)} ∧ ξ ∉ multiInitSet 1 1 1 := by
  intro ξ; have hξ : ξ ∈ multiErrorStateSet 1 1 1 := ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨zero_le_one,
    by norm_num [ξ, multiHorizon]⟩, ⟨0, by simp [ξ]⟩, by simp [ξ], by simp [ξ]⟩
  have hE0 : ({((0 : ℝ), 0)} : Set (ℝ × ℕ)) = Dynamics.compactHybridTimeDomain (fun _ ↦ 0) 0 0 := by
    ext ⟨t, j⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq,
      Dynamics.mem_compactHybridTimeDomain_iff]; exact ⟨by rintro ⟨rfl, rfl⟩; simp,
      by rintro (⟨h, _⟩ | ⟨rfl, h1, h2⟩) <;> [omega; exact ⟨le_antisymm h2 h1, rfl⟩]⟩
  have hsc : Dynamics.IsEventSchedule (fun _ : ℕ ↦ (0 : ℝ)) := ⟨rfl, monotone_const⟩
  have hs0 : (multiAgentErrorHybridSystem 1 1 1 (1 / 4)).IsSolution {((0 : ℝ), 0)} (fun _ ↦ ξ) :=
    ⟨⟨hE0 ▸ hsc.isHybridTimeDomain_compactHybridTimeDomain le_rfl, fun _ ↦ continuousOn_const⟩,
      fun _ ⟨_, ha, _, hb, hab⟩ _ _ ↦ (hab ((Prod.mk.inj (Set.mem_singleton_iff.mp ha)).1.trans
        (Prod.mk.inj (Set.mem_singleton_iff.mp hb)).1.symm)).elim,
      fun _ _ _ htj1 ↦ by have := (Prod.mk.inj (Set.mem_singleton_iff.mp htj1)).2; omega⟩
  refine ⟨hξ, ⟨hs0, rfl, Or.inl hξ, fun E' ψ hs' hsub heq ↦ Set.Subset.antisymm ?_ hsub⟩,
    hE0 ▸ Dynamics.not_isCompleteHybridTimeDomain_compactHybridTimeDomain hsc le_rfl, fun hM ↦ by
      obtain ⟨k, _, _, _, hk⟩ := Set.mem_iUnion.mp hM; fin_cases k <;> simp [ξ, multiRhoR] at hk⟩
  refine hs'.isHybridTimeDomain.prop_of_mem (fun _ ↦ rfl) (fun j a b hab ha hb h0 ↦ ?_)
    (fun t j htj htj1 h0 ↦ ?_)
  · obtain ⟨rfl, rfl⟩ : (a, j) = (0, 0) := h0; rcases eq_or_lt_of_le hab with rfl | hlt; · rfl
    have hp := slice_eq_multiErrorFlowStep hs' ha hb; have hnn := (hp.2 hlt b ⟨hab, le_rfl⟩).1.1
    rw [hp.1 b ⟨hab, le_rfl⟩, heq (0, 0) rfl] at hnn; change 0 ≤ 0 - (b - 0) at hnn; linarith
  · obtain ⟨rfl, rfl⟩ : (t, j) = (0, 0) := h0; have hD := hs'.mem_jumpSet htj htj1
    rw [heq (0, 0) rfl] at hD; obtain ⟨⟨i', k'⟩, hp⟩ := Set.mem_iUnion.mp hD
    have hk5 : k' = 5 := Fin.ext <| Nat.cast_injective (by simpa [ξ] using hp.2.2.1.symm)
    have h01 : (1 : ℝ) = 0 := by simpa [ξ, Fin.eq_zero i'] using hp.2.2.2.2 hk5
    norm_num at h01
theorem multiAgent_initSet4_paper_counterexample :
    let ξ : MultiAgentErrorSpace 1 := mkMultiErrorState (fun _ ↦ WithLp.toLp 2 ![0, -1])
      (mkMultiAgentState 0 0 0 (fun _ ↦ 1) 0 (fun _ ↦ 5) 0 (fun j ↦ if j.1 = 0 then -1 else 0)
        1 2 0)
    let xPlus : MultiAgentErrorSpace 1 := multiErrorJumpMapPiece 1 1 2 (1 / 4) 0 2 ξ
    ξ ∈ multiInitSetPiece 1 1 2 2 ∧ ξ ∈ multiErrorJumpSetPiece 1 1 2 0 2 ∧
      memSCoord (multiBaseState xPlus) 1 = multiRhoS 1 2 xPlus 0 1 ∧
      memSCoord (multiBaseState xPlus) 1 ≠ multiRhoS 1 2 xPlus 0 2 := by
  intro ξ xPlus; have hs : ξ ∈ multiErrorStateSet 1 1 2 := ⟨⟨by simp [ξ], by simp [ξ]⟩, fun _ ↦
    ⟨by simp [ξ], by norm_num [ξ, multiHorizon]⟩, ⟨0, by simp [ξ]⟩, by simp [ξ], by simp [ξ]⟩
  exact ⟨⟨hs, 0, by simp [ξ], rfl, rfl, by simp [ξ, multiRhoS], by simp [ξ, multiRhoR]⟩,
    ⟨hs, rfl, by simp [ξ], by simp [ξ], fun h ↦ by cases h⟩,
    by simp [xPlus, ξ, mErrJumpMapH, mJumpMapH, multiRhoS],
    by simp [xPlus, ξ, mErrJumpMapH, mJumpMapH, multiRhoS]⟩
end Papers.arxiv_2210_10185
