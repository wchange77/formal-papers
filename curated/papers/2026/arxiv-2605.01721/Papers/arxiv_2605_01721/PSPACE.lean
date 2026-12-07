module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Max von Hippel, Cristina
   Nita-Rotaru, "Automated Channel Fault Analysis with Tofu", arXiv:2605.01721,
   https://arxiv.org/abs/2605.01721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01721.CompModelCheckPSPACE
public import CslibFrontier.Computability.Complexity.Reduction
import Papers.arxiv_2605_01721.LTLModelCheckHardness
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# PSPACE Membership of R-∃ASP (`thm:easp-pspace`)

This module proves genuine Turing-machine `Cslib.Complexity.PSPACE` membership for the full attack
synthesis problem **R-∃ASP** (`def:threat`, `main.tex:432-453`; `thm:easp-pspace`,
`main.tex:477-494`), deciding whether an explicit instance `(P, (Qᵢ)ᵢ₌₀ᵐ, φ)` is a valid threat
model (`P ∥ Q₀ ∥ ⋯ ∥ Qₘ ⊨ φ` and non-triviality `HasInfiniteRun`) that admits a Daisy attack
(`P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ) ⊭ φ`). Each of the three semantic obligations is discharged in
`PSPACE` via polynomial-time reductions to `CompMCValid`, `CompMCViolation`, and
`LTLModelCheckViolation` (`composeDaisies`), and combined via `inter_mem_PSPACE`.

## Main definitions

* `Papers.arxiv_2605_01721.RExistsASPInstance`, `Papers.arxiv_2605_01721.encRExistsASP`:
  explicit finite-state R-∃ASP instance `(P, (Qᵢ)ᵢ₌₀ᵐ, φ)` and its bit-string encoding.
* `Papers.arxiv_2605_01721.RExistsASPInstance.WellFormed`,
  `Papers.arxiv_2605_01721.RExistsASPInstance.IsThreatModel`:
  structural well-formedness and full `def:threat` validity predicate.
* `Papers.arxiv_2605_01721.RExistsASPCleanValid`, `Papers.arxiv_2605_01721.RExistsASPNontrivial`,
  `Papers.arxiv_2605_01721.RExistsASPDaisy`, `Papers.arxiv_2605_01721.RExistsASP`:
  individual `def:threat` obligations and the full R-∃ASP decision problem.
* `Papers.arxiv_2605_01721.composeDaisies`: linear-size polynomial-time realization of
  `P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ)` on the exact state space of `P`.

## Main results

* `Papers.arxiv_2605_01721.models_composeDaisies_iff_daisySystem`: exact trace equivalence
  between `composeDaisies` and `RExistsASPInstance.daisySystem`.
* `Papers.arxiv_2605_01721.mem_rExistsASP_iff_hasAttack`: unconditional exact correspondence
  between `RExistsASP` membership and `ThreatModel.HasAttack` (`def:threat`).
* `Papers.arxiv_2605_01721.rExistsASPDaisy_polyTimeReducible_ltlModelCheck`: polynomial-time
  reduction from `RExistsASPDaisy` to `LTLModelCheckViolation`.
* `Papers.arxiv_2605_01721.rExistsASP_mem_PSPACE`: `RExistsASP ∈ PSPACE encRExistsASP`
  (`thm:easp-pspace`, `main.tex:477-494`).
* `Papers.arxiv_2605_01721.rExistsASP_polyTimeReducible_ltlModelCheck`: polynomial-time
  reduction from `RExistsASP` to `LTLModelCheckViolation`.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Explicit finite-state instance of the attack synthesis problem R-∃ASP
`(P, (Q₀, …, Qₘ), φ)` (`def:threat`, `thm:easp-pspace`, `main.tex:432-494`). -/
@[ext]
structure RExistsASPInstance where
  /-- Protocol process `P`. -/
  proto : FinProcess
  /-- Non-empty list of environment/channel processes `Q₀, …, Qₘ`. -/
  envs : List FinProcess
  /-- LTL correctness specification `φ`. -/
  formula : LTLFormula ℕ
  deriving DecidableEq, Repr

/-- Standard bit-string encoding of an `RExistsASPInstance`. -/
enc_structure encRExistsASP : RExistsASPInstance where
  proto : encFinProcess,
  envs : (encList encFinProcess),
  formula : encLTL

/-- Structural well-formedness of an `RExistsASPInstance` (`def:threat`, `def:composition`):
`P` and each `Qᵢ` are well-formed, `envs` is non-empty, each `Qᵢ` has `AP = ∅`, and outputs are
pairwise disjoint across `P` and `Q₀, …, Qₘ`. -/
@[expose] def RExistsASPInstance.WellFormed (inst : RExistsASPInstance) : Prop :=
  inst.proto.WellFormed ∧
    inst.envs ≠ [] ∧
    (∀ Q ∈ inst.envs, Q.WellFormed ∧ ∀ L ∈ Q.labels, L = []) ∧
    (∀ Q ∈ inst.envs, ∀ a ∈ inst.proto.outputs, a ∉ Q.outputs) ∧
    (∀ (i j : ℕ) (hi : i < inst.envs.length) (hj : j < inst.envs.length), i ≠ j →
      ∀ a ∈ inst.envs[i].outputs, a ∉ inst.envs[j].outputs)

/-- Computable Boolean checker for `RExistsASPInstance.WellFormed`. -/
@[expose] def RExistsASPInstance.checkWellFormed (inst : RExistsASPInstance) : Bool :=
  inst.proto.checkWellFormed &&
    !inst.envs.isEmpty &&
    (inst.envs.all fun Q =>
      Q.checkWellFormed && Q.labels.all fun L => L.isEmpty) &&
    (inst.envs.all fun Q =>
      inst.proto.outputs.all fun a => !Q.outputs.contains a) &&
    (inst.envs.zipIdx.all fun (Qi, i) =>
      inst.envs.zipIdx.all fun (Qj, j) =>
        decide (i = j) || Qi.outputs.all fun a => !Qj.outputs.contains a)

/-- Exact correctness of `RExistsASPInstance.checkWellFormed`. -/
theorem RExistsASPInstance.checkWellFormed_eq_true_iff (inst : RExistsASPInstance) :
    inst.checkWellFormed = true ↔ inst.WellFormed := by
  simp only [checkWellFormed, WellFormed, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, FinProcess.checkWellFormed_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨hP, hne⟩, hQ⟩, hPO⟩, hQQ⟩
    refine ⟨hP, fun hemp => hne (List.isEmpty_iff.mpr hemp), ?_, ?_, ?_⟩
    · intro Q hQm
      obtain ⟨hQw, hQap⟩ := hQ Q hQm
      exact ⟨hQw, fun L hL => List.isEmpty_iff.mp (hQap L hL)⟩
    · intro Q hQm a ha hmem
      exact hPO Q hQm a ha (List.contains_iff_mem.mpr hmem)
    · intro i j hi hj hij a ha hmem
      have hi_mem : (inst.envs[i], i) ∈ inst.envs.zipIdx := by
        simp [List.mem_zipIdx_iff_getElem?, hi]
      have hj_mem : (inst.envs[j], j) ∈ inst.envs.zipIdx := by
        simp [List.mem_zipIdx_iff_getElem?, hj]
      rcases hQQ _ hi_mem _ hj_mem with hEq | hDisj
      · exact hij hEq
      · exact hDisj a ha (List.contains_iff_mem.mpr hmem)
  · rintro ⟨hP, hne, hQ, hPO, hQQ⟩
    refine ⟨⟨⟨⟨hP, fun hemp => hne (List.isEmpty_iff.mp hemp)⟩, ?_⟩, ?_⟩, ?_⟩
    · intro Q hQm
      obtain ⟨hQw, hQap⟩ := hQ Q hQm
      exact ⟨hQw, fun L hL => List.isEmpty_iff.mpr (hQap L hL)⟩
    · intro Q hQm a ha hmem
      exact hPO Q hQm a ha (List.contains_iff_mem.mp hmem)
    · intro ⟨Qi, i⟩ hi ⟨Qj, j⟩ hj
      have hi_get : inst.envs[i]? = some Qi := by
        simpa [List.mem_zipIdx_iff_getElem?] using hi
      have hj_get : inst.envs[j]? = some Qj := by
        simpa [List.mem_zipIdx_iff_getElem?] using hj
      obtain ⟨hi_lt, hQi⟩ := List.getElem?_eq_some_iff.mp hi_get
      obtain ⟨hj_lt, hQj⟩ := List.getElem?_eq_some_iff.mp hj_get
      subst hQi; subst hQj
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr fun a ha hmem =>
          hQQ i j hi_lt hj_lt hij a ha (List.contains_iff_mem.mp hmem)

/-- Well-formedness of the protocol component of an `RExistsASPInstance`. -/
theorem RExistsASPInstance.WellFormed.proto_wf {inst : RExistsASPInstance} (h : inst.WellFormed) :
    inst.proto.WellFormed :=
  h.1

/-- Non-emptiness of the environment list of a well-formed `RExistsASPInstance`. -/
theorem RExistsASPInstance.WellFormed.envs_ne_nil {inst : RExistsASPInstance}
    (h : inst.WellFormed) : inst.envs ≠ [] :=
  h.2.1

/-- Every environment index `i : Fin (inst.envs.length - 1 + 1)` is in bounds for `inst.envs`. -/
theorem RExistsASPInstance.env_idx_lt {inst : RExistsASPInstance} (h : inst.WellFormed)
    (i : Fin (inst.envs.length - 1 + 1)) : i.val < inst.envs.length := by
  have hpos : 0 < inst.envs.length := List.length_pos_of_ne_nil h.envs_ne_nil
  omega

/-- Environment well-formedness extracted from `RExistsASPInstance.WellFormed`. -/
theorem RExistsASPInstance.WellFormed.env_wf {inst : RExistsASPInstance}
    (h : inst.WellFormed) (i : Fin (inst.envs.length - 1 + 1)) :
    (inst.envs[i.val]'(env_idx_lt h i)).WellFormed :=
  (h.2.2.1 _ (List.getElem_mem (env_idx_lt h i))).1

/-- Empty atomic proposition set for each environment process in `RExistsASPInstance`. -/
lemma RExistsASPInstance.env_ap_empty {inst : RExistsASPInstance} (h : inst.WellFormed)
    (i : Fin (inst.envs.length - 1 + 1)) :
    ((inst.envs[i.val]'(env_idx_lt h i)).toProcess (h.env_wf i)).ap = ∅ := by
  ext p
  rw [FinProcess.toProcess_ap]
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro L hL hp
  have hnil := (h.2.2.1 _ (List.getElem_mem (env_idx_lt h i))).2 L hL
  subst hnil
  exact List.not_mem_nil hp

/-- Output disjointness between protocol and each environment process in `RExistsASPInstance`. -/
lemma RExistsASPInstance.disjoint_proto_env {inst : RExistsASPInstance}
    (h : inst.WellFormed) (i : Fin (inst.envs.length - 1 + 1)) :
    Disjoint (inst.proto.toProcess h.proto_wf).outputs
      ((inst.envs[i.val]'(env_idx_lt h i)).toProcess (h.env_wf i)).outputs := by
  rw [Set.disjoint_left]
  intro a ha hmem
  rw [FinProcess.toProcess_outputs] at ha hmem
  exact h.2.2.2.1 _ (List.getElem_mem (env_idx_lt h i)) a ha hmem

/-- Pairwise output disjointness across environment processes in `RExistsASPInstance`. -/
lemma RExistsASPInstance.pairwise_disjoint_env {inst : RExistsASPInstance}
    (h : inst.WellFormed) :
    Pairwise fun i j : Fin (inst.envs.length - 1 + 1) =>
      Disjoint
        ((inst.envs[i.val]'(env_idx_lt h i)).toProcess (h.env_wf i)).outputs
        ((inst.envs[j.val]'(env_idx_lt h j)).toProcess (h.env_wf j)).outputs := by
  intro i j hij
  rw [Set.disjoint_left]
  intro a ha hmem
  rw [FinProcess.toProcess_outputs] at ha hmem
  exact h.2.2.2.2 i.val j.val (env_idx_lt h i) (env_idx_lt h j) (Fin.val_ne_of_ne hij) a ha hmem

/-- Pairwise atomic proposition disjointness across environment processes in
`RExistsASPInstance`. -/
lemma RExistsASPInstance.pairwise_disjoint_env_ap {inst : RExistsASPInstance}
    (h : inst.WellFormed) :
    Pairwise fun i j : Fin (inst.envs.length - 1 + 1) =>
      Disjoint
        ((inst.envs[i.val]'(env_idx_lt h i)).toProcess (h.env_wf i)).ap
        ((inst.envs[j.val]'(env_idx_lt h j)).toProcess (h.env_wf j)).ap := by
  intro i _ _
  rw [RExistsASPInstance.env_ap_empty h i]
  exact disjoint_bot_left

/-- Protocol-environment atomic proposition disjointness in `RExistsASPInstance`. -/
lemma RExistsASPInstance.disjoint_proto_env_ap {inst : RExistsASPInstance}
    (h : inst.WellFormed) (i : Fin (inst.envs.length - 1 + 1)) :
    Disjoint (inst.proto.toProcess h.proto_wf).ap
      ((inst.envs[i.val]'(env_idx_lt h i)).toProcess (h.env_wf i)).ap := by
  rw [RExistsASPInstance.env_ap_empty h i]
  exact disjoint_bot_right

/-- The clean composite system `P ∥ Q₀ ∥ ⋯ ∥ Qₘ` of a well-formed `RExistsASPInstance`. -/
def RExistsASPInstance.cleanSystem (inst : RExistsASPInstance) (h : inst.WellFormed) :
    Process ℕ ℕ (ComposeState (Fin inst.proto.labels.length)
      (fun i : Fin (inst.envs.length - 1 + 1) =>
        Fin (inst.envs[i.val]'(env_idx_lt h i)).labels.length)) :=
  composeFin (inst.proto.toProcess h.proto_wf)
    (fun i => (inst.envs[i.val]'(env_idx_lt h i)).toProcess (h.env_wf i))
    (disjoint_proto_env h)
    (pairwise_disjoint_env h)
    (disjoint_proto_env_ap h)
    (pairwise_disjoint_env_ap h)

/-- Unfolding equation for `RExistsASPInstance.cleanSystem`. -/
theorem RExistsASPInstance.cleanSystem_eq (inst : RExistsASPInstance) (h : inst.WellFormed) :
    inst.cleanSystem h =
      composeFin (inst.proto.toProcess h.proto_wf)
        (fun i => (inst.envs[i.val]'(env_idx_lt h i)).toProcess (h.env_wf i))
        (RExistsASPInstance.disjoint_proto_env h)
        (RExistsASPInstance.pairwise_disjoint_env h)
        (RExistsASPInstance.disjoint_proto_env_ap h)
        (RExistsASPInstance.pairwise_disjoint_env_ap h) := by rfl

/-- The semantic Daisy-instrumented system `P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ)` of a well-formed
`RExistsASPInstance`, matching `ThreatModel.daisySystem` definitionally. -/
def RExistsASPInstance.daisySystem (inst : RExistsASPInstance) (h : inst.WellFormed) :
    Process ℕ ℕ (ComposeState (Fin inst.proto.labels.length)
      (fun _ : Fin (inst.envs.length - 1 + 1) => PUnit.{1})) :=
  composeFin (inst.proto.toProcess h.proto_wf)
    (fun i : Fin (inst.envs.length - 1 + 1) =>
      let Qi := (inst.envs[i.val]'(env_idx_lt h i)).toProcess (h.env_wf i)
      { Tr := fun _ α _ => α = none ∨ ∃ a ∈ Qi.inputs ∪ Qi.outputs, α = some a
        ap := (∅ : Set ℕ)
        ap_finite := Set.finite_empty
        inputs := Qi.inputs
        inputs_finite := Qi.inputs_finite
        outputs := Qi.outputs
        outputs_finite := Qi.outputs_finite
        disjoint_io := Qi.disjoint_io
        init := PUnit.unit
        tr_valid := fun _ a _ htr => by
          rcases htr with hnone | ⟨a', ha', heq⟩
          · cases hnone
          · cases heq; exact ha'
        label := fun _ => (∅ : Set ℕ)
        label_subset := fun _ => subset_rfl })
    (disjoint_proto_env h)
    (pairwise_disjoint_env h)
    (fun _ => disjoint_bot_right)
    (fun _ _ _ => disjoint_bot_left)

/-- A `RExistsASPInstance` is a valid threat model (`def:threat`, `main.tex:432-443`) iff it is
structurally well-formed, its clean composite system satisfies `inst.formula`, and its clean
composite system admits an infinite run (non-triviality). -/
@[expose] def RExistsASPInstance.IsThreatModel (inst : RExistsASPInstance) : Prop :=
  ∃ h : inst.WellFormed,
    (inst.cleanSystem h).Models inst.formula ∧ (inst.cleanSystem h).HasInfiniteRun

/-- Clean-system correctness obligation of `def:threat`: `P ∥ Q₀ ∥ ⋯ ∥ Qₘ ⊨ φ`. -/
@[expose] def RExistsASPCleanValid : Set RExistsASPInstance :=
  { inst | ∃ h : inst.WellFormed, (inst.cleanSystem h).Models inst.formula }

/-- Non-triviality obligation of `def:threat`: `P ∥ Q₀ ∥ ⋯ ∥ Qₘ` admits an infinite run. -/
@[expose] def RExistsASPNontrivial : Set RExistsASPInstance :=
  { inst | ∃ h : inst.WellFormed, (inst.cleanSystem h).HasInfiniteRun }

/-- Daisy attack obligation of R-∃ASP: `P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ) ⊭ φ`. -/
@[expose] def RExistsASPDaisy : Set RExistsASPInstance :=
  { inst | ∃ h : inst.WellFormed, ¬ (inst.daisySystem h).Models inst.formula }

/-- The explicit **R-∃ASP** decision problem (`def:threat`, `thm:easp-pspace`):
does `(P, (Q₀, …, Qₘ), φ)` satisfy `clean_models` (`P ∥ Q₀ ∥ ⋯ ∥ Qₘ ⊨ φ`), non-triviality
(`HasInfiniteRun`), and Daisy attackability (`P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ) ⊭ φ`)? -/
@[expose] def RExistsASP : Set RExistsASPInstance :=
  { inst | ∃ h : inst.WellFormed,
      (inst.cleanSystem h).Models inst.formula ∧
      (inst.cleanSystem h).HasInfiniteRun ∧
      ¬ (inst.daisySystem h).Models inst.formula }

/-- Build a `ThreatModel` from a well-formed `RExistsASPInstance` satisfying the clean-system
correctness and non-triviality obligations of `def:threat`. -/
def RExistsASPInstance.toThreatModel (inst : RExistsASPInstance) (h : inst.WellFormed)
    (hclean : (inst.cleanSystem h).Models inst.formula)
    (hnontriv : (inst.cleanSystem h).HasInfiniteRun) :
    ThreatModel ℕ ℕ (Fin inst.proto.labels.length) (inst.envs.length - 1)
      (fun i => Fin (inst.envs[i.val]'(env_idx_lt h i)).labels.length) where
  proto := inst.proto.toProcess h.proto_wf
  env i := (inst.envs[i.val]'(env_idx_lt h i)).toProcess (h.env_wf i)
  env_ap_empty := env_ap_empty h
  disjoint_proto_env := disjoint_proto_env h
  pairwise_disjoint_env := pairwise_disjoint_env h
  spec := inst.formula
  clean_models := hclean
  nontrivial := hnontriv

/-- Unconditional exact bridge between explicit `RExistsASP` membership and `ThreatModel.HasAttack`
(`def:threat`, `main.tex:432-453`). -/
theorem mem_rExistsASP_iff_hasAttack (inst : RExistsASPInstance) :
    inst ∈ RExistsASP ↔
      ∃ (h : inst.WellFormed) (hclean : (inst.cleanSystem h).Models inst.formula)
        (hnontriv : (inst.cleanSystem h).HasInfiniteRun),
        (inst.toThreatModel h hclean hnontriv).HasAttack := by
  simp only [RExistsASP, Set.mem_ofPred_eq, ThreatModel.hasAttack_iff, ThreatModel.daisySystem_eq]
  exact ⟨fun ⟨h, hc, hn, hnot⟩ => ⟨h, hc, hn, hnot⟩,
    fun ⟨h, hc, hn, hnot⟩ => ⟨h, hc, hn, hnot⟩⟩

/-- Promise-form bridge on a fixed `ThreatModel` witness. -/
theorem mem_rExistsASP_iff_hasAttack_of_promise (inst : RExistsASPInstance) (h : inst.WellFormed)
    (hclean : (inst.cleanSystem h).Models inst.formula)
    (hnontriv : (inst.cleanSystem h).HasInfiniteRun) :
    inst ∈ RExistsASP ↔ (inst.toThreatModel h hclean hnontriv).HasAttack := by
  rw [mem_rExistsASP_iff_hasAttack]
  exact ⟨fun ⟨_, _, _, hnot⟩ => by
    rw [ThreatModel.hasAttack_iff, ThreatModel.daisySystem_eq] at hnot ⊢
    exact hnot,
    fun hnot => ⟨h, hclean, hnontriv, hnot⟩⟩

/-- Whether a visible action `a` of `P` survives iterated composition
`P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ)`: at each step `k`, `a` is not blocked as a shared input with
`Q_k` iff either `a` is already an output of `P ∥ Q₀ ∥ ⋯ ∥ Q_{k-1}` or `a ∉ Q_k.inputs`. -/
@[expose] def actionSurvivesDaisies (pOut : List ℕ) (envs : List FinProcess) (a : ℕ) : Bool :=
  envs.zipIdx.all fun (Q, k) =>
    pOut.contains a ||
      ((envs.take k).any fun Q' => Q'.outputs.contains a) ||
      !Q.inputs.contains a

/-- Polynomial-time single-process realization of `P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ)` on the exact
same state space `Fin P.labels.length`. -/
@[expose] def composeDaisies (P : FinProcess) (envs : List FinProcess) : FinProcess where
  init := P.init
  inputs := P.inputs
  outputs := P.outputs
  labels := P.labels
  transitions :=
    (P.transitions.filter fun t =>
      t.2.1.elim true fun a => actionSurvivesDaisies P.outputs envs a) ++
    if envs.isEmpty then [] else (List.range P.labels.length).map fun s => (s, none, s)

@[simp]
theorem composeDaisies_labels (P : FinProcess) (envs : List FinProcess) :
    (composeDaisies P envs).labels = P.labels :=
  rfl

/-- `composeDaisies` preserves `FinProcess.WellFormed`. -/
theorem composeDaisies_wellFormed {P : FinProcess} (hP : P.WellFormed)
    (envs : List FinProcess) : (composeDaisies P envs).WellFormed := by
  refine ⟨hP.1, hP.2.1, fun t ht => ?_⟩
  simp only [composeDaisies, List.mem_append, List.mem_filter] at ht
  rcases ht with ⟨htP, _⟩ | hself
  · exact hP.2.2 t htP
  · split_ifs at hself with hemp
    · cases hself
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hself
      rw [List.mem_range] at hs
      exact ⟨hs, hs, fun _ h => by cases h⟩

/-! ### Exact Unlabelled-Transition Equivalence Between `composeDaisies` and `composeFin` -/

private def liftDaisyState {S : Type} :
    ∀ {n : ℕ}, S → ComposeState S (fun _ : Fin n => PUnit.{1})
  | 0, s => s
  | _ + 1, s => (liftDaisyState s, PUnit.unit)

private def projDaisyState {S : Type} :
    ∀ {n : ℕ}, ComposeState S (fun _ : Fin n => PUnit.{1}) → S
  | 0, s => s
  | _ + 1, p => projDaisyState p.1

private theorem proj_liftDaisyState {S : Type} :
    ∀ {n : ℕ} (s : S), projDaisyState (liftDaisyState (n := n) s) = s
  | 0, _ => rfl
  | n + 1, s => proj_liftDaisyState (n := n) s

private theorem lift_projDaisyState {S : Type} :
    ∀ {n : ℕ} (u : ComposeState S (fun _ : Fin n => PUnit.{1})),
      liftDaisyState (projDaisyState u) = u
  | 0, _ => rfl
  | _ + 1, (u, PUnit.unit) => congrArg (·, PUnit.unit) (lift_projDaisyState u)

private theorem composeFin_daisies_spec {S : Type} (P : Process ℕ ℕ S) :
    ∀ {n : ℕ} (D : Fin n → Process ℕ ℕ PUnit.{1}),
      (∀ i u α v, (D i).Tr u α v ↔
        α = none ∨ ∃ a ∈ (D i).inputs ∪ (D i).outputs, α = some a) →
      (∀ i, (D i).ap = ∅) →
      (∀ i u, (D i).label u = ∅) →
      ∀ (hPO : ∀ i, Disjoint P.outputs (D i).outputs)
      (hQQO : Pairwise fun i j => Disjoint (D i).outputs (D j).outputs)
      (hPAP : ∀ i, Disjoint P.ap (D i).ap)
      (hQQAP : Pairwise fun i j => Disjoint (D i).ap (D j).ap),
      let sys := composeFin P D hPO hQQO hPAP hQQAP
      sys.init = liftDaisyState P.init ∧
      (∀ s, sys.label (liftDaisyState s) = P.label s) ∧
      (∀ a, a ∈ sys.outputs ↔ a ∈ P.outputs ∨ ∃ i : Fin n, a ∈ (D i).outputs) ∧
      (∀ s s' α, s ≠ s' →
        (sys.Tr (liftDaisyState s) α (liftDaisyState s') ↔
          P.Tr s α s' ∧
            ∀ a, α = some a → ∀ i : Fin n,
              (a ∈ P.outputs ∨ ∃ j : Fin n, j.val < i.val ∧ a ∈ (D j).outputs) ∨
                a ∉ (D i).inputs)) ∧
      (n ≥ 1 → ∀ s, sys.Tr (liftDaisyState s) none (liftDaisyState s)) := by
  intro n
  induction n with
  | zero =>
    intro D _ _ _ hPO hQQO hPAP hQQAP
    rw [composeFin_zero]
    refine ⟨rfl, fun _ => rfl, fun a => by simp,
      fun s s' α _ => by simp [liftDaisyState], fun h => by omega⟩
  | succ n ih =>
    intro D hD_tr hD_ap hD_lbl hPO hQQO hPAP hQQAP
    have hprev := ih (fun i : Fin n => D i.castSucc)
      (fun i => hD_tr i.castSucc) (fun i => hD_ap i.castSucc) (fun i => hD_lbl i.castSucc)
      (fun i => hPO i.castSucc)
      (fun i j hij => hQQO ((Fin.castSucc_injective n).ne hij))
      (fun i => hPAP i.castSucc)
      (fun i j hij => hQQAP ((Fin.castSucc_injective n).ne hij))
    rcases hprev with ⟨hinit_p, hlbl_p, hout_p, htr_p, hself_p⟩
    set prev := composeFin P (fun i : Fin n => D i.castSucc)
      (fun i => hPO i.castSucc)
      (fun i j hij => hQQO ((Fin.castSucc_injective n).ne hij))
      (fun i => hPAP i.castSucc)
      (fun i j hij => hQQAP ((Fin.castSucc_injective n).ne hij))
    have hO_last : Disjoint prev.outputs (D (Fin.last n)).outputs := by
      rw [Set.disjoint_left]
      intro a ha hlast
      rcases (hout_p a).mp ha with hP | ⟨i, hi⟩
      · exact Set.disjoint_left.mp (hPO (Fin.last n)) hP hlast
      · exact Set.disjoint_left.mp (hQQO (Fin.castSucc_ne_last i)) hi hlast
    have hAP_last : Disjoint prev.ap (D (Fin.last n)).ap := by
      rw [hD_ap (Fin.last n)]
      exact disjoint_bot_right
    have hsys_eq : composeFin P D hPO hQQO hPAP hQQAP =
        prev.compose (D (Fin.last n)) hO_last hAP_last :=
      composeFin_succ P D hPO hQQO hPAP hQQAP hO_last hAP_last
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsys_eq, Process.compose_init, liftDaisyState, hinit_p]
    · intro s
      rw [hsys_eq, liftDaisyState, Process.compose_label, hlbl_p s, hD_lbl, Set.union_empty]
    · intro a
      rw [hsys_eq, Process.compose_outputs, Set.mem_union, hout_p a]
      constructor
      · rintro ((hP | ⟨i, hi⟩) | hlast)
        · exact Or.inl hP
        · exact Or.inr ⟨i.castSucc, hi⟩
        · exact Or.inr ⟨Fin.last n, hlast⟩
      · rintro (hP | ⟨i, hi⟩)
        · exact Or.inl (Or.inl hP)
        · refine Fin.lastCases ?_ (fun j hj => Or.inl (Or.inr ⟨j, hj⟩)) i hi
          intro hlast
          exact Or.inr hlast
    · intro s s' α hne
      rw [hsys_eq]
      change (prev.compose (D (Fin.last n)) hO_last hAP_last).Tr
          (liftDaisyState s, PUnit.unit) α (liftDaisyState s', PUnit.unit) ↔ _
      rw [Process.compose_tr_iff, Process.composeTr_iff]
      have hne_lift : liftDaisyState (n := n) s ≠ liftDaisyState (n := n) s' := fun h =>
        hne (by simpa [proj_liftDaisyState] using congrArg projDaisyState h)
      have hright_false : ¬ ((D (Fin.last n)).Tr () α () ∧
          liftDaisyState (n := n) s' = liftDaisyState (n := n) s ∧
          ∀ a, α = some a → a ∉ prev.inputs ∪ prev.outputs) := fun h =>
        hne_lift h.2.1.symm
      simp only [hright_false, false_or]
      constructor
      · intro hcomp
        have hprev_tr : prev.Tr (liftDaisyState s) α (liftDaisyState s') := by
          rcases hcomp with ⟨hp, _, _⟩ | ⟨_, _, _, hp, _⟩
          · exact hp
          · rwa [‹α = some _›]
        obtain ⟨hPtr, hsurv⟩ := (htr_p s s' α hne).mp hprev_tr
        refine ⟨hPtr, fun a hα i => ?_⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · by_cases hOut : a ∈ prev.outputs
          · rcases (hout_p a).mp hOut with hP | ⟨j, hj⟩
            · exact Or.inl (Or.inl hP)
            · exact Or.inl (Or.inr ⟨j.castSucc, by simp [j.isLt], hj⟩)
          · right
            intro hIn
            subst hα
            rcases hcomp with ⟨_, _, hnotD⟩ | ⟨a', ha', hsync, _, _⟩
            · exact hnotD a rfl (Or.inl hIn)
            · cases ha'
              rcases hsync with ⟨hpo, _⟩ | ⟨hdo, _⟩
              · exact hOut hpo
              · exact Set.disjoint_left.mp (D (Fin.last n)).disjoint_io hIn hdo
        · rcases hsurv a hα j with (hP | ⟨k, hkj, hk⟩) | hnot
          · exact Or.inl (Or.inl hP)
          · exact Or.inl (Or.inr ⟨k.castSucc, hkj, hk⟩)
          · exact Or.inr hnot
      · rintro ⟨hPtr, hsurv⟩
        have hprev_tr : prev.Tr (liftDaisyState s) α (liftDaisyState s') := by
          rw [htr_p s s' α hne]
          refine ⟨hPtr, fun a hα j => ?_⟩
          rcases hsurv a hα j.castSucc with (hP | ⟨k, hkj, hk⟩) | hnot
          · exact Or.inl (Or.inl hP)
          · have hk_lt : k.val < n := lt_trans hkj j.isLt
            exact Or.inl (Or.inr ⟨⟨k.val, hk_lt⟩, hkj, hk⟩)
          · exact Or.inr hnot
        cases hα : α with
        | none =>
          rw [hα] at hprev_tr
          exact Or.inl ⟨hprev_tr, trivial, fun _ h => by cases h⟩
        | some a =>
          rw [hα] at hprev_tr
          by_cases hmemD : a ∈ (D (Fin.last n)).inputs ∪ (D (Fin.last n)).outputs
          · refine Or.inr ⟨a, rfl, ?_, hprev_tr, (hD_tr (Fin.last n) () (some a) ()).mpr
              (Or.inr ⟨a, hmemD, rfl⟩)⟩
            rcases prev.tr_valid _ a _ hprev_tr with hpin | hpout
            · rcases hmemD with hdin | hdout
              · rcases hsurv a hα (Fin.last n) with (hP | ⟨j, hj, hjout⟩) | hnot
                · exact (Set.disjoint_left.mp prev.disjoint_io hpin
                    ((hout_p a).mpr (Or.inl hP))).elim
                · have hj_lt : j.val < n := hj
                  exact (Set.disjoint_left.mp prev.disjoint_io hpin
                    ((hout_p a).mpr (Or.inr ⟨⟨j.val, hj_lt⟩, hjout⟩))).elim
                · exact (hnot hdin).elim
              · exact Or.inr ⟨hdout, hpin⟩
            · rcases hmemD with hdin | hdout
              · exact Or.inl ⟨hpout, hdin⟩
              · exact (Set.disjoint_left.mp hO_last hpout hdout).elim
          · exact Or.inl ⟨hprev_tr, trivial, fun a' ha' => by cases ha'; exact hmemD⟩
    · intro _ s
      rw [hsys_eq]
      change (prev.compose (D (Fin.last n)) hO_last hAP_last).Tr
        (liftDaisyState s, PUnit.unit) none (liftDaisyState s, PUnit.unit)
      rw [Process.compose_tr_iff, Process.composeTr_iff]
      refine Or.inr (Or.inl ⟨(hD_tr (Fin.last n) () none ()).mpr (Or.inl rfl), rfl,
        fun _ h => by cases h⟩)

/-- Exact equivalence between `composeDaisies` and `RExistsASPInstance.daisySystem`. -/
theorem models_composeDaisies_iff_daisySystem (inst : RExistsASPInstance) (h : inst.WellFormed) :
    ((composeDaisies inst.proto inst.envs).toProcess
        (composeDaisies_wellFormed h.proto_wf inst.envs)).Models inst.formula ↔
      (inst.daisySystem h).Models inst.formula := by
  have hspec := composeFin_daisies_spec (inst.proto.toProcess h.proto_wf)
    (fun i : Fin (inst.envs.length - 1 + 1) =>
      let Qi := (inst.envs[i.val]'(RExistsASPInstance.env_idx_lt h i)).toProcess (h.env_wf i)
      { Tr := fun _ α _ => α = none ∨ ∃ a ∈ Qi.inputs ∪ Qi.outputs, α = some a
        ap := (∅ : Set ℕ)
        ap_finite := Set.finite_empty
        inputs := Qi.inputs
        inputs_finite := Qi.inputs_finite
        outputs := Qi.outputs
        outputs_finite := Qi.outputs_finite
        disjoint_io := Qi.disjoint_io
        init := PUnit.unit
        tr_valid := fun _ a _ htr => by
          rcases htr with hnone | ⟨a', ha', heq⟩
          · cases hnone
          · cases heq; exact ha'
        label := fun _ => (∅ : Set ℕ)
        label_subset := fun _ => subset_rfl })
    (fun _ _ _ _ => Iff.rfl)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (RExistsASPInstance.disjoint_proto_env h)
    (RExistsASPInstance.pairwise_disjoint_env h)
    (fun _ => disjoint_bot_right)
    (fun _ _ _ => disjoint_bot_left)
  rcases hspec with ⟨hinit, hlbl, _, htr_ne, hself⟩
  have hinit_d :
      (inst.daisySystem h).init = liftDaisyState (inst.proto.toProcess h.proto_wf).init :=
    hinit
  have hlbl_d : ∀ s : Fin inst.proto.labels.length,
      (inst.daisySystem h).label (liftDaisyState s) = (inst.proto.toProcess h.proto_wf).label s :=
    hlbl
  have hlen_eq : inst.envs.length - 1 + 1 = inst.envs.length :=
    Nat.sub_add_cancel (List.length_pos_of_ne_nil h.envs_ne_nil)
  have hsurv_iff : ∀ a : ℕ,
      actionSurvivesDaisies inst.proto.outputs inst.envs a = true ↔
        ∀ i : Fin (inst.envs.length - 1 + 1),
          (a ∈ inst.proto.outputs ∨
            ∃ j : Fin (inst.envs.length - 1 + 1),
              j.val < i.val ∧ a ∈ (inst.envs[j.val]'(RExistsASPInstance.env_idx_lt h j)).outputs) ∨
            a ∉ (inst.envs[i.val]'(RExistsASPInstance.env_idx_lt h i)).inputs := by
    intro a
    simp only [actionSurvivesDaisies, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, List.contains_iff_mem, List.any_eq_true]
    constructor
    · intro hall i
      have hi_lt : i.val < inst.envs.length := RExistsASPInstance.env_idx_lt h i
      have hmem : (inst.envs[i.val], i.val) ∈ inst.envs.zipIdx := by
        simp [List.mem_zipIdx_iff_getElem?, hi_lt]
      rcases hall _ hmem with (hP | ⟨Q', hQ'mem, hQ'a⟩) | hnot
      · exact Or.inl (Or.inl hP)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ'mem
        have hj_lt_i : j < i.val := by
          simp only [List.length_take] at hj
          exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
        have hj_lt' : j < inst.envs.length - 1 + 1 := lt_trans hj_lt_i i.isLt
        rw [List.getElem_take] at hQ'a
        exact Or.inl (Or.inr ⟨⟨j, hj_lt'⟩, hj_lt_i, hQ'a⟩)
      · exact Or.inr fun hin => hnot (List.contains_iff_mem.mpr hin)
    · intro hall ⟨Q, k⟩ hk
      have hk_get : inst.envs[k]? = some Q := by
        simpa [List.mem_zipIdx_iff_getElem?] using hk
      obtain ⟨hk_lt, hQ⟩ := List.getElem?_eq_some_iff.mp hk_get
      subst hQ
      have hk_lt' : k < inst.envs.length - 1 + 1 := by omega
      rcases hall ⟨k, hk_lt'⟩ with (hP | ⟨j, hjk, hja⟩) | hnot
      · exact Or.inl (Or.inl hP)
      · refine Or.inl (Or.inr ⟨inst.envs[j.val]'(RExistsASPInstance.env_idx_lt h j), ?_, hja⟩)
        have hlt_take : j.val < (inst.envs.take k).length := by
          simp only [List.length_take]
          exact lt_min hjk (RExistsASPInstance.env_idx_lt h j)
        have hget : (inst.envs.take k)[j.val]'hlt_take =
            inst.envs[j.val]'(RExistsASPInstance.env_idx_lt h j) := by
          rw [List.getElem_take]
        rw [← hget]
        exact List.getElem_mem hlt_take
      · exact Or.inr fun hmem => hnot (List.contains_iff_mem.mp hmem)
  have hunlab : ∀ s s' : Fin inst.proto.labels.length,
      (∃ α, ((composeDaisies inst.proto inst.envs).toProcess
          (composeDaisies_wellFormed h.proto_wf inst.envs)).Tr s α s') ↔
        (∃ α, (inst.daisySystem h).Tr (liftDaisyState s) α (liftDaisyState s')) := by
    intro s s'
    have htr_cd : ∀ α, ((composeDaisies inst.proto inst.envs).toProcess
        (composeDaisies_wellFormed h.proto_wf inst.envs)).Tr s α s' ↔
        (s.val, α, s'.val) ∈ (composeDaisies inst.proto inst.envs).transitions := fun α =>
      FinProcess.toProcess_tr_iff (composeDaisies inst.proto inst.envs)
        (composeDaisies_wellFormed h.proto_wf inst.envs) s s' α
    by_cases hEq : s = s'
    · subst hEq
      constructor
      · intro _; exact ⟨none, hself (by omega) s⟩
      · intro _
        refine ⟨none, (htr_cd none).mpr ?_⟩
        simp only [composeDaisies, List.mem_append]
        right
        have hne : inst.envs.isEmpty = false := by
          cases he : inst.envs with
          | nil => exact absurd he h.envs_ne_nil
          | cons _ _ => rfl
        simp only [hne, Bool.false_eq_true, ite_false, List.mem_map, List.mem_range]
        exact ⟨s.val, s.isLt, rfl⟩
    · constructor
      · rintro ⟨α, htr⟩
        rw [htr_cd α] at htr
        simp only [composeDaisies, List.mem_append, List.mem_filter] at htr
        rcases htr with ⟨htrP, hfilt⟩ | hself'
        · refine ⟨α, (htr_ne s s' α hEq).mpr
            ⟨(FinProcess.toProcess_tr_iff inst.proto h.proto_wf s s' α).mpr htrP, fun a hα => ?_⟩⟩
          rw [hα] at hfilt
          simpa only [FinProcess.toProcess_outputs, FinProcess.toProcess_inputs,
            Set.mem_ofPred_eq] using (hsurv_iff a).mp hfilt
        · split_ifs at hself' with hemp
          · cases hself'
          · obtain ⟨r, _, hreq⟩ := List.mem_map.mp hself'
            have hs1 : r = s.val := (Prod.mk.inj hreq).1
            have hs2 : r = s'.val := (Prod.mk.inj (Prod.mk.inj hreq).2).2
            exact (hEq (Fin.ext (hs1.symm.trans hs2))).elim
      · rintro ⟨α, htr⟩
        obtain ⟨htrP, hsurv⟩ := (htr_ne s s' α hEq).mp htr
        refine ⟨α, (htr_cd α).mpr ?_⟩
        simp only [composeDaisies, List.mem_append, List.mem_filter]
        left
        refine ⟨(FinProcess.toProcess_tr_iff inst.proto h.proto_wf s s' α).mp htrP, ?_⟩
        cases hα : α with
        | none => rfl
        | some a =>
          exact (hsurv_iff a).mpr (by
            simpa only [FinProcess.toProcess_outputs, FinProcess.toProcess_inputs,
              Set.mem_ofPred_eq] using hsurv a hα)
  rw [Process.models_iff, Process.models_iff]
  constructor
  · intro hcd ss αs hrun
    let ss' : ωSequence (Fin (composeDaisies inst.proto inst.envs).labels.length) :=
      ⟨fun k => projDaisyState (ss k)⟩
    have htr_ex : ∀ k, ∃ α, ((composeDaisies inst.proto inst.envs).toProcess
        (composeDaisies_wellFormed h.proto_wf inst.envs)).Tr (ss' k) α (ss' (k + 1)) := fun k => by
      refine (hunlab (ss' k) (ss' (k + 1))).mpr ?_
      change ∃ α, (inst.daisySystem h).Tr (liftDaisyState (projDaisyState (ss k))) α
        (liftDaisyState (projDaisyState (ss (k + 1))))
      rw [lift_projDaisyState, lift_projDaisyState]
      exact ⟨αs k, hrun.tr k⟩
    let αs' : ωSequence (Option ℕ) := ⟨fun k => (htr_ex k).choose⟩
    have hrun' : ((composeDaisies inst.proto inst.envs).toProcess
        (composeDaisies_wellFormed h.proto_wf inst.envs)).Run ss' αs' := by
      refine Process.Run.mk ?_ fun k => (htr_ex k).choose_spec
      change projDaisyState (ss 0) = _
      rw [hrun.init_eq, hinit_d, proj_liftDaisyState]
      apply Fin.ext
      rw [FinProcess.toProcess_init, FinProcess.toProcess_init]
      rfl
    have hmod := hcd ss' αs' hrun'
    have htrace : (inst.daisySystem h).labelTrace ss =
        ((composeDaisies inst.proto inst.envs).toProcess
          (composeDaisies_wellFormed h.proto_wf inst.envs)).labelTrace ss' := by
      ext k p
      rw [Process.labelTrace_apply, Process.labelTrace_apply]
      have hlift_k : ss k = liftDaisyState (projDaisyState (ss k)) :=
        (lift_projDaisyState (ss k)).symm
      rw [hlift_k, hlbl_d (projDaisyState (ss k)),
        FinProcess.toProcess_label inst.proto h.proto_wf (projDaisyState (ss k)),
        FinProcess.toProcess_label (composeDaisies inst.proto inst.envs)
          (composeDaisies_wellFormed h.proto_wf inst.envs) (ss' k)]
      rfl
    rwa [htrace]
  · intro hdaisy ss αs hrun
    let ss' : ωSequence (ComposeState (Fin inst.proto.labels.length)
        (fun _ : Fin (inst.envs.length - 1 + 1) => PUnit.{1})) :=
      ⟨fun k => liftDaisyState (ss k)⟩
    have htr_ex : ∀ k, ∃ α, (inst.daisySystem h).Tr (ss' k) α (ss' (k + 1)) := fun k =>
      (hunlab (ss k) (ss (k + 1))).mp ⟨αs k, hrun.tr k⟩
    let αs' : ωSequence (Option ℕ) := ⟨fun k => (htr_ex k).choose⟩
    have hrun' : (inst.daisySystem h).Run ss' αs' := by
      refine Process.Run.mk ?_ fun k => (htr_ex k).choose_spec
      change liftDaisyState (ss 0) = (inst.daisySystem h).init
      rw [hrun.init_eq, hinit_d]
      congr 1
      apply Fin.ext
      rw [FinProcess.toProcess_init, FinProcess.toProcess_init]
      rfl
    have hmod := hdaisy ss' αs' hrun'
    have htrace : ((composeDaisies inst.proto inst.envs).toProcess
          (composeDaisies_wellFormed h.proto_wf inst.envs)).labelTrace ss =
        (inst.daisySystem h).labelTrace ss' := by
      ext k p
      rw [Process.labelTrace_apply, Process.labelTrace_apply]
      change p ∈ ((composeDaisies inst.proto inst.envs).toProcess
          (composeDaisies_wellFormed h.proto_wf inst.envs)).label (ss k) ↔
        p ∈ (inst.daisySystem h).label (liftDaisyState (ss k))
      rw [hlbl_d (ss k),
        FinProcess.toProcess_label (composeDaisies inst.proto inst.envs)
          (composeDaisies_wellFormed h.proto_wf inst.envs) (ss k),
        FinProcess.toProcess_label inst.proto h.proto_wf (ss k)]
      rfl
    rwa [htrace]

/-! ### Polynomial-Time Reduction and `PSPACE` Membership (`thm:easp-pspace`) -/

private def trivialNoMC : MCInstance :=
  ({ init := 0, inputs := [], outputs := [], labels := [[]], transitions := [] }, .top)

private theorem trivialNoMC_notMem : trivialNoMC ∉ LTLModelCheckViolation := by
  rintro ⟨hWF, hnot⟩
  apply hnot
  rw [Process.models_iff]
  intro ss αs _
  rw [LTLFormula.modelsWord_iff]
  exact LTLFormula.sat_top _ 0

/-- Polynomial-time reduction map from `RExistsASP` to `LTLModelCheckViolation`. -/
def reduceRExistsASP (inst : RExistsASPInstance) : MCInstance :=
  if inst.checkWellFormed then (composeDaisies inst.proto inst.envs, inst.formula)
  else trivialNoMC

private theorem checkRExistsASPWF_polyTime :
    ComputableInPolyTime RExistsASPInstance.checkWellFormed encRExistsASP encBool := by
  have hproto := encRExistsASP_proto_polyTime ComputableInPolyTime.id'
  have henvs := encRExistsASP_envs_polyTime ComputableInPolyTime.id'
  have h1 : ComputableInPolyTime (fun inst : RExistsASPInstance => inst.proto.checkWellFormed)
      encRExistsASP encBool :=
    computableInPolyTime_checkWellFormed.comp hproto
  have h2 : ComputableInPolyTime (fun inst : RExistsASPInstance => !inst.envs.isEmpty)
      encRExistsASP encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encFinProcess).comp henvs)
  have h3 : ComputableInPolyTime
      (fun inst : RExistsASPInstance =>
        inst.envs.all fun Q => Q.checkWellFormed && Q.labels.all fun L => L.isEmpty)
      encRExistsASP encBool := by
    refine ComputableInPolyTime.allWith (encA := encFinProcess) (encP := encRExistsASP)
      (test := fun p : RExistsASPInstance × FinProcess =>
        p.2.checkWellFormed && p.2.labels.all fun L => L.isEmpty)
      ?_ ComputableInPolyTime.id' henvs
    have hp2 := ComputableInPolyTime.snd encRExistsASP encFinProcess
    have hqwf := computableInPolyTime_checkWellFormed.comp hp2
    have hqap : ComputableInPolyTime
        (fun p : RExistsASPInstance × FinProcess => p.2.labels.all fun L => L.isEmpty)
        (encPair encRExistsASP encFinProcess) encBool :=
      ComputableInPolyTime.allWith (encA := encList encNat)
        (encP := encPair encRExistsASP encFinProcess)
        (test := fun q : (RExistsASPInstance × FinProcess) × List ℕ => q.2.isEmpty)
        ((ComputableInPolyTime.listIsEmpty' encNat).comp
          (ComputableInPolyTime.snd (encPair encRExistsASP encFinProcess) (encList encNat)))
        ComputableInPolyTime.id' (encFinProcess_labels_polyTime hp2)
    exact hqwf.bool_and' hqap
  have h4 : ComputableInPolyTime
      (fun inst : RExistsASPInstance =>
        inst.envs.all fun Q => inst.proto.outputs.all fun a => !Q.outputs.contains a)
      encRExistsASP encBool := by
    refine ComputableInPolyTime.allWith (encA := encFinProcess) (encP := encRExistsASP)
      (test := fun p : RExistsASPInstance × FinProcess =>
        p.1.proto.outputs.all fun a => !p.2.outputs.contains a)
      ?_ ComputableInPolyTime.id' henvs
    have hp1 := ComputableInPolyTime.fst encRExistsASP encFinProcess
    refine ComputableInPolyTime.allWith (encA := encNat)
      (encP := encPair encRExistsASP encFinProcess)
      (test := fun q : (RExistsASPInstance × FinProcess) × ℕ => !q.1.2.outputs.contains q.2)
      ?_ ComputableInPolyTime.id' (encFinProcess_outputs_polyTime (hproto.comp hp1))
    have hq1 := ComputableInPolyTime.fst (encPair encRExistsASP encFinProcess) encNat
    have hq2 := ComputableInPolyTime.snd (encPair encRExistsASP encFinProcess) encNat
    have hQ := (ComputableInPolyTime.snd encRExistsASP encFinProcess).comp hq1
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains (encFinProcess_outputs_polyTime hQ) hq2)
  have h5 : ComputableInPolyTime
      (fun inst : RExistsASPInstance =>
        inst.envs.zipIdx.all fun (Qi, i) =>
          inst.envs.zipIdx.all fun (Qj, j) =>
            decide (i = j) || Qi.outputs.all fun a => !Qj.outputs.contains a)
      encRExistsASP encBool := by
    let encE : (FinProcess × ℕ) ↪ List Bool := encPair encFinProcess encUnary
    have hzip : ComputableInPolyTime (fun inst : RExistsASPInstance => inst.envs.zipIdx)
        encRExistsASP (encList encE) :=
      (ComputableInPolyTime.zipIdx encFinProcess).comp henvs
    refine ComputableInPolyTime.allWith (encA := encE) (encP := encRExistsASP)
      (test := fun p : RExistsASPInstance × (FinProcess × ℕ) =>
        p.1.envs.zipIdx.all fun (Qj, j) =>
          decide (p.2.2 = j) || p.2.1.outputs.all fun a => !Qj.outputs.contains a)
      ?_ ComputableInPolyTime.id' hzip
    have hzip2 : ComputableInPolyTime
        (fun p : RExistsASPInstance × (FinProcess × ℕ) => p.1.envs.zipIdx)
        (encPair encRExistsASP encE) (encList encE) :=
      hzip.comp (ComputableInPolyTime.fst encRExistsASP encE)
    refine ComputableInPolyTime.allWith (encA := encE) (encP := encPair encRExistsASP encE)
      (test := fun q : (RExistsASPInstance × (FinProcess × ℕ)) × (FinProcess × ℕ) =>
        decide (q.1.2.2 = q.2.2) || q.1.2.1.outputs.all fun a => !q.2.1.outputs.contains a)
      ?_ ComputableInPolyTime.id' hzip2
    let encQ := encPair (encPair encRExistsASP encE) encE
    have hq1 := ComputableInPolyTime.fst (encPair encRExistsASP encE) encE
    have hq2 := ComputableInPolyTime.snd (encPair encRExistsASP encE) encE
    have hQi_pair := (ComputableInPolyTime.snd encRExistsASP encE).comp hq1
    have hQi := (ComputableInPolyTime.fst encFinProcess encUnary).comp hQi_pair
    have hi := (ComputableInPolyTime.snd encFinProcess encUnary).comp hQi_pair
    have hj := (ComputableInPolyTime.snd encFinProcess encUnary).comp hq2
    have heq := ComputableInPolyTime.decide_eq' hi hj
    have hdisj : ComputableInPolyTime
        (fun q : (RExistsASPInstance × (FinProcess × ℕ)) × (FinProcess × ℕ) =>
          q.1.2.1.outputs.all fun a => !q.2.1.outputs.contains a)
        encQ encBool := by
      refine ComputableInPolyTime.allWith (encA := encNat) (encP := encQ)
        (test := fun r : ((RExistsASPInstance × (FinProcess × ℕ)) × (FinProcess × ℕ)) × ℕ =>
          !r.1.2.1.outputs.contains r.2)
        ?_ ComputableInPolyTime.id' (encFinProcess_outputs_polyTime hQi)
      have hr1 := ComputableInPolyTime.fst encQ encNat
      have hr2 := ComputableInPolyTime.snd encQ encNat
      have hQj := (ComputableInPolyTime.fst encFinProcess encUnary).comp (hq2.comp hr1)
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.contains (encFinProcess_outputs_polyTime hQj) hr2)
    exact heq.bool_or' hdisj
  unfold RExistsASPInstance.checkWellFormed
  exact (((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5

private theorem actionSurvivesDaisies_polyTime :
    ComputableInPolyTime
      (fun q : (List ℕ × List FinProcess) × ℕ => actionSurvivesDaisies q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) (encList encFinProcess)) encNat) encBool := by
  let encIn := encPair (encPair (encList encNat) (encList encFinProcess)) encNat
  let encE : (FinProcess × ℕ) ↪ List Bool := encPair encFinProcess encUnary
  have h1 := ComputableInPolyTime.fst (encPair (encList encNat) (encList encFinProcess)) encNat
  have henvs := (ComputableInPolyTime.snd (encList encNat) (encList encFinProcess)).comp h1
  have hzip : ComputableInPolyTime
      (fun q : (List ℕ × List FinProcess) × ℕ => q.1.2.zipIdx)
      encIn (encList encE) :=
    (ComputableInPolyTime.zipIdx encFinProcess).comp henvs
  unfold actionSurvivesDaisies
  refine ComputableInPolyTime.allWith (encA := encE) (encP := encIn)
    (test := fun p : ((List ℕ × List FinProcess) × ℕ) × (FinProcess × ℕ) =>
      p.1.1.1.contains p.1.2 ||
        ((p.1.1.2.take p.2.2).any fun Q' => Q'.outputs.contains p.1.2) ||
        !p.2.1.inputs.contains p.1.2)
    ?_ ComputableInPolyTime.id' hzip
  let encP := encPair encIn encE
  have hp1 := ComputableInPolyTime.fst encIn encE
  have hp2 := ComputableInPolyTime.snd encIn encE
  have hpOut :=
    (ComputableInPolyTime.fst (encList encNat) (encList encFinProcess)).comp (h1.comp hp1)
  have hpEnvs := henvs.comp hp1
  have ha := (ComputableInPolyTime.snd (encPair (encList encNat) (encList encFinProcess))
    encNat).comp hp1
  have hQ := (ComputableInPolyTime.fst encFinProcess encUnary).comp hp2
  have hk := (ComputableInPolyTime.snd encFinProcess encUnary).comp hp2
  have htake : ComputableInPolyTime
      (fun p : ((List ℕ × List FinProcess) × ℕ) × (FinProcess × ℕ) => p.1.1.2.take p.2.2)
      encP (encList encFinProcess) :=
    ComputableInPolyTime.listTakeWithInput hpEnvs hk
  have hany : ComputableInPolyTime
      (fun p : ((List ℕ × List FinProcess) × ℕ) × (FinProcess × ℕ) =>
        (p.1.1.2.take p.2.2).any fun Q' => Q'.outputs.contains p.1.2)
      encP encBool := by
    refine ComputableInPolyTime.anyWith (encA := encFinProcess) (encP := encP)
      (test := fun r : (((List ℕ × List FinProcess) × ℕ) × (FinProcess × ℕ)) × FinProcess =>
        r.2.outputs.contains r.1.1.2)
      ?_ ComputableInPolyTime.id' htake
    exact ComputableInPolyTime.contains
      (encFinProcess_outputs_polyTime (ComputableInPolyTime.snd encP encFinProcess))
      (ha.comp (ComputableInPolyTime.fst encP encFinProcess))
  have hc1 := ComputableInPolyTime.contains hpOut ha
  have hc3 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.contains (encFinProcess_inputs_polyTime hQ) ha)
  exact (hc1.bool_or' hany).bool_or' hc3

private theorem composeDaisies_polyTime :
    ComputableInPolyTime (fun inst : RExistsASPInstance => composeDaisies inst.proto inst.envs)
      encRExistsASP encFinProcess := by
  let encTr : (ℕ × Option ℕ × ℕ) ↪ List Bool :=
    encPair encNat (encPair (encOption encNat) encNat)
  have hproto := encRExistsASP_proto_polyTime ComputableInPolyTime.id'
  have henvs := encRExistsASP_envs_polyTime ComputableInPolyTime.id'
  have hinit := encFinProcess_init_polyTime hproto
  have hin := encFinProcess_inputs_polyTime hproto
  have hout := encFinProcess_outputs_polyTime hproto
  have hlbl := encFinProcess_labels_polyTime hproto
  have htr := encFinProcess_transitions_polyTime hproto
  have hfilt : ComputableInPolyTime
      (fun inst : RExistsASPInstance =>
        inst.proto.transitions.filter fun t =>
          t.2.1.elim true fun a => actionSurvivesDaisies inst.proto.outputs inst.envs a)
      encRExistsASP (encList encTr) := by
    refine ComputableInPolyTime.filterWith (encA := encTr) (encP := encRExistsASP)
      (test := fun p : RExistsASPInstance × (ℕ × Option ℕ × ℕ) =>
        p.2.2.1.elim true fun a => actionSurvivesDaisies p.1.proto.outputs p.1.envs a)
      ?_ ComputableInPolyTime.id' htr
    let encP := encPair encRExistsASP encTr
    have hp1 := ComputableInPolyTime.fst encRExistsASP encTr
    have hp2 := ComputableInPolyTime.snd encRExistsASP encTr
    have hact := (ComputableInPolyTime.fst (encOption encNat) encNat).comp
      ((ComputableInPolyTime.snd encNat _).comp hp2)
    refine ComputableInPolyTime.optionElimWithInput
      (value := fun p : RExistsASPInstance × (ℕ × Option ℕ × ℕ) => p.2.2.1)
      (fallback := fun _ => true)
      (body := fun p a => actionSurvivesDaisies p.1.proto.outputs p.1.envs a)
      hact (ComputableInPolyTime.const true) ?_
    have hr1 := ComputableInPolyTime.fst encP encNat
    have hr2 := ComputableInPolyTime.snd encP encNat
    have harg := ((hout.comp (hp1.comp hr1)).prod (henvs.comp (hp1.comp hr1))).prod hr2
    exact actionSurvivesDaisies_polyTime.comp harg
  have hself : ComputableInPolyTime
      (fun inst : RExistsASPInstance =>
        (List.range inst.proto.labels.length).map fun s => (s, (none : Option ℕ), s))
      encRExistsASP (encList encTr) := by
    have hr : ComputableInPolyTime
        (fun inst : RExistsASPInstance => List.range inst.proto.labels.length)
        encRExistsASP (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list (encList encNat)).comp hlbl)
    refine ComputableInPolyTime.mapWith (encA := encUnary) (encB := encTr)
      (encP := encRExistsASP)
      (f := fun p : RExistsASPInstance × ℕ => (p.2, (none : Option ℕ), p.2))
      ?_ ComputableInPolyTime.id' hr
    have hbin : ComputableInPolyTime (fun p : RExistsASPInstance × ℕ => p.2)
        (encPair encRExistsASP encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encRExistsASP encUnary)
    have hnone : ComputableInPolyTime (fun _ : RExistsASPInstance × ℕ => (none : Option ℕ))
        (encPair encRExistsASP encUnary) (encOption encNat) :=
      ComputableInPolyTime.const none
    exact hbin.prod (hnone.prod hbin)
  have hselfIf : ComputableInPolyTime
      (fun inst : RExistsASPInstance =>
        if inst.envs.isEmpty then []
        else (List.range inst.proto.labels.length).map fun s => (s, (none : Option ℕ), s))
      encRExistsASP (encList encTr) :=
    ComputableInPolyTime.ite ((ComputableInPolyTime.listIsEmpty' encFinProcess).comp henvs)
      (ComputableInPolyTime.const []) hself
  have htrans : ComputableInPolyTime
      (fun inst : RExistsASPInstance => (composeDaisies inst.proto inst.envs).transitions)
      encRExistsASP (encList encTr) :=
    (ComputableInPolyTime.listAppend encTr).comp (hfilt.prod hselfIf)
  exact encFinProcess_mk_polyTime hinit hin hout hlbl htrans

/-- **Polynomial-Time Reduction of Daisy Attackability to LTL Model Checking**. -/
theorem rExistsASPDaisy_polyTimeReducible_ltlModelCheck :
    PolyTimeReducible encRExistsASP encMCInstance RExistsASPDaisy LTLModelCheckViolation := by
  refine ⟨reduceRExistsASP, ?_, fun inst => ?_⟩
  · unfold reduceRExistsASP
    exact ComputableInPolyTime.ite checkRExistsASPWF_polyTime
      (composeDaisies_polyTime.prod (encRExistsASP_formula_polyTime ComputableInPolyTime.id'))
      (ComputableInPolyTime.const trivialNoMC)
  · unfold reduceRExistsASP
    cases hwf : inst.checkWellFormed
    · simp only [Bool.false_eq_true, ite_false]
      have hnotWF : ¬ inst.WellFormed := fun h => by
        rw [(RExistsASPInstance.checkWellFormed_eq_true_iff inst).mpr h] at hwf
        exact absurd hwf (by decide)
      exact ⟨fun ⟨h, _⟩ => (hnotWF h).elim, fun h => (trivialNoMC_notMem h).elim⟩
    · simp only [ite_true]
      have hWF : inst.WellFormed := (RExistsASPInstance.checkWellFormed_eq_true_iff inst).mp hwf
      rw [mem_ltlModelCheckViolation_iff]
      simp only [RExistsASPDaisy, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hnot⟩
        refine ⟨composeDaisies_wellFormed hWF.proto_wf inst.envs, ?_⟩
        rwa [models_composeDaisies_iff_daisySystem inst hWF]
      · rintro ⟨_, hnot⟩
        refine ⟨hWF, ?_⟩
        rwa [← models_composeDaisies_iff_daisySystem inst hWF]

/-- Daisy attackability belongs to `PSPACE`. -/
theorem rExistsASPDaisy_mem_PSPACE :
    RExistsASPDaisy ∈ PSPACE encRExistsASP :=
  PolyTimeReducible.mem_PSPACE rExistsASPDaisy_polyTimeReducible_ltlModelCheck
    ltlModelCheckViolation_mem_PSPACE

private def toCompMCWith (inst : RExistsASPInstance) (ψ : LTLFormula ℕ) : CompMCInstance :=
  ⟨inst.proto, inst.envs, ψ⟩

private theorem toCompMCWith_wellFormed {inst : RExistsASPInstance} (h : inst.WellFormed)
    (ψ : LTLFormula ℕ) : (toCompMCWith inst ψ).WellFormed := by
  refine ⟨h.1, fun Q hQ => (h.2.2.1 Q hQ).1, h.2.2.2.1, h.2.2.2.2, ?_, ?_⟩
  · intro Q hQ _ _ L₂ hL₂ p _ hp2
    rw [(h.2.2.1 Q hQ).2 L₂ hL₂] at hp2
    exact List.not_mem_nil hp2
  · intro i j hi hj _ _ _ L₂ hL₂ p _ hp2
    rw [(h.2.2.1 _ (List.getElem_mem hj)).2 L₂ hL₂] at hp2
    exact List.not_mem_nil hp2

private lemma cleanSystem_models_iff_aux (P : FinProcess) (hP1 hP2 : P.WellFormed)
    (Qs : List FinProcess) (m n : ℕ) (hm : m = n) (hn : n = Qs.length)
    (hQ1 : ∀ i : Fin m, (Qs[i.val]'(by omega)).WellFormed)
    (hQ2 : ∀ i : Fin n, (Qs[i.val]'(by omega)).WellFormed)
    (hPO1 : ∀ i : Fin m, Disjoint (P.toProcess hP1).outputs
      ((Qs[i.val]'(by omega)).toProcess (hQ1 i)).outputs)
    (hQQO1 : Pairwise fun i j : Fin m => Disjoint
      ((Qs[i.val]'(by omega)).toProcess (hQ1 i)).outputs
      ((Qs[j.val]'(by omega)).toProcess (hQ1 j)).outputs)
    (hPAP1 : ∀ i : Fin m, Disjoint (P.toProcess hP1).ap
      ((Qs[i.val]'(by omega)).toProcess (hQ1 i)).ap)
    (hQQAP1 : Pairwise fun i j : Fin m => Disjoint
      ((Qs[i.val]'(by omega)).toProcess (hQ1 i)).ap
      ((Qs[j.val]'(by omega)).toProcess (hQ1 j)).ap)
    (hPO2 : ∀ i : Fin n, Disjoint (P.toProcess hP2).outputs
      ((Qs[i.val]'(by omega)).toProcess (hQ2 i)).outputs)
    (hQQO2 : Pairwise fun i j : Fin n => Disjoint
      ((Qs[i.val]'(by omega)).toProcess (hQ2 i)).outputs
      ((Qs[j.val]'(by omega)).toProcess (hQ2 j)).outputs)
    (hPAP2 : ∀ i : Fin n, Disjoint (P.toProcess hP2).ap
      ((Qs[i.val]'(by omega)).toProcess (hQ2 i)).ap)
    (hQQAP2 : Pairwise fun i j : Fin n => Disjoint
      ((Qs[i.val]'(by omega)).toProcess (hQ2 i)).ap
      ((Qs[j.val]'(by omega)).toProcess (hQ2 j)).ap)
    (φ : LTLFormula ℕ) :
    (composeFin (P.toProcess hP1)
      (fun i : Fin m => (Qs[i.val]'(by omega)).toProcess (hQ1 i))
      hPO1 hQQO1 hPAP1 hQQAP1).Models φ ↔
    (composeFin (P.toProcess hP2)
      (fun i : Fin n => (Qs[i.val]'(by omega)).toProcess (hQ2 i))
      hPO2 hQQO2 hPAP2 hQQAP2).Models φ := by
  subst hm
  rfl

private theorem cleanSystem_models_iff (inst : RExistsASPInstance) (h : inst.WellFormed)
    (ψ : LTLFormula ℕ) (hc : (toCompMCWith inst ψ).WellFormed) (φ : LTLFormula ℕ) :
    (inst.cleanSystem h).Models φ ↔ ((toCompMCWith inst ψ).system hc).Models φ := by
  have hm : inst.envs.length - 1 + 1 = inst.envs.length :=
    Nat.sub_add_cancel (List.length_pos_of_ne_nil h.envs_ne_nil)
  rw [RExistsASPInstance.cleanSystem_eq, CompMCInstance.system_eq]
  dsimp only [toCompMCWith]
  exact cleanSystem_models_iff_aux inst.proto h.proto_wf hc.proto_wf inst.envs
    (inst.envs.length - 1 + 1) inst.envs.length hm rfl
    h.env_wf hc.comp_wf _ _ _ _ _ _ _ _ φ

private lemma hasInfiniteRun_iff_not_models_bot {PropVar Act State : Type*}
    (P : Process PropVar Act State) :
    P.HasInfiniteRun ↔ ¬ P.Models (.neg .top) := by
  rw [Process.hasInfiniteRun_iff, Process.models_iff]
  simp only [LTLFormula.modelsWord_iff, LTLFormula.sat_neg_iff, LTLFormula.sat_top,
    not_true_eq_false, imp_false, not_forall, not_not]

private def trivialNoValidCompMC : CompMCInstance :=
  ⟨{ init := 0, inputs := [], outputs := [], labels := [], transitions := [] }, [], .top⟩

private theorem trivialNoValidCompMC_notMem : trivialNoValidCompMC ∉ CompMCValid := by
  rintro ⟨hWF, _⟩
  exact Nat.not_lt_zero 0 hWF.1.1

private def trivialNoViolCompMC : CompMCInstance :=
  ⟨{ init := 0, inputs := [], outputs := [], labels := [[]], transitions := [] }, [], .top⟩

private theorem trivialNoViolCompMC_notMem : trivialNoViolCompMC ∉ CompMCViolation := by
  rintro ⟨_, hnot⟩
  apply hnot
  rw [Process.models_iff]
  intro ss αs _
  rw [LTLFormula.modelsWord_iff]
  exact LTLFormula.sat_top _ 0

private def reduceRExistsASPCleanValid (inst : RExistsASPInstance) : CompMCInstance :=
  if inst.checkWellFormed then toCompMCWith inst inst.formula else trivialNoValidCompMC

private def reduceRExistsASPNontrivial (inst : RExistsASPInstance) : CompMCInstance :=
  if inst.checkWellFormed then toCompMCWith inst (.neg .top) else trivialNoViolCompMC

/-- Clean-system correctness obligation (`def:threat`) reduces in polynomial time to `CompMCValid`
and therefore belongs to `PSPACE`. -/
theorem rExistsASPCleanValid_mem_PSPACE :
    RExistsASPCleanValid ∈ PSPACE encRExistsASP := by
  refine PolyTimeReducible.mem_PSPACE ?_ compMCValid_mem_PSPACE
  refine ⟨reduceRExistsASPCleanValid, ?_, fun inst => ?_⟩
  · have hcomp : ComputableInPolyTime (fun inst => toCompMCWith inst inst.formula)
        encRExistsASP encCompMC :=
      encCompMC_mk_polyTime
        (encRExistsASP_proto_polyTime ComputableInPolyTime.id')
        (encRExistsASP_envs_polyTime ComputableInPolyTime.id')
        (encRExistsASP_formula_polyTime ComputableInPolyTime.id')
    unfold reduceRExistsASPCleanValid
    exact ComputableInPolyTime.ite checkRExistsASPWF_polyTime hcomp
      (ComputableInPolyTime.const trivialNoValidCompMC)
  · unfold reduceRExistsASPCleanValid
    cases hwf : inst.checkWellFormed
    · simp only [Bool.false_eq_true, ite_false]
      have hnotWF : ¬ inst.WellFormed := fun h => by
        rw [(RExistsASPInstance.checkWellFormed_eq_true_iff inst).mpr h] at hwf
        exact absurd hwf (by decide)
      exact ⟨fun ⟨h, _⟩ => (hnotWF h).elim, fun h => (trivialNoValidCompMC_notMem h).elim⟩
    · simp only [ite_true]
      have hWF : inst.WellFormed := (RExistsASPInstance.checkWellFormed_eq_true_iff inst).mp hwf
      have hCWF : (toCompMCWith inst inst.formula).WellFormed :=
        toCompMCWith_wellFormed hWF inst.formula
      change (∃ h : inst.WellFormed, (inst.cleanSystem h).Models inst.formula) ↔
        (∃ hc : (toCompMCWith inst inst.formula).WellFormed,
          ((toCompMCWith inst inst.formula).system hc).Models inst.formula)
      exact ⟨fun ⟨_, hm⟩ => ⟨hCWF, (cleanSystem_models_iff inst hWF _ hCWF _).mp hm⟩,
        fun ⟨_, hm⟩ => ⟨hWF, (cleanSystem_models_iff inst hWF _ hCWF _).mpr hm⟩⟩

/-- Clean-system non-triviality obligation (`def:threat`) reduces in polynomial time to
`CompMCViolation` (testing `⊭ ¬⊤`) and therefore belongs to `PSPACE`. -/
theorem rExistsASPNontrivial_mem_PSPACE :
    RExistsASPNontrivial ∈ PSPACE encRExistsASP := by
  refine PolyTimeReducible.mem_PSPACE ?_ compMCViolation_mem_PSPACE
  refine ⟨reduceRExistsASPNontrivial, ?_, fun inst => ?_⟩
  · have hbot : ComputableInPolyTime
        (fun inst : RExistsASPInstance => toCompMCWith inst (.neg .top))
        encRExistsASP encCompMC :=
      encCompMC_mk_polyTime
        (encRExistsASP_proto_polyTime ComputableInPolyTime.id')
        (encRExistsASP_envs_polyTime ComputableInPolyTime.id')
        (ComputableInPolyTime.const (LTLFormula.neg .top))
    unfold reduceRExistsASPNontrivial
    exact ComputableInPolyTime.ite checkRExistsASPWF_polyTime hbot
      (ComputableInPolyTime.const trivialNoViolCompMC)
  · unfold reduceRExistsASPNontrivial
    cases hwf : inst.checkWellFormed
    · simp only [Bool.false_eq_true, ite_false]
      have hnotWF : ¬ inst.WellFormed := fun h => by
        rw [(RExistsASPInstance.checkWellFormed_eq_true_iff inst).mpr h] at hwf
        exact absurd hwf (by decide)
      exact ⟨fun ⟨h, _⟩ => (hnotWF h).elim, fun h => (trivialNoViolCompMC_notMem h).elim⟩
    · simp only [ite_true]
      have hWF : inst.WellFormed := (RExistsASPInstance.checkWellFormed_eq_true_iff inst).mp hwf
      have hCWF : (toCompMCWith inst (.neg .top)).WellFormed :=
        toCompMCWith_wellFormed hWF (.neg .top)
      rw [mem_compMCViolation_iff]
      change (∃ h : inst.WellFormed, (inst.cleanSystem h).HasInfiniteRun) ↔
        (∃ hc : (toCompMCWith inst (.neg .top)).WellFormed,
          ¬ ((toCompMCWith inst (.neg .top)).system hc).Models (.neg .top))
      constructor
      · rintro ⟨_, hinf⟩
        refine ⟨hCWF, ?_⟩
        rw [← cleanSystem_models_iff inst hWF (LTLFormula.neg .top) hCWF (LTLFormula.neg .top),
          ← hasInfiniteRun_iff_not_models_bot]
        exact hinf
      · rintro ⟨_, hnot⟩
        refine ⟨hWF, ?_⟩
        rw [hasInfiniteRun_iff_not_models_bot,
          cleanSystem_models_iff inst hWF (LTLFormula.neg .top) hCWF (LTLFormula.neg .top)]
        exact hnot

/-- **Theorem (`thm:easp-pspace`, `main.tex:477-494`)**: The full R-∃ASP problem (including
`def:threat` clean-system correctness, non-triviality, and Daisy attackability) belongs to `PSPACE`
(`Cslib.Complexity.PSPACE encRExistsASP`). -/
theorem rExistsASP_mem_PSPACE :
    RExistsASP ∈ PSPACE encRExistsASP := by
  have hInter := inter_mem_PSPACE rExistsASPCleanValid_mem_PSPACE
    (inter_mem_PSPACE rExistsASPNontrivial_mem_PSPACE rExistsASPDaisy_mem_PSPACE)
  convert hInter using 1
  ext inst
  simp only [RExistsASP, RExistsASPCleanValid, RExistsASPNontrivial, RExistsASPDaisy,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hc, hn, hd⟩
    exact ⟨⟨h, hc⟩, ⟨h, hn⟩, ⟨h, hd⟩⟩
  · rintro ⟨⟨h, hc⟩, ⟨_, hn⟩, ⟨_, hd⟩⟩
    exact ⟨h, hc, hn, hd⟩

/-- **Polynomial-Time Reduction of `RExistsASP` to `LTLModelCheckViolation`**: since
`RExistsASP ∈ PSPACE` (`rExistsASP_mem_PSPACE`) and `LTLModelCheckViolation` is `PSPACE`-hard
(`ltlModelCheckViolation_pspaceHard`), `RExistsASP` reduces in polynomial time to
`LTLModelCheckViolation`. -/
theorem rExistsASP_polyTimeReducible_ltlModelCheck :
    PolyTimeReducible encRExistsASP encMCInstance RExistsASP LTLModelCheckViolation :=
  ltlModelCheckViolation_pspaceHard encRExistsASP RExistsASP rExistsASP_mem_PSPACE

end Papers.arxiv_2605_01721
