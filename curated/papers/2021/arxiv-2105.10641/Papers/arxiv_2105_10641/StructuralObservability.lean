module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Hamid R. Rabiee, Usman A. Khan, "Analysis of Contractions
   in System Graphs: Application to State Estimation", arXiv:2105.10641 (v1),
   https://arxiv.org/abs/2105.10641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import Papers.arxiv_2105_10641.Observability

/-!
# Lin's Structural Observability Sufficiency and Corollary 1 Observability Recovery

This module establishes the full real structural observability theorem (Lin's cactus + PBH
sufficiency combined with matching and output-reachability necessity) and proves Corollary 1
(`\label{cor_equiv}`, observational equivalence of nodes within a contraction for sensor-failure
observability recovery) for arbitrary strongly connected system digraphs of Doostmohammadian et
al., *Analysis of Contractions in System Graphs: Application to State Estimation*
(`arXiv:2105.10641v1`), under standard Lean axioms:

1. **Lin's structural observability theorem over $\mathbb{R}$**:
   `exists_isObservable_of_isOutputReachable_of_isStructurallyObservableByMatching`,
   `exists_isObservable_iff_isOutputReachable_and_isStructurallyObservableByMatching`, and
   `exists_isObservable_iff_isStructurallyObservableByMatching_of_isStronglyConnected`.
2. **Corollary 1 — Observational equivalence and recovery**:
   `not_isObservable_erase_of_isMaxSystemMatching`,
   `isStructurallyObservableByMatching_insert_erase_iff_mem_contractionFinset`,
   `exists_hasTrivialZeroModeKernel_insert_erase_iff_mem_contractionFinset`,
   `exists_isObservable_insert_erase_iff_mem_contractionFinset`,
   `exists_isTrajectoryObservable_insert_erase_iff_mem_contractionFinset`, and
   `exists_isMaxSystemMatching_chained_recovery_of_mem_contractionFinset`.

## Main declarations

- `exists_isObservable_of_isOutputReachable_of_isStructurallyObservableByMatching`
- `exists_isObservable_iff_isOutputReachable_and_isStructurallyObservableByMatching`
- `exists_isObservable_iff_isStructurallyObservableByMatching_of_isStronglyConnected`
- `not_isObservable_erase_of_isMaxSystemMatching`
- `isStructurallyObservableByMatching_insert_erase_iff_mem_contractionFinset`
- `exists_hasTrivialZeroModeKernel_insert_erase_iff_mem_contractionFinset`
- `exists_isObservable_insert_erase_iff_mem_contractionFinset`
- `exists_isTrajectoryObservable_insert_erase_iff_mem_contractionFinset`
- `exists_isMaxSystemMatching_chained_recovery_of_mem_contractionFinset`

## Source correspondence

- `Contraction_conf2.tex`: Section 3 (`\label{sec_sys}`, lines
  148–156) and Corollary 1 (`\label{cor_equiv}`, lines 151–156).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Function Matrix Relation
open scoped Matrix

namespace Papers.arxiv_2105_10641

/-! ### 1. Cactus Decomposition and Lin's Structural Observability Sufficiency over `ℝ` -/

section CactusPBH
variable {V : Type*}

private def mAdj (M : Finset (V × V)) (u v : V) : Prop := (u, v) ∈ M

private def mReach (M : Finset (V × V)) (u v : V) : Prop := ReflTransGen (mAdj M) u v

private def sameComp (M : Finset (V × V)) (u v : V) : Prop := mReach M u v ∨ mReach M v u

private lemma mReach_or_of_mReach_left {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {x y z : V} (hxy : mReach M x y) (hxz : mReach M x z) :
    mReach M y z ∨ mReach M z y := by
  induction hxy using ReflTransGen.head_induction_on generalizing z with
  | refl => exact .inl hxz
  | @head a b hab hby ih =>
    rcases ReflTransGen.cases_head hxz with rfl | ⟨c, hac, hcz⟩
    · exact .inr (ReflTransGen.head hab hby)
    · have hbc : b = c := hM.snd_eq_of_mem hab hac
      subst hbc; exact ih hcz

private lemma mReach_or_of_mReach_right {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {x y z : V} (hxz : mReach M x z) (hyz : mReach M y z) :
    mReach M x y ∨ mReach M y x := by
  induction hxz generalizing y with
  | refl => exact .inr hyz
  | @tail b c hxb hbc ih =>
    cases hyz with
    | refl => exact .inl (ReflTransGen.tail hxb hbc)
    | @tail d _ hyd hdc =>
      have hbd : b = d := hM.fst_eq_of_mem hbc hdc
      subst hbd; exact ih hyd

private lemma sameComp_refl (M : Finset (V × V)) (u : V) : sameComp M u u := .inl .refl

private lemma sameComp_symm {M : Finset (V × V)} {u v : V} (h : sameComp M u v) :
    sameComp M v u := h.symm

private lemma sameComp_trans {D : Digraph V} {M : Finset (V × V)} (hM : IsSystemMatching D M)
    {x y z : V} (hxy : sameComp M x y) (hyz : sameComp M y z) : sameComp M x z := by
  rcases hxy with hxy | hyx <;> rcases hyz with hyz | hzy
  · exact .inl (hxy.trans hyz)
  · exact mReach_or_of_mReach_right hM hxy hzy
  · exact mReach_or_of_mReach_left hM hyx hyz
  · exact .inr (hzy.trans hyx)

private noncomputable def compOf [Fintype V] (M : Finset (V × V)) (u : V) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ sameComp M u w

private lemma mem_compOf [Fintype V] {M : Finset (V × V)} {u w : V} :
    w ∈ compOf M u ↔ sameComp M u w := by classical simp [compOf]

private lemma self_mem_compOf [Fintype V] (M : Finset (V × V)) (u : V) : u ∈ compOf M u :=
  mem_compOf.mpr (sameComp_refl M u)

private lemma compOf_eq_of_mem [Fintype V] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {u w : V} (hw : w ∈ compOf M u) :
    compOf M w = compOf M u := by
  have huw : sameComp M u w := mem_compOf.mp hw
  ext z; simp only [mem_compOf]
  exact ⟨sameComp_trans hM huw, sameComp_trans hM (sameComp_symm huw)⟩

private lemma compOf_eq_of_mem_matching [Fintype V] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {u v : V} (huv : (u, v) ∈ M) : compOf M v = compOf M u :=
  compOf_eq_of_mem hM (mem_compOf.mpr (.inl (ReflTransGen.single huv)))

private noncomputable def mStep (M : Finset (V × V)) (u : V) : V := by
  classical exact if h : ∃ v, (u, v) ∈ M then h.choose else u

private lemma mStep_mem [DecidableEq V] {M : Finset (V × V)} {u : V} (hu : u ∈ matchedPlus M) :
    (u, mStep M u) ∈ M := by
  classical
  have h : ∃ v, (u, v) ∈ M := mem_matchedPlus.mp hu
  simpa [mStep, h] using h.choose_spec

private lemma mStep_eq_of_mem {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {u v : V} (huv : (u, v) ∈ M) : mStep M u = v := by
  classical
  exact hM.snd_eq_of_mem (mStep_mem (mem_matchedPlus.mpr ⟨v, huv⟩)) huv

private lemma mStep_mem_compOf [Fintype V] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {u w : V} (hw : w ∈ compOf M u) :
    mStep M w ∈ compOf M u := by
  classical
  by_cases h : w ∈ matchedPlus M
  · rw [← compOf_eq_of_mem hM hw]
    exact mem_compOf.mpr (.inl (ReflTransGen.single (mStep_mem h)))
  · have hno : ¬ ∃ v, (w, v) ∈ M := fun hex ↦ h (mem_matchedPlus.mpr hex)
    simpa [mStep, hno] using hw

private lemma isCycle_periodic [Fintype V] [DecidableEq V] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {u : V} (hcyc : ∀ w ∈ compOf M u, w ∈ matchedPlus M) :
    let K := compOf M u
    ∃ p : ℕ, 0 < p ∧ p = K.card ∧
      (mStep M)^[p] u = u ∧
      (∀ r < p, (mStep M)^[r] u ∈ K) ∧
      (∀ r₁ < p, ∀ r₂ < p, (mStep M)^[r₁] u = (mStep M)^[r₂] u → r₁ = r₂) ∧
      (∀ w ∈ K, ∃ r < p, (mStep M)^[r] u = w) := by
  intro K
  have hiter_mem : ∀ n : ℕ, (mStep M)^[n] u ∈ K := fun n ↦ by
    induction n with
    | zero => exact self_mem_compOf M u
    | succ n ih => rw [Function.iterate_succ_apply']; exact mStep_mem_compOf hM ih
  have hstep_inj : ∀ x ∈ K, ∀ y ∈ K, mStep M x = mStep M y → x = y := fun x hx y hy hxy ↦
    hM.fst_eq_of_mem (mStep_mem (hcyc x hx)) (hxy ▸ mStep_mem (hcyc y hy))
  have hper : ∃ p > 0, (mStep M)^[p] u = u := by
    let f : Fin (K.card + 1) → K := fun i ↦ ⟨(mStep M)^[i.1] u, hiter_mem i.1⟩
    have hnot_inj : ¬ Function.Injective f := by
      intro hinj
      have hle := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega
    rw [Function.not_injective_iff] at hnot_inj
    obtain ⟨i, j, hfeq, hne⟩ := hnot_inj
    wlog hlt : i.1 < j.1 generalizing i j
    · have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
      exact this j i hfeq.symm hne.symm (by omega)
    have heq : (mStep M)^[i.1] u = (mStep M)^[j.1] u := congrArg Subtype.val hfeq
    have hcancel : ∀ a b : ℕ, (mStep M)^[a] u = (mStep M)^[a + b] u → u = (mStep M)^[b] u := by
      intro a b
      induction a with
      | zero => simp
      | succ a ih =>
        intro h
        rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact ih (hstep_inj _ (hiter_mem a) _ (hiter_mem (a + b)) h)
    refine ⟨j.1 - i.1, by omega, (hcancel i.1 (j.1 - i.1) ?_).symm⟩
    rwa [Nat.add_sub_of_le (le_of_lt hlt)]
  classical
  let p := Nat.find hper
  have hp_spec : 0 < p ∧ (mStep M)^[p] u = u := Nat.find_spec hper
  have hinj_p : ∀ r₁ < p, ∀ r₂ < p, (mStep M)^[r₁] u = (mStep M)^[r₂] u → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ hr₂ r₁ hr₁ heq.symm (Ne.symm hne) (by omega)
    have hcancel : ∀ a b : ℕ, (mStep M)^[a] u = (mStep M)^[a + b] u → u = (mStep M)^[b] u := by
      intro a b
      induction a with
      | zero => simp
      | succ a ih =>
        intro h
        rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact ih (hstep_inj _ (hiter_mem a) _ (hiter_mem (a + b)) h)
    have hsmall : (mStep M)^[r₂ - r₁] u = u :=
      (hcancel r₁ (r₂ - r₁) (by rwa [Nat.add_sub_of_le (le_of_lt hlt)])).symm
    exact Nat.find_min hper (show r₂ - r₁ < p by omega) ⟨by omega, hsmall⟩
  let O : Finset V := (Finset.range p).image fun r ↦ (mStep M)^[r] u
  have hO_sub : O ⊆ K := by
    intro w hw; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw; exact hiter_mem r
  have hO_fwd : ∀ x ∈ O, ∀ y, (x, y) ∈ M → y ∈ O := by
    intro x hx y hxy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hr
    have hy : y = (mStep M)^[r + 1] u := by
      rw [Function.iterate_succ_apply']; exact (mStep_eq_of_mem hM hxy).symm
    rw [hy]
    by_cases hr1 : r + 1 = p
    · rw [hr1, hp_spec.2]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_spec.1, rfl⟩
    · exact Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hO_bwd : ∀ y ∈ O, ∀ x, (x, y) ∈ M → x ∈ O := by
    intro y hy x hxy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0
      have hx' : x = (mStep M)^[p - 1] u := by
        have hstep : mStep M ((mStep M)^[p - 1] u) = u := by
          rw [← Function.iterate_succ_apply' (mStep M) (p - 1) u,
            show (p - 1).succ = p by omega, hp_spec.2]
        have hmem_pm : ((mStep M)^[p - 1] u, u) ∈ M := by
          simpa only [hstep] using mStep_mem (hcyc _ (hiter_mem (p - 1)))
        exact hM.fst_eq_of_mem hxy hmem_pm
      rw [hx']
      exact Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hx' : x = (mStep M)^[r - 1] u := by
        have hstep : mStep M ((mStep M)^[r - 1] u) = (mStep M)^[r] u := by
          rw [← Function.iterate_succ_apply' (mStep M) (r - 1) u,
            show (r - 1).succ = r by omega]
        have hmem_rm : ((mStep M)^[r - 1] u, (mStep M)^[r] u) ∈ M := by
          rw [← hstep]; exact mStep_mem (hcyc _ (hiter_mem (r - 1)))
        exact hM.fst_eq_of_mem hxy hmem_rm
      rw [hx']
      exact Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hK_sub : K ⊆ O := by
    intro w hw
    have huO : u ∈ O := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_spec.1, rfl⟩
    have hcomp := mem_compOf.mp hw
    clear hw
    rcases hcomp with hreach | hreach
    · induction hreach with
      | refl => exact huO
      | tail _ hstep ih => exact hO_fwd _ ih _ hstep
    · induction hreach using ReflTransGen.head_induction_on with
      | refl => exact huO
      | head hstep _ ih => exact hO_bwd _ ih _ hstep
  have hOK : O = K := Finset.Subset.antisymm hO_sub hK_sub
  have hcard : p = K.card := by
    rw [← hOK, Finset.card_image_of_injOn (fun a ha b hb h ↦
      hinj_p a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h), Finset.card_range]
  refine ⟨p, hp_spec.1, hcard, hp_spec.2, fun r _ ↦ hiter_mem r, hinj_p, fun w hw ↦ ?_⟩
  rw [← hOK] at hw
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨r, Finset.mem_range.mp hr, rfl⟩

private lemma stem_acyclic [Fintype V] [DecidableEq V] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {u s : V} (hs : s ∈ unmatchedPlus M) (hreach : mReach M u s)
    {x y : V} (hx : x ∈ compOf M u) (hxy : (x, y) ∈ M) : ¬ mReach M y x := by
  intro hyx
  have hxs : mReach M x s := by
    rcases mem_compOf.mp hx with hux | hxu
    · rcases mReach_or_of_mReach_left hM hux hreach with hxs | hsx
      · exact hxs
      · rcases ReflTransGen.cases_head hsx with rfl | ⟨_, hstep, _⟩
        · exact .refl
        · exact False.elim (notMem_of_mem_unmatchedPlus hs _ hstep)
    · exact hxu.trans hreach
  have hcyc_reach : ∀ w, mReach M y w → mReach M w x := by
    intro w hyw
    induction hyw with
    | refl => exact hyx
    | @tail c d _ hcd ih =>
      rcases ReflTransGen.cases_head ih with rfl | ⟨b, hcb, hbx⟩
      · have hdy : d = y := hM.snd_eq_of_mem hcd hxy
        exact hdy ▸ hyx
      · have hbd : b = d := hM.snd_eq_of_mem hcb hcd
        exact hbd ▸ hbx
  have hsx : mReach M s x := by
    rcases ReflTransGen.cases_head hxs with rfl | ⟨b, hxb, hbs⟩
    · exact .refl
    · have hby : b = y := hM.snd_eq_of_mem hxb hxy
      subst hby; exact hcyc_reach s hbs
  rcases ReflTransGen.cases_head hsx with rfl | ⟨_, hstep, _⟩
  · exact notMem_of_mem_unmatchedPlus hs y hxy
  · exact notMem_of_mem_unmatchedPlus hs _ hstep

private lemma stem_reaches_unmatched [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) {u s : V} (hs : s ∈ unmatchedPlus M)
    (hs_mem : s ∈ compOf M u) {x : V} (hx : x ∈ compOf M u) : mReach M x s := by
  have hxs : sameComp M x s := sameComp_trans hM (sameComp_symm (mem_compOf.mp hx))
    (mem_compOf.mp hs_mem)
  rcases hxs with h | h
  · exact h
  · rcases ReflTransGen.cases_head h with rfl | ⟨_, hstep, _⟩
    · exact .refl
    · exact False.elim (notMem_of_mem_unmatchedPlus hs _ hstep)

private lemma exists_exit_edge_of_outputReachable {D : Digraph V}
    {S R : Finset V} (hreach : IsOutputReachable D S) (hSR : S ⊆ R) {v₀ : V} (hv₀ : v₀ ∉ R) :
    ∃ u w : V, u ∉ R ∧ w ∈ R ∧ D.Adj u w := by
  obtain ⟨s, hsS, hpath⟩ := hreach v₀
  have hsR : s ∈ R := hSR hsS
  induction hpath using ReflTransGen.head_induction_on with
  | refl => exact False.elim (hv₀ hsR)
  | @head a b hab _ ih =>
    by_cases hb : b ∈ R
    · exact ⟨a, b, hv₀, hb, hab⟩
    · exact ih hb

private structure CactusData [Fintype V] [DecidableEq V] (D : Digraph V) (M : Finset (V × V))
    (S : Finset V) where
  rank : V → ℕ
  exitTarget : V → Option V
  rank_const : ∀ u w, w ∈ compOf M u → rank w = rank u
  rank_zero_iff : ∀ u, rank u = 0 ↔ (compOf M u ∩ S).Nonempty
  exit_adj : ∀ u w, exitTarget u = some w → D.Adj u w
  exit_rank_lt : ∀ u w, exitTarget u = some w → rank w < rank u
  exit_unique_in_comp : ∀ u₁ u₂ w₁ w₂, u₂ ∈ compOf M u₁ →
    exitTarget u₁ = some w₁ → exitTarget u₂ = some w₂ → u₁ = u₂
  exit_exists_of_rank_pos : ∀ u, 0 < rank u →
    ∃ u' ∈ compOf M u, ∃ w, exitTarget u' = some w
  exit_none_of_rank_zero : ∀ u, rank u = 0 → exitTarget u = none

private lemma exists_cactusData [Fintype V] [DecidableEq V] {D : Digraph V} {M : Finset (V × V)}
    {S : Finset V} (hM : IsSystemMatching D M) (hreach : IsOutputReachable D S) :
    Nonempty (CactusData D M S) := by
  classical
  let R₀ : Finset V := Finset.univ.filter fun u ↦ (compOf M u ∩ S).Nonempty
  have hSR₀ : S ⊆ R₀ := fun s hs ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨s, Finset.mem_inter.mpr ⟨self_mem_compOf M s, hs⟩⟩⟩
  suffices ∀ (k : ℕ) (R : Finset V) (rank : V → ℕ) (exitTarget : V → Option V),
      (Finset.univ \ R).card ≤ k →
      S ⊆ R →
      (∀ u ∈ R, compOf M u ⊆ R) →
      (∀ u ∈ R, ∀ w ∈ compOf M u, rank w = rank u) →
      (∀ u ∈ R, rank u = 0 ↔ (compOf M u ∩ S).Nonempty) →
      (∀ u, u ∉ R → exitTarget u = none) →
      (∀ u w, exitTarget u = some w → D.Adj u w) →
      (∀ u w, exitTarget u = some w → w ∈ R ∧ rank w < rank u) →
      (∀ u₁ ∈ R, ∀ u₂ ∈ compOf M u₁, ∀ w₁ w₂,
        exitTarget u₁ = some w₁ → exitTarget u₂ = some w₂ → u₁ = u₂) →
      (∀ u ∈ R, 0 < rank u → ∃ u' ∈ compOf M u, ∃ w, exitTarget u' = some w) →
      (∀ u ∈ R, rank u = 0 → exitTarget u = none) →
      Nonempty (CactusData D M S) by
    refine this (Finset.univ \ R₀).card R₀ (fun _ ↦ 0) (fun _ ↦ none) le_rfl hSR₀
      (fun u hu w hw ↦ by
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_univ w, compOf_eq_of_mem hM hw ▸ hu.2⟩)
      (fun _ _ _ _ ↦ rfl)
      (fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2])
      (fun _ _ ↦ rfl) (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
      (fun _ _ _ _ _ _ h ↦ by cases h) (fun _ _ h ↦ by omega) (fun _ _ _ ↦ rfl)
  intro k
  induction k with
  | zero =>
    intro R rank exitTarget hk _ _ hrc hrz _ headj hrlt huniq hex hnone
    have hRuniv : R = Finset.univ := by
      have hcard : (Finset.univ \ R).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact Finset.Subset.antisymm (Finset.subset_univ R) hcard
    have hmem : ∀ u : V, u ∈ R := fun u ↦ hRuniv ▸ Finset.mem_univ u
    exact ⟨{
      rank := rank
      exitTarget := exitTarget
      rank_const := fun u w hw ↦ hrc u (hmem u) w hw
      rank_zero_iff := fun u ↦ hrz u (hmem u)
      exit_adj := headj
      exit_rank_lt := fun u w h ↦ (hrlt u w h).2
      exit_unique_in_comp := fun u₁ u₂ w₁ w₂ h12 h1 h2 ↦ huniq u₁ (hmem u₁) u₂ h12 w₁ w₂ h1 h2
      exit_exists_of_rank_pos := fun u hp ↦ hex u (hmem u) hp
      exit_none_of_rank_zero := fun u hz ↦ hnone u (hmem u) hz
    }⟩
  | succ k ih =>
    intro R rank exitTarget hk hSR hRclosed hrc hrz hout headj hrlt huniq hex hnone
    by_cases hRuniv : R = Finset.univ
    · have h0 : (Finset.univ \ R).card ≤ k := by rw [hRuniv, Finset.sdiff_self]; simp
      exact ih R rank exitTarget h0 hSR hRclosed hrc hrz hout headj hrlt huniq hex hnone
    · have hne : (Finset.univ \ R).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hRuniv (Finset.Subset.antisymm (Finset.subset_univ R) hemp)
      obtain ⟨v₀, hv₀⟩ := hne
      have hv₀_not : v₀ ∉ R := (Finset.mem_sdiff.mp hv₀).2
      obtain ⟨u₀, w₀, hu₀_not, hw₀_R, hadj₀⟩ :=
        exists_exit_edge_of_outputReachable hreach hSR hv₀_not
      let K := compOf M u₀
      have hK_disj : ∀ z ∈ K, z ∉ R := fun z hz hzR ↦
        hu₀_not (hRclosed z hzR (compOf_eq_of_mem hM hz ▸ self_mem_compOf M u₀))
      have hK_unrooted : ¬ (K ∩ S).Nonempty := by
        rintro ⟨s, hs⟩
        rw [Finset.mem_inter] at hs
        exact hK_disj s hs.1 (hSR hs.2)
      let R' : Finset V := R ∪ K
      let maxR : ℕ := R.sup rank + 1
      have hlt_maxR : ∀ z ∈ R, rank z < maxR := fun z hz ↦
        Nat.lt_succ_of_le (Finset.le_sup (f := rank) hz)
      let rank' : V → ℕ := fun x ↦ if x ∈ K then maxR else rank x
      let exitTarget' : V → Option V := fun x ↦ if x = u₀ then some w₀ else exitTarget x
      have hk' : (Finset.univ \ R').card ≤ k := by
        have hss : Finset.univ \ R' ⊂ Finset.univ \ R := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff (subset_refl _) Finset.subset_union_left, fun h ↦ ?_⟩
          have hu₀_in : u₀ ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀_not⟩
          rw [← h] at hu₀_in
          exact (Finset.mem_sdiff.mp hu₀_in).2
            (Finset.mem_union_right R (self_mem_compOf M u₀))
        have hlt := Finset.card_lt_card hss; omega
      refine ih R' rank' exitTarget' hk' (hSR.trans Finset.subset_union_left)
        (fun u hu w hw ↦ ?_) (fun u hu w hw ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        (fun u w h ↦ ?_) (fun u w h ↦ ?_) (fun u₁ hu₁ u₂ h12 w₁ w₂ h1 h2 ↦ ?_)
        (fun u hu hp ↦ ?_) (fun u hu hz ↦ ?_)
      · rcases Finset.mem_union.mp hu with huR | huK
        · exact Finset.mem_union_left K (hRclosed u huR hw)
        · exact Finset.mem_union_right R (by rwa [compOf_eq_of_mem hM huK] at hw)
      · rcases Finset.mem_union.mp hu with huR | huK
        · have hwR : w ∈ R := hRclosed u huR hw
          simp [rank', show u ∉ K from fun h ↦ hK_disj u h huR,
            show w ∉ K from fun h ↦ hK_disj w h hwR, hrc u huR w hw]
        · have hwK : w ∈ K := by rwa [compOf_eq_of_mem hM huK] at hw
          simp [rank', huK, hwK]
      · rcases Finset.mem_union.mp hu with huR | huK
        · simp [rank', show u ∉ K from fun h ↦ hK_disj u h huR, hrz u huR]
        · have hne0 : maxR ≠ 0 := Nat.succ_ne_zero _
          simp only [rank', huK, ite_true, hne0, false_iff, compOf_eq_of_mem hM huK]
          exact hK_unrooted
      · have huR : u ∉ R := fun h ↦ hu (Finset.mem_union_left K h)
        have hu_ne : u ≠ u₀ := fun h ↦ hu (Finset.mem_union_right R (h ▸ self_mem_compOf M u₀))
        simp [exitTarget', hu_ne, hout u huR]
      · by_cases hu : u = u₀
        · subst hu; simp only [exitTarget', ite_true, Option.some.injEq] at h; exact h ▸ hadj₀
        · simp only [exitTarget', hu, ite_false] at h; exact headj u w h
      · by_cases hu : u = u₀
        · subst hu; simp only [exitTarget', ite_true, Option.some.injEq] at h; subst h
          refine ⟨Finset.mem_union_left K hw₀_R, ?_⟩
          have hw₀_notK : w₀ ∉ K := fun hK ↦ hK_disj w₀ hK hw₀_R
          have hu_K : u ∈ K := self_mem_compOf M u
          simp only [rank', hw₀_notK, hu_K, ite_false, ite_true]
          exact hlt_maxR w₀ hw₀_R
        · simp only [exitTarget', hu, ite_false] at h
          have huR : u ∈ R := by_contra fun hnot ↦ by rw [hout u hnot] at h; cases h
          obtain ⟨hwR, hlt⟩ := hrlt u w h
          refine ⟨Finset.mem_union_left K hwR, ?_⟩
          simp [rank', show u ∉ K from fun hK ↦ hK_disj u hK huR,
            show w ∉ K from fun hK ↦ hK_disj w hK hwR, hlt]
      · rcases Finset.mem_union.mp hu₁ with hu₁R | hu₁K
        · have hu₂R : u₂ ∈ R := hRclosed u₁ hu₁R h12
          have h1ne : u₁ ≠ u₀ := fun h ↦ hK_disj u₁ (h ▸ self_mem_compOf M u₀) hu₁R
          have h2ne : u₂ ≠ u₀ := fun h ↦ hK_disj u₂ (h ▸ self_mem_compOf M u₀) hu₂R
          simp only [exitTarget', h1ne, h2ne, ite_false] at h1 h2
          exact huniq u₁ hu₁R u₂ h12 w₁ w₂ h1 h2
        · have h1eq : u₁ = u₀ := by
            by_contra h1ne; simp only [exitTarget', h1ne, ite_false] at h1
            rw [hout u₁ (hK_disj u₁ hu₁K)] at h1; cases h1
          have hu₂K : u₂ ∈ K := by rwa [compOf_eq_of_mem hM hu₁K] at h12
          have h2eq : u₂ = u₀ := by
            by_contra h2ne; simp only [exitTarget', h2ne, ite_false] at h2
            rw [hout u₂ (hK_disj u₂ hu₂K)] at h2; cases h2
          exact h1eq.trans h2eq.symm
      · rcases Finset.mem_union.mp hu with huR | huK
        · simp only [rank', show u ∉ K from fun h ↦ hK_disj u h huR, ite_false] at hp
          obtain ⟨u', hu', w, hw⟩ := hex u huR hp
          have hu'R : u' ∈ R := hRclosed u huR hu'
          have hu'ne : u' ≠ u₀ := fun h ↦ hK_disj u' (h ▸ self_mem_compOf M u₀) hu'R
          exact ⟨u', hu', w, by simp [exitTarget', hu'ne, hw]⟩
        · exact ⟨u₀, compOf_eq_of_mem hM huK ▸ self_mem_compOf M u₀, w₀, by simp [exitTarget']⟩
      · rcases Finset.mem_union.mp hu with huR | huK
        · have hune : u ≠ u₀ := fun h ↦ hK_disj u (h ▸ self_mem_compOf M u₀) huR
          simp only [rank', show u ∉ K from fun h ↦ hK_disj u h huR, ite_false] at hz
          simp [exitTarget', hune, hnone u huR hz]
        · simp [rank', huK, maxR] at hz

/-- **Lin's Structural Observability Sufficiency Theorem over `ℝ`**: if every state vertex can reach
the sensor set `S` in `D` (`IsOutputReachable D S`) and `D` admits a maximum system matching whose
unmatched nodes lie in `S` (`IsStructurallyObservableByMatching D S`), then there exists a real
system matrix `A : Matrix V V ℝ` supported on `D` such that `(A, sensorIndicatorMatrix ℝ S)` is
Kalman observable (and hence also trajectory observable). -/
theorem exists_isObservable_of_isOutputReachable_of_isStructurallyObservableByMatching
    [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hreach : IsOutputReachable D S) (hobs : IsStructurallyObservableByMatching D S) :
    ∃ A : Matrix V V ℝ,
      HasStructureInvariance D A ∧ Matrix.IsObservable A (sensorIndicatorMatrix ℝ S) := by
  classical
  obtain ⟨M, hMmax, hunm⟩ := hobs
  have hM : IsSystemMatching D M := hMmax.1
  obtain ⟨cd⟩ := exists_cactusData hM hreach
  -- Assign each component `K : Finset V` a unique positive index `compIdx K ≥ 1`
  let compIdx : Finset V → ℕ := fun K ↦ (Fintype.equivFin (Finset V) K).1 + 1
  have hcompIdx_inj : Function.Injective compIdx := fun K₁ K₂ h ↦
    (Fintype.equivFin (Finset V)).injective (Fin.ext (Nat.succ.inj h))
  let isCycle : Finset V → Prop := fun K ↦ ∀ w ∈ K, w ∈ matchedPlus M
  by_cases hVempty : IsEmpty V
  · refine ⟨0, fun i ↦ hVempty.elim i, ?_⟩
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x _; ext i; exact hVempty.elim i
  let _ : Nonempty V := not_isEmpty_iff.mp hVempty
  let repOf : Finset V → V := fun K ↦ if h : K.Nonempty then h.choose else Classical.arbitrary V
  have hrep_mem : ∀ u : V, repOf (compOf M u) ∈ compOf M u := fun u ↦ by
    have hne : (compOf M u).Nonempty := ⟨u, self_mem_compOf M u⟩
    simpa [repOf, hne] using hne.choose_spec
  -- Edge weight on matching arc `(j, i) ∈ M`: on a cycle component `K`, the distinguished vertex
  -- `repOf K` carries `(compIdx K + 1) ^ K.card`, and all other matching edges carry `1`.
  let mWeight : V → ℝ := fun j ↦
    if isCycle (compOf M j) ∧ j = repOf (compOf M j) then
      ((compIdx (compOf M j) + 1 : ℕ) : ℝ) ^ (compOf M j).card
    else 1
  have hmWeight_pos : ∀ j : V, 0 < mWeight j := fun j ↦ by
    dsimp [mWeight]; split_ifs
    · exact pow_pos (by positivity) _
    · exact zero_lt_one
  -- Construct the real system matrix `A`
  let A : Matrix V V ℝ := Matrix.of fun i j ↦
    (if (j, i) ∈ M then mWeight j else 0) + (if cd.exitTarget j = some i then 1 else 0)
  have hA_struct : HasStructureInvariance D A := by
    intro i j hij
    dsimp [A] at hij
    by_cases h1 : (j, i) ∈ M
    · exact hM.adj_of_mem h1
    · by_cases h2 : cd.exitTarget j = some i
      · exact cd.exit_adj j i h2
      · simp [h1, h2] at hij
  refine ⟨A, hA_struct, ?_⟩
  rw [Matrix.isObservable_real_iff_pbh]
  intro lam v hv_ne hAv hCv
  -- Extract `∀ s ∈ S, v s = 0` from `hCv`
  have hvS : ∀ s ∈ S, v s = 0 := fun s hs ↦ by
    have h0 := congrFun hCv ⟨s, hs⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, sensorIndicatorMatrix_apply,
      Complex.coe_algebraMap, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single s] at h0
    · simpa using h0
    · intro j _ hj; simp [hj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ s))
  -- Helper: entrywise eigenvector equation at row `i`
  have hrow : ∀ i : V,
      (∑ j : V, (if (j, i) ∈ M then (mWeight j : ℂ) else 0) * v j) +
      (∑ j : V, (if cd.exitTarget j = some i then (1 : ℂ) else 0) * v j) = lam * v i := fun i ↦ by
    have hi := congrFun hAv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, A,
      Matrix.of_apply, Complex.coe_algebraMap] at hi
    rw [← hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [add_mul]
  -- Simplify the matching sum at row `i`
  have hmSum_matched : ∀ {j i : V}, (j, i) ∈ M →
      (∑ x : V, (if (x, i) ∈ M then (mWeight x : ℂ) else 0) * v x) = (mWeight j : ℂ) * v j := by
    intro j i hji
    rw [Finset.sum_eq_single j]
    · simp [hji]
    · intro x _ hne; have hnot : (x, i) ∉ M := fun hxi ↦ hne (hM.fst_eq_of_mem hxi hji)
      simp [hnot]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have hmSum_unmatched : ∀ {i : V}, i ∈ unmatchedMinus M →
      (∑ x : V, (if (x, i) ∈ M then (mWeight x : ℂ) else 0) * v x) = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hnot : (x, i) ∉ M := fun hxi ↦ mem_unmatchedMinus.mp hi (mem_matchedMinus.mpr ⟨x, hxi⟩)
    simp [hnot]
  -- Pure internal component lemma: if all exit edges into `K = compOf M u` carry value `0`,
  -- then either `v|_K = 0` or `K` is a cycle with `‖lam‖ = compIdx K + 1` and `∀ x ∈ K, v x ≠ 0`.
  have hpure : ∀ u : V,
      (∀ x : V, ∀ w ∈ compOf M u, cd.exitTarget x = some w → v x = 0) →
      (∀ w ∈ compOf M u, v w = 0) ∨
        (isCycle (compOf M u) ∧ ‖lam‖ = ((compIdx (compOf M u) + 1 : ℕ) : ℝ) ∧
          ∀ w ∈ compOf M u, v w ≠ 0) := by
    intro u hzero_in
    have hexit0 : ∀ w ∈ compOf M u,
        (∑ j : V, (if cd.exitTarget j = some w then (1 : ℂ) else 0) * v j) = 0 := by
      intro w hw
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h
      · rw [hzero_in j w hw h, mul_zero]
      · exact zero_mul _
    by_cases hcyc : isCycle (compOf M u)
    · -- Cycle case: enumerate from `c₀ = repOf (compOf M u)`
      let K := compOf M u
      let c₀ := repOf K
      have hc₀K : c₀ ∈ K := hrep_mem u
      have hKeq : compOf M c₀ = K := compOf_eq_of_mem hM hc₀K
      have hcyc₀ : ∀ w ∈ compOf M c₀, w ∈ matchedPlus M := fun w hw ↦
        hcyc w (by simpa [K, hKeq] using hw)
      obtain ⟨p, hp_pos, hp_card, hp_per, hp_mem, hp_inj, hp_surj⟩ := isCycle_periodic hM hcyc₀
      have hcardK : p = K.card := by rwa [hKeq] at hp_card
      let c : ℕ → V := fun r ↦ (mStep M)^[r] c₀
      have hc_mem : ∀ r < p, c r ∈ K := fun r hr ↦ hKeq ▸ hp_mem r hr
      have hc_edge : ∀ r < p, (c r, c (r + 1)) ∈ M := fun r hr ↦ by
        rw [show c (r + 1) = mStep M (c r) from Function.iterate_succ_apply' _ _ _]
        exact mStep_mem (hcyc (c r) (hc_mem r hr))
      have hc_eq : ∀ r < p, (mWeight (c r) : ℂ) * v (c r) = lam * v (c (r + 1)) := fun r hr ↦ by
        have hcr1 : c (r + 1) ∈ K := by
          by_cases hr1 : r + 1 = p
          · rw [show c (r + 1) = c₀ by simpa [c, hr1] using hp_per]; exact hc₀K
          · exact hc_mem (r + 1) (by omega)
        have hrw := hrow (c (r + 1))
        rw [hmSum_matched (hc_edge r hr), hexit0 _ hcr1, add_zero] at hrw
        exact hrw
      -- Express `lam^r * v (c r)` in terms of `v c₀` (for `1 ≤ r ≤ p`)
      let W : ℂ := ((compIdx K + 1 : ℕ) : ℂ) ^ K.card
      have hmW₀ : (mWeight (c 0) : ℂ) = W := by
        have hc0 : c 0 = c₀ := rfl
        have hK0 : compOf M c₀ = K := hKeq
        dsimp [mWeight, W]
        rw [hc0, hK0, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hcyc, rfl⟩))]
        norm_cast
      have hmW_pos : ∀ r, 0 < r → r < p → (mWeight (c r) : ℂ) = 1 := fun r hr0 hrp ↦ by
        have hne : c r ≠ c₀ := fun h ↦
          Nat.ne_of_gt hr0 (hp_inj r hrp 0 hp_pos (by simpa [c] using h))
        have hKr : compOf M (c r) = K := compOf_eq_of_mem hM (hc_mem r hrp)
        simp [mWeight, hKr, c₀, hne]
      have hpow_rel : ∀ r, 1 ≤ r → r ≤ p → lam ^ r * v (c r) = W * v c₀ := by
        intro r hr1 hrp
        induction r with
        | zero => omega
        | succ r ih =>
          cases r with
          | zero =>
            have h0 := hc_eq 0 hp_pos
            rw [hmW₀] at h0
            simpa [c] using h0.symm
          | succ r =>
            have hrp' : r + 1 < p := by omega
            have hstep := hc_eq (r + 1) hrp'
            rw [hmW_pos (r + 1) (by omega) hrp', one_mul] at hstep
            calc lam ^ (r + 2) * v (c (r + 2))
                = lam ^ (r + 1) * (lam * v (c (r + 2))) := by ring
              _ = lam ^ (r + 1) * v (c (r + 1)) := by rw [← hstep]
              _ = W * v c₀ := ih (by omega) (by omega)
      have hfull := hpow_rel p hp_pos le_rfl
      rw [show c p = c₀ from hp_per] at hfull
      by_cases hvc₀ : v c₀ = 0
      · left
        intro w hw
        obtain ⟨r, hrp, rfl⟩ := hp_surj w (hKeq.symm ▸ hw)
        cases r with
        | zero => exact hvc₀
        | succ r =>
          have hrel := hpow_rel (r + 1) (by omega) (le_of_lt hrp)
          rw [hvc₀, mul_zero] at hrel
          by_cases hlam0 : lam = 0
          · -- If `lam = 0`, walk backwards from `c p = c₀`
            have hback : ∀ k < p, v (c k) = 0 := fun k hk ↦ by
              have he := hc_eq k hk; rw [hlam0, zero_mul] at he
              have hne : (mWeight (c k) : ℂ) ≠ 0 := by
                exact_mod_cast ne_of_gt (hmWeight_pos (c k))
              exact (mul_eq_zero.mp he).resolve_left hne
            exact hback (r + 1) hrp
          · exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero _ hlam0)
      · right
        have hlam_pow : lam ^ p = W := mul_right_cancel₀ hvc₀ hfull
        have hnorm_pow : ‖lam‖ ^ p = ((compIdx K + 1 : ℕ) : ℝ) ^ p := by
          have h1 := congrArg norm hlam_pow
          rw [norm_pow, hcardK] at h1
          have hWnorm : ‖W‖ = ((compIdx K + 1 : ℕ) : ℝ) ^ K.card := by
            dsimp [W]; rw [norm_pow, Complex.norm_natCast]
          rw [hWnorm, ← hcardK] at h1
          exact h1
        have hnorm : ‖lam‖ = ((compIdx K + 1 : ℕ) : ℝ) := by
          have hnonneg₁ : (0 : ℝ) ≤ ‖lam‖ := norm_nonneg lam
          have hnonneg₂ : (0 : ℝ) ≤ ((compIdx K + 1 : ℕ) : ℝ) := by positivity
          exact (pow_left_inj₀ hnonneg₁ hnonneg₂ (Nat.ne_of_gt hp_pos)).mp hnorm_pow
        have hlam_ne : lam ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hnorm
          have hpos : (0 : ℝ) < ((compIdx K + 1 : ℕ) : ℝ) := by positivity
          linarith
        refine ⟨hcyc, hnorm, fun w hw ↦ ?_⟩
        obtain ⟨r, hrp, rfl⟩ := hp_surj w (hKeq.symm ▸ hw)
        cases r with
        | zero => exact hvc₀
        | succ r =>
          intro hvr0
          have hrel := hpow_rel (r + 1) (by omega) (le_of_lt hrp)
          rw [hvr0, mul_zero] at hrel
          have hWne : W ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
          exact hWne ((mul_eq_zero.mp hrel.symm).resolve_right hvc₀)
    · -- Stem case: there exists `s ∈ compOf M u ∩ unmatchedPlus M`, hence `s ∈ S`
      left
      simp only [isCycle, not_forall] at hcyc
      obtain ⟨s, hsK, hs_unm⟩ := hcyc
      have hs_unm' : s ∈ unmatchedPlus M := mem_unmatchedPlus.mpr hs_unm
      have hsS : s ∈ S := hunm hs_unm'
      have hreach_s : ∀ w ∈ compOf M u, mReach M w s := fun w hw ↦
        stem_reaches_unmatched hM hs_unm' hsK hw
      by_cases hlam0 : lam = 0
      · intro w hw
        by_cases hwm : w ∈ matchedPlus M
        · obtain ⟨y, hwy⟩ := mem_matchedPlus.mp hwm
          have hyK : y ∈ compOf M u :=
            (compOf_eq_of_mem hM hw ▸ compOf_eq_of_mem_matching hM hwy) ▸ self_mem_compOf M y
          have hrw := hrow y
          rw [hmSum_matched hwy, hexit0 y hyK, add_zero, hlam0, zero_mul] at hrw
          have hne : (mWeight w : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hmWeight_pos w)
          exact (mul_eq_zero.mp hrw).resolve_left hne
        · have hwS : w ∈ S := hunm (mem_unmatchedPlus.mpr hwm)
          exact hvS w hwS
      · -- `lam ≠ 0`: induct on `{z ∈ compOf M u | mReach M z w}.card`
        suffices ∀ n : ℕ, ∀ w ∈ compOf M u,
            ((compOf M u).filter fun z ↦ mReach M z w).card ≤ n → v w = 0 from
          fun w hw ↦ this (compOf M u).card w hw (Finset.card_filter_le _ _)
        intro n
        induction n with
        | zero =>
          intro w hw hcard
          have hself : w ∈ (compOf M u).filter fun z ↦ mReach M z w :=
            Finset.mem_filter.mpr ⟨hw, .refl⟩
          have hpos := Finset.card_pos.mpr ⟨w, hself⟩; omega
        | succ n ih =>
          intro w hw hcard
          by_cases hwm : w ∈ matchedMinus M
          · obtain ⟨x, hxw⟩ := mem_matchedMinus.mp hwm
            have hxK : x ∈ compOf M u :=
              (compOf_eq_of_mem hM hw ▸ (compOf_eq_of_mem_matching hM hxw).symm) ▸
                self_mem_compOf M x
            have hnot_wx : ¬ mReach M w x :=
              stem_acyclic hM hs_unm' (hreach_s u (self_mem_compOf M u)) hxK hxw
            have hss : ((compOf M u).filter fun z ↦ mReach M z x) ⊂
                ((compOf M u).filter fun z ↦ mReach M z w) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
              · rw [Finset.mem_filter] at hz ⊢
                exact ⟨hz.1, hz.2.tail hxw⟩
              · have hw_in : w ∈ (compOf M u).filter fun z ↦ mReach M z w :=
                  Finset.mem_filter.mpr ⟨hw, .refl⟩
                rw [← heq, Finset.mem_filter] at hw_in
                exact hnot_wx hw_in.2
            have hx_card : ((compOf M u).filter fun z ↦ mReach M z x).card ≤ n := by
              have hlt := Finset.card_lt_card hss; omega
            have hvx : v x = 0 := ih x hxK hx_card
            have hrw := hrow w
            rw [hmSum_matched hxw, hexit0 w hw, hvx, mul_zero, add_zero] at hrw
            exact (mul_eq_zero.mp hrw.symm).resolve_left hlam0
          · have hrw := hrow w
            rw [hmSum_unmatched (mem_unmatchedMinus.mpr hwm), hexit0 w hw, add_zero] at hrw
            exact (mul_eq_zero.mp hrw.symm).resolve_left hlam0
  -- Find a vertex `u*` with `v u* ≠ 0` of maximum `cd.rank`
  have hact_ne : (Finset.univ.filter fun u : V ↦ v u ≠ 0).Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    apply hv_ne; ext u; by_contra hvu
    exact Finset.notMem_empty u (hnot ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩)
  obtain ⟨uStar, huStar_mem, huStar_max⟩ :=
    (Finset.univ.filter fun u : V ↦ v u ≠ 0).exists_max_image cd.rank hact_ne
  have hvuStar : v uStar ≠ 0 := (Finset.mem_filter.mp huStar_mem).2
  have huStar_no_in : ∀ x : V, ∀ w ∈ compOf M uStar, cd.exitTarget x = some w → v x = 0 := by
    intro x w hw hxw
    by_contra hvx
    have hle := huStar_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx⟩)
    have hlt := cd.exit_rank_lt x w hxw
    rw [cd.rank_const uStar w hw] at hlt; omega
  have hpureStar := hpure uStar huStar_no_in
  have hStar_info : isCycle (compOf M uStar) ∧
      ‖lam‖ = ((compIdx (compOf M uStar) + 1 : ℕ) : ℝ) ∧
      ∀ w ∈ compOf M uStar, v w ≠ 0 :=
    hpureStar.resolve_left fun h0 ↦ hvuStar (h0 uStar (self_mem_compOf M uStar))
  obtain ⟨_, hlam_norm, hStar_nz⟩ := hStar_info
  have hlam_ne : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlam_norm
    have hpos : (0 : ℝ) < ((compIdx (compOf M uStar) + 1 : ℕ) : ℝ) := by positivity
    linarith
  -- Define vertex-level component exit relation `compStep u₁ u₂`
  let compStep : V → V → Prop := fun u₁ u₂ ↦
    ∃ a ∈ compOf M u₁, ∃ b ∈ compOf M u₂, cd.exitTarget a = some b
  let onChain : V → Prop := fun u ↦ u ∈ compOf M uStar ∨ TransGen compStep uStar u
  have hcompStep_congr : ∀ {u₁ u₁' u₂ u₂' : V},
      u₁' ∈ compOf M u₁ → u₂' ∈ compOf M u₂ → (compStep u₁ u₂ ↔ compStep u₁' u₂') := by
    intro u₁ u₁' u₂ u₂' h1 h2
    simp only [compStep, compOf_eq_of_mem hM h1, compOf_eq_of_mem hM h2]
  have hcompStep_rank : ∀ {u₁ u₂ : V}, compStep u₁ u₂ → cd.rank u₂ < cd.rank u₁ := by
    rintro u₁ u₂ ⟨a, ha, b, hb, hab⟩
    have hlt := cd.exit_rank_lt a b hab
    rwa [cd.rank_const u₁ a ha, cd.rank_const u₂ b hb] at hlt
  have hcompStep_det : ∀ {u₁ u₂ u₂' : V},
      compStep u₁ u₂ → compStep u₁ u₂' → compOf M u₂ = compOf M u₂' := by
    rintro u₁ u₂ u₂' ⟨a, ha, b, hb, hab⟩ ⟨a', ha', b', hb', hab'⟩
    have ha'_in : a' ∈ compOf M a := compOf_eq_of_mem hM ha ▸ ha'
    have haeq : a = a' := cd.exit_unique_in_comp a a' b b' ha'_in hab hab'
    subst haeq
    have hbeq : b = b' := Option.some.inj (hab.symm.trans hab')
    subst hbeq
    rw [← compOf_eq_of_mem hM hb, ← compOf_eq_of_mem hM hb']
  have htrans_rank : ∀ {u₁ u₂ : V}, TransGen compStep u₁ u₂ → cd.rank u₂ < cd.rank u₁ := by
    intro u₁ u₂ h
    induction h with
    | single hstep => exact hcompStep_rank hstep
    | tail _ hstep ih => exact lt_trans (hcompStep_rank hstep) ih
  have honChain_congr : ∀ {u u' : V}, u' ∈ compOf M u → (onChain u ↔ onChain u') := by
    have hdir : ∀ a b : V, b ∈ compOf M a → onChain a → onChain b := by
      intro a b hab ha
      rcases ha with ha | ha
      · exact .inl (compOf_eq_of_mem hM ha ▸ hab)
      · right
        cases ha with
        | single hstep =>
          exact TransGen.single ((hcompStep_congr (self_mem_compOf M uStar) hab).mp hstep)
        | @tail y _ h1 h2 =>
          exact h1.tail ((hcompStep_congr (self_mem_compOf M y) hab).mp h2)
    intro u u' hu'
    exact ⟨hdir u u' hu', hdir u' u (compOf_eq_of_mem hM hu' ▸ self_mem_compOf M u)⟩
  have honChain_step : ∀ {u w : V}, onChain u → compStep u w → onChain w := by
    intro u w hu hstep
    rcases hu with hu | hu
    · exact .inr (TransGen.single ((hcompStep_congr hu (self_mem_compOf M w)).mpr hstep))
    · exact .inr (hu.tail hstep)
  -- Sublemma A: Every component not on `onChain` has `v = 0`.
  have hzero_offChain : ∀ u : V, ¬ onChain u → ∀ w ∈ compOf M u, v w = 0 := by
    let maxRk : ℕ := Finset.univ.sup cd.rank
    suffices ∀ (k : ℕ) (u : V), maxRk - cd.rank u ≤ k → ¬ onChain u →
        ∀ w ∈ compOf M u, v w = 0 from
      fun u hu ↦ this (maxRk - cd.rank u) u le_rfl hu
    intro k
    induction k with
    | zero =>
      intro u hk hnot
      have hno_in : ∀ x : V, ∀ w ∈ compOf M u, cd.exitTarget x = some w → v x = 0 := by
        intro x w hw hxw
        have hlt := cd.exit_rank_lt x w hxw
        rw [cd.rank_const u w hw] at hlt
        have hle : cd.rank x ≤ maxRk := Finset.le_sup (f := cd.rank) (Finset.mem_univ x)
        omega
      rcases hpure u hno_in with h0 | ⟨_, hnorm_u, _⟩
      · exact h0
      · exfalso
        have heq_nat : compIdx (compOf M u) + 1 = compIdx (compOf M uStar) + 1 := by
          exact_mod_cast hnorm_u.symm.trans hlam_norm
        have hKeq : compOf M u = compOf M uStar := hcompIdx_inj (Nat.succ.inj heq_nat)
        exact hnot (.inl (hKeq ▸ self_mem_compOf M u))
    | succ k ih =>
      intro u hk hnot
      have hno_in : ∀ x : V, ∀ w ∈ compOf M u, cd.exitTarget x = some w → v x = 0 := by
        intro x w hw hxw
        have hstep : compStep x u := ⟨x, self_mem_compOf M x, w, hw, hxw⟩
        have hlt : cd.rank u < cd.rank x := hcompStep_rank hstep
        have hnotx : ¬ onChain x := fun hx ↦ hnot (honChain_step hx hstep)
        have hkx : maxRk - cd.rank x ≤ k := by omega
        exact ih x hkx hnotx x (self_mem_compOf M x)
      rcases hpure u hno_in with h0 | ⟨_, hnorm_u, _⟩
      · exact h0
      · exfalso
        have heq_nat : compIdx (compOf M u) + 1 = compIdx (compOf M uStar) + 1 := by
          exact_mod_cast hnorm_u.symm.trans hlam_norm
        have hKeq : compOf M u = compOf M uStar := hcompIdx_inj (Nat.succ.inj heq_nat)
        exact hnot (.inl (hKeq ▸ self_mem_compOf M u))
  -- Sublemma B: Unique chain predecessor. If `onChain u₁` and `compStep u₁ u₂`, then any other
  -- component exiting into `compOf M u₂` is off-chain, hence has `v = 0`.
  have htg_head : ∀ {a c : V}, TransGen compStep a c →
      compStep a c ∨ ∃ d, compStep a d ∧ TransGen compStep d c := by
    intro a c hac
    induction hac with
    | single h => exact .inl h
    | tail _ hstep ih =>
      rcases ih with h | ⟨d, had, hdc⟩
      · exact .inr ⟨_, h, TransGen.single hstep⟩
      · exact .inr ⟨d, had, hdc.tail hstep⟩
  have htrans_after : ∀ {a b c : V}, TransGen compStep a c → compStep a b →
      c ∈ compOf M b ∨ TransGen compStep b c := by
    intro a b c hac hab
    rcases htg_head hac with hstep | ⟨d, had, hdc⟩
    · left; exact (hcompStep_det hstep hab) ▸ self_mem_compOf M c
    · right
      have hdb : d ∈ compOf M b := (hcompStep_det had hab) ▸ self_mem_compOf M d
      rcases htg_head hdc with hstep | ⟨e, hde, hec⟩
      · exact TransGen.single ((hcompStep_congr hdb (self_mem_compOf M c)).mpr hstep)
      · exact TransGen.head ((hcompStep_congr hdb (self_mem_compOf M e)).mpr hde) hec
  have hchain_trich : ∀ {u₁ u₂ : V}, onChain u₁ → onChain u₂ →
      u₂ ∈ compOf M u₁ ∨ TransGen compStep u₁ u₂ ∨ TransGen compStep u₂ u₁ := by
    intro u₁ u₂ h₁ h₂
    rcases h₁ with h₁ | h₁
    · rcases h₂ with h₂ | h₂
      · exact .inl (compOf_eq_of_mem hM h₁ ▸ h₂)
      · right; left
        rcases htg_head h₂ with hstep | ⟨y, hxy, hyz⟩
        · exact TransGen.single ((hcompStep_congr h₁ (self_mem_compOf M u₂)).mp hstep)
        · exact TransGen.head ((hcompStep_congr h₁ (self_mem_compOf M y)).mp hxy) hyz
    · induction h₁ with
      | single hstep =>
        rcases h₂ with h₂ | h₂
        · right; right
          exact TransGen.single ((hcompStep_congr h₂ (self_mem_compOf M _)).mp hstep)
        · rcases htrans_after h₂ hstep with hmem | htr
          · exact .inl hmem
          · exact .inr (.inl htr)
      | @tail y z h1 hstep ih =>
        rcases ih with hmem | htr | htr
        · right; right
          exact TransGen.single ((hcompStep_congr hmem (self_mem_compOf M z)).mp hstep)
        · rcases htrans_after htr hstep with hmem' | htr'
          · exact .inl hmem'
          · exact .inr (.inl htr')
        · right; right; exact htr.tail hstep
  have hunique_chain_in : ∀ {u₁ u₂ x w : V}, onChain u₁ → compStep u₁ u₂ →
      w ∈ compOf M u₂ → cd.exitTarget x = some w → x ∉ compOf M u₁ → v x = 0 := by
    intro u₁ u₂ x w hu₁ hstep hw hxw hxnot
    apply hzero_offChain x _ x (self_mem_compOf M x)
    intro hxon
    have hxstep : compStep x u₂ := ⟨x, self_mem_compOf M x, w, hw, hxw⟩
    rcases hchain_trich hu₁ hxon with hmem | htr | htr
    · exact hxnot hmem
    · rcases htrans_after htr hstep with hx₂ | htr'
      · have hlt := hcompStep_rank hxstep
        rw [cd.rank_const u₂ x hx₂] at hlt; exact lt_irrefl _ hlt
      · have hlt1 := hcompStep_rank hxstep
        have hlt2 := htrans_rank htr'; omega
    · rcases htrans_after htr hxstep with hu₂ | htr'
      · have hlt := hcompStep_rank hstep
        rw [cd.rank_const u₂ u₁ hu₂] at hlt; exact lt_irrefl _ hlt
      · have hlt1 := hcompStep_rank hstep
        have hlt2 := htrans_rank htr'; omega
  -- Sublemma C: Nonzero propagation down `onChain` reaches a sensor `s ∈ S`,
  -- contradicting `v s = 0`.
  have hprop : ∀ (k : ℕ) (u : V), cd.rank u ≤ k → onChain u →
      (∀ w ∈ compOf M u, v w ≠ 0) → False := by
    intro k
    induction k with
    | zero =>
      intro u hk _ hnz
      have hrk0 : cd.rank u = 0 := Nat.eq_zero_of_le_zero hk
      obtain ⟨s, hs⟩ := (cd.rank_zero_iff u).mp hrk0
      rw [Finset.mem_inter] at hs
      exact hnz s hs.1 (hvS s hs.2)
    | succ k ih =>
      intro u hk hon hnz
      by_cases hrk0 : cd.rank u = 0
      · obtain ⟨s, hs⟩ := (cd.rank_zero_iff u).mp hrk0
        rw [Finset.mem_inter] at hs
        exact hnz s hs.1 (hvS s hs.2)
      · obtain ⟨u₁, hu₁_comp, w₁, hu₁_exit⟩ :=
          cd.exit_exists_of_rank_pos u (Nat.pos_of_ne_zero hrk0)
        have hvu₁ : v u₁ ≠ 0 := hnz u₁ hu₁_comp
        have hstep : compStep u w₁ := ⟨u₁, hu₁_comp, w₁, self_mem_compOf M w₁, hu₁_exit⟩
        have hw₁_on : onChain w₁ := honChain_step hon hstep
        have hw₁_rk : cd.rank w₁ ≤ k := by have hlt := hcompStep_rank hstep; omega
        -- Exit sum at every `w ∈ compOf M w₁`
        have hexit_at : ∀ w ∈ compOf M w₁,
            (∑ j : V, (if cd.exitTarget j = some w then (1 : ℂ) else 0) * v j) =
              if w = w₁ then v u₁ else 0 := by
          intro w hw
          have hother : ∀ j : V, j ≠ u₁ →
              (if cd.exitTarget j = some w then (1 : ℂ) else 0) * v j = 0 := by
            intro j hjne
            split_ifs with hjw
            · by_cases hj_comp : j ∈ compOf M u
              · exfalso
                have hj_in : j ∈ compOf M u₁ := compOf_eq_of_mem hM hu₁_comp ▸ hj_comp
                exact hjne (cd.exit_unique_in_comp u₁ j w₁ w hj_in hu₁_exit hjw).symm
              · rw [hunique_chain_in hon hstep hw hjw hj_comp, mul_zero]
            · exact zero_mul _
          rw [Finset.sum_eq_single u₁ (fun j _ hjne ↦ hother j hjne)
            (fun h ↦ False.elim (h (Finset.mem_univ u₁)))]
          by_cases hww₁ : w = w₁
          · subst hww₁; simp [hu₁_exit]
          · have hne : cd.exitTarget u₁ ≠ some w := by
              rw [hu₁_exit]; intro h; exact hww₁ (Option.some.inj h).symm
            simp [hww₁, hne]
        by_cases hcyc : isCycle (compOf M w₁)
        · -- Cycle case on `K = compOf M w₁` enumerated starting at `w₁`
          let K := compOf M w₁
          obtain ⟨p, hp_pos, hp_card, hp_per, hp_mem, hp_inj, hp_surj⟩ := isCycle_periodic hM hcyc
          let c : ℕ → V := fun r ↦ (mStep M)^[r] w₁
          have hc_mem : ∀ r < p, c r ∈ K := fun r hr ↦ hp_mem r hr
          have hc_edge : ∀ r < p, (c r, c (r + 1)) ∈ M := fun r hr ↦ by
            rw [show c (r + 1) = mStep M (c r) from Function.iterate_succ_apply' _ _ _]
            exact mStep_mem (hcyc (c r) (hc_mem r hr))
          have hc_ne_w₁ : ∀ r, 0 < r → r < p → c r ≠ w₁ := fun r hr0 hrp h ↦
            Nat.ne_of_gt hr0 (hp_inj r hrp 0 hp_pos (by simpa [c] using h))
          let P : ℕ → ℂ := fun r ↦ ∏ q ∈ Finset.range r, (mWeight (c q) : ℂ)
          have hP_ne : ∀ r, P r ≠ 0 := fun r ↦
            Finset.prod_ne_zero_iff.mpr fun q _ ↦ by exact_mod_cast ne_of_gt (hmWeight_pos (c q))
          have hpow_rel : ∀ r < p, lam ^ r * v (c r) = P r * v w₁ := by
            intro r hrp
            induction r with
            | zero => simp [P, c]
            | succ r ih =>
              have hrp' : r < p := by omega
              have hcr1_mem : c (r + 1) ∈ K := hc_mem (r + 1) hrp
              have hcr1_ne : c (r + 1) ≠ w₁ := hc_ne_w₁ (r + 1) (by omega) hrp
              have hrw := hrow (c (r + 1))
              rw [hmSum_matched (hc_edge r hrp'), hexit_at _ hcr1_mem,
                ite_eq_right_iff.mpr (fun h ↦ False.elim (hcr1_ne h)), add_zero] at hrw
              calc lam ^ (r + 1) * v (c (r + 1))
                  = lam ^ r * (lam * v (c (r + 1))) := by ring
                _ = lam ^ r * ((mWeight (c r) : ℂ) * v (c r)) := by rw [← hrw]
                _ = (mWeight (c r) : ℂ) * (lam ^ r * v (c r)) := by ring
                _ = (mWeight (c r) : ℂ) * (P r * v w₁) := by rw [ih hrp']
                _ = P (r + 1) * v w₁ := by
                    dsimp [P]; rw [Finset.prod_range_succ]; ring
          -- Equation at `c p = w₁`
          have hlast_edge : (c (p - 1), w₁) ∈ M := by
            have h := hc_edge (p - 1) (by omega)
            rwa [Nat.sub_add_cancel hp_pos, show c p = w₁ from hp_per] at h
          have hrw₀ := hrow w₁
          rw [hmSum_matched hlast_edge, hexit_at w₁ (self_mem_compOf M w₁),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at hrw₀
          have hvw₁_ne : v w₁ ≠ 0 := by
            intro hv0
            have hmul := congrArg (fun z ↦ lam ^ (p - 1) * z) hrw₀
            have hrel_last := hpow_rel (p - 1) (by omega)
            rw [hv0, mul_zero] at hmul hrel_last
            have hzero_term : lam ^ (p - 1) * ((mWeight (c (p - 1)) : ℂ) * v (c (p - 1))) = 0 := by
              calc lam ^ (p - 1) * ((mWeight (c (p - 1)) : ℂ) * v (c (p - 1)))
                  = (mWeight (c (p - 1)) : ℂ) * (lam ^ (p - 1) * v (c (p - 1))) := by ring
                _ = 0 := by rw [hrel_last, mul_zero]
            rw [mul_add, hzero_term, zero_add, mul_zero] at hmul
            exact (mul_eq_zero.mp hmul).elim (pow_ne_zero _ hlam_ne) hvu₁
          refine ih w₁ hw₁_rk hw₁_on fun w hw ↦ ?_
          obtain ⟨r, hrp, rfl⟩ := hp_surj w hw
          intro hvr0
          have hrel := hpow_rel r hrp
          rw [hvr0, mul_zero] at hrel
          exact (mul_eq_zero.mp hrel.symm).elim (hP_ne r) hvw₁_ne
        · -- Stem case on `compOf M w₁`: nonzero propagates to stem endpoint `s ∈ S`!
          simp only [isCycle, not_forall] at hcyc
          obtain ⟨s, hsK, hs_unm⟩ := hcyc
          have hs_unm' : s ∈ unmatchedPlus M := mem_unmatchedPlus.mpr hs_unm
          have hsS : s ∈ S := hunm hs_unm'
          have hreach_s : ∀ w ∈ compOf M w₁, mReach M w s := fun w hw ↦
            stem_reaches_unmatched hM hs_unm' hsK hw
          -- Before `w₁`: `v = 0`
          have hpre_zero : ∀ w ∈ compOf M w₁, ¬ mReach M w₁ w → v w = 0 := by
            suffices ∀ n : ℕ, ∀ w ∈ compOf M w₁, ¬ mReach M w₁ w →
                ((compOf M w₁).filter fun z ↦ mReach M z w).card ≤ n → v w = 0 from
              fun w hw hnot ↦ this (compOf M w₁).card w hw hnot (Finset.card_filter_le _ _)
            intro n
            induction n with
            | zero =>
              intro w hw _ hcard
              have hpos : 0 < ((compOf M w₁).filter fun z ↦ mReach M z w).card :=
                Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ReflTransGen.refl⟩⟩
              omega
            | succ n ih' =>
              intro w hw hnot hcard
              have hne_w₁ : w ≠ w₁ := fun h ↦ hnot (h ▸ ReflTransGen.refl)
              by_cases hwm : w ∈ matchedMinus M
              · obtain ⟨x, hxw⟩ := mem_matchedMinus.mp hwm
                have hxK : x ∈ compOf M w₁ :=
                  (compOf_eq_of_mem hM hw ▸ (compOf_eq_of_mem_matching hM hxw).symm) ▸
                    self_mem_compOf M x
                have hnot_x : ¬ mReach M w₁ x := fun h ↦ hnot (h.tail hxw)
                have hnot_wx : ¬ mReach M w x :=
                  stem_acyclic hM hs_unm' (hreach_s w₁ (self_mem_compOf M w₁)) hxK hxw
                have hss : ((compOf M w₁).filter fun z ↦ mReach M z x) ⊂
                    ((compOf M w₁).filter fun z ↦ mReach M z w) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
                  · rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.tail hxw⟩
                  · have hw_in : w ∈ (compOf M w₁).filter fun z ↦ mReach M z w :=
                      Finset.mem_filter.mpr ⟨hw, .refl⟩
                    rw [← heq, Finset.mem_filter] at hw_in; exact hnot_wx hw_in.2
                have hvx : v x = 0 := ih' x hxK hnot_x (by have := Finset.card_lt_card hss; omega)
                have hrw := hrow w
                rw [hmSum_matched hxw, hexit_at w hw,
                  ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_w₁ h)), hvx, mul_zero, add_zero]
                  at hrw
                exact (mul_eq_zero.mp hrw.symm).resolve_left hlam_ne
              · have hrw := hrow w
                rw [hmSum_unmatched (mem_unmatchedMinus.mpr hwm), hexit_at w hw,
                  ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_w₁ h)), add_zero] at hrw
                exact (mul_eq_zero.mp hrw.symm).resolve_left hlam_ne
          -- At `w₁`: `v w₁ ≠ 0`
          have hvw₁_ne : v w₁ ≠ 0 := by
            have hrw := hrow w₁
            rw [hexit_at w₁ (self_mem_compOf M w₁),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at hrw
            have hm0 : (∑ x : V, (if (x, w₁) ∈ M then (mWeight x : ℂ) else 0) * v x) = 0 := by
              by_cases hwm : w₁ ∈ matchedMinus M
              · obtain ⟨x, hxw₁⟩ := mem_matchedMinus.mp hwm
                have hxK : x ∈ compOf M w₁ :=
                  (compOf_eq_of_mem_matching hM hxw₁).symm ▸ self_mem_compOf M x
                have hnot_x : ¬ mReach M w₁ x :=
                  stem_acyclic hM hs_unm' (hreach_s w₁ (self_mem_compOf M w₁)) hxK hxw₁
                rw [hmSum_matched hxw₁, hpre_zero x hxK hnot_x, mul_zero]
              · exact hmSum_unmatched (mem_unmatchedMinus.mpr hwm)
            rw [hm0, zero_add] at hrw
            intro hv0; rw [hv0, mul_zero] at hrw; exact hvu₁ hrw
          -- Forward along `mReach M w₁ w`: `v w ≠ 0`
          have hfwd_ne : ∀ w, mReach M w₁ w → v w ≠ 0 := by
            intro w hreach_w
            induction hreach_w with
            | refl => exact hvw₁_ne
            | @tail x y hreach_x hxy ih' =>
              have hxK : x ∈ compOf M w₁ := mem_compOf.mpr (.inl hreach_x)
              have hyK : y ∈ compOf M w₁ := mem_compOf.mpr (.inl (hreach_x.tail hxy))
              have hy_ne : y ≠ w₁ := fun h ↦
                stem_acyclic hM hs_unm' (hreach_s w₁ (self_mem_compOf M w₁)) hxK hxy
                  (h ▸ hreach_x)
              have hrw := hrow y
              rw [hmSum_matched hxy, hexit_at y hyK,
                ite_eq_right_iff.mpr (fun h ↦ False.elim (hy_ne h)), add_zero] at hrw
              intro hvy0; rw [hvy0, mul_zero] at hrw
              have hw_ne : (mWeight x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hmWeight_pos x)
              exact (mul_eq_zero.mp hrw).elim hw_ne ih'
          exact hfwd_ne s (hreach_s w₁ (self_mem_compOf M w₁)) (hvS s hsS)
  exact hprop (cd.rank uStar) uStar le_rfl (.inl (self_mem_compOf M uStar)) hStar_nz

/-- **Complete Lin Structural Observability Theorem over `ℝ`**: for any finite digraph `D` and
sensor set `S`, there exists a real matrix `A : Matrix V V ℝ` supported on `D` making
`(A, sensorIndicatorMatrix ℝ S)` Kalman observable if and only if `D` is output-reachable from `S`
and structurally observable by matching (`IsOutputReachable D S ∧
IsStructurallyObservableByMatching D S`). -/
theorem exists_isObservable_iff_isOutputReachable_and_isStructurallyObservableByMatching
    [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V} :
    (∃ A : Matrix V V ℝ,
        HasStructureInvariance D A ∧ Matrix.IsObservable A (sensorIndicatorMatrix ℝ S)) ↔
      IsOutputReachable D S ∧ IsStructurallyObservableByMatching D S :=
  ⟨fun ⟨_, hA, hobs⟩ ↦
      ⟨isOutputReachable_of_isObservable hA (isSupportedOnSensors_sensorIndicatorMatrix ℝ S) hobs,
       isStructurallyObservableByMatching_of_isObservable hA
         (isSupportedOnSensors_sensorIndicatorMatrix ℝ S) hobs⟩,
   fun ⟨hreach, hmatch⟩ ↦
      exists_isObservable_of_isOutputReachable_of_isStructurallyObservableByMatching hreach hmatch⟩

/-- **Structural Observability Theorem for Strongly Connected Digraphs over `ℝ`**: on any strongly
connected finite digraph `D` and nonempty sensor set `S`, there exists a real matrix `A` supported
on `D` making `(A, sensorIndicatorMatrix ℝ S)` Kalman observable iff
`IsStructurallyObservableByMatching D S`. -/
theorem exists_isObservable_iff_isStructurallyObservableByMatching_of_isStronglyConnected
    [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hsc : D.IsStronglyConnected) (hS : S.Nonempty) :
    (∃ A : Matrix V V ℝ,
        HasStructureInvariance D A ∧ Matrix.IsObservable A (sensorIndicatorMatrix ℝ S)) ↔
      IsStructurallyObservableByMatching D S := by
  rw [exists_isObservable_iff_isOutputReachable_and_isStructurallyObservableByMatching]
  exact and_iff_right (isOutputReachable_of_isStronglyConnected hsc hS)

end CactusPBH

/-! ### 2. Corollary 1: Observational Equivalence & Sensor-Failure Recovery -/

section ObservabilityRecovery
variable {V κ K : Type*}

/-- Removing $u \in \delta \mathcal{M}$ from `unmatchedPlus M` leaves `contractionFinset D M u`
completely unmeasured. -/
theorem contractionFinset_inter_erase_unmatchedPlus_eq_empty [Fintype V] [DecidableEq V]
    (D : Digraph V) (M : Finset (V × V)) {u : V} (hu : u ∈ unmatchedPlus M) :
    contractionFinset D M u ∩ (unmatchedPlus M).erase u = ∅ := by
  ext w; simp only [Finset.mem_inter, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
  intro hw hne hw_unm
  have hw_inter : w ∈ contractionFinset D M u ∩ unmatchedPlus M := Finset.mem_inter.mpr ⟨hw, hw_unm⟩
  rw [contractionFinset_inter_unmatchedPlus D M hu, Finset.mem_singleton] at hw_inter
  exact hne hw_inter

/-- When $u \in \delta \mathcal{M}$ fails from `unmatchedPlus M`, structural matching observability
is lost. -/
theorem not_isStructurallyObservableByMatching_erase_of_isMaxSystemMatching [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M)
    {u : V} (hu : u ∈ unmatchedPlus M) :
    ¬ IsStructurallyObservableByMatching D ((unmatchedPlus M).erase u) := fun hobs ↦ by
  have hne := nonempty_contractionFinset_inter_of_isStructurallyObservableByMatching hM hu hobs
  rw [contractionFinset_inter_erase_unmatchedPlus_eq_empty D M hu] at hne
  exact Finset.not_nonempty_empty hne

/-- When $u \in \delta \mathcal{M}$ fails from `unmatchedPlus M`, no `A` supported on `D` and `C`
supported on `(unmatchedPlus M).erase u` over a field `K` has `HasTrivialZeroModeKernel A C`. -/
theorem not_hasTrivialZeroModeKernel_erase_of_isMaxSystemMatching [Fintype V] [DecidableEq V]
    [Field K] {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u : V}
    (hu : u ∈ unmatchedPlus M) {A : Matrix V V K} (hA : HasStructureInvariance D A)
    {C : Matrix κ V K} (hC : IsSupportedOnSensors ((unmatchedPlus M).erase u) C) :
    ¬ HasTrivialZeroModeKernel A C := fun hker ↦ by
  have hne := nonempty_contractionFinset_inter_of_hasTrivialZeroModeKernel hM hu hA hC hker
  rw [contractionFinset_inter_erase_unmatchedPlus_eq_empty D M hu] at hne
  exact Finset.not_nonempty_empty hne

/-- When $u \in \delta \mathcal{M}$ fails from `unmatchedPlus M`, no `A` supported on `D` and `C`
supported on `(unmatchedPlus M).erase u` over a field `K` is Kalman observable. -/
theorem not_isObservable_erase_of_isMaxSystemMatching [Fintype V] [DecidableEq V] [Field K]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u : V}
    (hu : u ∈ unmatchedPlus M) {A : Matrix V V K} (hA : HasStructureInvariance D A)
    {C : Matrix κ V K} (hC : IsSupportedOnSensors ((unmatchedPlus M).erase u) C) :
    ¬ Matrix.IsObservable A C :=
  fun hobs ↦ not_hasTrivialZeroModeKernel_erase_of_isMaxSystemMatching hM hu hA hC
    (.of_isObservable hobs)

/-- When $u \in \delta \mathcal{M}$ fails from `unmatchedPlus M`, no real `A` supported on `D` and
`C` supported on `(unmatchedPlus M).erase u` is trajectory observable. -/
theorem not_isTrajectoryObservable_erase_of_isMaxSystemMatching [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u : V}
    (hu : u ∈ unmatchedPlus M) {A : Matrix V V ℝ} (hA : HasStructureInvariance D A)
    {C : Matrix κ V ℝ} (hC : IsSupportedOnSensors ((unmatchedPlus M).erase u) C) :
    ¬ Matrix.IsTrajectoryObservable A C :=
  fun hobs ↦ not_hasTrivialZeroModeKernel_erase_of_isMaxSystemMatching hM hu hA hC
    (.of_isTrajectoryObservable hobs)

/-- For $u \in \delta \mathcal{M}$, `insert w ((unmatchedPlus M).erase u)` intersects
`contractionFinset D M u` if and only if `w ∈ contractionFinset D M u`. -/
theorem contractionFinset_inter_insert_erase_unmatchedPlus_nonempty_iff [Fintype V]
    [DecidableEq V] (D : Digraph V) (M : Finset (V × V)) {u w : V} (hu : u ∈ unmatchedPlus M) :
    (contractionFinset D M u ∩ insert w ((unmatchedPlus M).erase u)).Nonempty ↔
      w ∈ contractionFinset D M u := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hw ↦ ⟨w, Finset.mem_inter.mpr ⟨hw, Finset.mem_insert_self w _⟩⟩⟩
  rw [Finset.mem_inter, Finset.mem_insert] at hz
  rcases hz.2 with rfl | hz_erase
  · exact hz.1
  · have hz_empty : z ∈ contractionFinset D M u ∩ (unmatchedPlus M).erase u :=
      Finset.mem_inter.mpr ⟨hz.1, hz_erase⟩
    rw [contractionFinset_inter_erase_unmatchedPlus_eq_empty D M hu] at hz_empty
    exact False.elim (Finset.notMem_empty z hz_empty)

/-- Structural matching observational equivalence: replacing a failed critical sensor
$u \in \delta \mathcal{M}$ by $w$ recovers `IsStructurallyObservableByMatching` iff
`w ∈ contractionFinset D M u`. -/
theorem isStructurallyObservableByMatching_insert_erase_iff_mem_contractionFinset [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M)
    {u w : V} (hu : u ∈ unmatchedPlus M) :
    IsStructurallyObservableByMatching D (insert w ((unmatchedPlus M).erase u)) ↔
      w ∈ contractionFinset D M u := by
  refine ⟨fun hobs ↦ (contractionFinset_inter_insert_erase_unmatchedPlus_nonempty_iff D M hu).mp
    (nonempty_contractionFinset_inter_of_isStructurallyObservableByMatching hM hu hobs),
    fun hw ↦ ?_⟩
  obtain ⟨M', hM', _, hplus', _⟩ :=
    exists_isMaxSystemMatching_exchange_of_mem_contractionFinset hM hu hw
  exact ⟨M', hM', hplus'.le⟩

/-- Zero-mode observational equivalence over any field `K`: replacing a failed critical sensor
$u \in \delta \mathcal{M}$ by $w$ admits a matrix `A` supported on `D` with trivial zero-mode
kernel for `sensorIndicatorMatrix K (insert w ((unmatchedPlus M).erase u))` iff
`w ∈ contractionFinset D M u`. -/
theorem exists_hasTrivialZeroModeKernel_insert_erase_iff_mem_contractionFinset [Fintype V]
    [DecidableEq V] (K : Type*) [Field K] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsMaxSystemMatching D M) {u w : V} (hu : u ∈ unmatchedPlus M) :
    (∃ A : Matrix V V K, HasStructureInvariance D A ∧
        HasTrivialZeroModeKernel A
          (sensorIndicatorMatrix K (insert w ((unmatchedPlus M).erase u)))) ↔
      w ∈ contractionFinset D M u :=
  ⟨fun ⟨_, hA, hker⟩ ↦ (contractionFinset_inter_insert_erase_unmatchedPlus_nonempty_iff D M hu).mp
    (nonempty_contractionFinset_inter_of_hasTrivialZeroModeKernel hM hu hA
      (isSupportedOnSensors_sensorIndicatorMatrix K _) hker),
   fun hw ↦ ((isStructurallyObservableByMatching_insert_erase_iff_mem_contractionFinset hM hu).mpr
    hw).exists_hasTrivialZeroModeKernel K⟩

/-- Full Kalman observational equivalence on any strongly connected digraph over `ℝ`: for any
strongly connected finite digraph `D`, maximum matching `M`, failed critical sensor
$u \in \delta \mathcal{M}$, and candidate replacement node $w$, there exists a real system matrix
`A` supported on `D` making `(A, sensorIndicatorMatrix ℝ (insert w ((unmatchedPlus M).erase u)))`
Kalman observable if and only if `w ∈ contractionFinset D M u`. -/
theorem exists_isObservable_insert_erase_iff_mem_contractionFinset [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hsc : D.IsStronglyConnected)
    (hM : IsMaxSystemMatching D M) {u w : V} (hu : u ∈ unmatchedPlus M) :
    (∃ A : Matrix V V ℝ, HasStructureInvariance D A ∧
        Matrix.IsObservable A
          (sensorIndicatorMatrix ℝ (insert w ((unmatchedPlus M).erase u)))) ↔
      w ∈ contractionFinset D M u := by
  rw [exists_isObservable_iff_isStructurallyObservableByMatching_of_isStronglyConnected hsc
    ⟨w, Finset.mem_insert_self w _⟩,
    isStructurallyObservableByMatching_insert_erase_iff_mem_contractionFinset hM hu]

/-- Full continuous-time trajectory observational equivalence on any strongly connected digraph
over `ℝ`: replacing a failed critical sensor $u \in \delta \mathcal{M}$ by $w$ admits a real
system matrix `A` supported on `D` with trajectory-observable pair
`(A, sensorIndicatorMatrix ℝ (insert w ((unmatchedPlus M).erase u)))` if and only if
`w ∈ contractionFinset D M u`. -/
theorem exists_isTrajectoryObservable_insert_erase_iff_mem_contractionFinset [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} (hsc : D.IsStronglyConnected)
    (hM : IsMaxSystemMatching D M) {u w : V} (hu : u ∈ unmatchedPlus M) :
    (∃ A : Matrix V V ℝ, HasStructureInvariance D A ∧
        Matrix.IsTrajectoryObservable A
          (sensorIndicatorMatrix ℝ (insert w ((unmatchedPlus M).erase u)))) ↔
      w ∈ contractionFinset D M u := by
  refine ⟨fun ⟨_, hA, hobs⟩ ↦
    (contractionFinset_inter_insert_erase_unmatchedPlus_nonempty_iff D M hu).mp
      (nonempty_contractionFinset_inter_of_isTrajectoryObservable hM hu hA
        (isSupportedOnSensors_sensorIndicatorMatrix ℝ _) hobs), fun hw ↦ ?_⟩
  obtain ⟨A, hA, hobs⟩ :=
    (exists_isObservable_insert_erase_iff_mem_contractionFinset hsc hM hu).mpr hw
  exact ⟨A, hA, hobs.isTrajectoryObservable⟩

/-- If replacing a failed critical sensor $u \in \delta \mathcal{M}$ by $w$ yields a Kalman
observable pair `(A, C)` over a field `K`, then `w ∈ contractionFinset D M u`. -/
theorem mem_contractionFinset_of_isObservable_insert_erase [Fintype V] [DecidableEq V] [Field K]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u w : V}
    (hu : u ∈ unmatchedPlus M) {A : Matrix V V K} (hA : HasStructureInvariance D A)
    {C : Matrix κ V K} (hC : IsSupportedOnSensors (insert w ((unmatchedPlus M).erase u)) C)
    (hobs : Matrix.IsObservable A C) : w ∈ contractionFinset D M u :=
  (contractionFinset_inter_insert_erase_unmatchedPlus_nonempty_iff D M hu).mp
    (nonempty_contractionFinset_inter_of_isObservable hM hu hA hC hobs)

/-- If replacing a failed critical sensor $u \in \delta \mathcal{M}$ by $w$ yields a trajectory
observable pair `(A, C)` over `ℝ`, then `w ∈ contractionFinset D M u`. -/
theorem mem_contractionFinset_of_isTrajectoryObservable_insert_erase [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u w : V}
    (hu : u ∈ unmatchedPlus M) {A : Matrix V V ℝ} (hA : HasStructureInvariance D A)
    {C : Matrix κ V ℝ} (hC : IsSupportedOnSensors (insert w ((unmatchedPlus M).erase u)) C)
    (hobs : Matrix.IsTrajectoryObservable A C) : w ∈ contractionFinset D M u :=
  (contractionFinset_inter_insert_erase_unmatchedPlus_nonempty_iff D M hu).mp
    (nonempty_contractionFinset_inter_of_isTrajectoryObservable hM hu hA hC hobs)

/-- Any two nodes $w_1, w_2 \in \mathcal{C}_u$ in the same contraction are observationally
equivalent for sequential recovery: replacing $u \in \delta \mathcal{M}$ by $w_1$ preserves the
contraction $\mathcal{C}_{w_1}^{M_1} = \mathcal{C}_u^M$, allowing subsequent replacement of $w_1$ by
$w_2$. -/
theorem exists_isMaxSystemMatching_chained_recovery_of_mem_contractionFinset [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M)
    {u w₁ w₂ : V} (hu : u ∈ unmatchedPlus M) (hw₁ : w₁ ∈ contractionFinset D M u)
    (hw₂ : w₂ ∈ contractionFinset D M u) :
    ∃ M₁ M₂ : Finset (V × V),
      IsMaxSystemMatching D M₁ ∧ unmatchedPlus M₁ = insert w₁ ((unmatchedPlus M).erase u) ∧
      contractionFinset D M₁ w₁ = contractionFinset D M u ∧ IsMaxSystemMatching D M₂ ∧
      unmatchedPlus M₂ = insert w₂ ((unmatchedPlus M₁).erase w₁) ∧
      unmatchedPlus M₂ = insert w₂ ((unmatchedPlus M).erase u) ∧
      contractionFinset D M₂ w₂ = contractionFinset D M u := by
  obtain ⟨M₁, hM₁, _, hplus₁, hcontr₁⟩ :=
    exists_isMaxSystemMatching_exchange_of_mem_contractionFinset hM hu hw₁
  have hw₁_unm : w₁ ∈ unmatchedPlus M₁ := hplus₁ ▸ Finset.mem_insert_self w₁ _
  have hw₂_M₁ : w₂ ∈ contractionFinset D M₁ w₁ := hcontr₁.symm ▸ hw₂
  obtain ⟨M₂, hM₂, _, hplus₂, hcontr₂⟩ :=
    exists_isMaxSystemMatching_exchange_of_mem_contractionFinset hM₁ hw₁_unm hw₂_M₁
  have hw₁_notMem : w₁ ∉ (unmatchedPlus M).erase u := fun hmem ↦ by
    have h_inter : w₁ ∈ contractionFinset D M u ∩ (unmatchedPlus M).erase u :=
      Finset.mem_inter.mpr ⟨hw₁, hmem⟩
    rw [contractionFinset_inter_erase_unmatchedPlus_eq_empty D M hu] at h_inter
    exact Finset.notMem_empty w₁ h_inter
  exact ⟨M₁, M₂, hM₁, hplus₁, hcontr₁, hM₂, hplus₂,
    by rw [hplus₂, hplus₁, Finset.erase_insert hw₁_notMem], hcontr₂.trans hcontr₁⟩

end ObservabilityRecovery

end Papers.arxiv_2105_10641
