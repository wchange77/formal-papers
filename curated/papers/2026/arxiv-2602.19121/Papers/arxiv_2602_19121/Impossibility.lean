module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Függer, Thomas Nowak, "Asymptotic
   Subspace Consensus in Dynamic Networks", arXiv:2602.19121, https://arxiv.org/abs/2602.19121.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19121.Model

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Lower Bound for Dimension Reduction (Impossibility in Non-Rooted Adversaries)

Formalization of Section 3.1 (`lem:imposs`, `main.tex:467-501`) of Függer and Nowak,
"Asymptotic Subspace Consensus in Dynamic Networks" (`arXiv:2602.19121`).

## Main results

* `Papers.arxiv_2602_19121.not_isKRooted_exists_disjoint_inClosed`: any communication graph
  that is not `k`-rooted contains `k + 1` processes with pairwise disjoint in-closed
  reachability sets (corresponding to distinct source strongly connected components).
* `Papers.arxiv_2602_19121.impossibility_not_rooted`: Theorem 2 (`lem:imposs`,
  `main.tex:474-501`): for `d > s ≥ 0`, no deterministic synchronous algorithm solves
  `d`-to-`s`-dimensional asymptotic subspace consensus in an oblivious message adversary
  that is not `(s + 1)`-rooted.
-/

namespace Papers.arxiv_2602_19121

public section

/-! ### Source Strongly Connected Components -/

/-- Set of processes that can reach `i` in `G`. -/
private noncomputable def reachIn {n : ℕ} (G : CommGraph n) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u ↦ G.Reachable u i

private theorem mem_reachIn {n : ℕ} {G : CommGraph n} {i u : Fin n} :
    u ∈ reachIn G i ↔ G.Reachable u i := by
  classical
  simp [reachIn]

private theorem self_mem_reachIn {n : ℕ} (G : CommGraph n) (i : Fin n) : i ∈ reachIn G i :=
  mem_reachIn.mpr Relation.ReflTransGen.refl

private theorem reachIn_inClosed {n : ℕ} (G : CommGraph n) (i : Fin n) :
    ∀ u v : Fin n, G.edge u v → v ∈ reachIn G i → u ∈ reachIn G i := by
  intro u v huv hv
  rw [mem_reachIn] at hv ⊢
  exact Relation.ReflTransGen.head huv hv

/-- A process `i` lies in a source SCC of `G` if every process reaching `i` is also reachable
from `i`. -/
private def IsSourceProc {n : ℕ} (G : CommGraph n) (i : Fin n) : Prop :=
  ∀ u : Fin n, G.Reachable u i → G.Reachable i u

private theorem exists_sourceProc_reachable {n : ℕ} (G : CommGraph n) (v : Fin n) :
    ∃ i : Fin n, IsSourceProc G i ∧ G.Reachable i v := by
  induction hcard : (reachIn G v).card using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    by_cases hs : IsSourceProc G v
    · exact ⟨v, hs, Relation.ReflTransGen.refl⟩
    · unfold IsSourceProc at hs
      push Not at hs
      obtain ⟨u, huv, hnot⟩ := hs
      have hsub : reachIn G u ⊆ reachIn G v := by
        intro w hw
        rw [mem_reachIn] at hw ⊢
        exact hw.trans huv
      have hlt : (reachIn G u).card < m := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hsub]
        exact ⟨v, self_mem_reachIn G v, fun hv ↦ hnot (mem_reachIn.mp hv)⟩
      obtain ⟨i, hi_src, hiu⟩ := ih (reachIn G u).card hlt u rfl
      exact ⟨i, hi_src, hiu.trans huv⟩

private theorem reachIn_eq_or_disjoint_of_source {n : ℕ} {G : CommGraph n} {i j : Fin n}
    (hi : IsSourceProc G i) (hj : IsSourceProc G j) :
    reachIn G i = reachIn G j ∨ Disjoint (reachIn G i) (reachIn G j) := by
  by_cases hdisj : Disjoint (reachIn G i) (reachIn G j)
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨u, hui, huj⟩ := hdisj
    rw [mem_reachIn] at hui huj
    have hij : G.Reachable i j := (hi u hui).trans huj
    have hji : G.Reachable j i := (hj u huj).trans hui
    ext w
    rw [mem_reachIn, mem_reachIn]
    exact ⟨fun h ↦ h.trans hij, fun h ↦ h.trans hji⟩

/-- If a communication graph `G` is not `k`-rooted, then there exist `k + 1` processes
`m : Fin (k + 1) → Fin n` whose backward reachability sets `A_r = {u | u ⇝ m r}` are
pairwise disjoint and in-closed in `G`. -/
theorem not_isKRooted_exists_disjoint_inClosed {n k : ℕ} {G : CommGraph n}
    (hnot : ¬ G.IsKRooted k) :
    ∃ (m : Fin (k + 1) → Fin n) (A : Fin (k + 1) → Finset (Fin n)),
      (∀ r, m r ∈ A r) ∧
      (∀ r u v, G.edge u v → v ∈ A r → u ∈ A r) ∧
      Pairwise fun r₁ r₂ ↦ Disjoint (A r₁) (A r₂) := by
  classical
  let srcSet : Finset (Fin n) := Finset.univ.filter (IsSourceProc G)
  let comps : Finset (Finset (Fin n)) := srcSet.image (reachIn G)
  -- Pick one representative source process per source SCC in `comps`.
  have hrep : ∀ C ∈ comps, ∃ i ∈ srcSet, reachIn G i = C := by
    intro C hC
    exact Finset.mem_image.mp hC
  let reps : Finset (Fin n) := comps.attach.image fun C ↦ (hrep C.1 C.2).choose
  have hreps_reach : ∀ v : Fin n, ∃ i ∈ reps, G.Reachable i v := by
    intro v
    obtain ⟨j, hj_src, hjv⟩ := exists_sourceProc_reachable G v
    have hj_mem : j ∈ srcSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_src⟩
    have hC_mem : reachIn G j ∈ comps := Finset.mem_image_of_mem _ hj_mem
    let i := (hrep (reachIn G j) hC_mem).choose
    have hi_spec := (hrep (reachIn G j) hC_mem).choose_spec
    have hi_mem : i ∈ reps :=
      Finset.mem_image.mpr ⟨⟨reachIn G j, hC_mem⟩, Finset.mem_attach _ _, rfl⟩
    have hj_in_i : j ∈ reachIn G i := by
      rw [hi_spec.2]
      exact self_mem_reachIn G j
    have hij : G.Reachable i j :=
      (Finset.mem_filter.mp hi_spec.1).2 j (mem_reachIn.mp hj_in_i)
    exact ⟨i, hi_mem, hij.trans hjv⟩
  have hreps_gt : k < reps.card := by
    by_contra hle
    push Not at hle
    exact hnot ⟨reps, hle, hreps_reach⟩
  have hcomps_gt : k < comps.card :=
    lt_of_lt_of_le hreps_gt (by simpa [reps] using Finset.card_image_le (s := comps.attach))
  have hk1 : k + 1 ≤ comps.card := hcomps_gt
  let e := comps.equivFin
  let Cfn : Fin (k + 1) → Finset (Fin n) := fun r ↦ (e.symm ⟨r.1, lt_of_lt_of_le r.2 hk1⟩).1
  have hCfn_mem : ∀ r, Cfn r ∈ comps := fun r ↦ (e.symm ⟨r.1, lt_of_lt_of_le r.2 hk1⟩).2
  have hCfn_inj : Function.Injective Cfn := by
    intro r₁ r₂ h
    have hsub := Subtype.ext h
    have hfin := e.symm.injective hsub
    exact Fin.ext (congrArg (Fin.val (n := comps.card)) hfin)
  let m : Fin (k + 1) → Fin n := fun r ↦ (hrep (Cfn r) (hCfn_mem r)).choose
  have hm_src : ∀ r, IsSourceProc G (m r) := fun r ↦
    (Finset.mem_filter.mp (hrep (Cfn r) (hCfn_mem r)).choose_spec.1).2
  have hm_eq : ∀ r, reachIn G (m r) = Cfn r := fun r ↦
    (hrep (Cfn r) (hCfn_mem r)).choose_spec.2
  refine ⟨m, Cfn, ?_, ?_, ?_⟩
  · intro r
    rw [← hm_eq r]
    exact self_mem_reachIn G (m r)
  · intro r u v huv hv
    rw [← hm_eq r] at hv ⊢
    exact reachIn_inClosed G (m r) u v huv hv
  · intro r₁ r₂ hne
    rw [← hm_eq r₁, ← hm_eq r₂]
    rcases reachIn_eq_or_disjoint_of_source (hm_src r₁) (hm_src r₂) with heq | hdisj
    · exfalso
      rw [hm_eq r₁, hm_eq r₂] at heq
      exact hne (hCfn_inj heq)
    · exact hdisj

/-! ### Indistinguishability on In-Closed Sets -/

/-- Two executions of a deterministic algorithm on the same constant communication graph `G`
produce identical local states on any in-closed set `S` where the initial vectors agree. -/
theorem execState_eq_on_inClosed {n d : ℕ} {State Msg : Type*} (A : Algorithm n d State Msg)
    (G : CommGraph n) {S : Finset (Fin n)}
    (hclosed : ∀ u v : Fin n, G.edge u v → v ∈ S → u ∈ S)
    {x₀ y₀ : Fin n → Vec d} (hinit : ∀ i ∈ S, x₀ i = y₀ i)
    (t : ℕ) {i : Fin n} (hi : i ∈ S) :
    A.execState x₀ (fun _ ↦ G) t i = A.execState y₀ (fun _ ↦ G) t i := by
  induction t generalizing i with
  | zero =>
    rw [Algorithm.execState_zero, Algorithm.execState_zero, hinit i hi]
  | succ t ih =>
    rw [Algorithm.execState_succ, Algorithm.execState_succ, ih hi]
    congr 1
    funext j
    by_cases hji : G.edge j i
    · rw [Algorithm.deliver_of_edge hji, Algorithm.deliver_of_edge hji, ih (hclosed j i hji hi)]
    · rw [Algorithm.deliver_of_not_edge hji, Algorithm.deliver_of_not_edge hji]

/-! ### Theorem 2 (`lem:imposs`): Lower Bound for Dimension Reduction -/

/-- **Theorem 2 (`lem:imposs`, `main.tex:474-501`)**: For `d > s ≥ 0`, the `d`-to-`s`-dimensional
asymptotic subspace consensus problem is unsolvable in any oblivious message adversary that is
not `(s + 1)`-rooted. -/
theorem impossibility_not_rooted {n d s : ℕ} {State Msg : Type*}
    (hsd : s < d) (𝒩 : ObliviousAdversary n) (hnot : ¬ 𝒩.IsKRooted (s + 1))
    (A : Algorithm n d State Msg) :
    ¬ SolvesSubspaceConsensus s 𝒩 A := by
  classical
  intro hsolves
  rw [ObliviousAdversary.not_isKRooted_iff] at hnot
  obtain ⟨G, hGmem, hGnot⟩ := hnot
  obtain ⟨m, C, hmC, hCclosed, hCdisj⟩ := not_isKRooted_exists_disjoint_inClosed hGnot
  -- Target limit vectors: `e_r` for `r < s + 1` and `0` for `r = s + 1`.
  let v : Fin (s + 2) → Vec d := fun r ↦
    if hr : r.1 < s + 1 then EuclideanSpace.single ⟨r.1, lt_of_lt_of_le hr hsd⟩ (1 : ℝ)
    else 0
  -- Construct initial configuration `x₀` setting `x₀ j = v r` for all `j ∈ C r`.
  let x₀ : Fin n → Vec d := fun j ↦
    if h : ∃ r : Fin (s + 2), j ∈ C r then v h.choose else 0
  have hx₀_on : ∀ (r : Fin (s + 2)) (j : Fin n), j ∈ C r → x₀ j = v r := by
    intro r j hj
    have hex : ∃ r' : Fin (s + 2), j ∈ C r' := ⟨r, hj⟩
    simp only [x₀, hex, ↓reduceDIte]
    have hch : hex.choose = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (hCdisj hne) hex.choose_spec hj
    rw [hch]
  -- Apply Subspace Agreement to `(x₀, fun _ ↦ G)`.
  obtain ⟨⟨E, ⟨hEne, hEdim⟩, hEconv⟩, _⟩ := hsolves x₀ (fun _ ↦ G) (fun _ ↦ hGmem)
  -- Show that every target vector `v r` belongs to `E`.
  have hv_mem_E : ∀ r : Fin (s + 2), v r ∈ E := by
    intro r
    -- Compare with the constant initial configuration `fun _ ↦ v r`.
    obtain ⟨_, hval_const⟩ := hsolves (fun _ ↦ v r) (fun _ ↦ G) (fun _ ↦ hGmem)
    have hrange : Set.range (A.execOutput (fun _ ↦ v r) (fun _ ↦ G) 0) = {v r} := by
      ext y
      simp only [Set.mem_range, Algorithm.execOutput_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨m r, h.symm⟩⟩
    have hhull : convexHull ℝ (Set.range (A.execOutput (fun _ ↦ v r) (fun _ ↦ G) 0)) = {v r} := by
      rw [hrange, convexHull_singleton]
    have hconv_const : Filter.Tendsto (fun t ↦ A.execOutput (fun _ ↦ v r) (fun _ ↦ G) t (m r))
        Filter.atTop (nhds (v r)) := by
      have hinf := convergesOnto_iff_tendsto.mp (hval_const (m r))
      rw [hhull] at hinf
      simp only [Metric.infDist_singleton] at hinf
      exact tendsto_iff_dist_tendsto_zero.mpr hinf
    have heq_out : ∀ t, A.execOutput x₀ (fun _ ↦ G) t (m r) =
        A.execOutput (fun _ ↦ v r) (fun _ ↦ G) t (m r) := fun t ↦ by
      rw [Algorithm.execOutput_eq_output, Algorithm.execOutput_eq_output,
        execState_eq_on_inClosed A G (hCclosed r) (hx₀_on r) t (hmC r)]
    have hconv_vr : Filter.Tendsto (fun t ↦ A.execOutput x₀ (fun _ ↦ G) t (m r))
        Filter.atTop (nhds (v r)) := by
      simpa only [heq_out] using hconv_const
    have hdist_zero : Metric.infDist (v r) (E : Set (Vec d)) = 0 := by
      have hcont : Filter.Tendsto
          (fun t ↦ Metric.infDist (A.execOutput x₀ (fun _ ↦ G) t (m r)) (E : Set (Vec d)))
          Filter.atTop (nhds (Metric.infDist (v r) (E : Set (Vec d)))) :=
        (Metric.continuous_infDist_pt (E : Set (Vec d))).continuousAt.tendsto.comp hconv_vr
      exact tendsto_nhds_unique hcont (hEconv (m r))
    have hclosedE : IsClosed (E : Set (Vec d)) := E.isClosed_of_finiteDimensional
    have hmem_cl : v r ∈ closure (E : Set (Vec d)) :=
      (Metric.mem_closure_iff_infDist_zero hEne).mpr hdist_zero
    rw [hclosedE.closure_eq] at hmem_cl
    exact hmem_cl
  -- `0 ∈ E` and `e_0, ..., e_s ∈ E`, so `e_0, ..., e_s ∈ E.direction`, contradicting `dim E = s`.
  have hzero_mem : (0 : Vec d) ∈ E := by
    have h := hv_mem_E ⟨s + 1, by omega⟩
    simpa [v] using h
  have hbasis_mem : ∀ r : Fin (s + 1),
      EuclideanSpace.single ⟨r.1, lt_of_lt_of_le r.2 hsd⟩ (1 : ℝ) ∈ E.direction := by
    intro r
    have hr : EuclideanSpace.single ⟨r.1, lt_of_lt_of_le r.2 hsd⟩ (1 : ℝ) ∈ E := by
      have h := hv_mem_E ⟨r.1, by omega⟩
      simp only [v, r.2, ↓reduceDIte] at h
      exact h
    have hsub : EuclideanSpace.single ⟨r.1, lt_of_lt_of_le r.2 hsd⟩ (1 : ℝ) -ᵥ (0 : Vec d) ∈
        E.direction := AffineSubspace.vsub_mem_direction hr hzero_mem
    simpa using hsub
  let f : Fin (s + 1) → E.direction := fun r ↦
    ⟨EuclideanSpace.single ⟨r.1, lt_of_lt_of_le r.2 hsd⟩ (1 : ℝ), hbasis_mem r⟩
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have hval : (∑ i : Fin (s + 1), g i • (f i : Vec d)) = 0 := by
      simpa using congrArg Subtype.val hg
    have hcoord := congrFun (congrArg WithLp.ofLp hval) ⟨r.1, lt_of_lt_of_le r.2 hsd⟩
    simp only [f, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at hcoord
    have hsingle : ∀ i : Fin (s + 1),
        (WithLp.ofLp (EuclideanSpace.single (𝕜 := ℝ) (⟨i.1, lt_of_lt_of_le i.2 hsd⟩ : Fin d)
          (1 : ℝ))) (⟨r.1, lt_of_lt_of_le r.2 hsd⟩ : Fin d) = if i = r then (1 : ℝ) else 0 := by
      intro i
      change (PiLp.single 2 (⟨i.1, lt_of_lt_of_le i.2 hsd⟩ : Fin d) (1 : ℝ) : Vec d)
        ⟨r.1, lt_of_lt_of_le r.2 hsd⟩ = _
      rw [PiLp.single_apply]
      by_cases h : i = r
      · subst h; simp
      · have hne : (⟨r.1, lt_of_lt_of_le r.2 hsd⟩ : Fin d) ≠ ⟨i.1, lt_of_lt_of_le i.2 hsd⟩ := by
          intro heq
          exact h (Fin.ext (congrArg Fin.val heq).symm)
        simp [h, hne]
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      at hcoord
    exact hcoord
  have hrank : s + 1 ≤ Module.finrank ℝ E.direction := by
    have := hli.fintype_card_le_finrank
    simpa using this
  omega

end

end Papers.arxiv_2602_19121
