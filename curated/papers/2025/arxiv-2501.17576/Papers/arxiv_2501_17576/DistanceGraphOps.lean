module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17576.DistanceGraph
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact DBM Projection and Time-Elapse Operations

This module proves exactness of the two core symbolic zone operations on canonical distance graphs
needed for the 1-ATA zone graph (`ZoneGraph.lean`) and entailment (`EntailmentAlgo.lean`):

* `DistGraph.restrict_canonicalize_semantics`: restricting a canonical consistent distance graph
  along an embedding `f : W ↪ V` gives the exact projection of `⟦G⟧` onto `W`.
* `DistGraph.timeElapse_canonicalize_semantics`: removing upper bounds `0 → x` on a canonical
  consistent distance graph gives the exact future closure `{v + d | v ∈ ⟦G⟧, d ≥ 0}`.
-/

public section

namespace Papers.arxiv_2501_17576

namespace DistGraph

variable {V W : Type*}

/-- Restrict / project a distance graph `G : DistGraph V` along a map `f : W → V`. -/
def restrict (G : DistGraph V) (f : W → V) : DistGraph W where
  weight x y := G.weight (Option.map f x) (Option.map f y)

@[simp]
theorem restrict_weight (G : DistGraph V) (f : W → V) (x y : Option W) :
    (G.restrict f).weight x y = G.weight (Option.map f x) (Option.map f y) := by rfl

/-- Augmented weight matrix pinning `v (f w) = v' w` for `w : W` on top of the `ε`-perturbed
weights of `G`. -/
private noncomputable def augWeight (G : DistGraph V) (f : W → V) (v' : W → ℝ) (ε : ℝ)
    (x y : Option V) : WithTop ℝ := by
  classical
  exact min ((G.weight x y).toRealWithEps ε)
    (match x, y with
      | none, some z => if h : ∃ w : W, f w = z then WithTop.some (v' h.choose) else ⊤
      | some z, none => if h : ∃ w : W, f w = z then WithTop.some (-v' h.choose) else ⊤
      | _, _ => ⊤)

private theorem augWeight_le_base (G : DistGraph V) (f : W → V) (v' : W → ℝ) (ε : ℝ)
    (x y : Option V) : augWeight G f v' ε x y ≤ (G.weight x y).toRealWithEps ε := by
  classical
  exact min_le_left _ _

private theorem augWeight_le_pin_pos (G : DistGraph V) (f : W ↪ V) (v' : W → ℝ) (ε : ℝ) (w : W) :
    augWeight G f v' ε none (some (f w)) ≤ WithTop.some (v' w) := by
  classical
  refine le_trans (min_le_right _ _) ?_
  have hex : ∃ w' : W, f w' = f w := ⟨w, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [f.injective hex.choose_spec]

private theorem augWeight_le_pin_neg (G : DistGraph V) (f : W ↪ V) (v' : W → ℝ) (ε : ℝ) (w : W) :
    augWeight G f v' ε (some (f w)) none ≤ WithTop.some (-v' w) := by
  classical
  refine le_trans (min_le_right _ _) ?_
  have hex : ∃ w' : W, f w' = f w := ⟨w, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [f.injective hex.choose_spec]

private theorem augWeight_eq_base_of_ne_none (G : DistGraph V) (f : W → V) (v' : W → ℝ) (ε : ℝ)
    {x y : Option V} (hx : x ≠ none) (hy : y ≠ none) :
    augWeight G f v' ε x y = (G.weight x y).toRealWithEps ε := by
  classical
  cases x with
  | none => exact absurd rfl hx
  | some _ =>
    cases y with
    | none => exact absurd rfl hy
    | some _ => exact min_eq_left le_top

private theorem augWeight_cases (G : DistGraph V) (f : W → V) (v' : W → ℝ) (ε : ℝ)
    (x y : Option V) :
    augWeight G f v' ε x y = (G.weight x y).toRealWithEps ε ∨
      (∃ (ax ay : Option W), x = Option.map f ax ∧ y = Option.map f ay ∧
        augWeight G f v' ε x y = WithTop.some (evalVal v' ay - evalVal v' ax)) := by
  classical
  unfold augWeight
  by_cases hmin : (G.weight x y).toRealWithEps ε ≤
      (match x, y with
        | none, some z => if h : ∃ w : W, f w = z then WithTop.some (v' h.choose) else ⊤
        | some z, none => if h : ∃ w : W, f w = z then WithTop.some (-v' h.choose) else ⊤
        | _, _ => ⊤)
  · left; exact min_eq_left hmin
  · right
    have hmr := min_eq_right (le_of_not_ge hmin)
    cases x with
    | none =>
      cases y with
      | none => exact False.elim (hmin le_top)
      | some z =>
        by_cases hex : ∃ w : W, f w = z
        · refine ⟨none, some hex.choose, rfl, congrArg some hex.choose_spec.symm, ?_⟩
          rw [hmr]; simp [hex]
        · simp [hex] at hmin
    | some z =>
      cases y with
      | none =>
        by_cases hex : ∃ w : W, f w = z
        · refine ⟨some hex.choose, none, congrArg some hex.choose_spec.symm, rfl, ?_⟩
          rw [hmr]; simp [hex]
        · simp [hex] at hmin
      | some _ => exact False.elim (hmin le_top)

/-- Every simple cycle in the augmented graph `augWeight G f v' ε` has weight `≥ 0` when `v'`
satisfies `G.canonicalize.restrict f` and `N * ε < δ`. -/
private theorem project_augmented_walk_nonneg [Fintype V] [DecidableEq V]
    (G : DistGraph V) (hno : ¬ G.HasNegCycle) (f : W ↪ V) (v' : W → ℝ)
    (hv' : (G.canonicalize.restrict f).Sat v')
    {δ ε : ℝ} (hδ1 : δ ≤ 1)
    (hδgap : ∀ (a b : Option W) (c : ℤ),
      G.canonicalize.weight (Option.map f a) (Option.map f b) = .finite .lt c →
      δ ≤ (c : ℝ) - (evalVal v' b - evalVal v' a))
    (hεpos : 0 < ε)
    (hεle : ((Fintype.card (Option V) : ℕ) : ℝ) * ε < δ)
    (u : Option V) (ms : List (Option V)) (hnd : (u :: ms).Nodup) :
    (0 : WithTop ℝ) ≤ realWalkWeight (augWeight G f v' ε) u ms u := by
  classical
  have hlen : ms.length + 1 ≤ Fintype.card (Option V) := by
    simpa using hnd.length_le_card
  have hGseg : ∀ (a b : Option W) (ps : List (Option V)),
      (∃ r : ℝ,
        realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε)
          (Option.map f a) ps (Option.map f b) = WithTop.some r ∧
        ((evalVal v' b - evalVal v' a ≤ r) ∨
         (evalVal v' b - evalVal v' a + δ - ((ps.length + 1 : ℕ) : ℝ) * ε ≤ r))) ∨
      realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε)
        (Option.map f a) ps (Option.map f b) = ⊤ := by
    intro a b ps
    have hge := realWalkWeight_toRealWithEps_ge G (le_of_lt hεpos)
      (Option.map f a) (Option.map f b) ps
    have hcan : G.canonicalize.weight (Option.map f a) (Option.map f b) ≤
        G.walkWeight (Option.map f a) ps (Option.map f b) :=
      canonicalize_le_walkWeight G hno _ _ ps
    cases hw : G.walkWeight (Option.map f a) ps (Option.map f b) with
    | infty =>
      rw [hw] at hge
      exact Or.inr hge
    | finite s c =>
      rw [hw] at hge hcan
      cases s with
      | le =>
        rw [hge]
        left
        refine ⟨(c : ℝ), rfl, Or.inl ?_⟩
        exact (Bound.sat_finite_le c _).1 (Bound.sat_mono hcan ((sat_iff _ _).1 hv' a b))
      | lt =>
        rcases hge with ⟨r, hr, hbound⟩
        left
        refine ⟨r, hr, Or.inr ?_⟩
        cases hcw : G.canonicalize.weight (Option.map f a) (Option.map f b) with
        | infty =>
          rw [hcw] at hcan
          exact False.elim (Bound.not_infty_le_finite _ _ hcan)
        | finite sc cc =>
          rw [hcw] at hcan
          cases sc with
          | le =>
            have hsatc : evalVal v' b - evalVal v' a ≤ (cc : ℝ) := by
              have h1 := (sat_iff _ _).1 hv' a b
              rw [restrict_weight, hcw, Bound.sat_finite_le] at h1
              exact h1
            have hcc : cc < c := by
              rw [Bound.finite_le_finite_iff] at hcan
              simp only [Strictness.toNat_le, Strictness.toNat_lt] at hcan
              omega
            have hccR : (cc : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hcc
            linarith
          | lt =>
            have hgap := hδgap a b cc hcw
            have hcc : cc ≤ c := by
              rw [Bound.finite_le_finite_iff] at hcan
              omega
            have hccR : (cc : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcc
            linarith
  have hseg_ge : ∀ (a b : Option W) (ps : List (Option V)),
      ps.length + 1 ≤ Fintype.card (Option V) →
      WithTop.some (evalVal v' b - evalVal v' a) ≤
        realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε)
          (Option.map f a) ps (Option.map f b) := by
    intro a b ps hplen
    rcases hGseg a b ps with ⟨r, hr, h1 | h2⟩ | htop
    · rw [hr]; exact WithTop.coe_le_coe.2 h1
    · rw [hr]
      apply WithTop.coe_le_coe.2
      have hplenR : ((ps.length + 1 : ℕ) : ℝ) ≤ (Fintype.card (Option V) : ℝ) := by
        exact_mod_cast hplen
      have hmul : ((ps.length + 1 : ℕ) : ℝ) * ε ≤ (Fintype.card (Option V) : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hplenR (le_of_lt hεpos)
      linarith
    · rw [htop]; exact le_top
  have hWaug_seg : ∀ (a b : Option W) (ps : List (Option V)),
      ps.length + 1 ≤ Fintype.card (Option V) →
      WithTop.some (evalVal v' b - evalVal v' a) ≤
        realWalkWeight (augWeight G f v' ε) (Option.map f a) ps (Option.map f b) := by
    intro a b ps
    induction hplen : ps.length using Nat.strong_induction_on generalizing a b ps with
    | ind m ih =>
      intro hleN
      have hall_or_split :
          (realWalkWeight (augWeight G f v' ε) (Option.map f a) ps (Option.map f b) =
            realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε)
              (Option.map f a) ps (Option.map f b)) ∨
          (∃ (p₁ p₂ : List (Option V)) (ax ay : Option W),
            (p₁.length + p₂.length < ps.length) ∧
            realWalkWeight (augWeight G f v' ε) (Option.map f a) ps (Option.map f b) =
              realWalkWeight (augWeight G f v' ε) (Option.map f a) p₁ (Option.map f ax) +
                WithTop.some (evalVal v' ay - evalVal v' ax) +
                realWalkWeight (augWeight G f v' ε) (Option.map f ay) p₂ (Option.map f b)) ∨
          (∃ (p₂ : List (Option V)) (ay : Option W),
            p₂.length < ps.length ∧
            realWalkWeight (augWeight G f v' ε) (Option.map f a) ps (Option.map f b) =
              WithTop.some (evalVal v' ay - evalVal v' a) +
                realWalkWeight (augWeight G f v' ε) (Option.map f ay) p₂ (Option.map f b)) ∨
          (∃ (p₁ : List (Option V)) (ax : Option W),
            p₁.length < ps.length ∧
            realWalkWeight (augWeight G f v' ε) (Option.map f a) ps (Option.map f b) =
              realWalkWeight (augWeight G f v' ε) (Option.map f a) p₁ (Option.map f ax) +
                WithTop.some (evalVal v' b - evalVal v' ax)) ∨
          (ps = [] ∧ realWalkWeight (augWeight G f v' ε) (Option.map f a) ps (Option.map f b) =
            WithTop.some (evalVal v' b - evalVal v' a)) := by
        have aux : ∀ (u0 : Option V) (qs : List (Option V)),
            (realWalkWeight (augWeight G f v' ε) u0 qs (Option.map f b) =
              realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε) u0 qs (Option.map f b)) ∨
            (qs = [] ∧ ∃ (ax ay : Option W),
              u0 = Option.map f ax ∧ Option.map f b = Option.map f ay ∧
              realWalkWeight (augWeight G f v' ε) u0 qs (Option.map f b) =
                WithTop.some (evalVal v' ay - evalVal v' ax)) ∨
            (∃ (q₂ : List (Option V)) (ax ay : Option W),
              q₂.length < qs.length ∧ u0 = Option.map f ax ∧
              realWalkWeight (augWeight G f v' ε) u0 qs (Option.map f b) =
                WithTop.some (evalVal v' ay - evalVal v' ax) +
                  realWalkWeight (augWeight G f v' ε) (Option.map f ay) q₂ (Option.map f b)) ∨
            (∃ (q₁ : List (Option V)) (ax : Option W),
              q₁.length < qs.length ∧
              realWalkWeight (augWeight G f v' ε) u0 qs (Option.map f b) =
                realWalkWeight (augWeight G f v' ε) u0 q₁ (Option.map f ax) +
                  WithTop.some (evalVal v' b - evalVal v' ax)) ∨
            (∃ (q₁ q₂ : List (Option V)) (ax ay : Option W),
              q₁.length + q₂.length < qs.length ∧
              realWalkWeight (augWeight G f v' ε) u0 qs (Option.map f b) =
                realWalkWeight (augWeight G f v' ε) u0 q₁ (Option.map f ax) +
                  WithTop.some (evalVal v' ay - evalVal v' ax) +
                  realWalkWeight (augWeight G f v' ε) (Option.map f ay) q₂ (Option.map f b)) := by
          intro u0 qs
          induction qs generalizing u0 with
          | nil =>
            rcases augWeight_cases G f v' ε u0 (Option.map f b) with hbase | ⟨ax, ay, h1, h2, hw⟩
            · exact Or.inl (by rw [realWalkWeight_nil, realWalkWeight_nil, hbase])
            · exact Or.inr (Or.inl ⟨rfl, ax, ay, h1, h2, by rw [realWalkWeight_nil, hw]⟩)
          | cons y ys ihy =>
            rcases augWeight_cases G f v' ε u0 y with hbase | ⟨ax, ay, h1, h2, hw⟩
            · rcases ihy y with hrest | ⟨rfl, ax, ay, hyEq, hbEq, hw⟩ |
                ⟨q₂, ax, ay, hlt, hyEq, hw⟩ | ⟨q₁, ax, hlt, hw⟩ |
                ⟨q₁, q₂, ax, ay, hlt, hw⟩
              · exact Or.inl (by simp [hbase, hrest])
              · have hb' : ay = b := Option.map_injective f.injective hbEq.symm
                subst hb'
                refine Or.inr (Or.inr (Or.inr (Or.inl ⟨[], ax, by simp, ?_⟩)))
                simp only [realWalkWeight_cons, realWalkWeight_nil, ← hyEq, hw]
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨[], q₂, ax, ay, by simp; omega, ?_⟩)))
                simp only [realWalkWeight_cons, realWalkWeight_nil, ← hyEq, hw, add_assoc]
              · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨y :: q₁, ax, by simp; omega, ?_⟩)))
                simp only [realWalkWeight_cons, hw, add_assoc]
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨y :: q₁, q₂, ax, ay, by simp; omega, ?_⟩)))
                simp only [realWalkWeight_cons, hw, add_assoc]
            · refine Or.inr (Or.inr (Or.inl ⟨ys, ax, ay, by simp, h1, ?_⟩))
              rw [realWalkWeight_cons, hw, h2]
        rcases aux (Option.map f a) ps with hbase | ⟨rfl, ax, ay, h1, h2, hw⟩ |
            ⟨q₂, ax, ay, hlt, h1, hw⟩ | ⟨q₁, ax, hlt, hw⟩ | ⟨q₁, q₂, ax, ay, hlt, hw⟩
        · exact Or.inl hbase
        · have ha' : ax = a := Option.map_injective f.injective h1.symm
          have hb' : ay = b := Option.map_injective f.injective h2.symm
          subst ha'; subst hb'
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hw⟩)))
        · have ha' : ax = a := Option.map_injective f.injective h1.symm
          subst ha'
          exact Or.inr (Or.inr (Or.inl ⟨q₂, ay, hlt, hw⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q₁, ax, hlt, hw⟩)))
        · exact Or.inr (Or.inl ⟨q₁, q₂, ax, ay, hlt, hw⟩)
      rcases hall_or_split with hbase | ⟨p₁, p₂, ax, ay, hlt, hw⟩ |
          ⟨p₂, ay, hlt, hw⟩ | ⟨p₁, ax, hlt, hw⟩ | ⟨_, hw⟩
      · rw [hbase]; exact hseg_ge a b ps (hplen ▸ hleN)
      · rw [hw]
        have h1 := ih p₁.length (by omega) a ax p₁ rfl (by omega)
        have h2 := ih p₂.length (by omega) ay b p₂ rfl (by omega)
        have hsum := add_le_add
          (add_le_add h1 (le_refl (WithTop.some (evalVal v' ay - evalVal v' ax)))) h2
        have hcollapse :
            WithTop.some (evalVal v' ax - evalVal v' a) +
              WithTop.some (evalVal v' ay - evalVal v' ax) +
              WithTop.some (evalVal v' b - evalVal v' ay) =
            WithTop.some (evalVal v' b - evalVal v' a) := by
          change WithTop.some
            ((evalVal v' ax - evalVal v' a) + (evalVal v' ay - evalVal v' ax) +
              (evalVal v' b - evalVal v' ay)) = _
          congr 1; ring
        rwa [hcollapse] at hsum
      · rw [hw]
        have h2 := ih p₂.length (by omega) ay b p₂ rfl (by omega)
        have hsum := add_le_add (le_refl (WithTop.some (evalVal v' ay - evalVal v' a))) h2
        have hcollapse :
            WithTop.some (evalVal v' ay - evalVal v' a) +
              WithTop.some (evalVal v' b - evalVal v' ay) =
            WithTop.some (evalVal v' b - evalVal v' a) := by
          change WithTop.some
            ((evalVal v' ay - evalVal v' a) + (evalVal v' b - evalVal v' ay)) = _
          congr 1; ring
        rwa [hcollapse] at hsum
      · rw [hw]
        have h1 := ih p₁.length (by omega) a ax p₁ rfl (by omega)
        have hsum := add_le_add h1 (le_refl (WithTop.some (evalVal v' b - evalVal v' ax)))
        have hcollapse :
            WithTop.some (evalVal v' ax - evalVal v' a) +
              WithTop.some (evalVal v' b - evalVal v' ax) =
            WithTop.some (evalVal v' b - evalVal v' a) := by
          change WithTop.some
            ((evalVal v' ax - evalVal v' a) + (evalVal v' b - evalVal v' ax)) = _
          congr 1; ring
        rwa [hcollapse] at hsum
      · rw [hw]
  by_cases hall :
      realWalkWeight (augWeight G f v' ε) u ms u =
        realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε) u ms u
  · rw [hall]
    have hnotneg : ¬ G.walkWeight u ms u < 0 := fun hlt ↦ hno ((hasNegCycle_iff G).2 ⟨u, ms, hlt⟩)
    have hge := realWalkWeight_toRealWithEps_ge G (le_of_lt hεpos) u u ms
    cases hw : G.walkWeight u ms u with
    | infty => rw [hw] at hge; rw [hge]; exact le_top
    | finite s c =>
      rw [hw] at hge hnotneg
      cases s with
      | le =>
        rw [hge]
        have hc : 0 ≤ c := by
          by_contra hlt; push Not at hlt
          exact hnotneg ((Bound.lt_zero_iff_finite _).2 (Or.inl ⟨c, hlt, rfl⟩))
        exact WithTop.coe_le_coe.2 (by exact_mod_cast hc)
      | lt =>
        rcases hge with ⟨r, hr, hbound⟩
        rw [hr]
        have hc : 1 ≤ c := by
          by_contra hlt; push Not at hlt
          exact hnotneg ((Bound.lt_zero_iff_finite _).2 (Or.inr ⟨c, by omega, rfl⟩))
        have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        have hlenR : ((ms.length + 1 : ℕ) : ℝ) ≤ (Fintype.card (Option V) : ℝ) := by
          exact_mod_cast hlen
        have hmul : ((ms.length + 1 : ℕ) : ℝ) * ε ≤ (Fintype.card (Option V) : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hlenR (le_of_lt hεpos)
        exact WithTop.coe_le_coe.2 (by linarith)
  · have hnone_mem : none ∈ u :: ms := by
      by_contra hnot
      apply hall
      have haux : ∀ (u0 : Option V) (qs : List (Option V)),
          u0 ≠ none → (∀ z ∈ qs, z ≠ none) → u ≠ none →
          realWalkWeight (augWeight G f v' ε) u0 qs u =
            realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε) u0 qs u := by
        intro u0 qs
        induction qs generalizing u0 with
        | nil =>
          intro hu0 _ hu
          rw [realWalkWeight_nil, realWalkWeight_nil]
          exact augWeight_eq_base_of_ne_none G f v' ε hu0 hu
        | cons z zs ihz =>
          intro hu0 hqs hu
          have hz : z ≠ none := hqs z List.mem_cons_self
          have hzs : ∀ w ∈ zs, w ≠ none := fun w hw ↦ hqs w (List.mem_cons_of_mem z hw)
          simp only [realWalkWeight_cons, augWeight_eq_base_of_ne_none G f v' ε hu0 hz,
            ihz z hz hzs hu]
      exact haux u ms (fun h ↦ hnot (h ▸ List.mem_cons_self))
        (fun z hz h ↦ hnot (List.mem_cons_of_mem u (h ▸ hz)))
        (fun h ↦ hnot (h ▸ List.mem_cons_self))
    simp only [List.mem_cons] at hnone_mem
    rcases hnone_mem with rfl | hmem
    · have h0 := hWaug_seg none none ms hlen
      simpa using h0
    · rcases List.append_of_mem hmem with ⟨pre, post, rfl⟩
      rw [realWalkWeight_append, add_comm, ← realWalkWeight_append]
      have hlen' : (post ++ u :: pre).length + 1 ≤ Fintype.card (Option V) := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have h0 := hWaug_seg none none (post ++ u :: pre) hlen'
      simpa using h0

/-- **Exact DBM projection**: restricting a canonical consistent distance graph `G` along an
embedding `f : W ↪ V` yields the exact projection of `⟦G⟧` onto `W`. -/
theorem restrict_canonicalize_semantics [Fintype V] [DecidableEq V] [Finite W]
    (G : DistGraph V) (hno : ¬ G.HasNegCycle) (f : W ↪ V) (v' : W → ℝ) :
    (G.canonicalize.restrict f).Sat v' ↔ ∃ v : V → ℝ, G.Sat v ∧ ∀ w, v (f w) = v' w := by
  classical
  have : Fintype W := Fintype.ofFinite W
  constructor
  · intro hv'
    let gaps : Finset ℝ :=
      Finset.univ.image fun p : Option W × Option W ↦
        match G.canonicalize.weight (Option.map f p.1) (Option.map f p.2) with
        | .finite .lt c => (c : ℝ) - (evalVal v' p.2 - evalVal v' p.1)
        | _ => 1
    let δ : ℝ := (insert (1 : ℝ) gaps).min' (Finset.insert_nonempty 1 gaps)
    have hδpos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro r hr
      simp only [Finset.mem_insert, gaps, Finset.mem_image, Finset.mem_univ, true_and] at hr
      rcases hr with rfl | ⟨⟨a, b⟩, rfl⟩
      · norm_num
      · cases hw : G.canonicalize.weight (Option.map f a) (Option.map f b) with
        | infty => norm_num
        | finite s c =>
          cases s with
          | le => norm_num
          | lt =>
            have hsat := (sat_iff _ _).1 hv' a b
            rw [restrict_weight, hw, Bound.sat_finite_lt] at hsat
            linarith
    have hδ1 : δ ≤ 1 := Finset.min'_le _ 1 (Finset.mem_insert_self 1 gaps)
    have hδgap : ∀ (a b : Option W) (c : ℤ),
        G.canonicalize.weight (Option.map f a) (Option.map f b) = .finite .lt c →
        δ ≤ (c : ℝ) - (evalVal v' b - evalVal v' a) := by
      intro a b c hw
      have hmem : (c : ℝ) - (evalVal v' b - evalVal v' a) ∈ insert (1 : ℝ) gaps := by
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        refine ⟨(a, b), Finset.mem_univ _, ?_⟩
        simp [hw]
      exact Finset.min'_le _ _ hmem
    let N : ℕ := Fintype.card (Option V)
    let ε : ℝ := δ / (2 * ((N : ℝ) + 1))
    have hεpos : 0 < ε := by positivity
    have hεle : ((N : ℕ) : ℝ) * ε < δ := by
      dsimp only [ε]
      have hden : 0 < 2 * ((N : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    have hsimple := project_augmented_walk_nonneg G hno f v' hv' hδ1 hδgap hεpos hεle
    obtain ⟨φ, hφ0, hφ⟩ := exists_potential_zero_at (none : Option V)
      (augWeight G f v' ε) hsimple
    have haug_le : ∀ (x y : Option V) (r : ℝ),
        augWeight G f v' ε x y ≤ WithTop.some r → φ y - φ x ≤ r := by
      intro x y r hr
      cases hW : augWeight G f v' ε x y with
      | top => rw [hW] at hr; exact False.elim (WithTop.not_top_le_coe r hr)
      | coe r' =>
        rw [hW] at hr
        have h1 := hφ x y r' hW
        have h2 : r' ≤ r := WithTop.coe_le_coe.1 hr
        linarith
    refine ⟨fun x ↦ φ (some x), ?_, ?_⟩
    · rw [sat_iff]
      intro x y
      have heval : ∀ z : Option V, evalVal (fun a ↦ φ (some a)) z = φ z := by
        intro z; cases z <;> simp [hφ0]
      rw [heval x, heval y]
      cases hw : G.weight x y with
      | infty => exact Bound.sat_infty _
      | finite s c =>
        cases s with
        | le =>
          rw [Bound.sat_finite_le]
          exact haug_le x y (c : ℝ) (by simpa [hw] using augWeight_le_base G f v' ε x y)
        | lt =>
          rw [Bound.sat_finite_lt]
          have hle := haug_le x y ((c : ℝ) - ε)
            (by simpa [hw] using augWeight_le_base G f v' ε x y)
          linarith
    · intro w
      have hle1 : φ (some (f w)) - φ none ≤ v' w :=
        haug_le none (some (f w)) (v' w) (augWeight_le_pin_pos G f v' ε w)
      have hle2 : φ none - φ (some (f w)) ≤ -v' w :=
        haug_le (some (f w)) none (-v' w) (augWeight_le_pin_neg G f v' ε w)
      linarith
  · rintro ⟨v, hv, hvf⟩
    rw [sat_iff]
    intro a b
    have hcan : G.canonicalize.Sat v := (canonicalize_sat_iff G v).2 hv
    have heq : ∀ z : Option W, evalVal v (Option.map f z) = evalVal v' z := by
      intro z; cases z with
      | none => simp
      | some w => simpa using hvf w
    have h := (sat_iff _ _).1 hcan (Option.map f a) (Option.map f b)
    rw [restrict_weight, ← heq a, ← heq b]
    exact h

/-- Time-elapse (future closure) of a distance graph: remove all upper bounds `0 → x`
(`none → some x`) while keeping lower bounds `x → 0` and difference bounds `x → y`. -/
def timeElapse (G : DistGraph V) : DistGraph V where
  weight x y := match x, y with
    | none, some _ => .infty
    | _, _ => G.weight x y

@[simp]
theorem timeElapse_weight_none_none (G : DistGraph V) :
    G.timeElapse.weight none none = G.weight none none := by rfl

@[simp]
theorem timeElapse_weight_none_some (G : DistGraph V) (x : V) :
    G.timeElapse.weight none (some x) = .infty := by rfl

@[simp]
theorem timeElapse_weight_some_none (G : DistGraph V) (x : V) :
    G.timeElapse.weight (some x) none = G.weight (some x) none := by rfl

@[simp]
theorem timeElapse_weight_some_some (G : DistGraph V) (x y : V) :
    G.timeElapse.weight (some x) (some y) = G.weight (some x) (some y) := by rfl

/-- **Exact DBM time-elapse**: on a canonical consistent distance graph `G`, `⟦G.timeElapse⟧` is
precisely `{v + d | v ∈ ⟦G⟧, d ≥ 0}`. -/
theorem timeElapse_canonicalize_semantics [Fintype V] [DecidableEq V]
    (G : DistGraph V) (hno : ¬ G.HasNegCycle) (w : V → ℝ) :
    G.canonicalize.timeElapse.Sat w ↔
      ∃ (v : V → ℝ) (d : ℝ), 0 ≤ d ∧ G.Sat v ∧ ∀ x, w x = v x + d := by
  classical
  have hcan := (isCanonical_iff _).1 (canonicalize_isCanonical G hno)
  constructor
  · intro hw
    have hw' := (sat_iff _ _).1 hw
    let lowerVals : Finset ℝ :=
      insert (0 : ℝ) (Finset.univ.image fun x : V ↦
        match G.canonicalize.weight none (some x) with
        | .finite _ c => w x - (c : ℝ)
        | .infty => 0)
    let L : ℝ := lowerVals.max' (Finset.insert_nonempty (0 : ℝ) _)
    have h0L : 0 ≤ L := Finset.le_max' lowerVals (0 : ℝ) (Finset.mem_insert_self (0 : ℝ) _)
    let upperFin : Finset V := Finset.univ.filter fun y : V ↦
      G.canonicalize.weight (some y) none ≠ .infty
    have hL_le_upper : ∀ (y : V) (s : Strictness) (c : ℤ),
        G.canonicalize.weight (some y) none = .finite s c →
        (Bound.finite s c).Sat (L - w y) := by
      intro y s c hy
      have hmemL : L ∈ lowerVals := Finset.max'_mem lowerVals _
      simp only [lowerVals, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmemL
      rcases hmemL with hL0 | ⟨x, hLx⟩
      · rw [hL0, zero_sub]
        have hwy := hw' (some y) none
        simp only [timeElapse_weight_some_none, evalVal_none, evalVal_some, hy, zero_sub] at hwy
        exact hwy
      · cases hx : G.canonicalize.weight none (some x) with
        | infty =>
          rw [hx] at hLx
          rw [← hLx, zero_sub]
          have hwy := hw' (some y) none
          simp only [timeElapse_weight_some_none, evalVal_none, evalVal_some, hy, zero_sub] at hwy
          exact hwy
        | finite sx cx =>
          rw [hx] at hLx
          rw [← hLx]
          have htri := hcan.2 (some y) none (some x)
          rw [hy, hx, Bound.finite_add_finite] at htri
          have hwyx := hw' (some y) (some x)
          simp only [timeElapse_weight_some_some, evalVal_some] at hwyx
          have hsum := Bound.sat_mono htri hwyx
          cases s <;> cases sx <;>
            simp only [Strictness.le_add, Strictness.lt_add, Strictness.add_lt,
              Bound.sat_finite_le, Bound.sat_finite_lt, Int.cast_add] at hsum ⊢ <;> linarith
    have hstrict_gap : ∀ (x : V) (cx : ℤ),
        G.canonicalize.weight none (some x) = .finite .lt cx →
        ∀ (y : V) (sy : Strictness) (cy : ℤ),
          G.canonicalize.weight (some y) none = .finite sy cy →
          w x - (cx : ℝ) < w y + (cy : ℝ) := by
      intro x cx hx y sy cy hy
      have htri := hcan.2 (some y) none (some x)
      rw [hy, hx, Bound.finite_add_finite] at htri
      have hwyx := hw' (some y) (some x)
      simp only [timeElapse_weight_some_some, evalVal_some] at hwyx
      have hsum := Bound.sat_mono htri hwyx
      cases sy <;>
        simp only [Strictness.add_lt, Bound.sat_finite_lt, Int.cast_add] at hsum <;> linarith
    by_cases hUempty : upperFin = ∅
    · refine ⟨fun x ↦ w x - (L + 1), L + 1, by linarith, ?_, fun x ↦ by ring⟩
      have hsatCan : G.canonicalize.Sat (fun x ↦ w x - (L + 1)) := by
        rw [sat_iff]
        intro x y
        cases x with
        | none =>
          cases y with
          | none =>
            rw [hcan.1 none, sub_self, Bound.sat_zero_iff]
          | some z =>
            simp only [evalVal_none, evalVal_some, sub_zero]
            cases hz : G.canonicalize.weight none (some z) with
            | infty => exact Bound.sat_infty _
            | finite sz cz =>
              have hleL : w z - (cz : ℝ) ≤ L := by
                apply Finset.le_max' lowerVals
                apply Finset.mem_insert_of_mem
                rw [Finset.mem_image]
                exact ⟨z, Finset.mem_univ z, by simp [hz]⟩
              cases sz <;> simp only [Bound.sat_finite_le, Bound.sat_finite_lt] <;> linarith
        | some z =>
          cases y with
          | none =>
            have hnot : z ∉ upperFin := by rw [hUempty]; exact Finset.notMem_empty z
            simp only [upperFin, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            rw [hnot]; exact Bound.sat_infty _
          | some z' =>
            simp only [evalVal_some]
            have hdiff : (w z' - (L + 1)) - (w z - (L + 1)) = w z' - w z := by ring
            rw [hdiff]
            simpa only [timeElapse_weight_some_some, evalVal_some] using hw' (some z) (some z')
      exact (canonicalize_sat_iff G _).1 hsatCan
    · have hUne : upperFin.Nonempty := Finset.nonempty_iff_ne_empty.2 hUempty
      let upperVal : V → ℝ := fun y ↦
        match G.canonicalize.weight (some y) none with
        | .finite _ c => w y + (c : ℝ)
        | .infty => 0
      let U : ℝ := (upperFin.image upperVal).min' (hUne.image upperVal)
      have hLU : L ≤ U := by
        rw [Finset.le_min'_iff]
        intro u hu
        rcases Finset.mem_image.1 hu with ⟨y, hy, rfl⟩
        simp only [upperFin, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        cases hwy : G.canonicalize.weight (some y) none with
        | infty => exact absurd hwy hy
        | finite sy cy =>
          have hs := hL_le_upper y sy cy hwy
          simp only [upperVal, hwy]
          cases sy <;> simp only [Bound.sat_finite_le, Bound.sat_finite_lt] at hs <;> linarith
      let d : ℝ := (L + U) / 2
      have hd0 : 0 ≤ d := by dsimp only [d]; linarith
      refine ⟨fun x ↦ w x - d, d, hd0, ?_, fun x ↦ by ring⟩
      have hsatCan : G.canonicalize.Sat (fun x ↦ w x - d) := by
        rw [sat_iff]
        intro x y
        cases x with
        | none =>
          cases y with
          | none => rw [hcan.1 none, sub_self, Bound.sat_zero_iff]
          | some z =>
            simp only [evalVal_none, evalVal_some, sub_zero]
            cases hz : G.canonicalize.weight none (some z) with
            | infty => exact Bound.sat_infty _
            | finite sz cz =>
              have hleL : w z - (cz : ℝ) ≤ L := by
                apply Finset.le_max' lowerVals
                apply Finset.mem_insert_of_mem
                rw [Finset.mem_image]
                exact ⟨z, Finset.mem_univ z, by simp [hz]⟩
              cases sz with
              | le => rw [Bound.sat_finite_le]; dsimp only [d]; linarith
              | lt =>
                rw [Bound.sat_finite_lt]
                have hltU : w z - (cz : ℝ) < U := by
                  rw [Finset.lt_min'_iff]
                  intro u hu
                  rcases Finset.mem_image.1 hu with ⟨y', hy', rfl⟩
                  simp only [upperFin, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
                  cases hwy' : G.canonicalize.weight (some y') none with
                  | infty => exact absurd hwy' hy'
                  | finite sy' cy' =>
                    simp only [upperVal, hwy']
                    exact hstrict_gap z cz hz y' sy' cy' hwy'
                dsimp only [d]; linarith
        | some z =>
          cases y with
          | none =>
            simp only [evalVal_some, evalVal_none, zero_sub]
            cases hz : G.canonicalize.weight (some z) none with
            | infty => exact Bound.sat_infty _
            | finite sz cz =>
              have hzmem : z ∈ upperFin := by
                simp only [upperFin, Finset.mem_filter, Finset.mem_univ, true_and, hz]
                intro hc; cases hc
              have hUle : U ≤ w z + (cz : ℝ) := by
                have h1 := Finset.min'_le (upperFin.image upperVal) (upperVal z)
                  (Finset.mem_image_of_mem upperVal hzmem)
                simpa [upperVal, hz] using h1
              have hLsat := hL_le_upper z sz cz hz
              cases sz with
              | le =>
                rw [Bound.sat_finite_le]
                dsimp only [d]; linarith
              | lt =>
                rw [Bound.sat_finite_lt] at hLsat ⊢
                dsimp only [d]; linarith
          | some z' =>
            simp only [evalVal_some]
            have hdiff : (w z' - d) - (w z - d) = w z' - w z := by ring
            rw [hdiff]
            simpa only [timeElapse_weight_some_some, evalVal_some] using hw' (some z) (some z')
      exact (canonicalize_sat_iff G _).1 hsatCan
  · rintro ⟨v, d, hd0, hv, hw⟩
    have hsatCan := (sat_iff _ _).1 ((canonicalize_sat_iff G v).2 hv)
    rw [sat_iff]
    intro x y
    cases x with
    | none =>
      cases y with
      | none =>
        simpa only [timeElapse_weight_none_none, evalVal_none] using hsatCan none none
      | some z =>
        rw [timeElapse_weight_none_some]
        exact Bound.sat_infty _
    | some z =>
      cases y with
      | none =>
        have h0 := hsatCan (some z) none
        simp only [timeElapse_weight_some_none, evalVal_some, evalVal_none, hw z] at h0 ⊢
        cases hgz : G.canonicalize.weight (some z) none with
        | infty => exact Bound.sat_infty _
        | finite sz cz =>
          rw [hgz] at h0
          cases sz <;> simp only [Bound.sat_finite_le, Bound.sat_finite_lt] at h0 ⊢ <;> linarith
      | some z' =>
        have h0 := hsatCan (some z) (some z')
        simp only [timeElapse_weight_some_some, evalVal_some, hw z, hw z'] at h0 ⊢
        have hdiff : (v z' + d) - (v z + d) = v z' - v z := by ring
        rw [hdiff]
        exact h0

end DistGraph

end Papers.arxiv_2501_17576
