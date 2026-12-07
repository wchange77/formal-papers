module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.RelClasses
public import Papers.arxiv_2610_12371.SimplicialField

import Mathlib.Tactic.Ring

/-!
# Simulation of Simplicity (SOS) Tie-Breaking Orders

Formalizes general Simulation of Simplicity (SOS) strict total orders `sosRel` parameterized by
finite vertex enumerations `e : V ≃ Fin (Fintype.card V)` (`sec-background.tex` lines 6–7),
proves equivalence with column-major 3D grid tie-breaking `sosLt` via `columnMajorEquiv3D`, and
provides finite extremum selection utilities (`minRel`, `maxRel`) for arbitrary strict total
orders.

## Main declarations

- `Papers.arxiv_2610_12371.sosRel`: strict total order breaking equal scalar values by `e`.
- `Papers.arxiv_2610_12371.instIsStrictTotalOrderSosRel`: `IsStrictTotalOrder` instance for any
  scalar field `f` and enumeration `e`.
- `Papers.arxiv_2610_12371.sosRel_iff_lt`, `Papers.arxiv_2610_12371.sosRel_eq_lt`,
  `Papers.arxiv_2610_12371.sosRel_neg_rev`: collapse to `f u < f v` under injectivity and
  reversal under negation with `Fin.revPerm`.
- `Papers.arxiv_2610_12371.columnMajorEquiv3D`,
  `Papers.arxiv_2610_12371.sosLt_iff_sosRel`: explicit column-major enumeration of
  `GridPoint3D nx ny nz` identifying `sosLt` with `sosRel`.
- `Papers.arxiv_2610_12371.minRel`, `Papers.arxiv_2610_12371.maxRel`: canonical extrema in a
  nonempty `Finset V` under any strict total order `lt`.
-/

public section

namespace Papers.arxiv_2610_12371

/-- General Simulation of Simplicity (SOS) tie-breaking strict order induced by a vertex
enumeration `e : V ≃ Fin (Fintype.card V)` (`sec-background.tex` lines 6–7): `sosRel e f u v` iff
`f u < f v`, or `f u = f v` and `e u < e v`. -/
@[expose]
def sosRel {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ)
    (u v : V) : Prop :=
  f u < f v ∨ (f u = f v ∧ (e u : ℕ) < (e v : ℕ))

/-- Definitional equation for `sosRel`. -/
theorem sosRel_iff {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ)
    (u v : V) : sosRel e f u v ↔ f u < f v ∨ (f u = f v ∧ (e u : ℕ) < (e v : ℕ)) :=
  Iff.rfl

/-- `sosRel` refines strict scalar inequality `f u < f v`. -/
theorem sosRel_of_lt {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ}
    {u v : V} (h : f u < f v) : sosRel e f u v :=
  Or.inl h

/-- `sosRel e f u v` implies `f u ≤ f v`. -/
theorem le_of_sosRel {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ}
    {u v : V} (h : sosRel e f u v) : f u ≤ f v :=
  h.elim le_of_lt fun ⟨heq, _⟩ ↦ heq.le

/-- When `f` is vertex-injective, `sosRel e f u v` is equivalent to `f u < f v`. -/
theorem sosRel_iff_lt {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ}
    (hinj : Function.Injective f) (u v : V) : sosRel e f u v ↔ f u < f v :=
  ⟨fun h ↦ h.elim id fun ⟨heq, hlt⟩ ↦ by rw [hinj heq] at hlt; exact False.elim (lt_irrefl _ hlt),
   Or.inl⟩

/-- When `f` is vertex-injective, `sosRel e f` equals `fun u v ↦ f u < f v`. -/
theorem sosRel_eq_lt {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ}
    (hinj : Function.Injective f) : sosRel e f = (fun u v ↦ f u < f v) :=
  funext fun u ↦ funext fun v ↦ propext (sosRel_iff_lt e hinj u v)

/-- Any injective real-valued function induces a strict total order on its domain via `<`. -/
theorem isStrictTotalOrder_lt_of_injective {V : Type*} {f : V → ℝ}
    (hinj : Function.Injective f) : IsStrictTotalOrder V (fun u v ↦ f u < f v) where
  irrefl _ h := lt_irrefl _ h
  trans _ _ _ h1 h2 := lt_trans h1 h2
  trichotomous _ _ h1 h2 :=
    (lt_trichotomy (f _) (f _)).elim (fun h ↦ absurd h h1) fun h ↦
      h.elim (fun heq ↦ hinj heq) fun h' ↦ absurd h' h2

/-- When `lt` is a strict total order extending `f u < f v`, `lt u v` implies `f u ≤ f v`. -/
theorem le_of_lt_extend {V : Type*} {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) {u v : V} (h : lt u v) : f u ≤ f v := by
  by_contra hnot
  exact irrefl_of lt u (trans_of lt h (hlt (not_le.mp hnot)))

/-- When `lt` extends `f u < f v`, `¬ lt b a` implies `f a ≤ f b`. -/
theorem le_of_not_lt_extend {V : Type*} {f : V → ℝ} {lt : V → V → Prop}
    (hlt : ∀ {u v : V}, f u < f v → lt u v) {a b : V} (h : ¬ lt b a) : f a ≤ f b := by
  by_contra hnot
  exact h (hlt (not_le.mp hnot))

/-- For any scalar field `f` and vertex indexing `e`, `sosRel e f` is a strict total order. -/
instance instIsStrictTotalOrderSosRel {V : Type*} [Fintype V]
    (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ) :
    IsStrictTotalOrder V (sosRel e f) where
  irrefl _ h := h.elim (lt_irrefl _) fun ⟨_, hlt⟩ ↦ lt_irrefl _ hlt
  trans _ _ _ h1 h2 := by
    rcases h1 with h1 | ⟨e1, k1⟩ <;> rcases h2 with h2 | ⟨e2, k2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lt_trans k1 k2⟩
  trichotomous a b hab hba := by
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact absurd (Or.inl h) hab
    · rcases lt_trichotomy (e a : ℕ) (e b : ℕ) with k | k | k
      · exact absurd (Or.inr ⟨h, k⟩) hab
      · exact e.injective (Fin.ext k)
      · exact absurd (Or.inr ⟨h.symm, k⟩) hba
    · exact absurd (Or.inl h) hba

/-- Reversing both scalar sign and enumeration index reverses `sosRel`. -/
theorem sosRel_neg_rev {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ)
    (u v : V) : sosRel (e.trans Fin.revPerm) (fun z ↦ -f z) u v ↔ sosRel e f v u := by
  simp only [sosRel, neg_lt_neg_iff, neg_inj, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
  have hu : (e u : ℕ) < Fintype.card V := (e u).isLt
  have hv : (e v : ℕ) < Fintype.card V := (e v).isLt
  exact or_congr Iff.rfl (and_congr eq_comm (by omega))

/-- Every nonempty finite set admits a minimum element under any strict total order `lt`. -/
theorem exists_min_rel {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (S : Finset V) (hS : S.Nonempty) : ∃ m ∈ S, ∀ z ∈ S, ¬ lt z m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert a S ha ih =>
    by_cases hSne : S.Nonempty
    · obtain ⟨m, hmS, hmin⟩ := ih hSne
      rcases trichotomous_of lt a m with ham | rfl | hma
      · refine ⟨a, Finset.mem_insert_self a S, fun z hz hza ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact irrefl_of lt z hza
        · exact hmin z hzS (trans_of lt hza ham)
      · exact ⟨a, Finset.mem_insert_self a S, fun z hz hza ↦
          (Finset.mem_insert.mp hz).elim (fun h ↦ irrefl_of lt z (h ▸ hza))
            (fun hzS ↦ hmin z hzS hza)⟩
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun z hz hzm ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact asymm_of lt hma hzm
        · exact hmin z hzS hzm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      refine ⟨a, Finset.mem_singleton_self a, fun z hz hza ↦ ?_⟩
      rw [Finset.mem_singleton.mp hz] at hza
      exact irrefl_of lt a hza

/-- Canonical minimum element of a nonempty `Finset V` under a strict total order `lt`. -/
@[expose]
noncomputable def minRel {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (S : Finset V) (hS : S.Nonempty) : V :=
  Classical.choose (exists_min_rel lt S hS)

/-- `minRel lt S hS` belongs to `S`. -/
theorem minRel_mem {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (S : Finset V) (hS : S.Nonempty) : minRel lt S hS ∈ S :=
  (Classical.choose_spec (exists_min_rel lt S hS)).1

/-- No element of `S` is strictly smaller under `lt` than `minRel lt S hS`. -/
theorem minRel_not_lt {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (S : Finset V) (hS : S.Nonempty) {z : V} (hz : z ∈ S) : ¬ lt z (minRel lt S hS) :=
  (Classical.choose_spec (exists_min_rel lt S hS)).2 z hz

/-- Uniqueness characterization of `minRel lt S hS`. -/
theorem minRel_eq_iff {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (S : Finset V) (hS : S.Nonempty) (m : V) :
    minRel lt S hS = m ↔ m ∈ S ∧ ∀ z ∈ S, ¬ lt z m := by
  refine ⟨fun h ↦ h ▸ ⟨minRel_mem lt S hS, fun z hz ↦ minRel_not_lt lt S hS hz⟩,
    fun ⟨hmS, hmin⟩ ↦ ?_⟩
  rcases trichotomous_of lt (minRel lt S hS) m with h | h | h
  · exact False.elim (hmin _ (minRel_mem lt S hS) h)
  · exact h
  · exact False.elim (minRel_not_lt lt S hS hmS h)

/-- Canonical maximum element of a nonempty `Finset V` under a strict total order `lt`. -/
@[expose]
noncomputable def maxRel {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (S : Finset V) (hS : S.Nonempty) : V :=
  @minRel V (fun u v ↦ lt v u) inferInstance S hS

/-- `maxRel lt S hS` belongs to `S`. -/
theorem maxRel_mem {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (S : Finset V) (hS : S.Nonempty) : maxRel lt S hS ∈ S :=
  minRel_mem (fun u v ↦ lt v u) S hS

/-- No element of `S` is strictly larger under `lt` than `maxRel lt S hS`. -/
theorem maxRel_not_lt {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (S : Finset V) (hS : S.Nonempty) {z : V} (hz : z ∈ S) : ¬ lt (maxRel lt S hS) z :=
  minRel_not_lt (fun u v ↦ lt v u) S hS hz

/-- Uniqueness characterization of `maxRel lt S hS`. -/
theorem maxRel_eq_iff {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (S : Finset V) (hS : S.Nonempty) (r : V) :
    maxRel lt S hS = r ↔ r ∈ S ∧ ∀ z ∈ S, ¬ lt r z :=
  minRel_eq_iff (fun u v ↦ lt v u) S hS r

private def colMajorIdx (nx ny nz : ℕ) (p : GridPoint3D nx ny nz) : ℕ :=
  (p.1 : ℕ) + (nx + 1) * ((p.2.1 : ℕ) + (ny + 1) * (p.2.2 : ℕ))

private lemma colMajorIdx_lt (nx ny nz : ℕ) (p : GridPoint3D nx ny nz) :
    colMajorIdx nx ny nz p < (nx + 1) * ((ny + 1) * (nz + 1)) := by
  dsimp [colMajorIdx]
  have hx := p.1.isLt; have hy := p.2.1.isLt; have hz := p.2.2.isLt
  calc (p.1 : ℕ) + (nx + 1) * ((p.2.1 : ℕ) + (ny + 1) * (p.2.2 : ℕ))
      < (nx + 1) + (nx + 1) * ((p.2.1 : ℕ) + (ny + 1) * (p.2.2 : ℕ)) := by omega
    _ = (nx + 1) * (1 + (p.2.1 : ℕ) + (ny + 1) * (p.2.2 : ℕ)) := by ring
    _ ≤ (nx + 1) * ((ny + 1) + (ny + 1) * (p.2.2 : ℕ)) := Nat.mul_le_mul_left _ (by omega)
    _ = (nx + 1) * ((ny + 1) * ((p.2.2 : ℕ) + 1)) := by ring
    _ ≤ (nx + 1) * ((ny + 1) * (nz + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

private lemma card_gridPoint3D (nx ny nz : ℕ) :
    Fintype.card (GridPoint3D nx ny nz) = (nx + 1) * ((ny + 1) * (nz + 1)) := by
  simp only [Fintype.card_prod, Fintype.card_fin]

/-- Column-major (Fortran-order) vertex enumeration of `GridPoint3D nx ny nz`. -/
def columnMajorEquiv3D (nx ny nz : ℕ) :
    GridPoint3D nx ny nz ≃ Fin (Fintype.card (GridPoint3D nx ny nz)) where
  toFun p := ⟨colMajorIdx nx ny nz p, (card_gridPoint3D nx ny nz).symm ▸ colMajorIdx_lt nx ny nz p⟩
  invFun i :=
    let hi : (i : ℕ) < (nx + 1) * ((ny + 1) * (nz + 1)) :=
      (card_gridPoint3D nx ny nz) ▸ i.isLt
    let q : ℕ := (i : ℕ) / (nx + 1)
    have hq : q < (ny + 1) * (nz + 1) := Nat.div_lt_of_lt_mul hi
    (⟨(i : ℕ) % (nx + 1), Nat.mod_lt _ (Nat.succ_pos nx)⟩,
     ⟨q % (ny + 1), Nat.mod_lt _ (Nat.succ_pos ny)⟩,
     ⟨q / (ny + 1), Nat.div_lt_of_lt_mul hq⟩)
  left_inv p := by
    rcases p with ⟨x, y, z⟩
    have hx := x.isLt; have hy := y.isLt
    have hmod1 : colMajorIdx nx ny nz (x, y, z) % (nx + 1) = (x : ℕ) := by
      dsimp [colMajorIdx]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hdiv1 : colMajorIdx nx ny nz (x, y, z) / (nx + 1) =
        (y : ℕ) + (ny + 1) * (z : ℕ) := by
      dsimp [colMajorIdx]
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos nx), Nat.div_eq_of_lt hx, zero_add]
    ext
    · exact hmod1
    · dsimp; rw [hdiv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    · dsimp; rw [hdiv1, Nat.add_mul_div_left _ _ (Nat.succ_pos ny), Nat.div_eq_of_lt hy, zero_add]
  right_inv i := by
    ext
    dsimp [colMajorIdx]
    have h1 : (i : ℕ) / (nx + 1) % (ny + 1) + (ny + 1) * ((i : ℕ) / (nx + 1) / (ny + 1)) =
        (i : ℕ) / (nx + 1) := by
      rw [mul_comm, add_comm]; exact Nat.div_add_mod' ((i : ℕ) / (nx + 1)) (ny + 1)
    rw [h1, mul_comm, add_comm]; exact Nat.div_add_mod' (i : ℕ) (nx + 1)

private lemma columnMajorEquiv3D_val (nx ny nz : ℕ) (p : GridPoint3D nx ny nz) :
    (columnMajorEquiv3D nx ny nz p : ℕ) = colMajorIdx nx ny nz p :=
  rfl

private lemma colMajorIdx_lt_iff (nx ny nz : ℕ) (p q : GridPoint3D nx ny nz) :
    colMajorIdx nx ny nz p < colMajorIdx nx ny nz q ↔
      p.2.2 < q.2.2 ∨ (p.2.2 = q.2.2 ∧ (p.2.1 < q.2.1 ∨ (p.2.1 = q.2.1 ∧ p.1 < q.1))) := by
  have fwd : ∀ a b : GridPoint3D nx ny nz,
      (a.2.2 < b.2.2 ∨ (a.2.2 = b.2.2 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.1 < b.1)))) →
      colMajorIdx nx ny nz a < colMajorIdx nx ny nz b := by
    intro a b hab
    dsimp [colMajorIdx]
    have ha1 := a.1.isLt; have ha2 := a.2.1.isLt
    rcases hab with hz | ⟨hz, hy | ⟨hy, hx⟩⟩
    · have hz1 : (a.2.2 : ℕ) + 1 ≤ (b.2.2 : ℕ) := hz
      calc (a.1 : ℕ) + (nx + 1) * ((a.2.1 : ℕ) + (ny + 1) * (a.2.2 : ℕ))
          < (nx + 1) + (nx + 1) * ((a.2.1 : ℕ) + (ny + 1) * (a.2.2 : ℕ)) := by omega
        _ = (nx + 1) * (1 + (a.2.1 : ℕ) + (ny + 1) * (a.2.2 : ℕ)) := by ring
        _ ≤ (nx + 1) * ((ny + 1) + (ny + 1) * (a.2.2 : ℕ)) := Nat.mul_le_mul_left _ (by omega)
        _ = (nx + 1) * ((ny + 1) * ((a.2.2 : ℕ) + 1)) := by ring
        _ ≤ (nx + 1) * ((b.2.1 : ℕ) + (ny + 1) * (b.2.2 : ℕ)) :=
          Nat.mul_le_mul_left _ (le_add_of_nonneg_of_le (Nat.zero_le _)
            (Nat.mul_le_mul_left _ hz1))
        _ ≤ (b.1 : ℕ) + (nx + 1) * ((b.2.1 : ℕ) + (ny + 1) * (b.2.2 : ℕ)) := by omega
    · have hy1 : (a.2.1 : ℕ) + 1 ≤ (b.2.1 : ℕ) := hy
      rw [Fin.ext_iff.mp hz]
      calc (a.1 : ℕ) + (nx + 1) * ((a.2.1 : ℕ) + (ny + 1) * (b.2.2 : ℕ))
          < (nx + 1) + (nx + 1) * ((a.2.1 : ℕ) + (ny + 1) * (b.2.2 : ℕ)) := by omega
        _ = (nx + 1) * (((a.2.1 : ℕ) + 1) + (ny + 1) * (b.2.2 : ℕ)) := by ring
        _ ≤ (nx + 1) * ((b.2.1 : ℕ) + (ny + 1) * (b.2.2 : ℕ)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ ≤ (b.1 : ℕ) + (nx + 1) * ((b.2.1 : ℕ) + (ny + 1) * (b.2.2 : ℕ)) := by omega
    · rw [Fin.ext_iff.mp hz, Fin.ext_iff.mp hy]
      have hx1 : (a.1 : ℕ) < (b.1 : ℕ) := hx
      omega
  refine ⟨fun h ↦ ?_, fwd p q⟩
  rcases lt_trichotomy p.2.2 q.2.2 with hz | hz | hz
  · exact Or.inl hz
  · rcases lt_trichotomy p.2.1 q.2.1 with hy | hy | hy
    · exact Or.inr ⟨hz, Or.inl hy⟩
    · rcases lt_trichotomy p.1 q.1 with hx | hx | hx
      · exact Or.inr ⟨hz, Or.inr ⟨hy, hx⟩⟩
      · have hpq : p = q := Prod.ext hx (Prod.ext hy hz)
        exact absurd (hpq ▸ h) (lt_irrefl _)
      · exact absurd (lt_trans h (fwd q p (Or.inr ⟨hz.symm, Or.inr ⟨hy.symm, hx⟩⟩))) (lt_irrefl _)
    · exact absurd (lt_trans h (fwd q p (Or.inr ⟨hz.symm, Or.inl hy⟩))) (lt_irrefl _)
  · exact absurd (lt_trans h (fwd q p (Or.inl hz))) (lt_irrefl _)

/-- `sosLt` on 3D structured grids coincides with `sosRel (columnMajorEquiv3D nx ny nz)`. -/
theorem sosLt_iff_sosRel (nx ny nz : ℕ) (f : GridPoint3D nx ny nz → ℝ)
    (p q : GridPoint3D nx ny nz) :
    sosLt f p q ↔ sosRel (columnMajorEquiv3D nx ny nz) f p q := by
  simp only [sosLt_iff, sosRel_iff, columnMajorEquiv3D_val, colMajorIdx_lt_iff]

end Papers.arxiv_2610_12371
