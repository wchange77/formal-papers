module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Schleimer, Henry Segerman, "Squares
   that Look Round: Transforming Spherical Images", arXiv:1605.01396 (v1),
   https://arxiv.org/abs/1605.01396. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.arxiv_1605_01396.Droste
public import Papers.arxiv_1605_01396.Mobius

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.FreeGroup.PingPong

/-!
# Two-Generator Schottky Groups, Ping-Pong Freeness, and Escape-Time Pullback

This module formalizes the Schottky group construction, ping-pong freeness, fundamental-domain
escape-time image pullback, and single-generator reduction to the straight Droste effect from
Schleimer and Segerman, *Squares that Look Round: Transforming Spherical Images*
(`arXiv:1605.01396v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1605_01396.IsHyperbolicMobius`,
  `Papers.arxiv_1605_01396.IsClosedSphericalDisk`,
  `Papers.arxiv_1605_01396.sphericalClosedDisk`: hyperbolic Möbius transformations and closed
  spherical disks in `OnePoint ℂ`.
- `Papers.arxiv_1605_01396.SchottkyGeneratorPair`,
  `Papers.arxiv_1605_01396.concreteSchottkyPair`,
  `Papers.arxiv_1605_01396.schottky_injective_freeGroup_lift`,
  `Papers.arxiv_1605_01396.SchottkyGeneratorPair.schottkySubgroupEquivFreeGroup`: two-generator
  Schottky configurations, concrete round-disk instantiation, and ping-pong freeness.
- `Papers.arxiv_1605_01396.SchottkyGeneratorPair.schottkyBlackRegion`,
  `Papers.arxiv_1605_01396.SchottkyGeneratorPair.schottkyStep`,
  `Papers.arxiv_1605_01396.SchottkyGeneratorPair.schottkyEscapePullback`,
  `Papers.arxiv_1605_01396.SchottkyGeneratorPair.schottkyImage`,
  `Papers.arxiv_1605_01396.SchottkyGeneratorPair.disjoint_freeGroup_smul_schottkyBlackRegion`:
  the black mask fundamental domain, escape-time pullback, invariance, and word uniqueness.
- `Papers.arxiv_1605_01396.SingleSchottkyDiskPair`,
  `Papers.arxiv_1605_01396.drosteSingleSchottkyPair`,
  `Papers.arxiv_1605_01396.compl_singleSchottkyDisks_eq_openDrosteAnnulus`,
  `Papers.arxiv_1605_01396.drosteSingleSchottkyEscapePullback_eq_straightDrostePullback`:
  reduction of the one-generator concentric Schottky group to the straight Droste effect.

## Source correspondence

- Section *"Schottky groups"* and Figure 9 (including Figure 9b) of
  `spherical_image_effects.tex` (`arXiv:1605.01396v1`).

## Formalization notes

- For closed Schottky disks $D_a, D_A, D_b, D_B$, the interior-to-exterior pairing satisfies
  $D_A = a^{-1}(\widehat{\mathbb{C}} \setminus \mathrm{int}\,D_a)$ and
  $D_B = b^{-1}(\widehat{\mathbb{C}} \setminus \mathrm{int}\,D_b)$
  (`DA_eq_inv_smul_compl_interior_Da`, `DB_eq_inv_smul_compl_interior_Db`), since
  $a^{-1}(\widehat{\mathbb{C}} \setminus D_a) = \mathrm{int}\,D_A$ is open.
- In the one-generator concentric reduction to the straight Droste effect
  (`drosteSingleSchottkyEscapePullback_eq_straightDrostePullback`), points on the boundary circles
  $\|z\| = r_1 (r_2 / r_1)^k$ ($k \in \mathbb{Z}$) alternate between the closed disk boundaries
  $\|z\| = r_1$ and $\|z\| = r_2$ and are excluded so the escape-time iteration enters the open
  annulus.
-/

public section

open Complex Function Metric OnePoint Set Topology
open scoped MatrixGroups Pointwise

namespace Papers.arxiv_1605_01396

/-! ### 1. Hyperbolic Möbius Transformations and Closed Spherical Disks -/

/-- A Möbius matrix $g \in \mathrm{GL}(2, \mathbb{C})$ is hyperbolic (zooming) if it is conjugate
in $\mathrm{GL}(2, \mathbb{C})$ modulo nonzero scalar multiples to `hyperbolicMobius lam` with
$0 < \lambda$ and $\lambda \ne 1$. -/
def IsHyperbolicMobius (g : GL (Fin 2) ℂ) : Prop :=
  ∃ (h : GL (Fin 2) ℂ) (u : ℂˣ) (lam : ℝ) (hlam : lam ≠ 0),
    0 < lam ∧ lam ≠ 1 ∧
    h * g * h⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) u * hyperbolicMobius lam hlam

@[simp, grind =]
theorem isHyperbolicMobius_iff (g : GL (Fin 2) ℂ) :
    IsHyperbolicMobius g ↔
      ∃ (h : GL (Fin 2) ℂ) (u : ℂˣ) (lam : ℝ) (hlam : lam ≠ 0),
        0 < lam ∧ lam ≠ 1 ∧
        h * g * h⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) u * hyperbolicMobius lam hlam := by
  rw [IsHyperbolicMobius]

/-- Every `hyperbolicMobius lam` with $0 < \lambda$ and $\lambda \ne 1$ is hyperbolic. -/
theorem isHyperbolicMobius_hyperbolicMobius {lam : ℝ} (hpos : 0 < lam) (hne : lam ≠ 1) :
    IsHyperbolicMobius (hyperbolicMobius lam hpos.ne') :=
  ⟨1, 1, lam, hpos.ne', hpos, hne, by simp⟩

/-- Conjugacy invariance of `IsHyperbolicMobius` in $\mathrm{GL}(2, \mathbb{C})$. -/
theorem IsHyperbolicMobius.conj {g : GL (Fin 2) ℂ} (hg : IsHyperbolicMobius g)
    (k : GL (Fin 2) ℂ) : IsHyperbolicMobius (k * g * k⁻¹) := by
  rcases hg with ⟨h, u, lam, hlam, hpos, hne, heq⟩
  exact ⟨h * k⁻¹, u, lam, hlam, hpos, hne, by rw [← heq]; group⟩

/-- A subset $D \subseteq \widehat{\mathbb{C}}$ is a closed spherical topological disk if it is
closed in `OnePoint ℂ` and homeomorphic to `Metric.closedBall (0 : ℂ) 1`. -/
def IsClosedSphericalDisk (D : Set (OnePoint ℂ)) : Prop :=
  IsClosed D ∧ Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1)

@[simp, grind =]
theorem isClosedSphericalDisk_iff (D : Set (OnePoint ℂ)) :
    IsClosedSphericalDisk D ↔ IsClosed D ∧ Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  rw [IsClosedSphericalDisk]

/-- Every closed spherical disk is closed in `OnePoint ℂ`. -/
theorem IsClosedSphericalDisk.isClosed {D : Set (OnePoint ℂ)} (hD : IsClosedSphericalDisk D) :
    IsClosed D := hD.1

/-- Every closed spherical disk is nonempty. -/
theorem IsClosedSphericalDisk.nonempty {D : Set (OnePoint ℂ)} (hD : IsClosedSphericalDisk D) :
    D.Nonempty := by
  rcases hD.2 with ⟨e⟩
  exact ⟨(e.symm ⟨0, by simp⟩).1, (e.symm ⟨0, by simp⟩).2⟩

/-- Möbius transformations in $\mathrm{GL}(2, \mathbb{C})$ preserve closed spherical disks. -/
theorem IsClosedSphericalDisk.smul {D : Set (OnePoint ℂ)} (hD : IsClosedSphericalDisk D)
    (g : GL (Fin 2) ℂ) : IsClosedSphericalDisk (g • D) := by
  have heq : g • D = Homeomorph.smul g '' D := rfl
  rcases hD.2 with ⟨e⟩
  exact ⟨heq ▸ (Homeomorph.smul g).isClosed_image.mpr hD.1,
    ⟨((Homeomorph.smul g).image D).symm.trans e⟩⟩

/-- The closed Euclidean disk $\overline{B}(c, r) \subset \mathbb{C}$ embedded in `OnePoint ℂ`. -/
noncomputable def sphericalClosedDisk (c : ℂ) (r : ℝ) : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall c r

@[simp, grind =]
theorem mem_sphericalClosedDisk_iff {c : ℂ} {r : ℝ} {p : OnePoint ℂ} :
    p ∈ sphericalClosedDisk c r ↔ ∃ z : ℂ, ‖z - c‖ ≤ r ∧ (z : OnePoint ℂ) = p := by
  simp [sphericalClosedDisk, Metric.mem_closedBall, dist_eq_norm]

/-- Every closed Euclidean ball of radius $r > 0$ in $\mathbb{C}$ embeds as a closed spherical
disk in `OnePoint ℂ`. -/
theorem isClosedSphericalDisk_sphericalClosedDisk (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsClosedSphericalDisk (sphericalClosedDisk c r) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨((isCompact_closedBall c r).image OnePoint.continuous_coe).isClosed, ?_⟩
  let aff : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ (r : ℂ) * z + c, invFun := fun w ↦ (r : ℂ)⁻¹ * (w - c)
      left_inv := fun z ↦ by field_simp [hr0]; ring
      right_inv := fun w ↦ by field_simp [hr0]; ring
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have himg : aff '' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall c r := by
    ext w; simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    refine ⟨?_, fun hw ↦ ⟨(r : ℂ)⁻¹ * (w - c), ?_, by dsimp [aff]; field_simp [hr0]; ring⟩⟩
    · rintro ⟨z, hz, rfl⟩; dsimp [aff]
      rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; nlinarith
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
      linarith
  exact ⟨(((aff.image _).trans (Homeomorph.setCongr himg)).trans
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (Metric.closedBall c r))).symm⟩

/-- The interior of `sphericalClosedDisk c r` ($r > 0$) is the embedded open ball `ball c r`. -/
theorem interior_sphericalClosedDisk (c : ℂ) {r : ℝ} (hr : 0 < r) :
    interior (sphericalClosedDisk c r) = ((↑) : ℂ → OnePoint ℂ) '' Metric.ball c r := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (interior_maximal (by rw [sphericalClosedDisk]; exact Set.image_mono ball_subset_closedBall)
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball))
  rcases interior_subset hp with ⟨z, _, rfl⟩
  have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' sphericalClosedDisk c r = Metric.closedBall c r := by
    rw [sphericalClosedDisk]; exact Set.preimage_image_eq _ OnePoint.coe_injective
  have hz_int : z ∈ interior (Metric.closedBall c r) :=
    mem_interior.mpr ⟨_, (Set.preimage_mono interior_subset).trans hpre.subset,
      isOpen_interior.preimage OnePoint.continuous_coe, hp⟩
  rw [interior_closedBall c hr.ne'] at hz_int
  exact ⟨z, hz_int, rfl⟩

/-! ### 2. Two-Generator Schottky Configurations and Ping-Pong Freeness -/

/-- A two-generator Schottky configuration on $\widehat{\mathbb{C}}$: two hyperbolic Möbius
transformations $a, b \in \mathrm{GL}(2, \mathbb{C})$ and four pairwise disjoint closed spherical
disks $D_a, D_A, D_b, D_B \subset \widehat{\mathbb{C}}$ paired interior-to-exterior. -/
structure SchottkyGeneratorPair where
  /-- First hyperbolic Möbius generator $a \in \mathrm{GL}(2, \mathbb{C})$. -/
  a : GL (Fin 2) ℂ
  /-- Second hyperbolic Möbius generator $b \in \mathrm{GL}(2, \mathbb{C})$. -/
  b : GL (Fin 2) ℂ
  /-- Closed disk $D_a$ paired with $D_A$ under $a$. -/
  Da : Set (OnePoint ℂ)
  /-- Closed disk $D_A$ whose interior maps onto $D_a^c$ under $a$. -/
  DA : Set (OnePoint ℂ)
  /-- Closed disk $D_b$ paired with $D_B$ under $b$. -/
  Db : Set (OnePoint ℂ)
  /-- Closed disk $D_B$ whose interior maps onto $D_b^c$ under $b$. -/
  DB : Set (OnePoint ℂ)
  /-- Hyperbolicity of $a$. -/
  ha : IsHyperbolicMobius a
  /-- Hyperbolicity of $b$. -/
  hb : IsHyperbolicMobius b
  /-- Closed-disk structure of $D_a$. -/
  hDa : IsClosedSphericalDisk Da
  /-- Closed-disk structure of $D_A$. -/
  hDA : IsClosedSphericalDisk DA
  /-- Closed-disk structure of $D_b$. -/
  hDb : IsClosedSphericalDisk Db
  /-- Closed-disk structure of $D_B$. -/
  hDB : IsClosedSphericalDisk DB
  /-- Disjointness of $D_a$ and $D_A$. -/
  disj_Da_DA : Disjoint Da DA
  /-- Disjointness of $D_a$ and $D_b$. -/
  disj_Da_Db : Disjoint Da Db
  /-- Disjointness of $D_a$ and $D_B$. -/
  disj_Da_DB : Disjoint Da DB
  /-- Disjointness of $D_A$ and $D_b$. -/
  disj_DA_Db : Disjoint DA Db
  /-- Disjointness of $D_A$ and $D_B$. -/
  disj_DA_DB : Disjoint DA DB
  /-- Disjointness of $D_b$ and $D_B$. -/
  disj_Db_DB : Disjoint Db DB
  /-- $a$ maps $\mathrm{int}\,D_A$ onto $D_a^c$. -/
  map_interior_DA : a • interior DA = Daᶜ
  /-- $a^{-1}$ maps $\mathrm{int}\,D_a$ onto $D_A^c$. -/
  map_interior_Da : a⁻¹ • interior Da = DAᶜ
  /-- $b$ maps $\mathrm{int}\,D_B$ onto $D_b^c$. -/
  map_interior_DB : b • interior DB = Dbᶜ
  /-- $b^{-1}$ maps $\mathrm{int}\,D_b$ onto $D_B^c$. -/
  map_interior_Db : b⁻¹ • interior Db = DBᶜ

/-- $a$ maps the exterior $D_A^c$ onto $\mathrm{int}\,D_a$. -/
theorem SchottkyGeneratorPair.smul_compl_DA (S : SchottkyGeneratorPair) :
    S.a • S.DAᶜ = interior S.Da := by rw [← S.map_interior_Da, smul_inv_smul]

/-- $a^{-1}$ maps the exterior $D_a^c$ onto $\mathrm{int}\,D_A$. -/
theorem SchottkyGeneratorPair.inv_smul_compl_Da (S : SchottkyGeneratorPair) :
    S.a⁻¹ • S.Daᶜ = interior S.DA := by rw [← S.map_interior_DA, inv_smul_smul]

/-- $b$ maps the exterior $D_B^c$ onto $\mathrm{int}\,D_b$. -/
theorem SchottkyGeneratorPair.smul_compl_DB (S : SchottkyGeneratorPair) :
    S.b • S.DBᶜ = interior S.Db := by rw [← S.map_interior_Db, smul_inv_smul]

/-- $b^{-1}$ maps the exterior $D_b^c$ onto $\mathrm{int}\,D_B$. -/
theorem SchottkyGeneratorPair.inv_smul_compl_Db (S : SchottkyGeneratorPair) :
    S.b⁻¹ • S.Dbᶜ = interior S.DB := by rw [← S.map_interior_DB, inv_smul_smul]

/-- $D_A$ equals $a^{-1}(\widehat{\mathbb{C}} \setminus \mathrm{int}\,D_a)$. -/
theorem SchottkyGeneratorPair.DA_eq_inv_smul_compl_interior_Da (S : SchottkyGeneratorPair) :
    S.DA = S.a⁻¹ • (interior S.Da)ᶜ := by rw [smul_set_compl, S.map_interior_Da, compl_compl]

/-- $D_B$ equals $b^{-1}(\widehat{\mathbb{C}} \setminus \mathrm{int}\,D_b)$. -/
theorem SchottkyGeneratorPair.DB_eq_inv_smul_compl_interior_Db (S : SchottkyGeneratorPair) :
    S.DB = S.b⁻¹ • (interior S.Db)ᶜ := by rw [smul_set_compl, S.map_interior_Db, compl_compl]

private lemma pow_smul_compl_subset_interior {g : GL (Fin 2) ℂ} {U V : Set (OnePoint ℂ)}
    (hdisj : Disjoint U V) (hmap : g • Vᶜ = interior U) :
    ∀ k : ℕ, g ^ (k + 1) • Vᶜ ⊆ interior U
  | 0 => by rw [pow_one, hmap]
  | k + 1 => by
    rw [pow_succ', mul_smul]
    exact (Set.smul_set_mono (pow_smul_compl_subset_interior hdisj hmap k)).trans
      ((Set.smul_set_mono (interior_subset.trans hdisj.subset_compl_right)).trans hmap.subset)

private lemma zpow_smul_subset_union {g : GL (Fin 2) ℂ} {U V W : Set (OnePoint ℂ)}
    (hUV : Disjoint U V) (hWU : W ⊆ Uᶜ) (hWV : W ⊆ Vᶜ)
    (hpos_map : g • Vᶜ = interior U) (hneg_map : g⁻¹ • Uᶜ = interior V)
    {n : ℤ} (hn : n ≠ 0) : g ^ n • W ⊆ U ∪ V := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (Set.smul_set_mono hWU).trans ((pow_smul_compl_subset_interior hUV.symm hneg_map k).trans
      (interior_subset.trans Set.subset_union_right))
  · exact absurd rfl hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [zpow_natCast]
    exact (Set.smul_set_mono hWV).trans ((pow_smul_compl_subset_interior hUV hpos_map k).trans
      (interior_subset.trans Set.subset_union_left))

/-- Every nonzero integer power $a^n$ ($n \ne 0$) maps $D_b \cup D_B$ into $D_a \cup D_A$. -/
theorem SchottkyGeneratorPair.zpow_a_smul_subset (S : SchottkyGeneratorPair) {n : ℤ}
    (hn : n ≠ 0) : S.a ^ n • (S.Db ∪ S.DB) ⊆ S.Da ∪ S.DA :=
  zpow_smul_subset_union S.disj_Da_DA
    (Set.union_subset S.disj_Da_Db.symm.subset_compl_right S.disj_Da_DB.symm.subset_compl_right)
    (Set.union_subset S.disj_DA_Db.symm.subset_compl_right S.disj_DA_DB.symm.subset_compl_right)
    S.smul_compl_DA S.inv_smul_compl_Da hn

/-- Every nonzero integer power $b^n$ ($n \ne 0$) maps $D_a \cup D_A$ into $D_b \cup D_B$. -/
theorem SchottkyGeneratorPair.zpow_b_smul_subset (S : SchottkyGeneratorPair) {n : ℤ}
    (hn : n ≠ 0) : S.b ^ n • (S.Da ∪ S.DA) ⊆ S.Db ∪ S.DB :=
  zpow_smul_subset_union S.disj_Db_DB
    (Set.union_subset S.disj_Da_Db.subset_compl_right S.disj_DA_Db.subset_compl_right)
    (Set.union_subset S.disj_Da_DB.subset_compl_right S.disj_DA_DB.subset_compl_right)
    S.smul_compl_DB S.inv_smul_compl_Db hn

/-- **Ping-pong freeness in $\mathrm{PGL}(2, \mathbb{C})$:** the projective Möbius generators of any
`SchottkyGeneratorPair` freely generate a rank-two free group. -/
theorem schottky_injective_freeGroup_lift_pgl (S : SchottkyGeneratorPair) :
    Function.Injective
      (FreeGroup.lift ![Matrix.ProjGenLinGroup.mk S.a, Matrix.ProjGenLinGroup.mk S.b]) := by
  have hdisj : Disjoint (S.Da ∪ S.DA) (S.Db ∪ S.DB) :=
    (S.disj_Da_Db.union_right S.disj_Da_DB).union_left (S.disj_DA_Db.union_right S.disj_DA_DB)
  refine FreeGroup.injective_lift_of_ping_pong_pair
    (S.hDa.nonempty.mono Set.subset_union_left) hdisj (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · rw [← map_zpow]; exact S.zpow_a_smul_subset hn
  · rw [← map_zpow]; exact S.zpow_b_smul_subset hn

/-- **Ping-pong freeness in $\mathrm{GL}(2, \mathbb{C})$:** `FreeGroup.lift ![S.a, S.b]` is
injective for every `S : SchottkyGeneratorPair`. -/
theorem schottky_injective_freeGroup_lift (S : SchottkyGeneratorPair) :
    Function.Injective (FreeGroup.lift ![S.a, S.b]) := by
  have hcomp : FreeGroup.lift ![Matrix.ProjGenLinGroup.mk S.a, Matrix.ProjGenLinGroup.mk S.b] =
      Matrix.ProjGenLinGroup.mk.comp (FreeGroup.lift ![S.a, S.b]) := by
    ext i; fin_cases i <;> simp
  refine Function.Injective.of_comp (f := Matrix.ProjGenLinGroup.mk) ?_
  change Function.Injective (Matrix.ProjGenLinGroup.mk.comp (FreeGroup.lift ![S.a, S.b]))
  rw [← hcomp]; exact schottky_injective_freeGroup_lift_pgl S

/-- **Ping-pong freeness in $\mathrm{PSL}(2, \mathbb{C})$:** any lifts $\gamma_a, \gamma_b \in
\mathrm{PSL}(2, \mathbb{C})$ of `S.a` and `S.b` freely generate a rank-two free subgroup. -/
theorem schottky_injective_freeGroup_lift_psl (S : SchottkyGeneratorPair) {γa γb : PSL(2, ℂ)}
    (ha : Matrix.ProjectiveSpecialLinearGroup.toPGL γa = Matrix.ProjGenLinGroup.mk S.a)
    (hb : Matrix.ProjectiveSpecialLinearGroup.toPGL γb = Matrix.ProjGenLinGroup.mk S.b) :
    Function.Injective (FreeGroup.lift ![γa, γb]) := by
  have hcomp : FreeGroup.lift ![Matrix.ProjGenLinGroup.mk S.a, Matrix.ProjGenLinGroup.mk S.b] =
      Matrix.ProjectiveSpecialLinearGroup.toPGL.comp (FreeGroup.lift ![γa, γb]) := by
    ext i; fin_cases i <;> simp [ha, hb]
  refine Function.Injective.of_comp (f := Matrix.ProjectiveSpecialLinearGroup.toPGL) ?_
  change Function.Injective (Matrix.ProjectiveSpecialLinearGroup.toPGL.comp (FreeGroup.lift _))
  rw [← hcomp]; exact schottky_injective_freeGroup_lift_pgl S

/-- The Schottky subgroup $\langle a, b \rangle \le \mathrm{GL}(2, \mathbb{C})$. -/
def SchottkyGeneratorPair.schottkySubgroup (S : SchottkyGeneratorPair) :
    Subgroup (GL (Fin 2) ℂ) :=
  Subgroup.closure ({S.a, S.b} : Set (GL (Fin 2) ℂ))

/-- Canonical isomorphism between `FreeGroup (Fin 2)` and `S.schottkySubgroup`. -/
noncomputable def SchottkyGeneratorPair.schottkySubgroupEquivFreeGroup
    (S : SchottkyGeneratorPair) : FreeGroup (Fin 2) ≃* S.schottkySubgroup := by
  have hrange : (FreeGroup.lift ![S.a, S.b]).range = S.schottkySubgroup := by
    rw [FreeGroup.range_lift_eq_closure, SchottkyGeneratorPair.schottkySubgroup]
    congr 1; ext g; simp [or_comm]
  exact (MulEquiv.ofBijective (FreeGroup.lift ![S.a, S.b]).rangeRestrict
    ⟨fun x y h ↦ schottky_injective_freeGroup_lift S (Subtype.ext_iff.mp h),
      (FreeGroup.lift ![S.a, S.b]).rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hrange)

/-! ### 3. Concrete Round-Disk Schottky Instantiation -/

/-- First concrete Schottky generator $a(z) = (-3z + 8)/(z - 3) = -3 - 1/(z - 3)$. -/
noncomputable def concreteSchottkyGenA : GL (Fin 2) ℂ :=
  mobiusMatrix (-3) 8 1 (-3) (by norm_num)

/-- Second concrete Schottky generator $b(z) = (-3z + 8i)/(-iz - 3) = -3i + 1/(z - 3i)$. -/
noncomputable def concreteSchottkyGenB : GL (Fin 2) ℂ :=
  mobiusMatrix (-3) (8 * Complex.I) (-Complex.I) (-3) (by
    rw [show (-3 : ℂ) * (-3) - (8 * Complex.I) * (-Complex.I) = 9 + 8 * Complex.I ^ 2 by ring,
      Complex.I_sq]; norm_num)

private noncomputable def scaleMobius (α : ℂ) (hα : α ≠ 0) : GL (Fin 2) ℂ :=
  mobiusMatrix α 0 0 1 (by simp [hα])

private lemma scaleMobius_smul_sphericalClosedDisk {α : ℂ} (hα : α ≠ 0) (c : ℂ) (r : ℝ) :
    scaleMobius α hα • sphericalClosedDisk c r = sphericalClosedDisk (α * c) (‖α‖ * r) := by
  have hn : 0 < ‖α‖ := norm_pos_iff.mpr hα
  ext p; induction p using OnePoint.rec with
  | infty => simp [sphericalClosedDisk, Set.mem_smul_set, scaleMobius, OnePoint.smul_some_eq_ite]
  | coe w =>
    simp only [mem_sphericalClosedDisk_iff, Set.mem_smul_set]
    refine ⟨?_, fun ⟨z, hz, hzw⟩ ↦ ?_⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hqw⟩
      simp only [scaleMobius, OnePoint.smul_some_eq_ite, mobiusMatrix_one_zero, zero_mul,
        mobiusMatrix_one_one, zero_add, one_ne_zero, ↓reduceIte, mobiusMatrix_zero_zero,
        mobiusMatrix_zero_one, add_zero, div_one, OnePoint.coe_eq_coe] at hqw
      refine ⟨w, ?_, rfl⟩
      rw [← hqw, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left hz hn.le
    · rcases OnePoint.coe_eq_coe.mp hzw with rfl
      refine ⟨((α⁻¹ * z : ℂ) : OnePoint ℂ), ⟨α⁻¹ * z, ?_, rfl⟩, ?_⟩
      · rw [show α⁻¹ * z - c = α⁻¹ * (z - α * c) by field_simp [hα], norm_mul, norm_inv]
        exact (inv_mul_le_iff₀ hn).mpr hz
      · simp [scaleMobius, OnePoint.smul_some_eq_ite, mul_inv_cancel_left₀ hα]

private lemma concreteSchottkyGenB_eq_conj :
    concreteSchottkyGenB =
      scaleMobius Complex.I Complex.I_ne_zero * concreteSchottkyGenA *
        (scaleMobius Complex.I Complex.I_ne_zero)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [concreteSchottkyGenA, concreteSchottkyGenB, scaleMobius, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- Hyperbolicity of `concreteSchottkyGenA` (scaling multiplier $17 + 12\sqrt{2} > 1$). -/
theorem isHyperbolicMobius_concreteSchottkyGenA : IsHyperbolicMobius concreteSchottkyGenA := by
  let s : ℝ := 2 * Real.sqrt 2
  have hs_pos : 0 < s := by positivity
  have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_sq : s ^ 2 = 8 := by dsimp [s]; linear_combination 4 * hsq2
  have hs_sqC : ((s : ℂ)) ^ 2 = 8 := by exact_mod_cast hs_sq
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
  let h : GL (Fin 2) ℂ := mobiusMatrix 1 (-(s : ℂ)) 1 (s : ℂ) (by
    rw [show (1 : ℂ) * (s : ℂ) - -(s : ℂ) * 1 = 2 * (s : ℂ) by ring]
    exact mul_ne_zero two_ne_zero hsC)
  let lam : ℝ := 17 + 12 * Real.sqrt 2
  have hlam_pos : 0 < lam := by positivity
  have hlam_ne1 : lam ≠ 1 :=
    (by dsimp [lam]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)] : 1 < lam).ne'
  let u₀ : ℝ := -(3 - s)
  have hu₀ : u₀ ≠ 0 := by dsimp [u₀]; nlinarith
  have hu₀C : (u₀ : ℂ) ≠ 0 := by exact_mod_cast hu₀
  have hprodC : ((u₀ * lam : ℝ) : ℂ) = -((3 + s : ℝ) : ℂ) := by
    have hprod : u₀ * lam = -(3 + s) := by dsimp [u₀, lam, s]; linear_combination 24 * hsq2
    exact_mod_cast hprod
  let D : GL (Fin 2) ℂ := mobiusMatrix ((u₀ * lam : ℝ) : ℂ) 0 0 (u₀ : ℂ) (by
    simp [hu₀, hlam_pos.ne'])
  have hconj : h * concreteSchottkyGenA * h⁻¹ = D := by
    rw [mul_inv_eq_iff_eq_mul]; ext i j; fin_cases i <;> fin_cases j
    · simp [h, D, concreteSchottkyGenA, Matrix.mul_apply, Fin.sum_univ_two, hprodC]; ring
    · simp [h, D, concreteSchottkyGenA, Matrix.mul_apply, Fin.sum_univ_two, hprodC]
      linear_combination -hs_sqC
    · simp [h, D, concreteSchottkyGenA, u₀, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [h, D, concreteSchottkyGenA, u₀, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -hs_sqC
  have hpgl : Matrix.ProjGenLinGroup.mk (hyperbolicMobius lam hlam_pos.ne') =
      Matrix.ProjGenLinGroup.mk (h * concreteSchottkyGenA * h⁻¹) := by
    refine eq_of_smul_eq_smul fun p : OnePoint ℂ ↦ ?_
    rw [OnePoint.pglMk_smul, OnePoint.pglMk_smul, hconj]
    induction p using OnePoint.rec with
    | infty => rw [hyperbolicMobius_smul_infty]; simp [D, OnePoint.smul_infty_eq_ite]
    | coe z =>
      rw [hyperbolicMobius_smul_coe]
      simp only [D, OnePoint.smul_some_eq_ite, mobiusMatrix_one_zero, zero_mul,
        mobiusMatrix_one_one, zero_add, hu₀C, ↓reduceIte, mobiusMatrix_zero_zero,
        mobiusMatrix_zero_one, add_zero, OnePoint.coe_eq_coe]
      push_cast; field_simp [hu₀C]
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hpgl
  have hcomm : hyperbolicMobius lam hlam_pos.ne' * Matrix.GeneralLinearGroup.scalar (Fin 2) u =
      Matrix.GeneralLinearGroup.scalar (Fin 2) u * hyperbolicMobius lam hlam_pos.ne' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm]
  exact ⟨h, u, lam, hlam_pos.ne', hlam_pos, hlam_ne1, hu.symm.trans hcomm⟩

/-- Hyperbolicity of `concreteSchottkyGenB`. -/
theorem isHyperbolicMobius_concreteSchottkyGenB : IsHyperbolicMobius concreteSchottkyGenB :=
  concreteSchottkyGenB_eq_conj ▸ isHyperbolicMobius_concreteSchottkyGenA.conj _

private lemma concreteSchottkyGenA_map_interior :
    concreteSchottkyGenA • interior (sphericalClosedDisk 3 1) =
      (sphericalClosedDisk (-3) 1)ᶜ := by
  rw [interior_sphericalClosedDisk 3 zero_lt_one]
  ext p; induction p using OnePoint.rec with
  | infty =>
    simp only [Set.mem_smul_set, Set.mem_image, Metric.mem_ball, dist_eq_norm, Set.mem_compl_iff,
      mem_sphericalClosedDisk_iff, OnePoint.coe_ne_infty, and_false, exists_false,
      not_false_eq_true, iff_true]
    exact ⟨(3 : ℂ), ⟨3, by simp, rfl⟩, by simp [concreteSchottkyGenA, OnePoint.smul_some_eq_ite]⟩
  | coe w =>
    simp only [Set.mem_smul_set, Set.mem_image, Metric.mem_ball, dist_eq_norm, Set.mem_compl_iff,
      mem_sphericalClosedDisk_iff, OnePoint.coe_eq_coe, exists_eq_right, sub_neg_eq_add, not_le]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzw⟩
      have hz3 : z - 3 ≠ 0 := fun h0 ↦ by
        rw [sub_eq_zero.mp h0] at hzw; simp [concreteSchottkyGenA, OnePoint.smul_some_eq_ite] at hzw
      have hden : (1 : ℂ) * z + (-3) ≠ 0 := by simpa [sub_eq_add_neg] using hz3
      simp only [concreteSchottkyGenA, OnePoint.smul_some_eq_ite, mobiusMatrix_one_zero,
        mobiusMatrix_one_one, hden, ↓reduceIte, mobiusMatrix_zero_zero, mobiusMatrix_zero_one,
        OnePoint.coe_eq_coe] at hzw
      have hw3 : w + 3 = -(z - 3)⁻¹ := by
        rw [← hzw, show (1 : ℂ) * z + -3 = z - 3 by ring]; field_simp [hz3]; ring
      rw [hw3, norm_neg, norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hz3)).mpr hz
    · have hw3 : w + 3 ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne'
      let z : ℂ := 3 - (w + 3)⁻¹
      have hz3 : z - 3 = -(w + 3)⁻¹ := by dsimp [z]; ring
      have hden : (1 : ℂ) * z + (-3) ≠ 0 := by
        rw [show (1 : ℂ) * z + -3 = z - 3 by ring, hz3]; exact neg_ne_zero.mpr (inv_ne_zero hw3)
      refine ⟨(z : OnePoint ℂ), ⟨z, by rw [hz3, norm_neg, norm_inv]; exact inv_lt_one_of_one_lt₀ hw,
        rfl⟩, ?_⟩
      simp only [concreteSchottkyGenA, OnePoint.smul_some_eq_ite, mobiusMatrix_one_zero,
        mobiusMatrix_one_one, hden, ↓reduceIte, mobiusMatrix_zero_zero, mobiusMatrix_zero_one,
        OnePoint.coe_eq_coe]
      dsimp [z]; field_simp [hw3]; ring

private lemma unitRot_conj_map_interior {u : ℂ} (hu1 : ‖u‖ = 1) {g : GL (Fin 2) ℂ}
    (hg : g = scaleMobius u (norm_ne_zero_iff.mp (hu1 ▸ one_ne_zero)) * concreteSchottkyGenA *
      (scaleMobius u (norm_ne_zero_iff.mp (hu1 ▸ one_ne_zero)))⁻¹) :
    g • interior (sphericalClosedDisk (3 * u) 1) = (sphericalClosedDisk (-(3 * u)) 1)ᶜ := by
  let k := scaleMobius u (norm_ne_zero_iff.mp (hu1 ▸ one_ne_zero))
  have h1 : k • sphericalClosedDisk 3 1 = sphericalClosedDisk (3 * u) 1 := by
    simpa [hu1, mul_comm] using scaleMobius_smul_sphericalClosedDisk (α := u)
      (norm_ne_zero_iff.mp (hu1 ▸ one_ne_zero)) 3 1
  have h2 : k • sphericalClosedDisk (-3) 1 = sphericalClosedDisk (-(3 * u)) 1 := by
    simpa [hu1, mul_comm] using scaleMobius_smul_sphericalClosedDisk (α := u)
      (norm_ne_zero_iff.mp (hu1 ▸ one_ne_zero)) (-3) 1
  have hint : interior (k • sphericalClosedDisk 3 1) = k • interior (sphericalClosedDisk 3 1) :=
    ((Homeomorph.smul k).image_interior _).symm
  rw [hg, ← h1, hint, mul_smul, mul_smul, inv_smul_smul, concreteSchottkyGenA_map_interior,
    smul_set_compl, h2]

private lemma disjoint_sphericalClosedDisk {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (h : (r₁ + r₂) ^ 2 < (c₁ - c₂).re ^ 2 + (c₁ - c₂).im ^ 2) (hr : 0 ≤ r₁ + r₂) :
    Disjoint (sphericalClosedDisk c₁ r₁) (sphericalClosedDisk c₂ r₂) := by
  have hsq : ‖c₁ - c₂‖ ^ 2 = (c₁ - c₂).re ^ 2 + (c₁ - c₂).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdist : r₁ + r₂ < dist c₁ c₂ := by rw [dist_eq_norm]; nlinarith [norm_nonneg (c₁ - c₂)]
  rw [Set.disjoint_left]; rintro _ ⟨z, hz₁, rfl⟩ ⟨w, hz₂, hzw⟩
  cases OnePoint.coe_eq_coe.mp hzw; rw [Metric.mem_closedBall] at hz₁ hz₂
  linarith [dist_triangle_left c₁ c₂ z]

/-- Explicit non-vacuous two-generator Schottky configuration on $\widehat{\mathbb{C}}$ whose four
closed round disks of radius $1$ are centered at $-3$, $3$, $-3i$, and $3i$. -/
noncomputable def concreteSchottkyPair : SchottkyGeneratorPair where
  a := concreteSchottkyGenA
  b := concreteSchottkyGenB
  Da := sphericalClosedDisk (-3) 1
  DA := sphericalClosedDisk 3 1
  Db := sphericalClosedDisk (-3 * Complex.I) 1
  DB := sphericalClosedDisk (3 * Complex.I) 1
  ha := isHyperbolicMobius_concreteSchottkyGenA
  hb := isHyperbolicMobius_concreteSchottkyGenB
  hDa := isClosedSphericalDisk_sphericalClosedDisk (-3) zero_lt_one
  hDA := isClosedSphericalDisk_sphericalClosedDisk 3 zero_lt_one
  hDb := isClosedSphericalDisk_sphericalClosedDisk (-3 * Complex.I) zero_lt_one
  hDB := isClosedSphericalDisk_sphericalClosedDisk (3 * Complex.I) zero_lt_one
  disj_Da_DA := disjoint_sphericalClosedDisk (by norm_num) (by norm_num)
  disj_Da_Db := disjoint_sphericalClosedDisk (by norm_num) (by norm_num)
  disj_Da_DB := disjoint_sphericalClosedDisk (by norm_num) (by norm_num)
  disj_DA_Db := disjoint_sphericalClosedDisk (by norm_num) (by norm_num)
  disj_DA_DB := disjoint_sphericalClosedDisk (by norm_num) (by norm_num)
  disj_Db_DB := disjoint_sphericalClosedDisk (by norm_num) (by norm_num)
  map_interior_DA := concreteSchottkyGenA_map_interior
  map_interior_Da := by
    simpa using unitRot_conj_map_interior (u := -1) (by simp) (g := concreteSchottkyGenA⁻¹) (by
      rw [eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [concreteSchottkyGenA, scaleMobius, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  map_interior_DB := by
    simpa using unitRot_conj_map_interior (u := Complex.I) (by simp) (g := concreteSchottkyGenB)
      concreteSchottkyGenB_eq_conj
  map_interior_Db := by
    simpa [neg_mul] using unitRot_conj_map_interior (u := -Complex.I) (by simp)
      (g := concreteSchottkyGenB⁻¹) (by
        rw [eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [concreteSchottkyGenA, concreteSchottkyGenB, scaleMobius, Matrix.mul_apply,
            Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]; norm_num)

/-! ### 4. Fundamental Domain, Escape-Time Pullback, and Reduced-Word Uniqueness -/

/-- The black mask region $\widehat{\mathbb{C}} \setminus (D_a \cup D_A \cup D_b \cup D_B)$ exterior
to all four closed Schottky disks. -/
def SchottkyGeneratorPair.schottkyBlackRegion (S : SchottkyGeneratorPair) : Set (OnePoint ℂ) :=
  (S.Da ∪ S.DA ∪ S.Db ∪ S.DB)ᶜ

@[simp, grind =]
theorem SchottkyGeneratorPair.mem_schottkyBlackRegion_iff {S : SchottkyGeneratorPair}
    {p : OnePoint ℂ} :
    p ∈ S.schottkyBlackRegion ↔ p ∉ S.Da ∧ p ∉ S.DA ∧ p ∉ S.Db ∧ p ∉ S.DB := by
  simp only [SchottkyGeneratorPair.schottkyBlackRegion, Set.mem_compl_iff, Set.mem_union, not_or]
  tauto

/-- The black mask region `S.schottkyBlackRegion` is open in `OnePoint ℂ`. -/
theorem SchottkyGeneratorPair.isOpen_schottkyBlackRegion (S : SchottkyGeneratorPair) :
    IsOpen S.schottkyBlackRegion :=
  (((S.hDa.isClosed.union S.hDA.isClosed).union S.hDb.isClosed).union S.hDB.isClosed).isOpen_compl

/-- Single step of the Schottky pixel-coloring pullback routine: fixes points in
`S.schottkyBlackRegion` and applies $a$, $a^{-1}$, $b$, or $b^{-1}$ on $D_A$, $D_a$, $D_B$,
or $D_b$, respectively. -/
noncomputable def SchottkyGeneratorPair.schottkyStep (S : SchottkyGeneratorPair)
    (q : OnePoint ℂ) : OnePoint ℂ :=
  @ite _ (q ∈ S.schottkyBlackRegion) (Classical.propDecidable _) q
    (@ite _ (q ∈ S.DA) (Classical.propDecidable _) (S.a • q)
      (@ite _ (q ∈ S.Da) (Classical.propDecidable _) (S.a⁻¹ • q)
        (@ite _ (q ∈ S.DB) (Classical.propDecidable _) (S.b • q) (S.b⁻¹ • q))))

/-- `S.schottkyStep` fixes every point in `S.schottkyBlackRegion`. -/
@[simp, grind =]
theorem SchottkyGeneratorPair.schottkyStep_of_mem_blackRegion {S : SchottkyGeneratorPair}
    {q : OnePoint ℂ} (hq : q ∈ S.schottkyBlackRegion) : S.schottkyStep q = q := by
  simp [SchottkyGeneratorPair.schottkyStep, hq]

/-- On $D_A$, `S.schottkyStep` applies `S.a`. -/
theorem SchottkyGeneratorPair.schottkyStep_of_mem_DA {S : SchottkyGeneratorPair}
    {q : OnePoint ℂ} (hq : q ∈ S.DA) : S.schottkyStep q = S.a • q := by
  have hnb : q ∉ S.schottkyBlackRegion :=
    fun hb ↦ (SchottkyGeneratorPair.mem_schottkyBlackRegion_iff.mp hb).2.1 hq
  simp [SchottkyGeneratorPair.schottkyStep, hnb, hq]

/-- On $D_a$, `S.schottkyStep` applies `S.a⁻¹`. -/
theorem SchottkyGeneratorPair.schottkyStep_of_mem_Da {S : SchottkyGeneratorPair}
    {q : OnePoint ℂ} (hq : q ∈ S.Da) : S.schottkyStep q = S.a⁻¹ • q := by
  have hnb : q ∉ S.schottkyBlackRegion :=
    fun hb ↦ (SchottkyGeneratorPair.mem_schottkyBlackRegion_iff.mp hb).1 hq
  simp [SchottkyGeneratorPair.schottkyStep, hnb, S.disj_Da_DA.notMem_of_mem_left hq, hq]

/-- On $D_B$, `S.schottkyStep` applies `S.b`. -/
theorem SchottkyGeneratorPair.schottkyStep_of_mem_DB {S : SchottkyGeneratorPair}
    {q : OnePoint ℂ} (hq : q ∈ S.DB) : S.schottkyStep q = S.b • q := by
  have hnb : q ∉ S.schottkyBlackRegion :=
    fun hb ↦ (SchottkyGeneratorPair.mem_schottkyBlackRegion_iff.mp hb).2.2.2 hq
  simp [SchottkyGeneratorPair.schottkyStep, hnb, S.disj_DA_DB.notMem_of_mem_right hq,
    S.disj_Da_DB.notMem_of_mem_right hq, hq]

/-- On $D_b$, `S.schottkyStep` applies `S.b⁻¹`. -/
theorem SchottkyGeneratorPair.schottkyStep_of_mem_Db {S : SchottkyGeneratorPair}
    {q : OnePoint ℂ} (hq : q ∈ S.Db) : S.schottkyStep q = S.b⁻¹ • q := by
  have hnb : q ∉ S.schottkyBlackRegion :=
    fun hb ↦ (SchottkyGeneratorPair.mem_schottkyBlackRegion_iff.mp hb).2.2.1 hq
  simp [SchottkyGeneratorPair.schottkyStep, hnb, S.disj_DA_Db.notMem_of_mem_right hq,
    S.disj_Da_Db.notMem_of_mem_right hq, S.disj_Db_DB.notMem_of_mem_left hq]

/-- Escaping set of pixels reaching `S.schottkyBlackRegion` under `S.schottkyStep`. -/
def SchottkyGeneratorPair.schottkyEscapingSet (S : SchottkyGeneratorPair) : Set (OnePoint ℂ) :=
  {p | ∃ n : ℕ, (S.schottkyStep)^[n] p ∈ S.schottkyBlackRegion}

@[simp, grind =]
theorem SchottkyGeneratorPair.mem_schottkyEscapingSet_iff {S : SchottkyGeneratorPair}
    {p : OnePoint ℂ} :
    p ∈ S.schottkyEscapingSet ↔ ∃ n : ℕ, (S.schottkyStep)^[n] p ∈ S.schottkyBlackRegion := by
  rw [SchottkyGeneratorPair.schottkyEscapingSet]; rfl

/-- First hitting iteration in `S.schottkyBlackRegion` (`0` off `S.schottkyEscapingSet`). -/
noncomputable def SchottkyGeneratorPair.schottkyEscapeTime (S : SchottkyGeneratorPair)
    (p : OnePoint ℂ) : ℕ :=
  @dite _ (p ∈ S.schottkyEscapingSet) (Classical.propDecidable _)
    (fun hp ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) hp) (fun _ ↦ 0)

/-- Escape-time pullback sending escaping points to `(S.schottkyStep)^[Nat.find hp] p` in
`S.schottkyBlackRegion` and fixing non-escaping points. -/
noncomputable def SchottkyGeneratorPair.schottkyEscapePullback (S : SchottkyGeneratorPair)
    (p : OnePoint ℂ) : OnePoint ℂ :=
  (S.schottkyStep)^[S.schottkyEscapeTime p] p

/-- Transformed spherical image obtained by pulling back `I : OnePoint ℂ → C` along
`S.schottkyEscapePullback`. -/
noncomputable def SchottkyGeneratorPair.schottkyImage (S : SchottkyGeneratorPair) {C : Type*}
    (I : OnePoint ℂ → C) : OnePoint ℂ → C :=
  I ∘ S.schottkyEscapePullback

@[simp, grind =]
theorem SchottkyGeneratorPair.schottkyImage_apply (S : SchottkyGeneratorPair) {C : Type*}
    (I : OnePoint ℂ → C) (p : OnePoint ℂ) :
    S.schottkyImage I p = I (S.schottkyEscapePullback p) := by
  rw [SchottkyGeneratorPair.schottkyImage]; rfl

private lemma iterate_schottkyStep_of_mem_blackRegion {S : SchottkyGeneratorPair} {q : OnePoint ℂ}
    (hq : q ∈ S.schottkyBlackRegion) : ∀ k : ℕ, (S.schottkyStep)^[k] q = q
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_schottkyStep_of_mem_blackRegion hq k,
      S.schottkyStep_of_mem_blackRegion hq]

private lemma schottkyEscapePullback_eq_iterate_of_mem {S : SchottkyGeneratorPair}
    {p : OnePoint ℂ} {n : ℕ} (hn : (S.schottkyStep)^[n] p ∈ S.schottkyBlackRegion) :
    S.schottkyEscapePullback p = (S.schottkyStep)^[n] p := by
  classical
  have hp : p ∈ S.schottkyEscapingSet := ⟨n, hn⟩
  let m := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hp
  have hle : m ≤ n := @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hp _ hn
  have hspec : (S.schottkyStep)^[m] p ∈ S.schottkyBlackRegion :=
    @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hp
  have htime : S.schottkyEscapeTime p = m := by
    simp [SchottkyGeneratorPair.schottkyEscapeTime, hp, m]
  rw [SchottkyGeneratorPair.schottkyEscapePullback, htime]
  conv_rhs => rw [(Nat.sub_add_cancel hle).symm, Function.iterate_add_apply]
  exact (iterate_schottkyStep_of_mem_blackRegion hspec (n - m)).symm

/-- Every escaping pixel pulls back into `S.schottkyBlackRegion`. -/
theorem SchottkyGeneratorPair.schottkyEscapePullback_mem_blackRegion {S : SchottkyGeneratorPair}
    {p : OnePoint ℂ} (hp : p ∈ S.schottkyEscapingSet) :
    S.schottkyEscapePullback p ∈ S.schottkyBlackRegion := by
  rcases hp with ⟨n, hn⟩; rwa [schottkyEscapePullback_eq_iterate_of_mem hn]

/-- `S.schottkyEscapePullback` is the identity on `S.schottkyBlackRegion`. -/
theorem SchottkyGeneratorPair.schottkyEscapePullback_eq_self_of_mem_blackRegion
    {S : SchottkyGeneratorPair} {p : OnePoint ℂ} (hp : p ∈ S.schottkyBlackRegion) :
    S.schottkyEscapePullback p = p :=
  schottkyEscapePullback_eq_iterate_of_mem (n := 0) hp

/-- Every `schottkyEscapePullback` value lies in the Schottky-subgroup orbit of $p$. -/
theorem SchottkyGeneratorPair.schottkyEscapePullback_orbit (S : SchottkyGeneratorPair)
    (p : OnePoint ℂ) :
    ∃ γ ∈ Subgroup.closure ({S.a, S.b} : Set (GL (Fin 2) ℂ)),
      S.schottkyEscapePullback p = γ • p := by
  suffices ∀ n : ℕ, ∃ γ ∈ Subgroup.closure ({S.a, S.b} : Set (GL (Fin 2) ℂ)),
      (S.schottkyStep)^[n] p = γ • p from this (S.schottkyEscapeTime p)
  intro n; induction n with
  | zero => exact ⟨1, Subgroup.one_mem _, (one_smul _ p).symm⟩
  | succ n ih =>
    classical
    rcases ih with ⟨γ, hγ, heq⟩
    have ha : S.a ∈ Subgroup.closure ({S.a, S.b} : Set (GL (Fin 2) ℂ)) :=
      Subgroup.subset_closure (by simp)
    have hb : S.b ∈ Subgroup.closure ({S.a, S.b} : Set (GL (Fin 2) ℂ)) :=
      Subgroup.subset_closure (by simp)
    rw [Function.iterate_succ_apply', SchottkyGeneratorPair.schottkyStep]
    split_ifs
    exacts [⟨γ, hγ, heq⟩, ⟨S.a * γ, Subgroup.mul_mem _ ha hγ, by rw [heq, mul_smul]⟩,
      ⟨S.a⁻¹ * γ, Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hγ, by rw [heq, mul_smul]⟩,
      ⟨S.b * γ, Subgroup.mul_mem _ hb hγ, by rw [heq, mul_smul]⟩,
      ⟨S.b⁻¹ * γ, Subgroup.mul_mem _ (Subgroup.inv_mem _ hb) hγ, by rw [heq, mul_smul]⟩]

/-- Step invariance of `S.schottkyImage` on `S.schottkyEscapingSet`. -/
theorem SchottkyGeneratorPair.schottkyImage_step_invariant {S : SchottkyGeneratorPair}
    {C : Type*} (I : OnePoint ℂ → C) {p : OnePoint ℂ} (hp : p ∈ S.schottkyEscapingSet) :
    S.schottkyImage I (S.schottkyStep p) = S.schottkyImage I p := by
  rcases hp with ⟨n, hn⟩
  have hnext : (S.schottkyStep)^[n] (S.schottkyStep p) ∈ S.schottkyBlackRegion := by
    rwa [← Function.iterate_succ_apply, Function.iterate_succ_apply',
      S.schottkyStep_of_mem_blackRegion hn]
  simp only [SchottkyGeneratorPair.schottkyImage_apply]
  rw [schottkyEscapePullback_eq_iterate_of_mem hnext,
    schottkyEscapePullback_eq_iterate_of_mem hn, ← Function.iterate_succ_apply,
    Function.iterate_succ_apply', S.schottkyStep_of_mem_blackRegion hn]

/-- Generator invariance of `S.schottkyImage` on escaping points of $D_A$. -/
theorem SchottkyGeneratorPair.schottkyImage_smul_a_of_mem_DA {S : SchottkyGeneratorPair}
    {C : Type*} (I : OnePoint ℂ → C) {p : OnePoint ℂ} (hpD : p ∈ S.DA)
    (hp : p ∈ S.schottkyEscapingSet) : S.schottkyImage I (S.a • p) = S.schottkyImage I p := by
  rw [← S.schottkyStep_of_mem_DA hpD, S.schottkyImage_step_invariant I hp]

/-- Inverse-generator invariance of `S.schottkyImage` on escaping points of $D_a$. -/
theorem SchottkyGeneratorPair.schottkyImage_inv_smul_a_of_mem_Da {S : SchottkyGeneratorPair}
    {C : Type*} (I : OnePoint ℂ → C) {p : OnePoint ℂ} (hpD : p ∈ S.Da)
    (hp : p ∈ S.schottkyEscapingSet) : S.schottkyImage I (S.a⁻¹ • p) = S.schottkyImage I p := by
  rw [← S.schottkyStep_of_mem_Da hpD, S.schottkyImage_step_invariant I hp]

/-- Generator invariance of `S.schottkyImage` on escaping points of $D_B$. -/
theorem SchottkyGeneratorPair.schottkyImage_smul_b_of_mem_DB {S : SchottkyGeneratorPair}
    {C : Type*} (I : OnePoint ℂ → C) {p : OnePoint ℂ} (hpD : p ∈ S.DB)
    (hp : p ∈ S.schottkyEscapingSet) : S.schottkyImage I (S.b • p) = S.schottkyImage I p := by
  rw [← S.schottkyStep_of_mem_DB hpD, S.schottkyImage_step_invariant I hp]

/-- Inverse-generator invariance of `S.schottkyImage` on escaping points of $D_b$. -/
theorem SchottkyGeneratorPair.schottkyImage_inv_smul_b_of_mem_Db {S : SchottkyGeneratorPair}
    {C : Type*} (I : OnePoint ℂ → C) {p : OnePoint ℂ} (hpD : p ∈ S.Db)
    (hp : p ∈ S.schottkyEscapingSet) : S.schottkyImage I (S.b⁻¹ • p) = S.schottkyImage I p := by
  rw [← S.schottkyStep_of_mem_Db hpD, S.schottkyImage_step_invariant I hp]

private def schottkyLetterDisk (S : SchottkyGeneratorPair) : Fin 2 × Bool → Set (OnePoint ℂ)
  | (0, true) => S.Da | (0, false) => S.DA | (1, true) => S.Db | (1, false) => S.DB

private noncomputable def schottkyLetterElem (S : SchottkyGeneratorPair) :
    Fin 2 × Bool → GL (Fin 2) ℂ
  | (0, true) => S.a | (0, false) => S.a⁻¹ | (1, true) => S.b | (1, false) => S.b⁻¹

private lemma lift_mk_singleton_eq_letterElem (S : SchottkyGeneratorPair) (e : Fin 2 × Bool) :
    FreeGroup.lift ![S.a, S.b] (FreeGroup.mk [e]) = schottkyLetterElem S e := by
  rcases e with ⟨i, (_ | _)⟩ <;> fin_cases i <;> simp [schottkyLetterElem, FreeGroup.lift_mk]

private lemma letterElem_smul_compl_opp (S : SchottkyGeneratorPair) (e : Fin 2 × Bool) :
    schottkyLetterElem S e • (schottkyLetterDisk S (e.1, !e.2))ᶜ =
      interior (schottkyLetterDisk S e) := by
  rcases e with ⟨i, (_ | _)⟩ <;> fin_cases i
  exacts [S.inv_smul_compl_Da, S.inv_smul_compl_Db, S.smul_compl_DA, S.smul_compl_DB]

private lemma disjoint_letterDisk {S : SchottkyGeneratorPair} {e₁ e₂ : Fin 2 × Bool}
    (hne : e₁ ≠ e₂) : Disjoint (schottkyLetterDisk S e₁) (schottkyLetterDisk S e₂) := by
  rcases e₁ with ⟨i₁, (_ | _)⟩ <;> rcases e₂ with ⟨i₂, (_ | _)⟩ <;>
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [schottkyLetterDisk]
  all_goals first
    | exact absurd rfl hne | exact S.disj_Da_DA | exact S.disj_Da_DA.symm
    | exact S.disj_Da_Db | exact S.disj_Da_Db.symm | exact S.disj_Da_DB | exact S.disj_Da_DB.symm
    | exact S.disj_DA_Db | exact S.disj_DA_Db.symm | exact S.disj_DA_DB | exact S.disj_DA_DB.symm
    | exact S.disj_Db_DB | exact S.disj_Db_DB.symm

private lemma schottkyBlackRegion_subset_compl_letterDisk (S : SchottkyGeneratorPair)
    (e : Fin 2 × Bool) : S.schottkyBlackRegion ⊆ (schottkyLetterDisk S e)ᶜ := by
  intro q hq; rw [SchottkyGeneratorPair.mem_schottkyBlackRegion_iff] at hq
  rcases e with ⟨i, (_ | _)⟩ <;> fin_cases i <;>
    simp [schottkyLetterDisk, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]

private lemma schottkyStep_of_mem_letterDisk {S : SchottkyGeneratorPair} {e : Fin 2 × Bool}
    {q : OnePoint ℂ} (hq : q ∈ schottkyLetterDisk S e) :
    S.schottkyStep q = (schottkyLetterElem S e)⁻¹ • q := by
  rcases e with ⟨i, (_ | _)⟩ <;> fin_cases i
  · simpa [schottkyLetterElem] using S.schottkyStep_of_mem_DA hq
  · simpa [schottkyLetterElem] using S.schottkyStep_of_mem_DB hq
  · simpa [schottkyLetterElem] using S.schottkyStep_of_mem_Da hq
  · simpa [schottkyLetterElem] using S.schottkyStep_of_mem_Db hq

private lemma reduced_word_smul_blackRegion {S : SchottkyGeneratorPair}
    (L : List (Fin 2 × Bool)) (hred : FreeGroup.IsReduced L) {q : OnePoint ℂ}
    (hq : q ∈ S.schottkyBlackRegion) :
    (∀ e tl, L = e :: tl →
      FreeGroup.lift ![S.a, S.b] (FreeGroup.mk L) • q ∈ interior (schottkyLetterDisk S e)) ∧
    (S.schottkyStep)^[L.length] (FreeGroup.lift ![S.a, S.b] (FreeGroup.mk L) • q) = q := by
  induction L with
  | nil =>
    exact ⟨(fun _ _ h ↦ nomatch h), by
      rw [List.length_nil, Function.iterate_zero_apply, ← FreeGroup.one_eq_mk, map_one, one_smul]⟩
  | cons e₁ rest ih =>
    have hmul : FreeGroup.mk (e₁ :: rest) = FreeGroup.mk [e₁] * FreeGroup.mk rest :=
      (FreeGroup.mul_mk (L₁ := [e₁]) (L₂ := rest)).symm
    have hred_rest : FreeGroup.IsReduced rest := by
      cases rest with
      | nil => exact List.isChain_nil
      | cons _ _ => exact (FreeGroup.isReduced_cons_cons.mp hred).2
    obtain ⟨hmem_tail, hiter_tail⟩ := ih hred_rest
    have hsub : FreeGroup.lift ![S.a, S.b] (FreeGroup.mk rest) • q ∈
        (schottkyLetterDisk S (e₁.1, !e₁.2))ᶜ := by
      cases rest with
      | nil =>
        rw [← FreeGroup.one_eq_mk, map_one, one_smul]
        exact schottkyBlackRegion_subset_compl_letterDisk S _ hq
      | cons e₂ tl =>
        have hne_opp : e₂ ≠ (e₁.1, !e₁.2) := fun heq ↦ by
          have hb := (FreeGroup.isReduced_cons_cons.mp hred).1 (congrArg Prod.fst heq).symm
          rw [congrArg Prod.snd heq] at hb; cases e₁.2 <;> simp at hb
        exact (interior_subset.trans (disjoint_letterDisk hne_opp).subset_compl_right)
          (hmem_tail e₂ tl rfl)
    have hmem_head : FreeGroup.lift ![S.a, S.b] (FreeGroup.mk (e₁ :: rest)) • q ∈
        interior (schottkyLetterDisk S e₁) := by
      rw [hmul, map_mul, mul_smul, lift_mk_singleton_eq_letterElem, ← letterElem_smul_compl_opp]
      exact Set.smul_mem_smul_set hsub
    refine ⟨fun e' _ hcons ↦ by injection hcons with he _; subst he; exact hmem_head, ?_⟩
    simp only [List.length_cons, Function.iterate_succ_apply]
    rw [schottkyStep_of_mem_letterDisk (interior_subset hmem_head), hmul, map_mul, mul_smul,
      lift_mk_singleton_eq_letterElem, inv_smul_smul]
    exact hiter_tail

/-- Distinct elements $w_1 \ne w_2$ of `FreeGroup (Fin 2)` map `S.schottkyBlackRegion` to
pairwise disjoint translates in `OnePoint ℂ`. -/
theorem SchottkyGeneratorPair.disjoint_freeGroup_smul_schottkyBlackRegion
    (S : SchottkyGeneratorPair) {w₁ w₂ : FreeGroup (Fin 2)} (hw : w₁ ≠ w₂) :
    Disjoint (FreeGroup.lift ![S.a, S.b] w₁ • S.schottkyBlackRegion)
      (FreeGroup.lift ![S.a, S.b] w₂ • S.schottkyBlackRegion) := by
  rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
  cases hL : (w₁⁻¹ * w₂).toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.not.mpr (inv_mul_eq_one.not.mpr hw) hL
  | cons e tl =>
    have hmem := (reduced_word_smul_blackRegion (e :: tl) (hL ▸ FreeGroup.isReduced_toWord)
      hq₂).1 e tl rfl
    have hrel : FreeGroup.lift ![S.a, S.b] (w₁⁻¹ * w₂) • q₂ = q₁ := by
      rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff]; exact heq
    rw [← hL, FreeGroup.mk_toWord, hrel] at hmem
    exact schottkyBlackRegion_subset_compl_letterDisk S e hq₁ (interior_subset hmem)

/-- Every Schottky-group translate of $q \in S.\text{schottkyBlackRegion}$ escapes and pulls back
to $q$. -/
theorem SchottkyGeneratorPair.schottkyEscapePullback_freeGroup_smul
    (S : SchottkyGeneratorPair) (w : FreeGroup (Fin 2)) {q : OnePoint ℂ}
    (hq : q ∈ S.schottkyBlackRegion) :
    FreeGroup.lift ![S.a, S.b] w • q ∈ S.schottkyEscapingSet ∧
      S.schottkyEscapePullback (FreeGroup.lift ![S.a, S.b] w • q) = q := by
  have hiter : (S.schottkyStep)^[w.toWord.length] (FreeGroup.lift ![S.a, S.b] w • q) = q := by
    have h := (reduced_word_smul_blackRegion w.toWord FreeGroup.isReduced_toWord hq).2
    rwa [FreeGroup.mk_toWord] at h
  have hmem : (S.schottkyStep)^[w.toWord.length] (FreeGroup.lift ![S.a, S.b] w • q) ∈
      S.schottkyBlackRegion := by rw [hiter]; exact hq
  exact ⟨⟨w.toWord.length, hmem⟩, (schottkyEscapePullback_eq_iterate_of_mem hmem).trans hiter⟩

/-- Uniqueness of both the reduced free-group word $w$ and the fundamental-domain point
$q \in S.\text{schottkyBlackRegion}$ along the Schottky orbit tiling. -/
theorem SchottkyGeneratorPair.eq_of_freeGroup_smul_eq_on_schottkyBlackRegion
    (S : SchottkyGeneratorPair) {w₁ w₂ : FreeGroup (Fin 2)} {q₁ q₂ : OnePoint ℂ}
    (hq₁ : q₁ ∈ S.schottkyBlackRegion) (hq₂ : q₂ ∈ S.schottkyBlackRegion)
    (heq : FreeGroup.lift ![S.a, S.b] w₁ • q₁ = FreeGroup.lift ![S.a, S.b] w₂ • q₂) :
    w₁ = w₂ ∧ q₁ = q₂ := by
  have hw : w₁ = w₂ := by
    by_contra hne
    exact (S.disjoint_freeGroup_smul_schottkyBlackRegion hne).le_bot
      ⟨⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, heq.symm⟩⟩
  subst hw; exact ⟨rfl, MulAction.injective _ heq⟩

/-! ### 5. One-Generator Reduction to the Straight Droste Effect -/

/-- The open Droste annulus $\{z \in \mathbb{C} \mid r_1 < \|z\| < r_2\}$. -/
noncomputable def openDrosteAnnulus (r₁ r₂ : ℝ) : Set ℂ :=
  {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}

@[simp, grind =]
theorem mem_openDrosteAnnulus_iff {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ openDrosteAnnulus r₁ r₂ ↔ r₁ < ‖z‖ ∧ ‖z‖ < r₂ := by
  rw [openDrosteAnnulus]; rfl

/-- Inner closed disk $D_A = \overline{B}(0, r_1)$ of the concentric one-generator Schottky
pair. -/
noncomputable def singleSchottkyDA (r₁ : ℝ) : Set (OnePoint ℂ) :=
  sphericalClosedDisk 0 r₁

/-- Outer closed spherical disk $D_a = \{\infty\} \cup \{z \in \mathbb{C} \mid r_2 \le \|z\|\}$. -/
noncomputable def singleSchottkyDa (r₂ : ℝ) : Set (OnePoint ℂ) :=
  (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) r₂)ᶜ

@[simp, grind =]
theorem mem_singleSchottkyDa_iff {r₂ : ℝ} {p : OnePoint ℂ} :
    p ∈ singleSchottkyDa r₂ ↔ p = ∞ ∨ ∃ z : ℂ, p = z ∧ r₂ ≤ ‖z‖ := by
  induction p using OnePoint.rec with
  | infty => simp [singleSchottkyDa]
  | coe z => simp [singleSchottkyDa, Metric.mem_ball, dist_zero_right]

/-- Complement of $D_a \cup D_A$ equals the embedded open Droste annulus. -/
theorem compl_singleSchottkyDisks_eq_openDrosteAnnulus (r₁ r₂ : ℝ) :
    (singleSchottkyDa r₂ ∪ singleSchottkyDA r₁)ᶜ =
      ((↑) : ℂ → OnePoint ℂ) '' openDrosteAnnulus r₁ r₂ := by
  ext p; induction p using OnePoint.rec with
  | infty => simp [singleSchottkyDa, singleSchottkyDA, sphericalClosedDisk]
  | coe z =>
    simp only [Set.mem_compl_iff, Set.mem_union, mem_singleSchottkyDa_iff, singleSchottkyDA,
      mem_sphericalClosedDisk_iff, sub_zero, OnePoint.coe_ne_infty, OnePoint.coe_eq_coe,
      false_or, exists_eq_left', exists_eq_right, not_or, not_le, Set.mem_image,
      mem_openDrosteAnnulus_iff]
    exact and_comm

/-- A one-generator Schottky configuration on $\widehat{\mathbb{C}}$. -/
structure SingleSchottkyDiskPair where
  /-- Hyperbolic Möbius generator $a \in \mathrm{GL}(2, \mathbb{C})$. -/
  a : GL (Fin 2) ℂ
  /-- Closed disk $D_a$. -/
  Da : Set (OnePoint ℂ)
  /-- Closed disk $D_A$. -/
  DA : Set (OnePoint ℂ)
  /-- Hyperbolicity of $a$. -/
  ha : IsHyperbolicMobius a
  /-- Closed-disk structure of $D_a$. -/
  hDa : IsClosedSphericalDisk Da
  /-- Closed-disk structure of $D_A$. -/
  hDA : IsClosedSphericalDisk DA
  /-- Disjointness of $D_a$ and $D_A$. -/
  disj_Da_DA : Disjoint Da DA
  /-- $a$ maps $\mathrm{int}\,D_A$ onto $D_a^c$. -/
  map_interior_DA : a • interior DA = Daᶜ
  /-- $a^{-1}$ maps $\mathrm{int}\,D_a$ onto $D_A^c$. -/
  map_interior_Da : a⁻¹ • interior Da = DAᶜ

/-- Fundamental annular black region $\widehat{\mathbb{C}} \setminus (D_a \cup D_A)$. -/
def SingleSchottkyDiskPair.blackRegion (S : SingleSchottkyDiskPair) : Set (OnePoint ℂ) :=
  (S.Da ∪ S.DA)ᶜ

/-- Single step of the one-generator Schottky pullback routine. -/
noncomputable def SingleSchottkyDiskPair.step (S : SingleSchottkyDiskPair) (q : OnePoint ℂ) :
    OnePoint ℂ :=
  @ite _ (q ∈ S.blackRegion) (Classical.propDecidable _) q
    (@ite _ (q ∈ S.DA) (Classical.propDecidable _) (S.a • q) (S.a⁻¹ • q))

/-- Escaping set of a one-generator Schottky pair. -/
def SingleSchottkyDiskPair.escapingSet (S : SingleSchottkyDiskPair) : Set (OnePoint ℂ) :=
  {p | ∃ n : ℕ, (S.step)^[n] p ∈ S.blackRegion}

/-- Escape-time pullback of a one-generator Schottky pair. -/
noncomputable def SingleSchottkyDiskPair.escapePullback (S : SingleSchottkyDiskPair)
    (p : OnePoint ℂ) : OnePoint ℂ :=
  @dite _ (p ∈ S.escapingSet) (Classical.propDecidable _)
    (fun hp ↦ (S.step)^[@Nat.find _ (fun _ ↦ Classical.propDecidable _) hp] p) (fun _ ↦ p)

private lemma isClosedSphericalDisk_singleSchottkyDa {r₂ : ℝ} (hr₂ : 0 < r₂) :
    IsClosedSphericalDisk (singleSchottkyDa r₂) := by
  have hr₂C : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂.ne'
  let g : GL (Fin 2) ℂ := mobiusMatrix 0 (r₂ : ℂ) 1 0 (by simp [hr₂C])
  have heq : g • sphericalClosedDisk 0 1 = singleSchottkyDa r₂ := by
    ext p; induction p using OnePoint.rec with
    | infty =>
      simp only [Set.mem_smul_set, mem_sphericalClosedDisk_iff, sub_zero,
        mem_singleSchottkyDa_iff, true_or, iff_true]
      exact ⟨((0 : ℂ) : OnePoint ℂ), ⟨0, by simp, rfl⟩, by simp [g, OnePoint.smul_some_eq_ite]⟩
    | coe w =>
      simp only [Set.mem_smul_set, mem_sphericalClosedDisk_iff, sub_zero,
        mem_singleSchottkyDa_iff, OnePoint.coe_ne_infty, OnePoint.coe_eq_coe, false_or,
        exists_eq_left']
      refine ⟨?_, fun hw ↦ ?_⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, hzw⟩
        have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; simp [g, OnePoint.smul_some_eq_ite] at hzw
        simp only [g, OnePoint.smul_some_eq_ite, mobiusMatrix_one_zero, one_mul,
          mobiusMatrix_one_one, add_zero, hz0, ↓reduceIte, mobiusMatrix_zero_zero, zero_mul,
          mobiusMatrix_zero_one, zero_add, OnePoint.coe_eq_coe] at hzw
        rw [← hzw, norm_div, Complex.norm_real, Real.norm_of_nonneg hr₂.le]
        exact (le_div_iff₀ (norm_pos_iff.mpr hz0)).mpr (mul_le_of_le_one_right hr₂.le hz)
      · have hw_pos : 0 < ‖w‖ := hr₂.trans_le hw
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
        have hdiv0 : (r₂ : ℂ) / w ≠ 0 := div_ne_zero hr₂C hw0
        refine ⟨(((r₂ : ℂ) / w : ℂ) : OnePoint ℂ), ⟨(r₂ : ℂ) / w, ?_, rfl⟩, ?_⟩
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₂.le, div_le_one hw_pos]; exact hw
        · simp only [g, OnePoint.smul_some_eq_ite, mobiusMatrix_one_zero, one_mul,
            mobiusMatrix_one_one, add_zero, hdiv0, ↓reduceIte, mobiusMatrix_zero_zero, zero_mul,
            mobiusMatrix_zero_one, zero_add, OnePoint.coe_eq_coe]
          field_simp [hw0]
  exact heq ▸ (isClosedSphericalDisk_sphericalClosedDisk 0 zero_lt_one).smul g

private lemma hyperbolicMobius_smul_sphericalClosedDisk {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    hyperbolicMobius lam hlam.ne' • sphericalClosedDisk 0 r = sphericalClosedDisk 0 (lam * r) := by
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hact : ∀ p : OnePoint ℂ, hyperbolicMobius lam hlam.ne' • p = scaleMobius (lam : ℂ) hlamC • p
    | ∞ => by rw [hyperbolicMobius_smul_infty]; simp [scaleMobius, OnePoint.smul_infty_eq_ite]
    | (z : ℂ) => by
      rw [hyperbolicMobius_smul_coe]; simp [scaleMobius, OnePoint.smul_some_eq_ite, mul_comm]
  have heq : hyperbolicMobius lam hlam.ne' • sphericalClosedDisk 0 r =
      scaleMobius (lam : ℂ) hlamC • sphericalClosedDisk 0 r := by
    ext p; simp [Set.mem_smul_set, hact]
  rw [heq, scaleMobius_smul_sphericalClosedDisk, mul_zero, Complex.norm_real,
    Real.norm_of_nonneg hlam.le]

/-- The concentric one-generator Schottky configuration for $0 < r_1 < r_2$ with generator
$a(z) = (r_2 / r_1) z$. -/
noncomputable def drosteSingleSchottkyPair (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    SingleSchottkyDiskPair where
  a := hyperbolicMobius (r₂ / r₁) (div_pos (hr₁.trans hr) hr₁).ne'
  Da := singleSchottkyDa r₂
  DA := singleSchottkyDA r₁
  ha := isHyperbolicMobius_hyperbolicMobius (div_pos (hr₁.trans hr) hr₁)
    ((one_lt_div hr₁).mpr hr).ne'
  hDa := isClosedSphericalDisk_singleSchottkyDa (hr₁.trans hr)
  hDA := isClosedSphericalDisk_sphericalClosedDisk 0 hr₁
  disj_Da_DA := by
    rw [Set.disjoint_left]; intro p hpDa hpDA
    rcases mem_sphericalClosedDisk_iff.mp hpDA with ⟨z, hz, rfl⟩; rw [sub_zero] at hz
    linarith [show r₂ ≤ ‖z‖ by simpa [mem_singleSchottkyDa_iff, OnePoint.coe_ne_infty] using hpDa]
  map_interior_DA := by
    let g := hyperbolicMobius (r₂ / r₁) (div_pos (hr₁.trans hr) hr₁).ne'
    have hdisk : g • sphericalClosedDisk 0 r₁ = sphericalClosedDisk 0 r₂ := by
      rw [hyperbolicMobius_smul_sphericalClosedDisk (div_pos (hr₁.trans hr) hr₁),
        div_mul_cancel₀ r₂ hr₁.ne']
    have hint : g • interior (sphericalClosedDisk 0 r₁) = interior (g • sphericalClosedDisk 0 r₁) :=
      (Homeomorph.smul g).image_interior _
    rw [singleSchottkyDA, hint, hdisk, interior_sphericalClosedDisk 0 (hr₁.trans hr),
      singleSchottkyDa, compl_compl]
  map_interior_Da := by
    have hr₂ : 0 < r₂ := hr₁.trans hr
    have hintDa : interior (singleSchottkyDa r₂) = (sphericalClosedDisk 0 r₂)ᶜ := by
      rw [singleSchottkyDa, interior_compl]; congr 1
      refine Subset.antisymm (closure_minimal
          (by rw [sphericalClosedDisk]; exact Set.image_mono Metric.ball_subset_closedBall)
          (isClosedSphericalDisk_sphericalClosedDisk 0 hr₂).isClosed) ?_
      rw [sphericalClosedDisk, ← closure_ball (0 : ℂ) hr₂.ne']
      exact image_closure_subset_closure_image OnePoint.continuous_coe
    rw [inv_smul_eq_iff, singleSchottkyDA, hintDa, smul_set_compl,
      hyperbolicMobius_smul_sphericalClosedDisk (div_pos hr₂ hr₁), div_mul_cancel₀ r₂ hr₁.ne']

/-- Agreement of the one-generator Schottky escape-time pullback with `straightDrostePullback`:
every $z \in \mathbb{C} \setminus \{0\}$ off the boundary circles $\|z\| = r_1 (r_2 / r_1)^k$
escapes to `straightDrostePullback r₁ r₂ z` in the open Droste annulus. -/
theorem drosteSingleSchottkyEscapePullback_eq_straightDrostePullback {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {z : ℂ} (hz : z ≠ 0)
    (hbdry : ∀ k : ℤ, ‖z‖ ≠ r₁ * (r₂ / r₁) ^ k) :
    let S := drosteSingleSchottkyPair r₁ r₂ hr₁ hr
    (z : OnePoint ℂ) ∈ S.escapingSet ∧
      S.escapePullback (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' openDrosteAnnulus r₁ r₂ ∧
      S.escapePullback (z : OnePoint ℂ) = straightDrostePullback r₁ r₂ (z : OnePoint ℂ) := by
  classical
  intro S
  have hlam : 0 < r₂ / r₁ := div_pos (hr₁.trans hr) hr₁
  have hlam1 : 1 < r₂ / r₁ := (one_lt_div hr₁).mpr hr
  let c : ℂ := ((r₂ / r₁ : ℝ) : ℂ)
  have hc : c ≠ 0 := by dsimp [c]; exact_mod_cast hlam.ne'
  let k : ℤ := straightDrosteExponent r₁ r₂ z
  let w : ℂ := c ^ (-k) * z
  have hw_ann : w ∈ drosteAnnulus r₁ r₂ :=
    zpow_neg_straightDrosteExponent_mem_drosteAnnulus hr₁ hr hz
  have hw_ne_r₁ : ‖w‖ ≠ r₁ := fun heq ↦ hbdry k (by
    have hnw : ‖w‖ = (r₂ / r₁) ^ (-k) * ‖z‖ := by
      dsimp [w, c]; rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    have hp : 0 < (r₂ / r₁) ^ (-k) := zpow_pos hlam _
    calc ‖z‖ = ((r₂ / r₁) ^ (-k))⁻¹ * ((r₂ / r₁) ^ (-k) * ‖z‖) := by field_simp [hp.ne']
      _ = r₁ * (r₂ / r₁) ^ k := by rw [← hnw, heq, zpow_neg, inv_inv, mul_comm])
  have hw_open : w ∈ openDrosteAnnulus r₁ r₂ := ⟨lt_of_le_of_ne hw_ann.1 hw_ne_r₁.symm, hw_ann.2⟩
  have hw_black : (w : OnePoint ℂ) ∈ S.blackRegion := by
    change (w : OnePoint ℂ) ∈ (singleSchottkyDa r₂ ∪ singleSchottkyDA r₁)ᶜ
    rw [compl_singleSchottkyDisks_eq_openDrosteAnnulus]; exact ⟨w, hw_open, rfl⟩
  have hneg_iter : ∀ m : ℕ, (S.step)^[m] ((c⁻¹ ^ m * w : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      set zm : ℂ := c⁻¹ ^ (m + 1) * w
      have hzm_le : ‖zm‖ ≤ r₁ := by
        have hpow : (r₂ / r₁)⁻¹ ^ m ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr hlam.le) (inv_le_one_of_one_le₀ hlam1.le)
        have hnorm : ‖zm‖ = (r₂ / r₁)⁻¹ ^ m * ((r₂ / r₁)⁻¹ * ‖w‖) := by
          dsimp [zm, c]; rw [pow_succ, mul_assoc, norm_mul, norm_mul, norm_pow, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg hlam.le]
        have hlt1 : (r₂ / r₁)⁻¹ * ‖w‖ < r₁ := by
          rw [inv_mul_lt_iff₀ hlam, div_mul_cancel₀ r₂ hr₁.ne']; exact hw_open.2
        nlinarith [norm_nonneg w, pow_nonneg (inv_nonneg.mpr hlam.le) m]
      have hDA : (zm : OnePoint ℂ) ∈ S.DA :=
        mem_sphericalClosedDisk_iff.mpr ⟨zm, by simpa using hzm_le, rfl⟩
      have hnb : (zm : OnePoint ℂ) ∉ S.blackRegion := fun hb ↦ hb (Or.inr hDA)
      have hstep : S.step (zm : OnePoint ℂ) = ((c⁻¹ ^ m * w : ℂ) : OnePoint ℂ) := by
        simp only [SingleSchottkyDiskPair.step, hnb, ↓reduceIte, hDA]
        change hyperbolicMobius (r₂ / r₁) hlam.ne' • (zm : OnePoint ℂ) = _
        rw [hyperbolicMobius_smul_coe, OnePoint.coe_eq_coe]
        change c * (c⁻¹ ^ (m + 1) * w) = c⁻¹ ^ m * w
        rw [pow_succ', mul_assoc, mul_inv_cancel_left₀ hc]
      rw [hstep, ih]
  have hpos_iter : ∀ m : ℕ, (S.step)^[m] ((c ^ m * w : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      set zm : ℂ := c ^ (m + 1) * w
      have hzm_ge : r₂ ≤ ‖zm‖ := by
        have hpow : 1 ≤ (r₂ / r₁) ^ m := one_le_pow₀ hlam1.le
        have hnorm : ‖zm‖ = (r₂ / r₁) ^ m * ((r₂ / r₁) * ‖w‖) := by
          dsimp [zm, c]; rw [pow_succ, mul_assoc, norm_mul, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hlam.le]
        have hgt2 : r₂ < (r₂ / r₁) * ‖w‖ := by
          calc r₂ = (r₂ / r₁) * r₁ := (div_mul_cancel₀ r₂ hr₁.ne').symm
            _ < (r₂ / r₁) * ‖w‖ := mul_lt_mul_of_pos_left hw_open.1 hlam
        nlinarith
      have hDa : (zm : OnePoint ℂ) ∈ S.Da := mem_singleSchottkyDa_iff.mpr (Or.inr ⟨zm, rfl, hzm_ge⟩)
      have hnb : (zm : OnePoint ℂ) ∉ S.blackRegion := fun hb ↦ hb (Or.inl hDa)
      have hstep : S.step (zm : OnePoint ℂ) = ((c ^ m * w : ℂ) : OnePoint ℂ) := by
        simp only [SingleSchottkyDiskPair.step, hnb, ↓reduceIte,
          S.disj_Da_DA.notMem_of_mem_left hDa]
        change (hyperbolicMobius (r₂ / r₁) hlam.ne')⁻¹ • (zm : OnePoint ℂ) = _
        rw [inv_smul_eq_iff, hyperbolicMobius_smul_coe, OnePoint.coe_eq_coe]
        change zm = c * (c ^ m * w); dsimp [zm]; rw [pow_succ', mul_assoc]
      rw [hstep, ih]
  have hreach : (S.step)^[k.natAbs] (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
    cases hk : k with
    | ofNat m =>
      have hz_eq : z = c ^ m * w := by
        dsimp [w]; rw [hk, Int.ofNat_eq_natCast, zpow_neg, zpow_natCast,
          mul_inv_cancel_left₀ (pow_ne_zero m hc)]
      simpa [hz_eq] using hpos_iter m
    | negSucc m =>
      have hz_eq : z = c⁻¹ ^ (m + 1) * w := by
        dsimp [w]; rw [hk, Int.neg_negSucc, zpow_natCast, inv_pow,
          inv_mul_cancel_left₀ (pow_ne_zero (m + 1) hc)]
      simpa [hz_eq] using hneg_iter (m + 1)
  have hesc : (z : OnePoint ℂ) ∈ S.escapingSet := ⟨k.natAbs, hreach ▸ hw_black⟩
  have hfix_black : ∀ {q : OnePoint ℂ}, q ∈ S.blackRegion → ∀ n : ℕ, (S.step)^[n] q = q := by
    intro q hq n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [SingleSchottkyDiskPair.step, hq]
  have hpull : S.escapePullback (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
    let m := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hesc
    have hle : m ≤ k.natAbs :=
      @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hesc _ (hreach ▸ hw_black)
    have hspec : (S.step)^[m] (z : OnePoint ℂ) ∈ S.blackRegion :=
      @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hesc
    have heq_pull : S.escapePullback (z : OnePoint ℂ) = (S.step)^[m] (z : OnePoint ℂ) := by
      simp [SingleSchottkyDiskPair.escapePullback, hesc, m]
    have hfix := hfix_black hspec (k.natAbs - m)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hreach] at hfix
    exact heq_pull.trans hfix.symm
  exact ⟨hesc, hpull ▸ ⟨w, hw_open, rfl⟩,
    hpull.trans (straightDrostePullback_coe_of_ne_zero hz).symm⟩

end Papers.arxiv_1605_01396
