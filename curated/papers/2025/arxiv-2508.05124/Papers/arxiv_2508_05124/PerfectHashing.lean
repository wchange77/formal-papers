module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.Defs
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.Construction
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Carter–Wegman 2-Universal Hashing and FKS Perfect Hash Dictionary

This module supplies the two randomized static hashing primitives invoked across Sections 3 and 4 of
`arXiv:2508.05124`:

1. **Carter–Wegman 2-universal hash family (`carterWegmanFamily`)**: for any universe size `U` and
   range parameter `r`, let `p ≥ max U (r + 1)` be prime. The family
   `h_{a,b}(x) = (((a + 1) * x + b) mod p) mod (r + 1)` over `a ∈ Fin (p - 1)`, `b ∈ Fin p` has
   `O(1)`-word seeds and satisfies `Cslib.Probability.IsTwoUniversal`.
2. **Array-backed FKS static key-value dictionary (`FKSDict`)**: materialized directly from any
   `Cslib.DataStructure.Dictionary.PerfectHashing.Valid` description produced by the upstream
   Las Vegas construction `PerfectHashing.build`, yielding `O(k)` expected preprocessing time,
   `O(k)` worst-case word space (`≤ 12 * k + 10`), and `O(1)` worst-case lookup (`≤ 6` steps).
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib
open Cslib.DataStructure.Dictionary
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ## Carter–Wegman 2-Universal Hash Family -/

/-- Prime modulus `p ≥ max U (r + 1)` for Carter–Wegman hashing on `Fin U → Fin (r + 1)`. -/
def carterWegmanPrime (U r : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (max U (r + 1)))

theorem carterWegmanPrime_ge (U r : ℕ) : max U (r + 1) ≤ carterWegmanPrime U r :=
  (Nat.find_spec (Nat.exists_infinite_primes (max U (r + 1)))).1

theorem carterWegmanPrime_prime (U r : ℕ) : Nat.Prime (carterWegmanPrime U r) :=
  (Nat.find_spec (Nat.exists_infinite_primes (max U (r + 1)))).2

theorem two_le_carterWegmanPrime (U r : ℕ) : 2 ≤ carterWegmanPrime U r :=
  (carterWegmanPrime_prime U r).two_le

/-- Concrete `O(1)`-word seed `(a, b) ∈ Fin (p - 1) × Fin p` representing `(a + 1, b)` with
`a + 1 ∈ {1, ..., p - 1}` and `b ∈ {0, ..., p - 1}`. -/
abbrev carterWegmanSeed (U r : ℕ) : Type :=
  Fin (carterWegmanPrime U r - 1) × Fin (carterWegmanPrime U r)

/-- Evaluate the Carter–Wegman hash function `h_{a,b}(x) = (((a+1)*x + b) mod p) mod (r+1)`. -/
@[expose] def carterWegmanHash (U r : ℕ) (s : carterWegmanSeed U r) (x : Fin U) : Fin (r + 1) :=
  ⟨(((s.1.val + 1) * x.val + s.2.val) % carterWegmanPrime U r) % (r + 1),
    Nat.mod_lt _ (Nat.succ_pos r)⟩

/-- Range-indexed Carter–Wegman family over `Fin U` for `PerfectHashing`. -/
noncomputable def carterWegmanFamily (U : ℕ) : PerfectHashing.Family (Fin U) where
  Seed := carterWegmanSeed U
  seed r :=
    have : Nonempty (carterWegmanSeed U r) :=
      ⟨⟨⟨0, by have := two_le_carterWegmanPrime U r; omega⟩,
        ⟨0, by have := two_le_carterWegmanPrime U r; omega⟩⟩⟩
    PMF.uniformOfFintype (carterWegmanSeed U r)
  hash := carterWegmanHash U

private theorem mod_eq_imp_dvd_sub {a b p : ℕ} (h : a % p = b % p) (hle : b ≤ a) :
    p ∣ a - b := by
  have h1 := Nat.div_add_mod a p
  have h2 := Nat.div_add_mod b p
  have hq : b / p ≤ a / p := Nat.div_le_div_right hle
  refine ⟨a / p - b / p, ?_⟩
  rw [Nat.mul_sub]
  omega

/-- Exact natural-number collision count bound for `carterWegmanHash U r` over all seeds. -/
theorem carterWegman_collision_card (U r : ℕ) {x y : Fin U} (hxy : x ≠ y) :
    (r + 1) * (Finset.univ.filter fun s : carterWegmanSeed U r =>
      carterWegmanHash U r s x = carterWegmanHash U r s y).card ≤
    Fintype.card (carterWegmanSeed U r) := by
  set p := carterWegmanPrime U r
  have hp : Nat.Prime p := carterWegmanPrime_prime U r
  have hp_ge : max U (r + 1) ≤ p := carterWegmanPrime_ge U r
  have hU_le : U ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := hp.pos
  let evalMod : carterWegmanSeed U r → Fin p × Fin p := fun s =>
    (⟨((s.1.val + 1) * x.val + s.2.val) % p, Nat.mod_lt _ hp_pos⟩,
     ⟨((s.1.val + 1) * y.val + s.2.val) % p, Nat.mod_lt _ hp_pos⟩)
  have heval_ne : ∀ s : carterWegmanSeed U r, (evalMod s).1 ≠ (evalMod s).2 := by
    intro s heq
    have hmod : ((s.1.val + 1) * x.val + s.2.val) % p =
        ((s.1.val + 1) * y.val + s.2.val) % p := congrArg Fin.val heq
    have hx_ne_y : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have ha_lt : s.1.val + 1 < p := by have := s.1.isLt; omega
    have hnot_dvd_a : ¬ p ∣ (s.1.val + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) ha_lt
    rcases Nat.lt_or_gt_of_ne hx_ne_y with hlt | hgt
    · have hdvd : p ∣ ((s.1.val + 1) * y.val + s.2.val) - ((s.1.val + 1) * x.val + s.2.val) :=
        mod_eq_imp_dvd_sub hmod.symm (by nlinarith)
      have hsub : ((s.1.val + 1) * y.val + s.2.val) - ((s.1.val + 1) * x.val + s.2.val) =
          (s.1.val + 1) * (y.val - x.val) := by
        rw [Nat.mul_sub]; omega
      rw [hsub] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hnot_dvd_a h1
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := y.isLt; omega) h2
    · have hdvd : p ∣ ((s.1.val + 1) * x.val + s.2.val) - ((s.1.val + 1) * y.val + s.2.val) :=
        mod_eq_imp_dvd_sub hmod (by nlinarith)
      have hsub : ((s.1.val + 1) * x.val + s.2.val) - ((s.1.val + 1) * y.val + s.2.val) =
          (s.1.val + 1) * (x.val - y.val) := by
        rw [Nat.mul_sub]; omega
      rw [hsub] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hnot_dvd_a h1
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := x.isLt; omega) h2
  have heval_inj : Function.Injective evalMod := by
    intro s₁ s₂ heq
    have hx_mod : ((s₁.1.val + 1) * x.val + s₁.2.val) % p =
        ((s₂.1.val + 1) * x.val + s₂.2.val) % p := congrArg (fun z => z.1.val) heq
    have hy_mod : ((s₁.1.val + 1) * y.val + s₁.2.val) % p =
        ((s₂.1.val + 1) * y.val + s₂.2.val) % p := congrArg (fun z => z.2.val) heq
    have hx_ne_y : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have ha_eq : s₁.1.val = s₂.1.val := by
      by_contra hne
      have hdiff_dvd : ∀ {a₁ a₂ b₁ b₂ u v : ℕ},
          a₁ < a₂ → a₂ < p → u < v → v < p →
          ((a₁ + 1) * u + b₁) % p = ((a₂ + 1) * u + b₂) % p →
          ((a₁ + 1) * v + b₁) % p = ((a₂ + 1) * v + b₂) % p → False := by
        intro a₁ a₂ b₁ b₂ u v ha12 ha2 huv hv hm1 hm2
        have hsum_mod :
            (((a₂ + 1) * v + b₂) + ((a₁ + 1) * u + b₁)) % p =
            (((a₁ + 1) * v + b₁) + ((a₂ + 1) * u + b₂)) % p := by
          rw [Nat.add_mod, hm1, ← hm2, ← Nat.add_mod]
        have hge : ((a₁ + 1) * v + b₁) + ((a₂ + 1) * u + b₂) ≤
            ((a₂ + 1) * v + b₂) + ((a₁ + 1) * u + b₁) := by nlinarith
        have hdvd := mod_eq_imp_dvd_sub hsum_mod hge
        have hsub :
            (((a₂ + 1) * v + b₂) + ((a₁ + 1) * u + b₁)) -
            (((a₁ + 1) * v + b₁) + ((a₂ + 1) * u + b₂)) = (a₂ - a₁) * (v - u) := by
          have h1 : (a₂ - a₁) * (v - u) + (((a₁ + 1) * v + b₁) + ((a₂ + 1) * u + b₂)) =
              ((a₂ + 1) * v + b₂) + ((a₁ + 1) * u + b₁) := by
            zify [Nat.le_of_lt ha12, Nat.le_of_lt huv]; ring
          omega
        rw [hsub] at hdvd
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
        · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2
      rcases Nat.lt_or_gt_of_ne hne with ha | ha <;>
        rcases Nat.lt_or_gt_of_ne hx_ne_y with hlt | hgt
      · exact hdiff_dvd ha (by have := s₂.1.isLt; omega) hlt (by have := y.isLt; omega)
          hx_mod hy_mod
      · exact hdiff_dvd ha (by have := s₂.1.isLt; omega) hgt (by have := x.isLt; omega)
          hy_mod hx_mod
      · exact hdiff_dvd ha (by have := s₁.1.isLt; omega) hlt (by have := y.isLt; omega)
          hx_mod.symm hy_mod.symm
      · exact hdiff_dvd ha (by have := s₁.1.isLt; omega) hgt (by have := x.isLt; omega)
          hy_mod.symm hx_mod.symm
    have hb_eq : s₁.2.val = s₂.2.val := by
      rw [ha_eq] at hx_mod
      rcases le_total s₁.2.val s₂.2.val with hle | hle
      · have hdvd := mod_eq_imp_dvd_sub hx_mod.symm (by omega)
        have hsub : ((s₂.1.val + 1) * x.val + s₂.2.val) -
            ((s₂.1.val + 1) * x.val + s₁.2.val) = s₂.2.val - s₁.2.val := by omega
        rw [hsub] at hdvd
        by_contra hne
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := s₂.2.isLt; omega) hdvd
      · have hdvd := mod_eq_imp_dvd_sub hx_mod (by omega)
        have hsub : ((s₂.1.val + 1) * x.val + s₁.2.val) -
            ((s₂.1.val + 1) * x.val + s₂.2.val) = s₁.2.val - s₂.2.val := by omega
        rw [hsub] at hdvd
        by_contra hne
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := s₁.2.isLt; omega) hdvd
    exact Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq)
  let C : Finset (carterWegmanSeed U r) :=
    Finset.univ.filter fun s => carterWegmanHash U r s x = carterWegmanHash U r s y
  let D : Finset (Fin p × Fin p) :=
    Finset.univ.filter fun uv => uv.1 ≠ uv.2 ∧ uv.1.val % (r + 1) = uv.2.val % (r + 1)
  have hC_le_D : C.card ≤ D.card := by
    refine Finset.card_le_card_of_injOn evalMod (fun s hs => ?_)
      (fun a _ b _ h => heval_inj h)
    simp only [Finset.mem_coe, C, D, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨heval_ne s, congrArg Fin.val hs⟩
  have hD_card : D.card ≤ p * ((p - 1) / (r + 1)) := by
    have hD_eq : D = Finset.univ.biUnion (fun u : Fin p =>
        (Finset.univ.filter fun v : Fin p =>
          u ≠ v ∧ u.val % (r + 1) = v.val % (r + 1)).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨u, v⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro h; exact ⟨u, v, h, rfl⟩
      · rintro ⟨a, b, h, hab⟩
        have h1 : a = u := (Prod.mk.inj hab).1
        have h2 : b = v := (Prod.mk.inj hab).2
        subst h1; subst h2; exact h
    rw [hD_eq, Finset.card_biUnion]
    · calc ∑ u : Fin p, ((Finset.univ.filter fun v : Fin p =>
              u ≠ v ∧ u.val % (r + 1) = v.val % (r + 1)).map _).card
          = ∑ u : Fin p, (Finset.univ.filter fun v : Fin p =>
              u ≠ v ∧ u.val % (r + 1) = v.val % (r + 1)).card := by
            refine Finset.sum_congr rfl fun u _ => Finset.card_map _
        _ ≤ ∑ _u : Fin p, ((p - 1) / (r + 1)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            set qMax := (p - 1) / (r + 1)
            let qu : Fin (qMax + 1) :=
              ⟨u.val / (r + 1), by
                have := Nat.div_le_div_right (c := r + 1) (show u.val ≤ p - 1 by omega)
                omega⟩
            have hle_erase : (Finset.univ.filter fun v : Fin p =>
                u ≠ v ∧ u.val % (r + 1) = v.val % (r + 1)).card ≤
                ((Finset.univ : Finset (Fin (qMax + 1))).erase qu).card := by
              refine Finset.card_le_card_of_injOn
                (fun v => ⟨v.val / (r + 1), by
                  have := Nat.div_le_div_right (c := r + 1) (show v.val ≤ p - 1 by omega)
                  omega⟩)
                (fun v hv => ?_) (fun v₁ hv₁ v₂ hv₂ h => ?_)
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                rw [Finset.mem_erase]
                refine ⟨?_, Finset.mem_univ _⟩
                intro hqeq
                have hdiv : v.val / (r + 1) = u.val / (r + 1) := congrArg Fin.val hqeq
                have hv_eq : v.val = u.val := by
                  have h1 := Nat.div_add_mod v.val (r + 1)
                  have h2 := Nat.div_add_mod u.val (r + 1)
                  rw [hdiv, ← hv.2] at h1
                  omega
                exact hv.1 (Fin.ext hv_eq.symm)
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
                have hdiv : v₁.val / (r + 1) = v₂.val / (r + 1) := congrArg Fin.val h
                have h1 := Nat.div_add_mod v₁.val (r + 1)
                have h2 := Nat.div_add_mod v₂.val (r + 1)
                rw [hdiv, ← hv₁.2, hv₂.2] at h1
                exact Fin.ext (by omega)
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, Nat.add_sub_cancel] at hle_erase
            exact hle_erase
        _ = p * ((p - 1) / (r + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro uv h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h2eq⟩
      exact hne (Prod.mk.inj h2eq).1.symm
  have hcard_seed : Fintype.card (carterWegmanSeed U r) = (p - 1) * p := by
    simp [carterWegmanSeed, Fintype.card_prod, Fintype.card_fin, p]
  rw [hcard_seed]
  calc (r + 1) * C.card
      ≤ (r + 1) * D.card := Nat.mul_le_mul_left _ hC_le_D
    _ ≤ (r + 1) * (p * ((p - 1) / (r + 1))) := Nat.mul_le_mul_left _ hD_card
    _ = ((r + 1) * ((p - 1) / (r + 1))) * p := by ring
    _ ≤ (p - 1) * p := Nat.mul_le_mul_right _ (Nat.mul_div_le (p - 1) (r + 1))

/-- **Carter–Wegman 2-universality**: for every universe `U` and range `r`, `carterWegmanFamily U`
is a 2-universal hash family in the sense of `Cslib.Probability.IsTwoUniversal`. -/
theorem carterWegmanFamily_isTwoUniversal (U r : ℕ) :
    IsTwoUniversal ((carterWegmanFamily U).seed r) ((carterWegmanFamily U).hash r) := by
  have : Nonempty (carterWegmanSeed U r) :=
    ⟨⟨⟨0, by have := two_le_carterWegmanPrime U r; omega⟩,
      ⟨0, by have := two_le_carterWegmanPrime U r; omega⟩⟩⟩
  change IsTwoUniversal (PMF.uniformOfFintype (carterWegmanSeed U r)) (carterWegmanHash U r)
  rw [isTwoUniversal_uniformOfFintype_iff]
  intro x y hxy
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fin]
  have hcard_pos : (0 : ℝ) < (Fintype.card (carterWegmanSeed U r) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := carterWegmanSeed U r)
  have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hcard_pos, le_inv_mul_iff₀ hr_pos]
  have hsum : (∑ i : carterWegmanSeed U r,
      @ite ℝ (carterWegmanHash U r i x = carterWegmanHash U r i y)
        (Classical.propDecidable _) 1 0) =
      ((Finset.univ.filter fun s : carterWegmanSeed U r =>
        carterWegmanHash U r s x = carterWegmanHash U r s y).card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : carterWegmanHash U r s x = carterWegmanHash U r s y <;> simp [h]
  rw [hsum]
  exact_mod_cast carterWegman_collision_card U r hxy

/-! ## Concrete Array-Backed FKS Key-Value Dictionary (`FKSDict`) -/

/-- Concrete `O(k)`-word-space, `O(1)`-worst-case-lookup static key-value dictionary backed by
two-level Carter–Wegman FKS hashing over universe `Fin U`. -/
structure FKSDict (U : ℕ) (β : Type) where
  /-- Top-level range parameter `r₀` (`r₀ + 1` buckets). -/
  topRange : ℕ
  /-- Top-level Carter–Wegman seed `(a₀, b₀)`. -/
  topSeed : carterWegmanSeed U topRange
  /-- Bucket headers: `none` if empty, or `some (offset, ⟨rⱼ, sⱼ⟩)`. -/
  headers : Array (Option (ℕ × Σ r, carterWegmanSeed U r))
  /-- Flat secondary slot array storing `some (key, val)` or `none`. -/
  table : Array (Option (Fin U × β))

/-- Word space of `FKSDict`: `4` top words + `4` words per header + `2` words per slot. -/
@[expose] def FKSDict.wordSpace {U : ℕ} {β : Type} (d : FKSDict U β) : ℕ :=
  4 + 4 * d.headers.size + 2 * d.table.size

/-- `O(1)` worst-case lookup in `FKSDict`: at most `6` primitive RAM steps unconditionally. -/
def FKSDict.lookup {U : ℕ} {β : Type} (d : FKSDict U β) (x : Fin U) : CostM (Option β) :=
  let j := (carterWegmanHash U d.topRange d.topSeed x).val
  match d.headers[j]? with
  | some (some (off, ⟨r, s⟩)) =>
    let idx := off + (carterWegmanHash U r s x).val
    match d.table[idx]? with
    | some (some (y, v)) =>
      if y = x then CostM.charge 6 (some v) else CostM.charge 6 none
    | _ => CostM.charge 6 none
  | _ => CostM.charge 4 none

/-- Unconditional worst-case `O(1)` step bound for `FKSDict.lookup`. -/
theorem FKSDict.lookup_cost_le {U : ℕ} {β : Type} (d : FKSDict U β) (x : Fin U) :
    (d.lookup x).cost ≤ 6 := by
  unfold FKSDict.lookup
  dsimp only
  split
  · split
    · split_ifs <;> simp
    · simp
  · simp

/-- Semantic validity invariant of an `FKSDict` for a duplicate-free association list `entries`. -/
@[expose] def FKSDict.Valid {U : ℕ} {β : Type} (d : FKSDict U β) (entries : List (Fin U × β)) :
    Prop :=
  (entries.map Prod.fst).Nodup ∧
  (∀ x : Fin U, (d.lookup x).val = (entries.find? (fun kv => decide (kv.1 = x))).map Prod.snd) ∧
  d.wordSpace ≤ 12 * entries.length + 10

private def countBucketsLoop {U : ℕ} {β : Type} (r₀ : ℕ) (s₀ : carterWegmanSeed U r₀) :
    List (Fin U × β) → Array ℕ → CostM (Array ℕ)
  | [], cnt => CostM.charge 1 cnt
  | kv :: rest, cnt =>
    let j := (carterWegmanHash U r₀ s₀ kv.1).val
    let cnt' := cnt.setIfInBounds j (cnt.getD j 0 + 1)
    (countBucketsLoop r₀ s₀ rest cnt').bind fun out => CostM.charge 3 out

private theorem countBucketsLoop_spec {U : ℕ} {β : Type} (r₀ : ℕ) (s₀ : carterWegmanSeed U r₀) :
    ∀ (es : List (Fin U × β)) (cnt : Array ℕ), cnt.size = r₀ + 1 →
      let res := countBucketsLoop r₀ s₀ es cnt
      res.val.size = r₀ + 1 ∧
      res.cost ≤ 3 * es.length + 1 ∧
      ∀ j : Fin (r₀ + 1),
        res.val.getD j.val 0 =
          cnt.getD j.val 0 +
            (es.filter fun kv => decide (carterWegmanHash U r₀ s₀ kv.1 = j)).length := by
  intro es
  induction es with
  | nil =>
    intro cnt hsz
    simp [countBucketsLoop, hsz]
  | cons kv rest ih =>
    intro cnt hsz
    simp only [countBucketsLoop, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge, List.length_cons, List.filter_cons]
    set j0 := (carterWegmanHash U r₀ s₀ kv.1).val
    have hj0 : j0 < cnt.size := by rw [hsz]; exact (carterWegmanHash U r₀ s₀ kv.1).isLt
    set cnt' := cnt.setIfInBounds j0 (cnt.getD j0 0 + 1)
    have hcnt'_sz : cnt'.size = r₀ + 1 := by simp [cnt', hsz]
    obtain ⟨hsz', hcost', hval'⟩ := ih cnt' hcnt'_sz
    refine ⟨hsz', by omega, fun j => ?_⟩
    rw [hval' j]
    have hget : cnt'.getD j.val 0 =
        if j0 = j.val then cnt.getD j0 0 + 1 else cnt.getD j.val 0 := by
      simp only [cnt', Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases heq : j0 = j.val
      · simp only [heq, ↓reduceIte, show j.val < cnt.size by omega, Option.getD_some]
      · simp [heq]
    rw [hget]
    by_cases heq : carterWegmanHash U r₀ s₀ kv.1 = j
    · have hjeq : j0 = j.val := congrArg Fin.val heq
      simp only [heq, decide_true, ↓reduceIte, hjeq, List.length_cons]; omega
    · have hjne : j0 ≠ j.val := fun h => heq (Fin.ext h)
      simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hjne]

private def buildHeadersLoop {U : ℕ}
    (D : PerfectHashing.Description (carterWegmanFamily U))
    (cnt : Array ℕ) (j off : ℕ)
    (hdrs : Array (Option (ℕ × Σ r, carterWegmanSeed U r))) :
    CostM (Array (Option (ℕ × Σ r, carterWegmanSeed U r)) × ℕ) :=
  if h : j < D.top.range + 1 then
    let jf : Fin (D.top.range + 1) := ⟨j, h⟩
    let c := cnt.getD j 0
    if c = 0 then
      (buildHeadersLoop D cnt (j + 1) off (hdrs.push none)).bind fun res => CostM.charge 3 res
    else
      let sec := D.secondary jf
      let w := sec.range + 1
      let hdrs' := hdrs.push (some (off, ⟨sec.range, sec.seed⟩))
      (buildHeadersLoop D cnt (j + 1) (off + w) hdrs').bind fun res => CostM.charge 4 res
  else
    CostM.charge 1 (hdrs, off)
termination_by D.top.range + 1 - j

private def fillTableLoop {U : ℕ} {β : Type}
    (r₀ : ℕ) (s₀ : carterWegmanSeed U r₀)
    (hdrs : Array (Option (ℕ × Σ r, carterWegmanSeed U r))) :
    List (Fin U × β) → Array (Option (Fin U × β)) → CostM (Array (Option (Fin U × β)))
  | [], tbl => CostM.charge 1 tbl
  | kv :: rest, tbl =>
    let j := (carterWegmanHash U r₀ s₀ kv.1).val
    let tbl' :=
      match hdrs[j]? with
      | some (some (off, ⟨r, s⟩)) =>
        let idx := off + (carterWegmanHash U r s kv.1).val
        tbl.setIfInBounds idx (some kv)
      | _ => tbl
    (fillTableLoop r₀ s₀ hdrs rest tbl').bind fun out => CostM.charge 4 out

/-- Deterministic `O(k)`-step materialization of an array-backed `FKSDict` from any valid
two-level `PerfectHashing.Description` returned by `PerfectHashing.build`. -/
noncomputable def materializeFKSDict {U : ℕ} {β : Type}
    (D : PerfectHashing.Description (carterWegmanFamily U))
    (entries : List (Fin U × β)) : CostM (FKSDict U β) :=
  let m := D.top.range + 1
  (CostM.charge (m + 1) (Array.replicate m 0)).bind fun cnt0 =>
    (countBucketsLoop D.top.range D.top.seed entries cnt0).bind fun cnt =>
      (buildHeadersLoop D cnt 0 0 #[]).bind fun ho =>
        let hdrs := ho.1
        let totalW := ho.2
        (CostM.charge (totalW + 1) (Array.replicate totalW none)).bind fun tbl0 =>
          (fillTableLoop D.top.range D.top.seed hdrs entries tbl0).bind fun tbl =>
            CostM.charge 4 ⟨D.top.range, D.top.seed, hdrs, tbl⟩

private theorem buildHeadersLoop_spec {U : ℕ}
    (D : PerfectHashing.Description (carterWegmanFamily U))
    (keys : List (Fin U)) (cnt : Array ℕ)
    (hcnt : ∀ j : Fin (D.top.range + 1),
      cnt.getD j.val 0 = (PerfectHashing.bucket D keys j).card) :
    ∀ j off hdrs (hj : j ≤ D.top.range + 1) (hsz : hdrs.size = j),
      (∀ t (ht : t < j),
        hdrs[t]'(by omega) =
          let tf : Fin (D.top.range + 1) := ⟨t, by omega⟩
          if (PerfectHashing.bucket D keys tf).card = 0 then none
          else some (∑ i ∈ Finset.Iio tf, PerfectHashing.width D keys i,
            ⟨(D.secondary tf).range, (D.secondary tf).seed⟩)) →
      (off = ∑ i : Fin (D.top.range + 1),
        if i.val < j then PerfectHashing.width D keys i else 0) →
      let res := buildHeadersLoop D cnt j off hdrs
      res.val.1.size = D.top.range + 1 ∧
      res.val.2 = ∑ i : Fin (D.top.range + 1), PerfectHashing.width D keys i ∧
      res.cost ≤ 4 * (D.top.range + 1 - j) + 1 ∧
      ∀ jf : Fin (D.top.range + 1),
        res.val.1[jf.val]? =
          some (if (PerfectHashing.bucket D keys jf).card = 0 then none
            else some (∑ i ∈ Finset.Iio jf, PerfectHashing.width D keys i,
              ⟨(D.secondary jf).range, (D.secondary jf).seed⟩)) := by
  intro j
  induction hrem : D.top.range + 1 - j generalizing j with
  | zero =>
    intro off hdrs hj hsz hhdr hoff
    have heq : j = D.top.range + 1 := by omega
    subst heq
    unfold buildHeadersLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨hsz, ?_, by omega, fun jf => ?_⟩
    · rw [hoff]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt]
    · rw [Array.getElem?_eq_getElem (by omega)]
      exact congrArg some (hhdr jf.val jf.isLt)
  | succ rem ih =>
    intro off hdrs hj hsz hhdr hoff
    have hjlt : j < D.top.range + 1 := by omega
    let jf : Fin (D.top.range + 1) := ⟨j, hjlt⟩
    have hoff_eq : off = ∑ i ∈ Finset.Iio jf, PerfectHashing.width D keys i := by
      rw [hoff, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp [Finset.mem_Iio, Fin.lt_def, jf]
    have hstep_sum :
        off + PerfectHashing.width D keys jf =
          ∑ i : Fin (D.top.range + 1),
            if i.val < j + 1 then PerfectHashing.width D keys i else 0 := by
      have hite : PerfectHashing.width D keys jf =
          ∑ i : Fin (D.top.range + 1), if i = jf then PerfectHashing.width D keys i else 0 := by
        simp
      rw [hoff, hite, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hlt : i.val < j
      · have hne : i ≠ jf := fun h => by
          have := congrArg Fin.val h; simp [jf] at this; omega
        simp [hlt, show i.val < j + 1 by omega, hne]
      · by_cases heq : i.val = j
        · have hij : i = jf := Fin.ext heq
          simp only [hij, ↓reduceIte, show ¬ jf.val < j by simp [jf],
            show jf.val < j + 1 by simp [jf], Nat.zero_add]
        · have hne : i ≠ jf := fun h => heq (congrArg Fin.val h)
          simp [hlt, show ¬ i.val < j + 1 by omega, hne]
    unfold buildHeadersLoop
    simp only [hjlt, ↓reduceDIte]
    have hc_eq : cnt.getD j 0 = (PerfectHashing.bucket D keys jf).card := hcnt jf
    by_cases hc0 : cnt.getD j 0 = 0
    · simp only [hc0, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hw0 : PerfectHashing.width D keys jf = 0 := by
        unfold PerfectHashing.width; rw [← hc_eq]; simp only [hc0, ↓reduceIte]
      have hhdr' : ∀ t (ht : t < j + 1),
          (hdrs.push none)[t]'(by simp [hsz]; omega) =
            let tf : Fin (D.top.range + 1) := ⟨t, by omega⟩
            if (PerfectHashing.bucket D keys tf).card = 0 then none
            else some (∑ i ∈ Finset.Iio tf, PerfectHashing.width D keys i,
              ⟨(D.secondary tf).range, (D.secondary tf).seed⟩) := by
        intro t ht
        by_cases htj : t < j
        · rw [Array.getElem_push_lt (by omega)]; exact hhdr t htj
        · have hteq : t = j := by omega
          subst t
          have hgetp : (hdrs.push none)[j]'(by simp [hsz]) = none := by
            have h1 : (hdrs.push none)[hdrs.size] = none := Array.getElem_push_eq
            simpa [hsz] using h1
          rw [hgetp]
          have hcard0 : (PerfectHashing.bucket D keys ⟨j, by omega⟩).card = 0 := by
            simpa [jf] using hc_eq.symm.trans hc0
          simp [hcard0]
      obtain ⟨h1, h2, h3, h4⟩ := ih (j + 1) (by omega) off (hdrs.push none) (by omega)
        (by simp [hsz]) hhdr' (by rw [← hstep_sum, hw0, Nat.add_zero])
      exact ⟨h1, h2, by omega, h4⟩
    · simp only [hc0, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hw_eq : PerfectHashing.width D keys jf = (D.secondary jf).range + 1 := by
        unfold PerfectHashing.width; rw [← hc_eq]; simp only [hc0, ↓reduceIte]
      set hdrs' := hdrs.push (some (off, ⟨(D.secondary jf).range, (D.secondary jf).seed⟩))
      have hhdr' : ∀ t (ht : t < j + 1),
          hdrs'[t]'(by simp [hdrs', hsz]; omega) =
            let tf : Fin (D.top.range + 1) := ⟨t, by omega⟩
            if (PerfectHashing.bucket D keys tf).card = 0 then none
            else some (∑ i ∈ Finset.Iio tf, PerfectHashing.width D keys i,
              ⟨(D.secondary tf).range, (D.secondary tf).seed⟩) := by
        intro t ht
        by_cases htj : t < j
        · rw [Array.getElem_push_lt (by omega)]; exact hhdr t htj
        · have hteq : t = j := by omega
          subst t
          have hgetp : hdrs'[j]'(by simp [hdrs', hsz]) =
              some (off, ⟨(D.secondary jf).range, (D.secondary jf).seed⟩) := by
            have h1 : (hdrs.push (some (off, ⟨(D.secondary jf).range,
                (D.secondary jf).seed⟩)))[hdrs.size] =
                some (off, ⟨(D.secondary jf).range, (D.secondary jf).seed⟩) := Array.getElem_push_eq
            simpa [hdrs', hsz] using h1
          rw [hgetp]
          have hcardne : (PerfectHashing.bucket D keys ⟨j, by omega⟩).card ≠ 0 := by
            intro h
            exact hc0 (hc_eq.trans h)
          simp [hcardne, hoff_eq, jf]
      obtain ⟨h1, h2, h3, h4⟩ := ih (j + 1) (by omega)
        (off + ((D.secondary jf).range + 1)) hdrs' (by omega)
        (by simp [hdrs', hsz]) hhdr' (by rw [← hstep_sum, hw_eq])
      dsimp only [jf] at h3
      exact ⟨h1, h2, by omega, h4⟩

private noncomputable def slotOf {U : ℕ}
    (D : PerfectHashing.Description (carterWegmanFamily U))
    (keys : List (Fin U)) (x : Fin U) : ℕ :=
  (∑ i ∈ Finset.Iio (D.top.apply x), PerfectHashing.width D keys i) +
    ((D.secondary (D.top.apply x)).apply x).val

private theorem fillTableLoop_spec {U : ℕ} {β : Type}
    (D : PerfectHashing.Description (carterWegmanFamily U))
    (keys : List (Fin U)) (hD : PerfectHashing.SecondaryInjective D keys)
    (hdrs : Array (Option (ℕ × Σ r, carterWegmanSeed U r)))
    (hhdr_val : ∀ jf : Fin (D.top.range + 1),
      hdrs[jf.val]? =
        some (if (PerfectHashing.bucket D keys jf).card = 0 then none
          else some (∑ i ∈ Finset.Iio jf, PerfectHashing.width D keys i,
            ⟨(D.secondary jf).range, (D.secondary jf).seed⟩)))
    (totalW : ℕ) (htot : totalW = ∑ i : Fin (D.top.range + 1), PerfectHashing.width D keys i) :
    ∀ (es : List (Fin U × β)) (tbl : Array (Option (Fin U × β))),
      tbl.size = totalW →
      (∀ kv ∈ es, kv.1 ∈ keys) →
      (es.map Prod.fst).Nodup →
      let res := fillTableLoop D.top.range D.top.seed hdrs es tbl
      res.val.size = totalW ∧
      res.cost ≤ 4 * es.length + 1 ∧
      (∀ kv ∈ es, slotOf D keys kv.1 < totalW ∧
        res.val[slotOf D keys kv.1]? = some (some kv)) ∧
      (∀ s, s < totalW → (∀ kv ∈ es, slotOf D keys kv.1 ≠ s) →
        res.val[s]? = tbl[s]?) := by
  have hslot_lt : ∀ x ∈ keys, slotOf D keys x < totalW := by
    intro x hx
    have hlt := PerfectHashing.slot_lt_size (D := D) (keys := keys) hx
    unfold PerfectHashing.slot PerfectHashing.offset PerfectHashing.size at hlt
    unfold slotOf
    omega
  have hslot_inj : ∀ {x y}, x ∈ keys → y ∈ keys → slotOf D keys x = slotOf D keys y → x = y := by
    intro x y hx hy heq
    refine PerfectHashing.slot_injOn hD hx hy ?_
    unfold PerfectHashing.slot PerfectHashing.offset
    unfold slotOf at heq
    omega
  intro es
  induction es with
  | nil =>
    intro tbl hsz _ _
    simp only [fillTableLoop, CostM.val_charge, CostM.cost_charge, List.length_nil]
    exact ⟨hsz, by omega, fun _ h => (by cases h), fun _ _ _ => trivial⟩
  | cons kv rest ih =>
    intro tbl hsz hsub hnd
    simp only [fillTableLoop, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge, List.length_cons]
    have hkv_keys : kv.1 ∈ keys := hsub kv List.mem_cons_self
    set jf := D.top.apply kv.1
    have hne_b : (PerfectHashing.bucket D keys jf).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨kv.1, PerfectHashing.mem_bucket.mpr ⟨hkv_keys, rfl⟩⟩
    have hhdr_kv : hdrs[jf.val]? =
        some (some (∑ i ∈ Finset.Iio jf, PerfectHashing.width D keys i,
          ⟨(D.secondary jf).range, (D.secondary jf).seed⟩)) := by
      rw [hhdr_val jf]; simp [hne_b]
    set s0 := slotOf D keys kv.1
    have hs0_lt : s0 < totalW := hslot_lt kv.1 hkv_keys
    have htbl'_eq :
        (match hdrs[(carterWegmanHash U D.top.range D.top.seed kv.1).val]? with
          | some (some (off, ⟨r, s⟩)) =>
            tbl.setIfInBounds (off + (carterWegmanHash U r s kv.1).val) (some kv)
          | _ => tbl) = tbl.setIfInBounds s0 (some kv) := by
      change (match hdrs[jf.val]? with
        | some (some (off, ⟨r, s⟩)) =>
          tbl.setIfInBounds (off + (carterWegmanHash U r s kv.1).val) (some kv)
        | _ => tbl) = tbl.setIfInBounds s0 (some kv)
      rw [hhdr_kv]; rfl
    rw [htbl'_eq]
    set tbl' := tbl.setIfInBounds s0 (some kv)
    have htbl'_sz : tbl'.size = totalW := by simp [tbl', hsz]
    have hnd_rest : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hkv_notin : kv.1 ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hsub_rest : ∀ p ∈ rest, p.1 ∈ keys := fun p hp => hsub p (List.mem_cons_of_mem _ hp)
    obtain ⟨h1, h2, h3, h4⟩ := ih tbl' htbl'_sz hsub_rest hnd_rest
    refine ⟨h1, by omega, fun p hp => ?_, fun s hs hnone => ?_⟩
    · rcases List.mem_cons.mp hp with hp_eq | hprest
      · subst p
        refine ⟨hs0_lt, ?_⟩
        have hnot_rest : ∀ q ∈ rest, slotOf D keys q.1 ≠ s0 := by
          intro q hq heq
          have hq_eq : q.1 = kv.1 := hslot_inj (hsub_rest q hq) hkv_keys heq
          exact hkv_notin (hq_eq ▸ List.mem_map_of_mem hq)
        rw [h4 s0 hs0_lt hnot_rest]
        simp [tbl', show s0 < tbl.size by omega]
      · exact h3 p hprest
    · have hnot_rest : ∀ q ∈ rest, slotOf D keys q.1 ≠ s :=
        fun q hq => hnone q (List.mem_cons_of_mem _ hq)
      have hne_s0 : s0 ≠ s := hnone kv List.mem_cons_self
      rw [h4 s hs hnot_rest]
      simp [tbl', hne_s0]

/-- Exact correctness, `O(k)` space, and `O(k)` deterministic step bound for
`materializeFKSDict` given any valid `PerfectHashing.Description`. -/
theorem materializeFKSDict_spec {U : ℕ} {β : Type}
    {D : PerfectHashing.Description (carterWegmanFamily U)}
    {entries : List (Fin U × β)}
    (hnd : (entries.map Prod.fst).Nodup)
    (hvalid : PerfectHashing.Valid D (entries.map Prod.fst)) :
    let res := materializeFKSDict D entries
    res.val.Valid entries ∧
    res.cost ≤ 18 * entries.length + 14 := by
  set keys := entries.map Prod.fst
  have hkeys_len : keys.length = entries.length := List.length_map _
  have htop_r : D.top.range = entries.length - 1 := by
    rw [hvalid.top_range, hkeys_len]
  unfold materializeFKSDict
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  obtain ⟨hcnt_sz, hcnt_cost, hcnt_val⟩ :=
    countBucketsLoop_spec D.top.range D.top.seed entries (Array.replicate (D.top.range + 1) 0)
      Array.size_replicate
  set cnt := (countBucketsLoop D.top.range D.top.seed entries
    (Array.replicate (D.top.range + 1) 0)).val
  have hcnt_bucket : ∀ j : Fin (D.top.range + 1),
      cnt.getD j.val 0 = (PerfectHashing.bucket D keys j).card := by
    intro j
    have h0 : (Array.replicate (D.top.range + 1) 0).getD j.val 0 = 0 := by
      rw [Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by rw [Array.size_replicate]; exact j.isLt),
        Array.getElem_replicate, Option.getD_some]
    rw [hcnt_val j, h0, Nat.zero_add]
    have hmap_filter :
        (entries.filter fun kv => decide (carterWegmanHash U D.top.range D.top.seed kv.1 = j)).map
          Prod.fst =
        keys.filter fun x => decide (D.top.apply x = j) := by
      simp only [keys, List.filter_map]
      rfl
    have hnd_f : (keys.filter fun x => decide (D.top.apply x = j)).Nodup :=
      hnd.filter _
    have hlen_eq :
        (entries.filter fun kv =>
          decide (carterWegmanHash U D.top.range D.top.seed kv.1 = j)).length =
        (keys.filter fun x => decide (D.top.apply x = j)).length := by
      rw [← hmap_filter, List.length_map]
    rw [hlen_eq, ← List.toFinset_card_of_nodup hnd_f]
    congr 1
    ext x
    simp [PerfectHashing.bucket]
  obtain ⟨hhdr_sz, htot_eq, hhdr_cost, hhdr_val⟩ :=
    buildHeadersLoop_spec D keys cnt hcnt_bucket 0 0 #[] (Nat.zero_le _) rfl
      (fun _ h => (by omega)) (by simp)
  set ho := (buildHeadersLoop D cnt 0 0 #[]).val
  set hdrs := ho.1
  set totalW := ho.2
  have htot_le : totalW ≤ 4 * entries.length := by
    have hsz := PerfectHashing.size_le hvalid
    unfold PerfectHashing.size at hsz
    rw [hkeys_len] at hsz
    have hsum_eq : ∑ i : Fin (D.top.range + 1), PerfectHashing.width D keys i ≤
        4 * entries.length := by
      have h1 := PerfectHashing.size_eq hvalid.secondary_range
      unfold PerfectHashing.size at h1
      have h2 := hvalid.sum_sq_le
      rw [hkeys_len] at h2
      omega
    omega
  obtain ⟨htbl_sz, htbl_cost, htbl_mem, htbl_other⟩ :=
    fillTableLoop_spec D keys hvalid.secondaryInjective hdrs hhdr_val totalW htot_eq
      entries (Array.replicate totalW none) Array.size_replicate
      (fun kv hkv => List.mem_map_of_mem hkv) hnd
  set tbl := (fillTableLoop D.top.range D.top.seed hdrs entries
    (Array.replicate totalW none)).val
  refine ⟨⟨hnd, fun x => ?_, ?_⟩, ?_⟩
  · unfold FKSDict.lookup
    dsimp only
    set jf := D.top.apply x
    change (match hdrs[jf.val]? with
      | some (some (off, ⟨r, s⟩)) =>
        match tbl[off + (carterWegmanHash U r s x).val]? with
        | some (some (y, v)) =>
          if y = x then CostM.charge 6 (some v) else CostM.charge 6 none
        | _ => CostM.charge 6 none
      | _ => CostM.charge 4 none).val =
      (entries.find? (fun kv => decide (kv.1 = x))).map Prod.snd
    rw [hhdr_val jf]
    by_cases hmem : x ∈ keys
    · have hne_b : (PerfectHashing.bucket D keys jf).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨x, PerfectHashing.mem_bucket.mpr ⟨hmem, rfl⟩⟩
      simp only [hne_b, ↓reduceIte]
      obtain ⟨kv, hkv_mem, hkv_fst⟩ := List.mem_map.mp hmem
      have hfind : entries.find? (fun p => decide (p.1 = x)) = some kv := by
        have hsome : (entries.find? (fun p => decide (p.1 = x))).isSome :=
          List.find?_isSome.mpr ⟨kv, hkv_mem, by simp [hkv_fst]⟩
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
        have hq_mem := List.mem_of_find?_eq_some hq
        have hq_fst : q.1 = x := by simpa using List.find?_some hq
        have heq_q : q = kv := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq_mem
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hkv_mem
          have hij : i = j := by
            have hinj := List.nodup_iff_injective_getElem.mp hnd
            have hfin := hinj
              (a₁ := ⟨i, by rw [hkeys_len]; exact hi⟩)
              (a₂ := ⟨j, by rw [hkeys_len]; exact hj⟩)
              (by
                change (entries.map Prod.fst)[i]'(by rw [List.length_map]; exact hi) =
                  (entries.map Prod.fst)[j]'(by rw [List.length_map]; exact hj)
                simp only [List.getElem_map]
                rw [hq_fst, hkv_fst])
            exact congrArg Fin.val hfin
          subst hij; rfl
        rw [hq, heq_q]
      rw [hfind, Option.map_some]
      obtain ⟨_, htbl_kv⟩ := htbl_mem kv hkv_mem
      have hs_eq : (∑ i ∈ Finset.Iio jf, PerfectHashing.width D keys i) +
          (carterWegmanHash U (D.secondary jf).range (D.secondary jf).seed x).val =
          slotOf D keys kv.1 := by
        rw [hkv_fst]; rfl
      rw [hs_eq, htbl_kv]
      simp [hkv_fst]
    · have hfind : entries.find? (fun p => decide (p.1 = x)) = none := by
        rw [List.find?_eq_none]
        intro p hp hpx
        have hpf : p.1 = x := by simpa using hpx
        exact hmem (hpf ▸ List.mem_map_of_mem hp)
      rw [hfind, Option.map_none]
      by_cases hb0 : (PerfectHashing.bucket D keys jf).card = 0
      · simp [hb0]
      · simp only [hb0, ↓reduceIte]
        set s := (∑ i ∈ Finset.Iio jf, PerfectHashing.width D keys i) +
          (carterWegmanHash U (D.secondary jf).range (D.secondary jf).seed x).val
        cases hget : tbl[s]? with
        | none => rfl
        | some e =>
          cases e with
          | none => rfl
          | some p =>
            have hs_lt : s < totalW := by
              obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp hget
              omega
            by_cases hex : ∃ kv ∈ entries, slotOf D keys kv.1 = s
            · obtain ⟨kv, hkv_mem, hkv_s⟩ := hex
              obtain ⟨_, htbl_kv⟩ := htbl_mem kv hkv_mem
              rw [hkv_s] at htbl_kv
              rw [htbl_kv] at hget
              have hp_eq : p = kv := Option.some.inj (Option.some.inj hget.symm)
              subst hp_eq
              have hne : p.1 ≠ x := fun h => hmem (h ▸ List.mem_map_of_mem hkv_mem)
              simp [hne]
            · push Not at hex
              have h0 := htbl_other s hs_lt hex
              rw [h0, Array.getElem?_eq_getElem (by rw [Array.size_replicate]; exact hs_lt),
                Array.getElem_replicate] at hget
              cases Option.some.inj hget
  · unfold FKSDict.wordSpace
    dsimp only
    omega
  · simp only [Nat.sub_zero] at hhdr_cost
    omega

/-- **Las Vegas FKS Construction Specification**: running `PerfectHashing.build` on
`carterWegmanFamily U` for duplicate-free `entries` of size `k` makes at most `2 * (k + 1)`
expected seed draws and `4 * k` expected hash evaluations, fails with probability at most
`(k + 1) * 2⁻¹ ^ fuel`, and every returned description materializes in `≤ 18 * k + 14`
deterministic steps to a valid `O(k)`-space, `O(1)`-worst-case-lookup `FKSDict`. -/
theorem buildFKSDict_lasVegas_spec {U : ℕ} {β : Type} (fuel : ℕ)
    (entries : List (Fin U × β)) (hnd : (entries.map Prod.fst).Nodup) :
    let F := carterWegmanFamily U
    let keys := entries.map Prod.fst
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.drawCost
      (PerfectHashing.build F fuel keys) ≤ 2 * ((entries.length - 1 + 2 : ℕ) : ℝ≥0∞) ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.evalCost
      (PerfectHashing.build F fuel keys) ≤ 4 * (entries.length : ℝ≥0∞) ∧
    OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel keys) none ≤
      ((entries.length - 1 + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
    ∀ D, some D ∈ (OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel keys)).support →
      (materializeFKSDict D entries).val.Valid entries ∧
      (materializeFKSDict D entries).cost ≤ 18 * entries.length + 14 := by
  have hF : ∀ r, IsTwoUniversal ((carterWegmanFamily U).seed r) ((carterWegmanFamily U).hash r) :=
    carterWegmanFamily_isTwoUniversal U
  have hlen : (entries.map Prod.fst).length = entries.length := List.length_map _
  refine ⟨?_, ?_, ?_, fun D hD => ?_⟩
  · simpa [hlen] using PerfectHashing.expectedCost_build_draw_le hF fuel hnd
  · simpa [hlen] using PerfectHashing.expectedCost_build_eval_le hF fuel hnd
  · simpa [hlen] using PerfectHashing.evalWith_build_none_le hF fuel hnd
  · exact materializeFKSDict_spec hnd (PerfectHashing.valid_of_mem_support_build hnd hD)

/-- Probabilistic-method existence corollary: for every duplicate-free association list `entries`
of `Fin U × β`, there exists a valid `O(k)`-space, `O(1)`-lookup `FKSDict` materialized from the
support of `PerfectHashing.build`. -/
theorem exists_valid_fksDict {U : ℕ} {β : Type}
    (entries : List (Fin U × β)) (hnd : (entries.map Prod.fst).Nodup) :
    ∃ d : FKSDict U β, d.Valid entries := by
  set fuel := entries.length + 3
  obtain ⟨_, _, hfail, hmat⟩ := buildFKSDict_lasVegas_spec fuel entries hnd
  set pmf := OracleComp.evalWith (PerfectHashing.answer (carterWegmanFamily U))
    (PerfectHashing.build (carterWegmanFamily U) fuel (entries.map Prod.fst))
  have hlt1 : pmf none < 1 := by
    refine lt_of_le_of_lt hfail ?_
    have hnat : entries.length - 1 + 2 < 2 ^ fuel := by
      have hpow := Nat.lt_two_pow_self (n := entries.length + 2)
      have hfuel : 2 ^ fuel = 2 * 2 ^ (entries.length + 2) := by
        simp [fuel, Nat.pow_succ, Nat.mul_comm]
      omega
    have hpow_ne : ((2 : ℝ≥0∞) ^ fuel) ≠ 0 := by positivity
    have hpow_top : ((2 : ℝ≥0∞) ^ fuel) ≠ ⊤ := by
      exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv,
      ENNReal.div_lt_iff (Or.inl hpow_ne) (Or.inl hpow_top), one_mul]
    exact_mod_cast hnat
  have hex : ∃ D, some D ∈ pmf.support := by
    by_contra hall
    push Not at hall
    have hsum : ∑' o, pmf o = pmf none := by
      rw [tsum_eq_single none]
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some D =>
        by_contra hne
        exact hall D (Function.mem_support.mpr hne)
    rw [pmf.tsum_coe] at hsum
    rw [← hsum] at hlt1
    exact lt_irrefl 1 hlt1
  obtain ⟨D, hD⟩ := hex
  exact ⟨(materializeFKSDict D entries).val, (hmat D hD).1⟩


end Papers.arxiv_2508_05124
