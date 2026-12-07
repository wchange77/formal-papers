module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.Defs
public import Papers.arxiv_1910_09072.BuchiMuller
import Papers.arxiv_1910_09072.InfOutput
import Papers.arxiv_1910_09072.TokenFlow
import Papers.arxiv_1910_09072.NSSTToMSOT

/-!
# MSO Uniformization of Functional Streaming ω-String Transducers

This module proves that every **functional** `ω-NBT`- or `ω-NMT`-definable relation over finite
alphabets is definable by a deterministic MSO ω-string transducer (`ω-DMSOT`), without invoking
Safra determinization. Using `OmegaNBT.enforceInfOutput` (from `InfOutput.lean`), every accepting
run produces an infinite output ω-string; lexicographically minimal milestone run selection then
defines a unique canonical accepting run in MSO, and pulling back `evalUpdatesDMSOT` via
`OmegaMSOFormula.substLetter` yields the desired `ω-DMSOT`.

## Main results

* `isRegularFunction_of_isFunctionalNBTDefinable` and
  `isRegularFunction_of_isFunctionalNMTDefinable`: every functional `ω-NSST`-definable relation
  is a regular function (`ω-DMSOT`-definable).
-/

public section

open Filter Set Cslib

namespace Papers.arxiv_1910_09072

universe u

/-! ### Canonical Milestone Run Selection in MSO -/

section CanonicalRun

variable {A S U : Type u}

/-- Finite-step reachability in a nondeterministic transition system over `w`. -/
private def RunReach (trans : S → A → Set (U × S)) (w : ωSequence A)
    (t₁ : ℕ) (s₁ : S) (t₂ : ℕ) (s₂ : S) : Prop :=
  t₁ ≤ t₂ ∧ ∃ ss : ℕ → S, ss t₁ = s₁ ∧ ss t₂ = s₂ ∧
    ∀ r, t₁ ≤ r → r < t₂ → ∃ u : U, (u, ss (r + 1)) ∈ trans (ss r) (w r)

/-- Existence of an accepting infinite suffix run starting at `(t, s)`. -/
private def RunGood (trans : S → A → Set (U × S)) (accept : Set S) (w : ωSequence A)
    (t : ℕ) (s : S) : Prop :=
  ∃ ss : ℕ → S, ss t = s ∧
    (∀ r, t ≤ r → ∃ u : U, (u, ss (r + 1)) ∈ trans (ss r) (w r)) ∧
    (∀ N : ℕ, ∃ r > N, t ≤ r ∧ ss r ∈ accept)

/-- Canonical milestone-guided accepting run `(M, ss, us)` with respect to linear orders
`eS : S ≃ Fin nS` and `eU : U ≃ Fin nU`. -/
private def IsCanonRun [Fintype S] [Fintype U]
    (init accept : Set S) (trans : S → A → Set (U × S)) (w : ωSequence A)
    (M : Set ℕ) (ss : ℕ → S) (us : ℕ → U) : Prop :=
  let eS := Fintype.equivFin S
  let eU := Fintype.equivFin U
  (0 ∈ M) ∧
  (ss 0 ∈ init ∧ RunGood trans accept w 0 (ss 0) ∧
    ∀ s' ∈ init, eS s' < eS (ss 0) → ¬ RunGood trans accept w 0 s') ∧
  (∀ N : ℕ, ∃ t > N, t ∈ M) ∧
  (∀ t₁ t₂ : ℕ, t₁ < t₂ → t₁ ∈ M → t₂ ∈ M → (∀ r, t₁ < r → r < t₂ → r ∉ M) →
    (ss t₂ ∈ accept ∧ RunReach trans w t₁ (ss t₁) t₂ (ss t₂) ∧ RunGood trans accept w t₂ (ss t₂)) ∧
    (∀ t', t₁ < t' → t' < t₂ →
      ¬ ∃ s' ∈ accept, RunReach trans w t₁ (ss t₁) t' s' ∧ RunGood trans accept w t' s') ∧
    (∀ s' ∈ accept, eS s' < eS (ss t₂) →
      ¬ (RunReach trans w t₁ (ss t₁) t₂ s' ∧ RunGood trans accept w t₂ s')) ∧
    (∀ r, t₁ ≤ r → r < t₂ →
      ((us r, ss (r + 1)) ∈ trans (ss r) (w r) ∧
        RunReach trans w (r + 1) (ss (r + 1)) t₂ (ss t₂)) ∧
      (∀ u' s', (u', s') ∈ trans (ss r) (w r) →
        RunReach trans w (r + 1) s' t₂ (ss t₂) →
        eU (us r) < eU u' ∨ (u' = us r ∧ eS (ss (r + 1)) ≤ eS s'))))

private theorem isCanonRun_exists [Fintype S] [Fintype U]
    (init accept : Set S) (trans : S → A → Set (U × S)) (w : ωSequence A)
    (hgood : ∃ s₀ ∈ init, RunGood trans accept w 0 s₀) :
    ∃ (M : Set ℕ) (ss : ℕ → S) (us : ℕ → U), IsCanonRun init accept trans w M ss us := by
  classical
  let eS := Fintype.equivFin S
  let eU := Fintype.equivFin U
  have hminS : ∀ (P : S → Prop), (∃ s, P s) → ∃ s, P s ∧ ∀ s', eS s' < eS s → ¬ P s' := by
    intro P ⟨s, hs⟩
    have hex : ∃ n : ℕ, ∃ s : S, (eS s).val = n ∧ P s := ⟨(eS s).val, s, rfl, hs⟩
    obtain ⟨s₀, hs₀_val, hs₀_P⟩ := Nat.find_spec hex
    refine ⟨s₀, hs₀_P, fun s' hlt hP' => Nat.find_min hex ?_ ⟨s', rfl, hP'⟩⟩
    rw [← hs₀_val]; exact hlt
  have hnextMile : ∀ (t : ℕ) (s : S), RunGood trans accept w t s →
      ∃ t' > t, ∃ s' ∈ accept,
        (RunReach trans w t s t' s' ∧ RunGood trans accept w t' s') ∧
        (∀ t'', t < t'' → t'' < t' →
          ¬ ∃ s'' ∈ accept, RunReach trans w t s t'' s'' ∧ RunGood trans accept w t'' s'') ∧
        (∀ s'' ∈ accept, eS s'' < eS s' →
          ¬ (RunReach trans w t s t' s'' ∧ RunGood trans accept w t' s'')) := by
    intro t s ⟨ss, hst, htr, hinf⟩
    have hex_t : ∃ t', t < t' ∧
        ∃ s' ∈ accept, RunReach trans w t s t' s' ∧ RunGood trans accept w t' s' := by
      obtain ⟨r, hr, _, hra⟩ := hinf t
      refine ⟨r, hr, ss r, hra, ⟨by omega, ss, hst, rfl, fun k hk1 _ => htr k hk1⟩,
        ss, rfl, fun k hk => htr k (by omega), fun N => ?_⟩
      obtain ⟨r', hr', _, hra'⟩ := hinf (max N r)
      exact ⟨r', by omega, by omega, hra'⟩
    let t' := Nat.find hex_t
    have ht'_spec := Nat.find_spec hex_t
    obtain ⟨s', ⟨hs'a, hs'r, hs'g⟩, hs'min⟩ :=
      hminS (fun s' => s' ∈ accept ∧ RunReach trans w t s t' s' ∧ RunGood trans accept w t' s')
        ht'_spec.2
    refine ⟨t', ht'_spec.1, s', hs'a, ⟨hs'r, hs'g⟩, fun t'' h1 h2 hex => ?_,
      fun s'' hs''a hlt ⟨hr'', hg''⟩ => hs'min s'' hlt ⟨hs''a, hr'', hg''⟩⟩
    exact Nat.find_min hex_t h2 ⟨h1, hex⟩
  obtain ⟨s₀, ⟨hs₀i, hs₀g⟩, hs₀min⟩ := hminS (fun s => s ∈ init ∧ RunGood trans accept w 0 s) hgood
  let mileStep : (p : { p : ℕ × S // RunGood trans accept w p.1 p.2 }) →
      { q : ℕ × S // RunGood trans accept w q.1 q.2 } := fun ⟨⟨t, s⟩, hg⟩ =>
    let h := Classical.choose_spec (hnextMile t s hg)
    let t' := Classical.choose (hnextMile t s hg)
    let s' := Classical.choose h.2
    let hs' := Classical.choose_spec h.2
    ⟨(t', s'), hs'.2.1.2⟩
  let miles : ℕ → { p : ℕ × S // RunGood trans accept w p.1 p.2 } :=
    Nat.rec ⟨(0, s₀), hs₀g⟩ (fun _ cur => mileStep cur)
  let tm : ℕ → ℕ := fun k => (miles k).1.1
  let sm : ℕ → S := fun k => (miles k).1.2
  have htm0 : tm 0 = 0 := rfl
  have hsm0 : sm 0 = s₀ := rfl
  have hmile_prop : ∀ k : ℕ,
      tm k < tm (k + 1) ∧ sm (k + 1) ∈ accept ∧
      RunReach trans w (tm k) (sm k) (tm (k + 1)) (sm (k + 1)) ∧
      RunGood trans accept w (tm (k + 1)) (sm (k + 1)) ∧
      (∀ t'', tm k < t'' → t'' < tm (k + 1) →
        ¬ ∃ s'' ∈ accept, RunReach trans w (tm k) (sm k) t'' s'' ∧ RunGood trans accept w t'' s'') ∧
      (∀ s'' ∈ accept, eS s'' < eS (sm (k + 1)) →
        ¬ (RunReach trans w (tm k) (sm k) (tm (k + 1)) s'' ∧
          RunGood trans accept w (tm (k + 1)) s'')) := by
    intro k
    have h := Classical.choose_spec (hnextMile (tm k) (sm k) (miles k).2)
    have hs' := Classical.choose_spec h.2
    exact ⟨h.1, hs'.1, hs'.2.1.1, hs'.2.1.2, hs'.2.2.1, hs'.2.2.2⟩
  have htm_strict : StrictMono tm := strictMono_nat_of_lt_succ fun k => (hmile_prop k).1
  have htm_ge : ∀ k : ℕ, k ≤ tm k := fun k => by
    induction k with
    | zero => simp [htm0]
    | succ k ih => have := (hmile_prop k).1; omega
  have hminStep : ∀ (r t₂ : ℕ) (s s₂ : S), r < t₂ → RunReach trans w r s t₂ s₂ →
      ∃ u : U, ∃ s' : S,
        (u, s') ∈ trans s (w r) ∧ RunReach trans w (r + 1) s' t₂ s₂ ∧
        ∀ u' s'', (u', s'') ∈ trans s (w r) → RunReach trans w (r + 1) s'' t₂ s₂ →
          eU u < eU u' ∨ (u' = u ∧ eS s' ≤ eS s'') := by
    intro r t₂ s s₂ hlt ⟨_, ss, hss1, hss2, htr⟩
    have hexU : ∃ u : U, ∃ s' : S, (u, s') ∈ trans s (w r) ∧ RunReach trans w (r + 1) s' t₂ s₂ := by
      obtain ⟨u, hu⟩ := htr r le_rfl hlt
      rw [hss1] at hu
      exact ⟨u, ss (r + 1), hu, by omega, ss, rfl, hss2, fun k hk1 hk2 => htr k (by omega) hk2⟩
    have hminU : ∃ u : U, (∃ s', (u, s') ∈ trans s (w r) ∧ RunReach trans w (r + 1) s' t₂ s₂) ∧
        ∀ u', eU u' < eU u →
          ¬ ∃ s', (u', s') ∈ trans s (w r) ∧ RunReach trans w (r + 1) s' t₂ s₂ := by
      rcases hexU with ⟨u, hu⟩
      have hex : ∃ n : ℕ, ∃ u : U, (eU u).val = n ∧
          ∃ s', (u, s') ∈ trans s (w r) ∧ RunReach trans w (r + 1) s' t₂ s₂ :=
        ⟨(eU u).val, u, rfl, hu⟩
      obtain ⟨u₀, hu₀v, hu₀P⟩ := Nat.find_spec hex
      refine ⟨u₀, hu₀P, fun u' hlt' hP' => Nat.find_min hex ?_ ⟨u', rfl, hP'⟩⟩
      rw [← hu₀v]; exact hlt'
    obtain ⟨u, huex, humin⟩ := hminU
    obtain ⟨s', ⟨hs'tr, hs'r⟩, hs'min⟩ :=
      hminS (fun s' => (u, s') ∈ trans s (w r) ∧ RunReach trans w (r + 1) s' t₂ s₂) huex
    refine ⟨u, s', hs'tr, hs'r, fun u' s'' htr' hr' => ?_⟩
    by_cases heq : u' = u
    · subst heq
      right
      refine ⟨rfl, ?_⟩
      by_contra hnot
      exact hs'min s'' (lt_of_not_ge hnot) ⟨htr', hr'⟩
    · left
      by_contra hnot
      have hlt' : eU u' < eU u :=
        lt_of_le_of_ne (le_of_not_gt hnot) (fun h => heq (eU.injective h))
      exact humin u' hlt' ⟨s'', htr', hr'⟩
  have hseg : ∀ k : ℕ, ∃ (segS : ℕ → S) (segU : ℕ → U),
      segS 0 = sm k ∧ segS (tm (k + 1) - tm k) = sm (k + 1) ∧
      ∀ d < tm (k + 1) - tm k,
        (segU d, segS (d + 1)) ∈ trans (segS d) (w (tm k + d)) ∧
        RunReach trans w (tm k + d + 1) (segS (d + 1)) (tm (k + 1)) (sm (k + 1)) ∧
        ∀ u' s'', (u', s'') ∈ trans (segS d) (w (tm k + d)) →
          RunReach trans w (tm k + d + 1) s'' (tm (k + 1)) (sm (k + 1)) →
          eU (segU d) < eU u' ∨ (u' = segU d ∧ eS (segS (d + 1)) ≤ eS s'') := by
    intro k
    let L := tm (k + 1) - tm k
    have hL : tm k + L = tm (k + 1) := by have := (hmile_prop k).1; omega
    let step : ∀ d : ℕ,
        (cur : { s : S // d ≤ L → RunReach trans w (tm k + d) s (tm (k + 1)) (sm (k + 1)) }) →
        { s : S // d + 1 ≤ L → RunReach trans w (tm k + (d + 1)) s (tm (k + 1)) (sm (k + 1)) } :=
      fun d cur =>
        if hd : d < L then
          let h := hminStep (tm k + d) (tm (k + 1)) cur.1 (sm (k + 1)) (by omega)
            (cur.2 (by omega))
          let s' := Classical.choose (Classical.choose_spec h)
          let hs' := Classical.choose_spec (Classical.choose_spec h)
          ⟨s', fun _ => by simpa [Nat.add_assoc] using hs'.2.1⟩
        else
          ⟨cur.1, fun hle => absurd hle (by omega)⟩
    let states : ∀ d : ℕ,
        { s : S // d ≤ L → RunReach trans w (tm k + d) s (tm (k + 1)) (sm (k + 1)) } :=
      fun d => Nat.rec ⟨sm k, fun _ => (hmile_prop k).2.2.1⟩ (fun d' cur => step d' cur) d
    let segS : ℕ → S := fun d => (states d).1
    let hsomeU : U :=
      Classical.choose (hminStep (tm k) (tm (k + 1)) (sm k) (sm (k + 1))
        (hmile_prop k).1 (hmile_prop k).2.2.1)
    let segU : ℕ → U := fun d =>
      if hd : d < L then
        Classical.choose (hminStep (tm k + d) (tm (k + 1)) (states d).1 (sm (k + 1)) (by omega)
          ((states d).2 (by omega)))
      else hsomeU
    refine ⟨segS, segU, rfl, ?_, ?_⟩
    · rcases (states L).2 le_rfl with ⟨_, ss, h1, h2, _⟩
      have h1' : ss (tm (k + 1)) = (states L).1 := (congrArg ss hL).symm.trans h1
      exact h1'.symm.trans h2
    · intro d hd
      have hdL : d < L := hd
      have hspec := Classical.choose_spec (Classical.choose_spec
        (hminStep (tm k + d) (tm (k + 1)) (states d).1 (sm (k + 1)) (by omega)
          ((states d).2 (by omega))))
      have hUeq : segU d = Classical.choose
          (hminStep (tm k + d) (tm (k + 1)) (states d).1 (sm (k + 1)) (by omega)
            ((states d).2 (by omega))) := by
        simp only [segU, hdL, ↓reduceDIte]
      have hSeq : segS (d + 1) = Classical.choose (Classical.choose_spec
          (hminStep (tm k + d) (tm (k + 1)) (states d).1 (sm (k + 1)) (by omega)
            ((states d).2 (by omega)))) := by
        change (step d (states d)).1 = _
        simp only [step, hdL, ↓reduceDIte]
      rw [hUeq, hSeq]
      exact hspec
  choose segS segU hseg0 hsegEnd hsegStep using hseg
  let M : Set ℕ := Set.range tm
  have hinterval : ∀ r : ℕ, ∃ k : ℕ, tm k ≤ r ∧ r < tm (k + 1) := by
    intro r
    have hex : ∃ k : ℕ, r < tm (k + 1) := ⟨r, lt_of_le_of_lt (htm_ge r) (hmile_prop r).1⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hk : Nat.find hex with
    | zero => simp [htm0]
    | succ k' =>
      have hnot : ¬ r < tm (k' + 1) := Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self k')
      omega
  let idxOf : ℕ → ℕ := fun r => Nat.find (hinterval r)
  have hidx_spec : ∀ r : ℕ, tm (idxOf r) ≤ r ∧ r < tm (idxOf r + 1) :=
    fun r => Nat.find_spec (hinterval r)
  have hidx_eq : ∀ {k r : ℕ}, tm k ≤ r → r < tm (k + 1) → idxOf r = k := by
    intro k r h1 h2
    have hlt := hidx_spec r
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : tm (idxOf r + 1) ≤ tm k := htm_strict.monotone (show idxOf r + 1 ≤ k by omega)
      omega
    · have : tm (k + 1) ≤ tm (idxOf r) := htm_strict.monotone (show k + 1 ≤ idxOf r by omega)
      omega
  let ss : ℕ → S := fun r => segS (idxOf r) (r - tm (idxOf r))
  let us : ℕ → U := fun r => segU (idxOf r) (r - tm (idxOf r))
  have hss_tm : ∀ k : ℕ, ss (tm k) = sm k := by
    intro k
    have hi : idxOf (tm k) = k := hidx_eq le_rfl (hmile_prop k).1
    simp [ss, hi, hseg0]
  refine ⟨M, ss, us, ⟨0, htm0⟩, ?_, ?_, ?_⟩
  · rw [← htm0, hss_tm 0, hsm0]
    exact ⟨hs₀i, hs₀g, fun s' hs'i hlt hg' => hs₀min s' hlt ⟨hs'i, hg'⟩⟩
  · intro N
    exact ⟨tm (N + 1), by have := htm_ge (N + 1); omega, ⟨N + 1, rfl⟩⟩
  · rintro t₁ t₂ hlt ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ hnone
    have hklt : k₁ < k₂ := htm_strict.lt_iff_lt.mp hlt
    have hk2 : k₂ = k₁ + 1 := by
      by_contra hne
      have : k₁ + 1 < k₂ := by omega
      exact hnone (tm (k₁ + 1)) (hmile_prop k₁).1 (htm_strict this) ⟨k₁ + 1, rfl⟩
    subst hk2
    rw [hss_tm k₁, hss_tm (k₁ + 1)]
    obtain ⟨_, hacc, hreach, hgd, hminT, hminS'⟩ := hmile_prop k₁
    refine ⟨⟨hacc, hreach, hgd⟩, hminT, hminS', fun r hr1 hr2 => ?_⟩
    have hi : idxOf r = k₁ := hidx_eq hr1 hr2
    have hd : r - tm k₁ < tm (k₁ + 1) - tm k₁ := by omega
    have hstep := hsegStep k₁ (r - tm k₁) hd
    rw [show tm k₁ + (r - tm k₁) = r by omega] at hstep
    have hss_r : ss r = segS k₁ (r - tm k₁) := by simp [ss, hi]
    have hus_r : us r = segU k₁ (r - tm k₁) := by simp [us, hi]
    have hss_r1 : ss (r + 1) = segS k₁ (r - tm k₁ + 1) := by
      by_cases hlast : r + 1 = tm (k₁ + 1)
      · rw [hlast, hss_tm (k₁ + 1), show r - tm k₁ + 1 = tm (k₁ + 1) - tm k₁ by omega, hsegEnd]
      · have hi1 : idxOf (r + 1) = k₁ := hidx_eq (by omega) (by omega)
        simp [ss, hi1, show r + 1 - tm k₁ = r - tm k₁ + 1 by omega]
    rw [hss_r, hus_r, hss_r1]
    exact ⟨⟨hstep.1, hstep.2.1⟩, hstep.2.2⟩

private theorem isCanonRun_unique [Fintype S] [Fintype U]
    {init accept : Set S} {trans : S → A → Set (U × S)} {w : ωSequence A}
    {M₁ M₂ : Set ℕ} {ss₁ ss₂ : ℕ → S} {us₁ us₂ : ℕ → U}
    (h1 : IsCanonRun init accept trans w M₁ ss₁ us₁)
    (h2 : IsCanonRun init accept trans w M₂ ss₂ us₂) :
    M₁ = M₂ ∧ ss₁ = ss₂ ∧ us₁ = us₂ := by
  classical
  let eS := Fintype.equivFin S
  let eU := Fintype.equivFin U
  rcases h1 with ⟨hM1_0, ⟨hs1_i, hs1_g, hs1_min⟩, hM1_inf, hM1_seg⟩
  rcases h2 with ⟨hM2_0, ⟨hs2_i, hs2_g, hs2_min⟩, hM2_inf, hM2_seg⟩
  have hss0 : ss₁ 0 = ss₂ 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (eS.injective h)) with h | h
    · exact hs2_min (ss₁ 0) hs1_i h hs1_g
    · exact hs1_min (ss₂ 0) hs2_i h hs2_g
  have hnext : ∀ (M : Set ℕ), (∀ N, ∃ t > N, t ∈ M) → ∀ t : ℕ,
      ∃ t' > t, t' ∈ M ∧ ∀ r, t < r → r < t' → r ∉ M := by
    intro M hinf t
    have hex : ∃ t', t < t' ∧ t' ∈ M := hinf t
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun r h1 h2 hmem => Nat.find_min hex h2 ⟨h1, hmem⟩⟩
  have hstepMile : ∀ t : ℕ, t ∈ M₁ → t ∈ M₂ → ss₁ t = ss₂ t →
      ∃ t₂ > t, t₂ ∈ M₁ ∧ t₂ ∈ M₂ ∧
        (∀ r, t < r → r < t₂ → r ∉ M₁ ∧ r ∉ M₂) ∧
        (∀ r, t ≤ r → r ≤ t₂ → ss₁ r = ss₂ r) ∧
        (∀ r, t ≤ r → r < t₂ → us₁ r = us₂ r) := by
    intro t ht1 ht2 hsst
    obtain ⟨t₂, ht2_gt, ht2_M1, ht2_none1⟩ := hnext M₁ hM1_inf t
    obtain ⟨t₂', ht2'_gt, ht2'_M2, ht2'_none2⟩ := hnext M₂ hM2_inf t
    obtain ⟨⟨ha1, hr1, hg1⟩, hminT1, hminS1, hstep1⟩ := hM1_seg t t₂ ht2_gt ht1 ht2_M1 ht2_none1
    obtain ⟨⟨ha2, hr2, hg2⟩, hminT2, hminS2, hstep2⟩ := hM2_seg t t₂' ht2'_gt ht2 ht2'_M2 ht2'_none2
    have ht2_eq : t₂ = t₂' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hminT2 t₂ ht2_gt h ⟨ss₁ t₂, ha1, hsst ▸ hr1, hg1⟩
      · exact hminT1 t₂' ht2'_gt h ⟨ss₂ t₂', ha2, hsst.symm ▸ hr2, hg2⟩
    subst ht2_eq
    have hs2_eq : ss₁ t₂ = ss₂ t₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (eS.injective h)) with h | h
      · exact hminS2 (ss₁ t₂) ha1 h ⟨hsst ▸ hr1, hg1⟩
      · exact hminS1 (ss₂ t₂) ha2 h ⟨hsst.symm ▸ hr2, hg2⟩
    have hseg_eq : ∀ d : ℕ, t + d < t₂ →
        ss₁ (t + d) = ss₂ (t + d) ∧ us₁ (t + d) = us₂ (t + d) := by
      intro d hd
      induction d with
      | zero =>
        refine ⟨by simpa using hsst, ?_⟩
        obtain ⟨⟨htr1, hrr1⟩, hmin1⟩ := hstep1 t le_rfl (by omega)
        obtain ⟨⟨htr2, hrr2⟩, hmin2⟩ := hstep2 t le_rfl (by omega)
        have hc1 := hmin1 (us₂ t) (ss₂ (t + 1)) (hsst ▸ htr2) (hs2_eq ▸ hrr2)
        have hc2 := hmin2 (us₁ t) (ss₁ (t + 1)) (hsst.symm ▸ htr1) (hs2_eq.symm ▸ hrr1)
        rcases hc1 with hlt1 | ⟨hu, _⟩
        · rcases hc2 with hlt2 | ⟨hu, _⟩
          · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
          · rw [hu] at hlt1; exact absurd hlt1 (lt_irrefl _)
        · simpa using hu.symm
      | succ d ih =>
        obtain ⟨hss_d, hus_d⟩ := ih (by omega)
        obtain ⟨⟨htr1_d, hrr1_d⟩, hmin1_d⟩ := hstep1 (t + d) (by omega) (by omega)
        obtain ⟨⟨htr2_d, hrr2_d⟩, hmin2_d⟩ := hstep2 (t + d) (by omega) (by omega)
        have hss_succ : ss₁ (t + d + 1) = ss₂ (t + d + 1) := by
          have hc1 := hmin1_d (us₂ (t + d)) (ss₂ (t + d + 1)) (hss_d ▸ htr2_d) (hs2_eq ▸ hrr2_d)
          have hc2 := hmin2_d (us₁ (t + d)) (ss₁ (t + d + 1)) (hss_d.symm ▸ htr1_d)
            (hs2_eq.symm ▸ hrr1_d)
          rcases hc1 with hlt1 | ⟨_, hle1⟩
          · rw [hus_d] at hlt1; exact absurd hlt1 (lt_irrefl _)
          · rcases hc2 with hlt2 | ⟨_, hle2⟩
            · rw [hus_d] at hlt2; exact absurd hlt2 (lt_irrefl _)
            · exact eS.injective (le_antisymm hle1 hle2)
        refine ⟨hss_succ, ?_⟩
        obtain ⟨⟨htr1, hrr1⟩, hmin1⟩ := hstep1 (t + (d + 1)) (by omega) hd
        obtain ⟨⟨htr2, hrr2⟩, hmin2⟩ := hstep2 (t + (d + 1)) (by omega) hd
        have hc1 := hmin1 (us₂ (t + (d + 1))) (ss₂ (t + (d + 1) + 1))
          (hss_succ ▸ htr2) (hs2_eq ▸ hrr2)
        have hc2 := hmin2 (us₁ (t + (d + 1))) (ss₁ (t + (d + 1) + 1))
          (hss_succ.symm ▸ htr1) (hs2_eq.symm ▸ hrr1)
        rcases hc1 with hlt1 | ⟨hu, _⟩
        · rcases hc2 with hlt2 | ⟨hu, _⟩
          · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
          · rw [hu] at hlt1; exact absurd hlt1 (lt_irrefl _)
        · exact hu.symm
    refine ⟨t₂, ht2_gt, ht2_M1, ht2'_M2, fun r h1 h2 => ⟨ht2_none1 r h1 h2, ht2'_none2 r h1 h2⟩,
      fun r hr1 hr2 => ?_, fun r hr1 hr2 => ?_⟩
    · by_cases hrt : r = t₂
      · rw [hrt]; exact hs2_eq
      · have := (hseg_eq (r - t) (by omega)).1
        rwa [show t + (r - t) = r by omega] at this
    · have := (hseg_eq (r - t) (by omega)).2
      rwa [show t + (r - t) = r by omega] at this
  have hcover : ∀ n : ℕ, ∃ T ≥ n, T ∈ M₁ ∧ T ∈ M₂ ∧
      (∀ r ≤ T, (r ∈ M₁ ↔ r ∈ M₂) ∧ ss₁ r = ss₂ r) ∧
      (∀ r < T, us₁ r = us₂ r) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, le_rfl, hM1_0, hM2_0, fun r hr => ?_, fun r hr => by omega⟩
      have hr0 : r = 0 := by omega
      subst hr0
      exact ⟨⟨fun _ => hM2_0, fun _ => hM1_0⟩, hss0⟩
    | succ n ih =>
      obtain ⟨T, hTn, hTM1, hTM2, hleT, hltT⟩ := ih
      by_cases hgt : n + 1 ≤ T
      · exact ⟨T, hgt, hTM1, hTM2, hleT, hltT⟩
      · obtain ⟨T₂, hT2_gt, hT2_M1, hT2_M2, hnone, hss_seg, hus_seg⟩ :=
          hstepMile T hTM1 hTM2 (hleT T le_rfl).2
        refine ⟨T₂, by omega, hT2_M1, hT2_M2, fun r hr => ?_, fun r hr => ?_⟩
        · by_cases hrT : r ≤ T
          · exact hleT r hrT
          · by_cases hrT2 : r = T₂
            · rw [hrT2]
              exact ⟨⟨fun _ => hT2_M2, fun _ => hT2_M1⟩, hss_seg T₂ (by omega) le_rfl⟩
            · exact ⟨⟨fun h => absurd h (hnone r (by omega) (by omega)).1,
                fun h => absurd h (hnone r (by omega) (by omega)).2⟩,
                hss_seg r (by omega) hr⟩
        · by_cases hrT : r < T
          · exact hltT r hrT
          · exact hus_seg r (by omega) hr
  refine ⟨?_, ?_, ?_⟩
  · ext r; obtain ⟨T, hT, _, _, hle, _⟩ := hcover r; exact (hle r hT).1
  · funext r; obtain ⟨T, hT, _, _, hle, _⟩ := hcover r; exact (hle r hT).2
  · funext r; obtain ⟨T, hT, _, _, _, hlt⟩ := hcover (r + 1); exact hlt r (by omega)

private theorem isCanonRun_accepts [Fintype S] [Fintype U]
    {init accept : Set S} {trans : S → A → Set (U × S)} {w : ωSequence A}
    {M : Set ℕ} {ss : ℕ → S} {us : ℕ → U}
    (h : IsCanonRun init accept trans w M ss us) :
    ss 0 ∈ init ∧ (∀ t : ℕ, (us t, ss (t + 1)) ∈ trans (ss t) (w t)) ∧
      (∀ N : ℕ, ∃ t > N, ss t ∈ accept) := by
  classical
  rcases h with ⟨hM0, ⟨hs0i, _, _⟩, hMinf, hMseg⟩
  have hnext : ∀ t : ℕ, ∃ t' > t, t' ∈ M ∧ ∀ r, t < r → r < t' → r ∉ M := fun t =>
    let hex : ∃ t', t < t' ∧ t' ∈ M := hMinf t
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun r h1 h2 hmem => Nat.find_min hex h2 ⟨h1, hmem⟩⟩
  have hstep : ∀ t : ℕ, (us t, ss (t + 1)) ∈ trans (ss t) (w t) := by
    intro t
    have hex_le : ∃ m ≤ t, m ∈ M ∧ ∀ r, m < r → r ≤ t → r ∉ M := by
      have hex' : ∃ d, t - d ∈ M := ⟨t, by simpa using hM0⟩
      let d := Nat.find hex'
      have hd_le : d ≤ t := Nat.find_min' hex' (by simpa using hM0)
      refine ⟨t - d, by omega, Nat.find_spec hex', fun r h1 h2 hmem => ?_⟩
      exact Nat.find_min hex' (by omega : t - r < d) (by rwa [show t - (t - r) = r by omega])
    rcases hex_le with ⟨t₁, ht1_le, ht1_M, hno_le⟩
    obtain ⟨t₂, ht2_gt, ht2_M, hno_lt⟩ := hnext t₁
    have ht_lt : t < t₂ := by
      by_contra hge
      exact hno_le t₂ ht2_gt (by omega) ht2_M
    exact ((hMseg t₁ t₂ ht2_gt ht1_M ht2_M hno_lt).2.2.2 t ht1_le ht_lt).1.1
  refine ⟨hs0i, hstep, fun N => ?_⟩
  obtain ⟨t₁, ht1_gt, ht1_M⟩ := hMinf N
  obtain ⟨t₂, ht2_gt, ht2_M, hno⟩ := hnext t₁
  exact ⟨t₂, by omega, (hMseg t₁ t₂ ht2_gt ht1_M ht2_M hno).1.1⟩

/-! ### MSO Formulas for `RunReach`, `RunGood`, and `IsCanonRun` -/

private theorem append_elim0_cast {n : ℕ} (W : Fin n → Set ℕ) :
    Fin.append (Fin.elim0 : Fin 0 → Set ℕ) W ∘ Fin.cast (Nat.zero_add n).symm = W := by
  ext j
  have hj : Fin.cast (Nat.zero_add n).symm j = Fin.natAdd 0 j := Fin.ext (by simp)
  simp only [Function.comp_apply, hj, Fin.append_right]

private noncomputable def runReachFormula [Fintype A] [Fintype S] [DecidableEq S]
    (trans : S → A → Set (U × S)) (s₁ s₂ : S) : OmegaMSOFormula A 2 0 :=
  let nS := Fintype.card S
  let eS : S ≃ Fin nS := Fintype.equivFin S
  let t₁ : Fin 2 := 0
  let t₂ : Fin 2 := 1
  let partAt : OmegaMSOFormula A 3 nS :=
    .imp (.and (leFormula t₁.castSucc 2) (leFormula 2 t₂.castSucc))
      (.disjList ((Finset.univ : Finset S).toList.map fun q =>
        .and (.mem 2 (eS q))
          (.conjList ((Finset.univ.erase q).toList.map fun q' =>
            OmegaMSOFormula.not (.mem 2 (eS q'))))))
  let stepAt : OmegaMSOFormula A 4 nS :=
    .imp (.and (.and (leFormula (Fin.castAdd 2 t₁) 2) (.lt 2 (Fin.castAdd 2 t₂))) (.prec 2 3))
      (.disjList ((Finset.univ : Finset (S × S)).toList.map fun ⟨q₁, q₂⟩ =>
        .and (.and (.mem 2 (eS q₁)) (.mem 3 (eS q₂)))
          (let _ := Classical.propDecidable
           finPredFormula (fun a : A => ∃ u : U, (u, q₂) ∈ trans q₁ a) 2)))
  let body : OmegaMSOFormula A 2 nS :=
    .and (leFormula t₁ t₂)
      (.and (.and (.mem t₁ (eS s₁)) (.mem t₂ (eS s₂)))
        (.and (.all partAt) (.all (.all stepAt))))
  exSetN nS (body.reindex id (Fin.cast (Nat.zero_add nS).symm))

private theorem realize_runReachFormula [Fintype A] [Fintype S] [DecidableEq S]
    (trans : S → A → Set (U × S)) (s₁ s₂ : S) (w : ωSequence A) (t₁ t₂ : ℕ) :
    (runReachFormula trans s₁ s₂).Realize w ![t₁, t₂] Fin.elim0 ↔
      RunReach trans w t₁ s₁ t₂ s₂ := by
  classical
  let nS := Fintype.card S
  let eS : S ≃ Fin nS := Fintype.equivFin S
  simp only [runReachFormula, realize_exSetN, OmegaMSOFormula.realize_reindex]
  have hsn3 : ∀ (r : ℕ),
      Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r (Fin.castSucc (0 : Fin 2)) = t₁ ∧
      Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r (Fin.castSucc (1 : Fin 2)) = t₂ ∧
      Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r (2 : Fin 3) = r := fun r =>
    ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  have hsn4 : ∀ (r r' : ℕ),
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r) r'
        (Fin.castAdd 2 (0 : Fin 2)) = t₁ ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r) r'
        (Fin.castAdd 2 (1 : Fin 2)) = t₂ ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r) r' (2 : Fin 4) =
        r ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t₁, t₂] ∘ id) r) r' (3 : Fin 4) =
        r' := fun r r' =>
    ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  constructor
  · rintro ⟨W, hbody⟩
    rw [append_elim0_cast W] at hbody
    simp only [OmegaMSOFormula.realize_and, realize_leFormula, OmegaMSOFormula.realize_mem,
      OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_disjList,
      OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_prec, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at hbody
    rcases hbody with ⟨hle, ⟨hx, hy⟩, hpart, hstep⟩
    have hle' : t₁ ≤ t₂ := hle
    have hx' : t₁ ∈ W (eS s₁) := hx
    have hy' : t₂ ∈ W (eS s₂) := hy
    have hex_q : ∀ r, t₁ ≤ r → r ≤ t₂ →
        ∃ q : S, r ∈ W (eS q) ∧ ∀ q' : S, q' ≠ q → r ∉ W (eS q') := by
      intro r hr1 hr2
      obtain ⟨h0, h1, h2⟩ := hsn3 r
      rcases hpart r ⟨by rw [h0, h2]; exact hr1, by rw [h2, h1]; exact hr2⟩ with
        ⟨_, ⟨q, rfl⟩, hreal⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map, Finset.mem_toList, Finset.mem_erase,
        h2] at hreal
      exact ⟨q, hreal.1, fun q' hne => hreal.2 _ ⟨q', ⟨hne, Finset.mem_univ q'⟩, rfl⟩⟩
    have hpath_ex : ∀ r : ℕ, ∃ q : S,
        t₁ ≤ r → r ≤ t₂ → r ∈ W (eS q) ∧ ∀ q' : S, q' ≠ q → r ∉ W (eS q') := by
      intro r
      by_cases hr : t₁ ≤ r ∧ r ≤ t₂
      · obtain ⟨q, h1, h2⟩ := hex_q r hr.1 hr.2
        exact ⟨q, fun _ _ => ⟨h1, h2⟩⟩
      · exact ⟨s₁, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
    choose path hpath using hpath_ex
    have huniq : ∀ r q, t₁ ≤ r → r ≤ t₂ → r ∈ W (eS q) → path r = q := by
      intro r q hr1 hr2 hm
      by_contra hne
      exact (hpath r hr1 hr2).2 q (Ne.symm hne) hm
    refine ⟨hle', path, huniq t₁ s₁ le_rfl hle' hx', huniq t₂ s₂ hle' le_rfl hy', ?_⟩
    intro r hr1 hr2
    obtain ⟨h0, h1, h2, h3⟩ := hsn4 r (r + 1)
    rcases hstep r (r + 1) ⟨⟨by rw [h0, h2]; exact hr1, by rw [h2, h1]; exact hr2⟩,
      by rw [h2, h3]⟩ with ⟨_, ⟨⟨q₁, q₂⟩, rfl⟩, hreal⟩
    simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem, realize_finPredFormula,
      h2, h3] at hreal
    have hq1 : path r = q₁ := huniq r q₁ hr1 (by omega) hreal.1.1
    have hq2 : path (r + 1) = q₂ := huniq (r + 1) q₂ (by omega) (by omega) hreal.1.2
    simpa [hq1, hq2] using hreal.2
  · rintro ⟨hle, path, hp1, hp2, htr⟩
    let W : Fin nS → Set ℕ := fun j => { r | t₁ ≤ r ∧ r ≤ t₂ ∧ path r = eS.symm j }
    refine ⟨W, ?_⟩
    rw [append_elim0_cast W]
    simp only [OmegaMSOFormula.realize_and, realize_leFormula, OmegaMSOFormula.realize_mem,
      OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp, OmegaMSOFormula.realize_disjList,
      OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_prec, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and]
    refine ⟨hle, ⟨?_, ?_⟩, ?_, ?_⟩
    · change t₁ ≤ t₁ ∧ t₁ ≤ t₂ ∧ path t₁ = eS.symm (eS s₁); simp [hle, hp1]
    · change t₁ ≤ t₂ ∧ t₂ ≤ t₂ ∧ path t₂ = eS.symm (eS s₂); simp [hle, hp2]
    · rintro r ⟨hr1, hr2⟩
      obtain ⟨h0, h1, h2⟩ := hsn3 r
      rw [h0, h2] at hr1; rw [h2, h1] at hr2
      refine ⟨_, ⟨path r, rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map, Finset.mem_toList, Finset.mem_erase, h2]
      refine ⟨?_, ?_⟩
      · change t₁ ≤ r ∧ r ≤ t₂ ∧ path r = eS.symm (eS (path r)); simp [hr1, hr2]
      · rintro _ ⟨q', ⟨hne, _⟩, rfl⟩ hm
        change t₁ ≤ r ∧ r ≤ t₂ ∧ path r = eS.symm (eS q') at hm
        rw [Equiv.symm_apply_apply] at hm
        exact hne hm.2.2.symm
    · rintro r r' ⟨⟨hr1, hr2⟩, hprec⟩
      obtain ⟨h0, h1, h2, h3⟩ := hsn4 r r'
      rw [h0, h2] at hr1; rw [h2, h1] at hr2; rw [h2, h3] at hprec
      have hr' : r' = r + 1 := hprec
      subst hr'
      refine ⟨_, ⟨(path r, path (r + 1)), rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem, realize_finPredFormula,
        h2, h3]
      refine ⟨⟨?_, ?_⟩, htr r hr1 hr2⟩
      · change t₁ ≤ r ∧ r ≤ t₂ ∧ path r = eS.symm (eS (path r)); simp [hr1, show r ≤ t₂ by omega]
      · change t₁ ≤ r + 1 ∧ r + 1 ≤ t₂ ∧ path (r + 1) = eS.symm (eS (path (r + 1)))
        simp [show t₁ ≤ r + 1 by omega, show r + 1 ≤ t₂ by omega]

private noncomputable def runGoodFormula [Fintype A] [Fintype S] [DecidableEq S]
    (trans : S → A → Set (U × S)) (accept : Set S) (s : S) : OmegaMSOFormula A 1 0 :=
  let nS := Fintype.card S
  let eS : S ≃ Fin nS := Fintype.equivFin S
  let t : Fin 1 := 0
  let partAt : OmegaMSOFormula A 2 nS :=
    .imp (leFormula t.castSucc 1)
      (.disjList ((Finset.univ : Finset S).toList.map fun q =>
        .and (.mem 1 (eS q))
          (.conjList ((Finset.univ.erase q).toList.map fun q' =>
            OmegaMSOFormula.not (.mem 1 (eS q'))))))
  let stepAt : OmegaMSOFormula A 3 nS :=
    .imp (.and (leFormula (Fin.castAdd 2 t) 1) (.prec 1 2))
      (.disjList ((Finset.univ : Finset (S × S)).toList.map fun ⟨q₁, q₂⟩ =>
        .and (.and (.mem 1 (eS q₁)) (.mem 2 (eS q₂)))
          (let _ := Classical.propDecidable
           finPredFormula (fun a : A => ∃ u : U, (u, q₂) ∈ trans q₁ a) 1)))
  let infAcc : OmegaMSOFormula A 1 nS :=
    .all (.ex (.and (.and (.lt 1 2) (leFormula (Fin.castAdd 2 t) 2))
      (.disjList ((@Finset.filter S (fun q : S => q ∈ accept) (Classical.decPred _)
          Finset.univ).toList.map fun q =>
        .mem 2 (eS q)))))
  let body : OmegaMSOFormula A 1 nS :=
    .and (.mem t (eS s)) (.and (.all partAt) (.and (.all (.all stepAt)) infAcc))
  exSetN nS (body.reindex id (Fin.cast (Nat.zero_add nS).symm))

private theorem realize_runGoodFormula [Fintype A] [Fintype S] [DecidableEq S]
    (trans : S → A → Set (U × S)) (accept : Set S) (s : S) (w : ωSequence A) (t : ℕ) :
    (runGoodFormula trans accept s).Realize w ![t] Fin.elim0 ↔ RunGood trans accept w t s := by
  classical
  let nS := Fintype.card S
  let eS : S ≃ Fin nS := Fintype.equivFin S
  simp only [runGoodFormula, realize_exSetN, OmegaMSOFormula.realize_reindex]
  have hsn2 : ∀ (r : ℕ),
      Fin.snoc (α := fun _ => ℕ) (![t] ∘ id) r (Fin.castSucc (0 : Fin 1)) = t ∧
      Fin.snoc (α := fun _ => ℕ) (![t] ∘ id) r (1 : Fin 2) = r := fun r =>
    ⟨by simp [Fin.snoc], by simp [Fin.snoc]⟩
  have hsn3 : ∀ (a b : ℕ),
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t] ∘ id) a) b
        (Fin.castAdd 2 (0 : Fin 1)) = t ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t] ∘ id) a) b (1 : Fin 3) = a ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (![t] ∘ id) a) b (2 : Fin 3) = b :=
    fun a b => ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  constructor
  · rintro ⟨W, hbody⟩
    rw [append_elim0_cast W] at hbody
    simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
      OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp, realize_leFormula,
      OmegaMSOFormula.realize_disjList, OmegaMSOFormula.realize_prec, OmegaMSOFormula.realize_ex,
      OmegaMSOFormula.realize_lt, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      Finset.mem_filter, true_and] at hbody
    rcases hbody with ⟨hs, hpart, hstep, hinf⟩
    have hs' : t ∈ W (eS s) := hs
    have hex_q : ∀ r, t ≤ r → ∃ q : S, r ∈ W (eS q) ∧ ∀ q' : S, q' ≠ q → r ∉ W (eS q') := by
      intro r hr
      obtain ⟨h0, h1⟩ := hsn2 r
      rcases hpart r (by rw [h0, h1]; exact hr) with ⟨_, ⟨q, rfl⟩, hreal⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map, Finset.mem_toList, Finset.mem_erase,
        h1] at hreal
      exact ⟨q, hreal.1, fun q' hne => hreal.2 _ ⟨q', ⟨hne, Finset.mem_univ q'⟩, rfl⟩⟩
    have hpath_ex : ∀ r : ℕ, ∃ q : S,
        t ≤ r → r ∈ W (eS q) ∧ ∀ q' : S, q' ≠ q → r ∉ W (eS q') := by
      intro r
      by_cases hr : t ≤ r
      · obtain ⟨q, h1, h2⟩ := hex_q r hr
        exact ⟨q, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨s, fun h => absurd h hr⟩
    choose path hpath using hpath_ex
    have huniq : ∀ r q, t ≤ r → r ∈ W (eS q) → path r = q := by
      intro r q hr hm
      by_contra hne
      exact (hpath r hr).2 q (Ne.symm hne) hm
    refine ⟨path, huniq t s le_rfl hs', ?_, ?_⟩
    · intro r hr
      obtain ⟨h0, h1, h2⟩ := hsn3 r (r + 1)
      rcases hstep r (r + 1) ⟨by rw [h0, h1]; exact hr, by rw [h1, h2]⟩ with
        ⟨_, ⟨⟨q₁, q₂⟩, rfl⟩, hreal⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem, realize_finPredFormula,
        h1, h2] at hreal
      have hq1 : path r = q₁ := huniq r q₁ hr hreal.1.1
      have hq2 : path (r + 1) = q₂ := huniq (r + 1) q₂ (by omega) hreal.1.2
      simpa [hq1, hq2] using hreal.2
    · intro N
      obtain ⟨r, ⟨hlt, hge⟩, _, ⟨q, hqa, rfl⟩, hmem⟩ := hinf N
      obtain ⟨h0, h1, h2⟩ := hsn3 N r
      rw [h1, h2] at hlt
      rw [h0, h2] at hge
      rw [OmegaMSOFormula.realize_mem, h2] at hmem
      exact ⟨r, hlt, hge, (huniq r q hge hmem).symm ▸ hqa⟩
  · rintro ⟨path, hp, htr, hinf⟩
    let W : Fin nS → Set ℕ := fun j => { r | t ≤ r ∧ path r = eS.symm j }
    refine ⟨W, ?_⟩
    rw [append_elim0_cast W]
    simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
      OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp, realize_leFormula,
      OmegaMSOFormula.realize_disjList, OmegaMSOFormula.realize_prec, OmegaMSOFormula.realize_ex,
      OmegaMSOFormula.realize_lt, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      Finset.mem_filter, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change t ≤ t ∧ path t = eS.symm (eS s); simp [hp]
    · intro r hr
      obtain ⟨h0, h1⟩ := hsn2 r
      rw [h0, h1] at hr
      refine ⟨_, ⟨path r, rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map, Finset.mem_toList, Finset.mem_erase, h1]
      refine ⟨?_, ?_⟩
      · change t ≤ r ∧ path r = eS.symm (eS (path r)); simp [hr]
      · rintro _ ⟨q', ⟨hne, _⟩, rfl⟩ hm
        change t ≤ r ∧ path r = eS.symm (eS q') at hm
        rw [Equiv.symm_apply_apply] at hm
        exact hne hm.2.symm
    · rintro r r' ⟨hr, hprec⟩
      obtain ⟨h0, h1, h2⟩ := hsn3 r r'
      rw [h0, h1] at hr; rw [h1, h2] at hprec
      have hr' : r' = r + 1 := hprec
      subst hr'
      refine ⟨_, ⟨(path r, path (r + 1)), rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem, realize_finPredFormula,
        h1, h2]
      refine ⟨⟨?_, ?_⟩, htr r hr⟩
      · change t ≤ r ∧ path r = eS.symm (eS (path r)); simp [hr]
      · change t ≤ r + 1 ∧ path (r + 1) = eS.symm (eS (path (r + 1)))
        simp [show t ≤ r + 1 by omega]
    · intro N
      obtain ⟨r, hlt, hge, hra⟩ := hinf N
      obtain ⟨h0, h1, h2⟩ := hsn3 N r
      refine ⟨r, ⟨by rw [h1, h2]; exact hlt, by rw [h0, h2]; exact hge⟩,
        _, ⟨path r, hra, rfl⟩, ?_⟩
      rw [OmegaMSOFormula.realize_mem, h2]
      change t ≤ r ∧ path r = eS.symm (eS (path r))
      simp [hge]

/-- Index encoding for the `1 + nS + nU` second-order variables `(M, W_S, W_U)`. -/
private def idxM (nS nU : ℕ) : Fin (1 + nS + nU) := ⟨0, by omega⟩

private def idxS (nS nU : ℕ) (i : Fin nS) : Fin (1 + nS + nU) := ⟨1 + i.val, by omega⟩

private def idxU (nS nU : ℕ) (j : Fin nU) : Fin (1 + nS + nU) := ⟨1 + nS + j.val, by omega⟩

/-- MSO formula with `1 + nS + nU` free second-order variables asserting that `(M, W_S, W_U)`
encodes the unique canonical accepting run of `(init, accept, trans)`. -/
private noncomputable def isCanonRunBody [Fintype A] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]
    (init accept : Set S) (trans : S → A → Set (U × S)) :
    OmegaMSOFormula A 0 (1 + Fintype.card S + Fintype.card U) :=
  let nS := Fintype.card S
  let nU := Fintype.card U
  let K := 1 + nS + nU
  let eS : S ≃ Fin nS := Fintype.equivFin S
  let eU : U ≃ Fin nU := Fintype.equivFin U
  let partS : OmegaMSOFormula A 0 K :=
    .all (.disjList ((Finset.univ : Finset S).toList.map fun s =>
      .and (.mem 0 (idxS nS nU (eS s)))
        (.conjList ((Finset.univ.erase s).toList.map fun s' =>
          OmegaMSOFormula.not (.mem 0 (idxS nS nU (eS s')))))))
  let partU : OmegaMSOFormula A 0 K :=
    .all (.disjList ((Finset.univ : Finset U).toList.map fun u =>
      .and (.mem 0 (idxU nS nU (eU u)))
        (.conjList ((Finset.univ.erase u).toList.map fun u' =>
          OmegaMSOFormula.not (.mem 0 (idxU nS nU (eU u')))))))
  let zeroClause : OmegaMSOFormula A 0 K :=
    .ex (.and (.first 0)
      (.and (.mem 0 (idxM nS nU))
        (.disjList ((@Finset.filter S (fun s : S => s ∈ init) (Classical.decPred _)
            Finset.univ).toList.map fun s =>
          .and (.mem 0 (idxS nS nU (eS s)))
            (.and ((runGoodFormula trans accept s).reindex ![0] Fin.elim0)
              (.conjList ((@Finset.filter S (fun s' : S => s' ∈ init ∧ eS s' < eS s)
                  (Classical.decPred _) Finset.univ).toList.map
                fun s' => OmegaMSOFormula.not
                  ((runGoodFormula trans accept s').reindex ![0] Fin.elim0))))))))
  let infM : OmegaMSOFormula A 0 K :=
    .all (.ex (.and (.lt 0 1) (.mem 1 (idxM nS nU))))
  let consecM : OmegaMSOFormula A 2 K :=
    .and (.lt 0 1)
      (.and (.mem 0 (idxM nS nU))
        (.and (.mem 1 (idxM nS nU))
          (.all (.imp (.and (.lt 0 2) (.lt 2 1)) (OmegaMSOFormula.not (.mem 2 (idxM nS nU)))))))
  let mileTarget : OmegaMSOFormula A 2 K :=
    .disjList ((Finset.univ : Finset (S × S)).toList.filterMap fun ⟨s₁, s₂⟩ =>
      @ite _ (s₂ ∈ accept) (Classical.propDecidable _)
        (some (.and (.and (.mem 0 (idxS nS nU (eS s₁))) (.mem 1 (idxS nS nU (eS s₂))))
          (.and ((runReachFormula trans s₁ s₂).reindex ![0, 1] Fin.elim0)
            (.and ((runGoodFormula trans accept s₂).reindex ![1] Fin.elim0)
              (.and
                (.all (.imp (.and (.lt 0 2) (.lt 2 1))
                  (.conjList ((@Finset.filter S (fun s' : S => s' ∈ accept)
                      (Classical.decPred _) Finset.univ).toList.map fun s' =>
                    OmegaMSOFormula.not
                      (.and ((runReachFormula trans s₁ s').reindex ![0, 2] Fin.elim0)
                        ((runGoodFormula trans accept s').reindex ![2] Fin.elim0))))))
                (.conjList ((@Finset.filter S (fun s' : S =>
                    s' ∈ accept ∧ eS s' < eS s₂) (Classical.decPred _)
                    Finset.univ).toList.map fun s' =>
                  OmegaMSOFormula.not
                    (.and ((runReachFormula trans s₁ s').reindex ![0, 1] Fin.elim0)
                      ((runGoodFormula trans accept s').reindex ![1] Fin.elim0)))))))))
        none)
  let stepClause : OmegaMSOFormula A 2 K :=
    .all (.all (.imp (.and (.and (leFormula 0 2) (.lt 2 1)) (.prec 2 3))
      (.disjList ((Finset.univ : Finset (S × U × S × S)).toList.map fun ⟨s, u, s', s₂⟩ =>
        .and (.and (.mem 2 (idxS nS nU (eS s)))
            (.and (.mem 2 (idxU nS nU (eU u)))
              (.and (.mem 3 (idxS nS nU (eS s'))) (.mem 1 (idxS nS nU (eS s₂))))))
          (.and (let _ := Classical.propDecidable
                 finPredFormula (fun a : A => (u, s') ∈ trans s a) 2)
            (.and ((runReachFormula trans s' s₂).reindex ![3, 1] Fin.elim0)
              (.conjList ((Finset.univ.filter fun p : U × S =>
                  eU p.1 < eU u ∨ (p.1 = u ∧ eS p.2 < eS s')).toList.map fun ⟨u', s''⟩ =>
                OmegaMSOFormula.not
                  (.and (let _ := Classical.propDecidable
                         finPredFormula (fun a : A => (u', s'') ∈ trans s a) 2)
                    ((runReachFormula trans s'' s₂).reindex ![3, 1] Fin.elim0))))))))))
  let segClause : OmegaMSOFormula A 0 K :=
    .all (.all (.imp consecM (.and mileTarget stepClause)))
  .and partS (.and partU (.and zeroClause (.and infM segClause)))

private theorem realize_isCanonRunBody [Fintype A] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]
    (init accept : Set S) (trans : S → A → Set (U × S)) (w : ωSequence A)
    (W : Fin (1 + Fintype.card S + Fintype.card U) → Set ℕ) :
    (isCanonRunBody init accept trans).Realize w Fin.elim0 W ↔
      ∃ (ss : ℕ → S) (us : ℕ → U),
        (∀ r s, r ∈ W (idxS (Fintype.card S) (Fintype.card U) (Fintype.equivFin S s)) ↔ ss r = s) ∧
        (∀ r u, r ∈ W (idxU (Fintype.card S) (Fintype.card U) (Fintype.equivFin U u)) ↔ us r = u) ∧
        IsCanonRun init accept trans w (W (idxM (Fintype.card S) (Fintype.card U))) ss us := by
  classical
  let nS := Fintype.card S
  let nU := Fintype.card U
  let eS : S ≃ Fin nS := Fintype.equivFin S
  let eU : U ≃ Fin nU := Fintype.equivFin U
  have hsn1 : ∀ a : ℕ, Fin.snoc (α := fun _ => ℕ) Fin.elim0 a (0 : Fin 1) = a := fun a => by
    simp [Fin.snoc]
  have hsn2_0 : ∀ a b : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b (0 : Fin 2) = a :=
    fun _ _ => by simp [Fin.snoc]
  have hsn2_1 : ∀ a b : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b (1 : Fin 2) = b :=
    fun _ _ => by simp [Fin.snoc]
  have hsn3 : ∀ a b c : ℕ,
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c (0 : Fin 3) =
          a ∧
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c (1 : Fin 3) =
          b ∧
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c (2 : Fin 3) =
          c :=
    fun _ _ _ => ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  have hsn4 : ∀ a b c d : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c) d
        (0 : Fin 4) = a ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c) d
        (1 : Fin 4) = b ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c) d
        (2 : Fin 4) = c ∧
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c) d
        (3 : Fin 4) = d :=
    fun _ _ _ _ => ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  have hW0 : W ∘ (Fin.elim0 : Fin 0 → Fin (1 + nS + nU)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have hvec1 : ∀ a : ℕ, Fin.snoc (α := fun _ => ℕ) Fin.elim0 a ∘ ![0] = ![a] := fun a => by
    ext i; fin_cases i; exact hsn1 a
  have hvec2_01 : ∀ a b : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b ∘ ![0, 1] = ![a, b] :=
    fun a b => by ext i; fin_cases i <;> simp [Fin.snoc]
  have hvec2_1 : ∀ a b : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b ∘ ![1] = ![b] :=
    fun a b => by ext i; fin_cases i; simp [Fin.snoc]
  have hvec3_02 : ∀ a b c : ℕ,
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c ∘ ![0, 2] =
        ![a, c] :=
    fun a b c => by ext i; fin_cases i <;> simp [Fin.snoc]
  have hvec3_2 : ∀ a b c : ℕ,
      Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c ∘ ![2] = ![c] :=
    fun a b c => by ext i; fin_cases i; simp [Fin.snoc]
  have hvec4_31 : ∀ a b c d : ℕ,
      Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) Fin.elim0 a) b) c) d ∘ ![3, 1] =
        ![d, b] :=
    fun a b c d => by ext i; fin_cases i <;> simp [Fin.snoc]
  simp only [isCanonRunBody, OmegaMSOFormula.realize_and]
  constructor
  · rintro ⟨hpartS, hpartU, hzero, hinf, hseg⟩
    have hss_ex : ∀ r : ℕ, ∃ s : S,
        r ∈ W (idxS nS nU (eS s)) ∧ ∀ s' : S, s' ≠ s → r ∉ W (idxS nS nU (eS s')) := by
      intro r
      rw [OmegaMSOFormula.realize_all] at hpartS
      have hr := hpartS r
      simp only [OmegaMSOFormula.realize_disjList, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and] at hr
      rcases hr with ⟨_, ⟨s, rfl⟩, hreal⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map, Finset.mem_toList, Finset.mem_erase,
        hsn1] at hreal
      exact ⟨s, hreal.1, fun s' hne => hreal.2 _ ⟨s', ⟨hne, Finset.mem_univ s'⟩, rfl⟩⟩
    choose ss hss using hss_ex
    have hss_iff : ∀ r s, r ∈ W (idxS nS nU (eS s)) ↔ ss r = s := fun r s =>
      ⟨fun hm => by by_contra hne; exact (hss r).2 s (Ne.symm hne) hm, fun h => h ▸ (hss r).1⟩
    have hus_ex : ∀ r : ℕ, ∃ u : U,
        r ∈ W (idxU nS nU (eU u)) ∧ ∀ u' : U, u' ≠ u → r ∉ W (idxU nS nU (eU u')) := by
      intro r
      rw [OmegaMSOFormula.realize_all] at hpartU
      have hr := hpartU r
      simp only [OmegaMSOFormula.realize_disjList, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and] at hr
      rcases hr with ⟨_, ⟨u, rfl⟩, hreal⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map, Finset.mem_toList, Finset.mem_erase,
        hsn1] at hreal
      exact ⟨u, hreal.1, fun u' hne => hreal.2 _ ⟨u', ⟨hne, Finset.mem_univ u'⟩, rfl⟩⟩
    choose us hus using hus_ex
    have hus_iff : ∀ r u, r ∈ W (idxU nS nU (eU u)) ↔ us r = u := fun r u =>
      ⟨fun hm => by by_contra hne; exact (hus r).2 u (Ne.symm hne) hm, fun h => h ▸ (hus r).1⟩
    refine ⟨ss, us, hss_iff, hus_iff, ?_⟩
    simp only [OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_and,
      OmegaMSOFormula.realize_first, OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_disjList,
      List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, hsn1] at hzero
    rcases hzero with ⟨t0, rfl, h0M, _, ⟨s0, hs0i, rfl⟩, hreal0⟩
    simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
      OmegaMSOFormula.realize_reindex, OmegaMSOFormula.realize_conjList, List.mem_map,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, hsn1, hvec1, hW0,
      realize_runGoodFormula] at hreal0
    rcases hreal0 with ⟨hmem0, hg0, hmin0⟩
    have hss0 : ss 0 = s0 := (hss_iff 0 s0).mp hmem0
    simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_and,
      OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_mem, hsn2_0, hsn2_1] at hinf
    refine ⟨h0M, ⟨hss0.symm ▸ hs0i, hss0.symm ▸ hg0, fun s' hs'i hlt => ?_⟩, hinf, ?_⟩
    · have := hmin0 _ ⟨s', ⟨hs'i, hss0 ▸ hlt⟩, rfl⟩
      simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_reindex, hvec1, hW0,
        realize_runGoodFormula] at this
      exact this
    · intro t₁ t₂ hlt ht1 ht2 hnone
      simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp,
        OmegaMSOFormula.realize_and] at hseg
      obtain ⟨htarg, hstep⟩ := hseg t₁ t₂
        ⟨by rw [OmegaMSOFormula.realize_lt, hsn2_0, hsn2_1]; exact hlt,
        by rw [OmegaMSOFormula.realize_mem, hsn2_0]; exact ht1,
        by rw [OmegaMSOFormula.realize_mem, hsn2_1]; exact ht2,
        fun r ⟨hr1, hr2⟩ => by
          obtain ⟨ha, hb, hc⟩ := hsn3 t₁ t₂ r
          rw [OmegaMSOFormula.realize_lt, ha, hc] at hr1
          rw [OmegaMSOFormula.realize_lt, hc, hb] at hr2
          rw [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_mem, hc]
          exact hnone r hr1 hr2⟩
      simp only [OmegaMSOFormula.realize_disjList, List.mem_filterMap, Finset.mem_toList,
        Finset.mem_univ, true_and] at htarg
      rcases htarg with ⟨_, ⟨⟨s₁, s₂⟩, hopt⟩, hrealT⟩
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hopt
      rcases hopt with ⟨hs2a, rfl⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_reindex, OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp,
        OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_conjList, List.mem_map,
        Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, hsn2_0, hsn2_1, hvec2_01,
        hvec2_1, hW0, realize_runReachFormula, realize_runGoodFormula] at hrealT
      rcases hrealT with ⟨⟨hm1, hm2⟩, hreach12, hgood2, hminT, hminS'⟩
      have hss1 : ss t₁ = s₁ := (hss_iff t₁ s₁).mp hm1
      have hss2 : ss t₂ = s₂ := (hss_iff t₂ s₂).mp hm2
      rw [hss1, hss2]
      refine ⟨⟨hs2a, hreach12, hgood2⟩, ?_, ?_, ?_⟩
      · rintro t' ht'1 ht'2 ⟨s', hs'a, hr', hg'⟩
        obtain ⟨ha, hb, hc⟩ := hsn3 t₁ t₂ t'
        have hnot := hminT t' ⟨by rw [ha, hc]; exact ht'1, by rw [hc, hb]; exact ht'2⟩ _
          ⟨s', hs'a, rfl⟩
        simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_and,
          OmegaMSOFormula.realize_reindex, hvec3_02, hvec3_2, hW0, realize_runReachFormula,
          realize_runGoodFormula] at hnot
        exact hnot ⟨hr', hg'⟩
      · intro s' hs'a hlt'
        have hnot := hminS' _ ⟨s', ⟨hs'a, hlt'⟩, rfl⟩
        simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_and,
          OmegaMSOFormula.realize_reindex, hvec2_01, hvec2_1, hW0, realize_runReachFormula,
          realize_runGoodFormula] at hnot
        exact hnot
      · intro r hr1 hr2
        simp only [realize_leFormula, OmegaMSOFormula.realize_lt,
          OmegaMSOFormula.realize_prec, OmegaMSOFormula.realize_disjList, List.mem_map,
          Finset.mem_toList, Finset.mem_univ, true_and] at hstep
        obtain ⟨h0, h1, h2, h3⟩ := hsn4 t₁ t₂ r (r + 1)
        rcases hstep r (r + 1) ⟨⟨by rw [h0, h2]; exact hr1, by rw [h2, h1]; exact hr2⟩,
          by rw [h2, h3]⟩ with ⟨_, ⟨⟨q, u, q', q₂⟩, rfl⟩, hrealS⟩
        simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
          realize_finPredFormula, OmegaMSOFormula.realize_reindex, OmegaMSOFormula.realize_conjList,
          List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
          h1, h2, h3, hvec4_31, hW0, realize_runReachFormula] at hrealS
        rcases hrealS with ⟨⟨hmq, hmu, hmq', hmq2⟩, htr, hrr, hminStep⟩
        have hq : ss r = q := (hss_iff r q).mp hmq
        have hu : us r = u := (hus_iff r u).mp hmu
        have hq' : ss (r + 1) = q' := (hss_iff (r + 1) q').mp hmq'
        have hq2 : s₂ = q₂ := hss2.symm.trans ((hss_iff t₂ q₂).mp hmq2)
        rw [hq, hu, hq', hq2]
        refine ⟨⟨htr, hrr⟩, fun u' s'' htr' hrr' => ?_⟩
        by_contra hnot
        have hlt_lex : eU u' < eU u ∨ (u' = u ∧ eS s'' < eS q') := by
          push Not at hnot
          rcases hnot with ⟨hgeU, hneq⟩
          by_cases heqU : u' = u
          · exact Or.inr ⟨heqU, hneq heqU⟩
          · exact Or.inl (lt_of_le_of_ne hgeU (fun h => heqU (eU.injective h)))
        have hf := hminStep _ ⟨(u', s''), hlt_lex, rfl⟩
        simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_and, realize_finPredFormula,
          OmegaMSOFormula.realize_reindex, h2, hvec4_31, hW0, realize_runReachFormula] at hf
        exact hf ⟨htr', hrr'⟩
  · rintro ⟨ss, us, hss_iff, hus_iff, h0M, ⟨hs0i, hs0g, hs0min⟩, hinfM, hsegM⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [OmegaMSOFormula.realize_all]
      intro r
      simp only [OmegaMSOFormula.realize_disjList, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and]
      refine ⟨_, ⟨ss r, rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map, Finset.mem_toList, Finset.mem_erase, hsn1]
      refine ⟨(hss_iff r (ss r)).mpr rfl, ?_⟩
      rintro _ ⟨s', ⟨hne, _⟩, rfl⟩ hm
      exact hne ((hss_iff r s').mp hm).symm
    · rw [OmegaMSOFormula.realize_all]
      intro r
      simp only [OmegaMSOFormula.realize_disjList, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and]
      refine ⟨_, ⟨us r, rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_conjList, List.mem_map, Finset.mem_toList, Finset.mem_erase, hsn1]
      refine ⟨(hus_iff r (us r)).mpr rfl, ?_⟩
      rintro _ ⟨u', ⟨hne, _⟩, rfl⟩ hm
      exact hne ((hus_iff r u').mp hm).symm
    · simp only [OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_first, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_disjList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and, hsn1]
      refine ⟨0, rfl, h0M, _, ⟨ss 0, hs0i, rfl⟩, ?_⟩
      simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_reindex, OmegaMSOFormula.realize_conjList, List.mem_map,
        Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, hsn1, hvec1, hW0,
        realize_runGoodFormula]
      refine ⟨(hss_iff 0 (ss 0)).mpr rfl, hs0g, ?_⟩
      rintro _ ⟨s', ⟨hs'i, hlt⟩, rfl⟩
      simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_reindex, hvec1, hW0,
        realize_runGoodFormula]
      exact hs0min s' hs'i hlt
    · simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_ex,
        OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_mem,
        hsn2_0, hsn2_1]
      exact hinfM
    · simp only [OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp,
        OmegaMSOFormula.realize_and]
      intro t₁ t₂ hconsec
      simp only [OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_mem,
        OmegaMSOFormula.realize_not, hsn2_0, hsn2_1] at hconsec
      rcases hconsec with ⟨hlt, ht1, ht2, hnone_raw⟩
      have hnone : ∀ r, t₁ < r → r < t₂ → r ∉ W (idxM nS nU) := fun r hr1 hr2 => by
        obtain ⟨ha, hb, hc⟩ := hsn3 t₁ t₂ r
        have := hnone_raw r ⟨by rw [ha, hc]; exact hr1, by rw [hc, hb]; exact hr2⟩
        rwa [hc] at this
      obtain ⟨⟨ha2, hr12, hg2⟩, hminT, hminS', hstepM⟩ := hsegM t₁ t₂ hlt ht1 ht2 hnone
      constructor
      · simp only [OmegaMSOFormula.realize_disjList, List.mem_filterMap, Finset.mem_toList,
          Finset.mem_univ, true_and]
        refine ⟨_, ⟨(ss t₁, ss t₂), by simp only [ha2, ↓reduceIte]; rfl⟩, ?_⟩
        simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
          OmegaMSOFormula.realize_reindex, OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_imp,
          OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_conjList, List.mem_map,
          Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, hsn2_0, hsn2_1,
          hvec2_01, hvec2_1, hW0, realize_runReachFormula, realize_runGoodFormula]
        refine ⟨⟨(hss_iff t₁ (ss t₁)).mpr rfl, (hss_iff t₂ (ss t₂)).mpr rfl⟩, hr12, hg2, ?_, ?_⟩
        · rintro t' ⟨ht'1, ht'2⟩ _ ⟨s', hs'a, rfl⟩
          obtain ⟨ha, hb, hc⟩ := hsn3 t₁ t₂ t'
          rw [ha, hc] at ht'1; rw [hc, hb] at ht'2
          simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_and,
            OmegaMSOFormula.realize_reindex, hvec3_02, hvec3_2, hW0, realize_runReachFormula,
            realize_runGoodFormula]
          rintro ⟨hr', hg'⟩
          exact hminT t' ht'1 ht'2 ⟨s', hs'a, hr', hg'⟩
        · rintro _ ⟨s', ⟨hs'a, hlt'⟩, rfl⟩
          simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_and,
            OmegaMSOFormula.realize_reindex, hvec2_01, hvec2_1, hW0, realize_runReachFormula,
            realize_runGoodFormula]
          exact hminS' s' hs'a hlt'
      · simp only [realize_leFormula, OmegaMSOFormula.realize_lt,
          OmegaMSOFormula.realize_prec, OmegaMSOFormula.realize_disjList, List.mem_map,
          Finset.mem_toList, Finset.mem_univ, true_and]
        rintro r r' ⟨⟨hr1, hr2⟩, hprec⟩
        obtain ⟨h0, h1, h2, h3⟩ := hsn4 t₁ t₂ r r'
        rw [h0, h2] at hr1; rw [h2, h1] at hr2; rw [h2, h3] at hprec
        subst hprec
        obtain ⟨⟨htr, hrr⟩, hminSt⟩ := hstepM r hr1 hr2
        refine ⟨_, ⟨(ss r, us r, ss (r + 1), ss t₂), rfl⟩, ?_⟩
        simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem,
          realize_finPredFormula, OmegaMSOFormula.realize_reindex, OmegaMSOFormula.realize_conjList,
          List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
          h1, h2, h3, hvec4_31, hW0, realize_runReachFormula]
        refine ⟨⟨(hss_iff r (ss r)).mpr rfl, (hus_iff r (us r)).mpr rfl,
          (hss_iff (r + 1) (ss (r + 1))).mpr rfl, (hss_iff t₂ (ss t₂)).mpr rfl⟩, htr, hrr, ?_⟩
        rintro _ ⟨⟨u', s''⟩, hlt_lex, rfl⟩
        simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_and, realize_finPredFormula,
          OmegaMSOFormula.realize_reindex, h2, hvec4_31, hW0, realize_runReachFormula]
        rintro ⟨htr', hrr'⟩
        rcases hminSt u' s'' htr' hrr' with hltU | ⟨rfl, hleS⟩
        · rcases hlt_lex with hltU' | ⟨rfl, _⟩
          · exact absurd (lt_trans hltU hltU') (lt_irrefl _)
          · exact absurd hltU (lt_irrefl _)
        · rcases hlt_lex with hltU' | ⟨_, hltS⟩
          · exact absurd hltU' (lt_irrefl _)
          · exact not_lt_of_ge hleS hltS

end CanonicalRun

/-! ### Main Uniformization Theorems -/

section UniformizationMain

/-- Every functional `ω-NBT`-definable relation over finite alphabets is a regular function
(`ω-DMSOT`-definable). -/
theorem isRegularFunction_of_isFunctionalNBTDefinable {A B : Type u} [Finite A] [Finite B]
    {R : Set (ωSequence A × ωSequence B)} (hR : IsNBTDefinable R) (hfunc : IsFunctionalRel R) :
    IsRegularFunction R := by
  classical
  rcases hR with ⟨S₀, X, hS₀, hX, T₀, hU₀, rfl⟩
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  have : Fintype X := Fintype.ofFinite X
  let T := T₀.enforceInfOutput
  have hrel : T.rel = T₀.rel := T₀.enforceInfOutput_rel
  rw [← hrel] at hfunc ⊢
  let S := S₀ × Finset X × Fin 3
  have : Fintype S := Fintype.ofFinite S
  let U := T.updates
  have hU_fin : T.updates.Finite := hU₀.subset T₀.enforceInfOutput_updates_subset
  have : Finite U := hU_fin.to_subtype
  have : Fintype U := Fintype.ofFinite U
  by_cases hne : Nonempty S ∧ Nonempty U
  · rcases hne with ⟨hS_ne, hU_ne⟩
    let transU : S → A → Set (U × S) := fun s a => { p | (p.1.1, p.2) ∈ T.trans s a }
    let nS := Fintype.card S
    let nU := Fintype.card U
    let K := 1 + nS + nU
    let eU : U ≃ Fin nU := Fintype.equivFin U
    let domF : OmegaMSOFormula A 0 0 :=
      .ex (.and (.first 0)
        (.disjList ((Finset.univ.filter fun s : S => s ∈ T.init).toList.map fun s =>
          runGoodFormula transU T.accept s)))
    let stepF : U → OmegaMSOFormula A 1 0 := fun u =>
      exSetN K (((isCanonRunBody T.init T.accept transU).reindex Fin.elim0 id).and
          (.mem 0 (idxU nS nU (eU u))) |>.reindex id (Fin.cast (Nat.zero_add K).symm))
    let E := evalUpdatesDMSOT (val := fun u : U => u.1) T.outVar
    let D : OmegaDMSOT A B :=
      { copyCount := E.copyCount
        dom := .and domF (E.dom.substLetter stepF)
        node := fun c b => (E.node c b).substLetter stepF
        edge := fun c₁ c₂ => (E.edge c₁ c₂).substLetter stepF }
    have hdom_iff : ∀ w : ωSequence A,
        domF.Realize w Fin.elim0 Fin.elim0 ↔ ∃ s₀ ∈ T.init, RunGood transU T.accept w 0 s₀ := by
      intro w
      simp only [domF, OmegaMSOFormula.realize_ex, OmegaMSOFormula.realize_and,
        OmegaMSOFormula.realize_first, OmegaMSOFormula.realize_disjList, List.mem_map,
        Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsn : ∀ a : ℕ, Fin.snoc (α := fun _ => ℕ) Fin.elim0 a = ![a] := fun a => by
        ext i; fin_cases i; simp [Fin.snoc]
      constructor
      · rintro ⟨t, ht, _, ⟨s, hsi, rfl⟩, hg⟩
        rw [hsn] at ht hg
        have ht0 : t = 0 := ht
        subst ht0
        exact ⟨s, hsi, (realize_runGoodFormula transU T.accept s w 0).mp hg⟩
      · rintro ⟨s, hsi, hg⟩
        refine ⟨0, by rw [hsn]; rfl, _, ⟨s, hsi, rfl⟩, ?_⟩
        rw [hsn]
        exact (realize_runGoodFormula transU T.accept s w 0).mpr hg
    have hgood_iff_acc : ∀ w : ωSequence A,
        (∃ s₀ ∈ T.init, RunGood transU T.accept w 0 s₀) ↔
          ∃ ss us, T.AcceptsRun w ss us := by
      intro w
      constructor
      · rintro ⟨s₀, hs0i, ss, hss0, htr, hinf⟩
        choose ufun hufun using fun r => htr r (Nat.zero_le r)
        have hrun : T.Run w ⟨ss⟩ ⟨fun r => (ufun r).1⟩ :=
          ⟨by change ss 0 ∈ T.init; rwa [hss0], hufun⟩
        have hfreq : ∃ᶠ r in Filter.atTop, (⟨ss⟩ : ωSequence S) r ∈ T.accept := by
          rw [Filter.frequently_atTop]
          intro N
          obtain ⟨r, hr, _, hra⟩ := hinf N
          exact ⟨r, by omega, hra⟩
        obtain ⟨s, hsa, hsi⟩ := ωSequence.frequently_in_finite_type.mp hfreq
        exact ⟨⟨ss⟩, ⟨fun r => (ufun r).1⟩, hrun, ⟨s, hsi, hsa⟩⟩
      · rintro ⟨ss, us, hrun, s, hsi, hsa⟩
        refine ⟨ss 0, hrun.start, fun r => ss r, rfl, fun r _ => ?_, fun N => ?_⟩
        · exact ⟨⟨us r, T.trans_mem_updates _ _ _ _ (hrun.step r)⟩, hrun.step r⟩
        · obtain ⟨r, hr, hsr⟩ := exists_ge_of_mem_infOcc hsi (N + 1)
          exact ⟨r, by omega, Nat.zero_le r, by dsimp only; exact hsr ▸ hsa⟩
    have hstepF_canon : ∀ (w : ωSequence A) (M : Set ℕ) (ss : ℕ → S) (us : ℕ → U),
        IsCanonRun T.init T.accept transU w M ss us →
        ∀ t u, (stepF u).Realize w ![t] Fin.elim0 ↔ us t = u := by
      intro w M ss us hcanon t u
      simp only [stepF, realize_exSetN, OmegaMSOFormula.realize_reindex,
        OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_mem, append_elim0_cast]
      have hvec : (![t] ∘ id) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      constructor
      · rintro ⟨W, hbody, hmem⟩
        rw [hvec, realize_isCanonRunBody] at hbody
        rcases hbody with ⟨ss', us', _, hus', hcanon'⟩
        obtain ⟨_, _, hus_eq⟩ := isCanonRun_unique hcanon hcanon'
        rw [hus_eq]
        exact (hus' t u).mp hmem
      · intro htu
        let W : Fin K → Set ℕ := fun idx =>
          if h0 : idx.val = 0 then M
          else if h1 : idx.val < 1 + nS then
            { r | ss r = (Fintype.equivFin S).symm ⟨idx.val - 1, by omega⟩ }
          else
            { r | us r = eU.symm ⟨idx.val - 1 - nS, by omega⟩ }
        have hWM : W (idxM nS nU) = M := by simp [W, idxM]
        have hWS : ∀ r s, r ∈ W (idxS nS nU (Fintype.equivFin S s)) ↔ ss r = s := by
          intro r s
          simp [W, idxS, show 1 + (Fintype.equivFin S s).val < 1 + nS by omega]
        have hWU : ∀ r u', r ∈ W (idxU nS nU (eU u')) ↔ us r = u' := by
          intro r u'
          simp only [W, idxU, show ¬ (1 + nS + (eU u').val = 0) by omega,
            show ¬ (1 + nS + (eU u').val < 1 + nS) by omega, ↓reduceDIte, Set.mem_ofPred_eq]
          have hfin : (⟨1 + nS + (eU u').val - 1 - nS, by omega⟩ : Fin nU) = eU u' :=
            Fin.ext (by dsimp; omega)
          rw [hfin, Equiv.symm_apply_apply]
        refine ⟨W, ?_, (hWU t u).mpr htu⟩
        rw [hvec, realize_isCanonRunBody]
        have hWM' : (W ∘ id) (idxM (Fintype.card S) (Fintype.card U)) = M := hWM
        exact ⟨ss, us, hWS, hWU, by rw [hWM']; exact hcanon⟩
    have hE_rel : E.rel =
        { p : ωSequence U × ωSequence B |
          ConvergesTo (fun n => runVal (p.1.map fun u : U => u.1) n T.outVar) p.2 } :=
      evalUpdatesDMSOT_rel (val := fun u : U => u.1) T.outVar
        (fun u => T.copyless u.1 u.2) (fun u => T.appendOnly u.1 u.2)
    refine ⟨D, ?_⟩
    ext ⟨w, w'⟩
    simp only [OmegaDMSOT.mem_rel]
    constructor
    · rintro ⟨V, ⟨hdomw, hdomE⟩, huniq, e, hlab, hedge⟩
      have hV : V = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hV
      obtain ⟨M, ss, us, hcanon⟩ :=
        isCanonRun_exists T.init T.accept transU w ((hdom_iff w).mp hdomw)
      have hst := hstepF_canon w M ss us hcanon
      change (E.dom.substLetter stepF).Realize w Fin.elim0 Fin.elim0 at hdomE
      rw [realize_substLetter stepF w ⟨us⟩ hst] at hdomE
      have hE_mem : (⟨us⟩, w') ∈ E.rel := by
        refine ⟨Fin.elim0, hdomE, ?_, ?_⟩
        · intro n i b₁ b₂ h1 h2
          exact huniq n i b₁ b₂ ((realize_substLetter stepF w ⟨us⟩ hst _ _ _).mpr h1)
            ((realize_substLetter stepF w ⟨us⟩ hst _ _ _).mpr h2)
        · let eqv := Equiv.subtypeEquivRight fun p : Fin E.copyCount × ℕ =>
            exists_congr fun b =>
              realize_substLetter stepF w ⟨us⟩ hst (E.node p.1 b) ![p.2] Fin.elim0
          refine ⟨e.trans eqv, fun j => (realize_substLetter stepF w ⟨us⟩ hst _ _ _).mp (hlab j),
            fun j₁ j₂ => ((realize_substLetter stepF w ⟨us⟩ hst _ _ _).symm).trans (hedge j₁ j₂)⟩
      rw [hE_rel] at hE_mem
      obtain ⟨hs0i, htr, hinf⟩ := isCanonRun_accepts hcanon
      have hfreq : ∃ᶠ r in Filter.atTop, (⟨ss⟩ : ωSequence S) r ∈ T.accept := by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨r, hr, hra⟩ := hinf N
        exact ⟨r, by omega, hra⟩
      obtain ⟨s, hsa, hsi⟩ := ωSequence.frequently_in_finite_type.mp hfreq
      exact ⟨⟨ss⟩, ⟨fun r => (us r).1⟩, ⟨⟨hs0i, htr⟩, ⟨s, hsi, hsa⟩⟩, hE_mem⟩
    · intro hw_rel
      rcases hw_rel with ⟨ss₁, us₁, hacc₁, hconv₁⟩
      have hgood : ∃ s₀ ∈ T.init, RunGood transU T.accept w 0 s₀ :=
        (hgood_iff_acc w).mpr ⟨ss₁, us₁, hacc₁⟩
      obtain ⟨M, ss, us, hcanon⟩ := isCanonRun_exists T.init T.accept transU w hgood
      have hst := hstepF_canon w M ss us hcanon
      obtain ⟨hs0i, htr, hinf⟩ := isCanonRun_accepts hcanon
      have hfreq : ∃ᶠ r in Filter.atTop, (⟨ss⟩ : ωSequence S) r ∈ T.accept := by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨r, hr, hra⟩ := hinf N
        exact ⟨r, by omega, hra⟩
      obtain ⟨s, hsa, hsi⟩ := ωSequence.frequently_in_finite_type.mp hfreq
      have hacc_can : T.AcceptsRun w ⟨ss⟩ ⟨fun r => (us r).1⟩ := ⟨⟨hs0i, htr⟩, ⟨s, hsi, hsa⟩⟩
      obtain ⟨_, w'', hconv''⟩ := T₀.enforceInfOutput_acceptsRun_converges hacc_can
      have hconvT : ConvergesTo (T.outputSeq ⟨fun r => (us r).1⟩) w'' := by
        have hseq : T.outputSeq ⟨fun r => (us r).1⟩ = T₀.outputSeq ⟨fun r => (us r).1⟩ :=
          funext fun n => by
            dsimp only [T]
            rw [OmegaNSSTBase.outputSeq_at, OmegaNSSTBase.outputSeq_at,
              OmegaNBT.enforceInfOutput_outVar]
        rwa [hseq]
      have hw''_rel : (w, w'') ∈ T.rel := ⟨⟨ss⟩, ⟨fun r => (us r).1⟩, hacc_can, hconvT⟩
      have hw'_rel : (w, w') ∈ T.rel := ⟨ss₁, us₁, hacc₁, hconv₁⟩
      have heqw : w'' = w' := hfunc w w'' w' hw''_rel hw'_rel
      subst heqw
      have hE_mem : (⟨us⟩, w'') ∈ E.rel := by
        rw [hE_rel]
        exact hconvT
      rcases hE_mem with ⟨V, hdomE, huniq, e, hlab, hedge⟩
      have hV : V = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hV
      refine ⟨Fin.elim0, ⟨(hdom_iff w).mpr hgood,
        (realize_substLetter stepF w ⟨us⟩ hst _ _ _).mpr hdomE⟩, ?_, ?_⟩
      · intro n i b₁ b₂ h1 h2
        exact huniq n i b₁ b₂ ((realize_substLetter stepF w ⟨us⟩ hst _ _ _).mp h1)
          ((realize_substLetter stepF w ⟨us⟩ hst _ _ _).mp h2)
      · let eqv := Equiv.subtypeEquivRight fun p : Fin E.copyCount × ℕ =>
          exists_congr fun b =>
            (realize_substLetter stepF w ⟨us⟩ hst (E.node p.1 b) ![p.2] Fin.elim0).symm
        refine ⟨e.trans eqv, fun j => (realize_substLetter stepF w ⟨us⟩ hst _ _ _).mpr (hlab j),
          fun j₁ j₂ => (realize_substLetter stepF w ⟨us⟩ hst _ _ _).trans (hedge j₁ j₂)⟩
  · have hempty : T.rel = ∅ := by
      ext ⟨w, w'⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨ss, us, hacc, _⟩
      exact hne ⟨⟨ss 0⟩, ⟨⟨us 0, T.trans_mem_updates _ _ _ _ (hacc.1.step 0)⟩⟩⟩
    let D0 : OmegaDMSOT A B :=
      { copyCount := 0
        dom := .bot
        node := fun c => Fin.elim0 c
        edge := fun c => Fin.elim0 c }
    refine ⟨D0, ?_⟩
    rw [hempty]
    ext ⟨w, w'⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨V, hdom, _⟩
    exact OmegaMSOFormula.realize_bot hdom

/-- Every functional `ω-NMT`-definable relation over finite alphabets is a regular function
(`ω-DMSOT`-definable). -/
theorem isRegularFunction_of_isFunctionalNMTDefinable {A B : Type u} [Finite A] [Finite B]
    {R : Set (ωSequence A × ωSequence B)} (hR : IsNMTDefinable R) (hfunc : IsFunctionalRel R) :
    IsRegularFunction R :=
  isRegularFunction_of_isFunctionalNBTDefinable ((isNBTDefinable_iff_isNMTDefinable R).mpr hR) hfunc

end UniformizationMain

end Papers.arxiv_1910_09072
