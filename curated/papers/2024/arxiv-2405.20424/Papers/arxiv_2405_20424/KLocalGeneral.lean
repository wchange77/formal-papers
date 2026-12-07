module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Euclidean Maximum Matchings in the Plane---Local to Global", arXiv:2405.20424,
   https://arxiv.org/abs/2405.20424. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20424.Defs

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Lower Bound for `k`-Local Maximum Matchings (Section 2)

Formalizes Section 2 of Biniaz, Maheshwari, and Smid (`arXiv:2405.20424`),
proving Theorem 1: every `k`-local maximum matching (`k ≥ 2`) in a
nonnegative symmetric edge-weighted complete graph is a `(k - 1) / k`-approximation of any global
maximum matching, and hence `μ_k ≥ (k - 1) / k` in the Euclidean plane (`μ_2 ≥ 1 / 2`,
`μ_3 ≥ 2 / 3`).

## Main results

* `Papers.arxiv_2405_20424.k_local_max_approx`: Theorem 1 (`k-local-thr`) for general
  nonnegative symmetric edge-weighted complete graphs.
* `Papers.arxiv_2405_20424.k_local_max_approx_euclidean`: Euclidean specialization.
* `Papers.arxiv_2405_20424.muRatio_ge_sub_one_div`: `((k - 1 : ℝ) / k) ≤ muRatio k` for `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2405_20424

section CycleHelpers

private lemma perm_inv_self {V : Type*} (M : TauCeti.PerfectMatching V) :
    M.val⁻¹ = M.val :=
  inv_eq_iff_mul_eq_one.mpr (by ext y; simp)

private lemma perm_conj_matching {V : Type*} (M Mstar : TauCeti.PerfectMatching V) (x : V) :
    M.val ((Mstar.val * M.val) x) = (Mstar.val * M.val)⁻¹ (M.val x) := by
  simp [Equiv.Perm.mul_apply, mul_inv_rev, perm_inv_self M, perm_inv_self Mstar]

private lemma perm_zpow_conj_matching {V : Type*} (M Mstar : TauCeti.PerfectMatching V)
    (n : ℤ) (x : V) :
    M.val (((Mstar.val * M.val) ^ n) x) = ((Mstar.val * M.val) ^ (-n)) (M.val x) := by
  let σ : Equiv.Perm V := Mstar.val * M.val
  have hconj : M.val * σ * M.val = σ⁻¹ := by
    ext y
    simp only [Equiv.Perm.mul_apply]
    simpa [σ, M.apply_apply] using perm_conj_matching M Mstar (M.val y)
  have hMinv : M.val⁻¹ = M.val := perm_inv_self M
  have hzpow : M.val * σ ^ n * M.val = σ ^ (-n) := by
    calc M.val * σ ^ n * M.val
        = M.val * σ ^ n * M.val⁻¹ := by rw [hMinv]
      _ = (M.val * σ * M.val⁻¹) ^ n := conj_zpow.symm
      _ = (σ⁻¹) ^ n := by rw [hMinv, hconj]
      _ = σ ^ (-n) := by rw [inv_zpow, zpow_neg]
  have happly := congrArg (fun p : Equiv.Perm V ↦ p (M.val x)) hzpow
  simpa [Equiv.Perm.mul_apply, M.apply_apply] using happly

private lemma perm_pow_ne_matching {V : Type*} (M Mstar : TauCeti.PerfectMatching V)
    (n : ℕ) (x : V) :
    M.val x ≠ ((Mstar.val * M.val) ^ n) x := by
  intro h
  let σ : Equiv.Perm V := Mstar.val * M.val
  rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · let z : V := (σ ^ (q : ℤ)) x
    have hMz : M.val z = z := by
      have h1 := perm_zpow_conj_matching M Mstar (q : ℤ) x
      change M.val z = (σ ^ (-(q : ℤ))) (M.val x) at h1
      rw [h1, h, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      have hexp : -(q : ℤ) + (n : ℤ) = (q : ℤ) := by omega
      rw [hexp]
    exact M.apply_ne z hMz
  · let z : V := (σ ^ (q : ℤ)) x
    have hMz : M.val z = σ z := by
      have h1 := perm_zpow_conj_matching M Mstar (q : ℤ) x
      change M.val z = (σ ^ (-(q : ℤ))) (M.val x) at h1
      rw [h1, h, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      have hexp : -(q : ℤ) + (n : ℤ) = 1 + (q : ℤ) := by omega
      rw [hexp, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    have hfix : Mstar.val (M.val z) = M.val z := by
      simpa [σ, Equiv.Perm.mul_apply] using hMz.symm
    exact Mstar.apply_ne (M.val z) hfix

private lemma mem_periodicPts_perm {V : Type*} [Finite V] (σ : Equiv.Perm V) (x : V) :
    x ∈ Function.periodicPts σ := by
  refine Function.mem_periodicPts.mpr ⟨orderOf σ, orderOf_pos σ, ?_⟩
  simp [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]

private lemma minimalPeriod_perm_pos {V : Type*} [Finite V] (σ : Equiv.Perm V) (x : V) :
    0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ x)

private lemma minimalPeriod_perm_apply {V : Type*} [Finite V] (σ : Equiv.Perm V) (x : V) :
    Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x :=
  Function.minimalPeriod_apply (mem_periodicPts_perm σ x)

private lemma minimalPeriod_perm_matching {V : Type*} [Finite V]
    (M Mstar : TauCeti.PerfectMatching V) (x : V) :
    Function.minimalPeriod (Mstar.val * M.val) (M.val x) =
      Function.minimalPeriod (Mstar.val * M.val) x := by
  let σ : Equiv.Perm V := Mstar.val * M.val
  have hper : ∀ n : ℕ, Function.IsPeriodicPt σ n (M.val x) ↔ Function.IsPeriodicPt σ n x := by
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt]
    have h1 : ∀ y, (σ ^[n]) y = (σ ^ n) y := fun y ↦ by rw [Equiv.Perm.iterate_eq_pow]
    rw [h1, h1]
    constructor
    · intro h
      have h2 : M.val ((σ ^ (-(n : ℤ))) x) = (σ ^ (n : ℤ)) (M.val x) := by
        simpa using perm_zpow_conj_matching M Mstar (-(n : ℤ)) x
      have hn : (σ ^ (n : ℤ)) (M.val x) = M.val x := by simpa using h
      rw [hn] at h2
      have h5 : (σ ^ (-(n : ℤ))) x = x := M.val.injective h2
      calc (σ ^ n) x = (σ ^ (n : ℤ)) x := by rw [zpow_natCast]
        _ = (σ ^ (n : ℤ)) ((σ ^ (-(n : ℤ))) x) := by rw [h5]
        _ = x := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
    · intro h
      have h2 : M.val ((σ ^ (n : ℤ)) x) = (σ ^ (-(n : ℤ))) (M.val x) :=
        perm_zpow_conj_matching M Mstar (n : ℤ) x
      have hn : (σ ^ (n : ℤ)) x = x := by simpa using h
      rw [hn] at h2
      calc (σ ^ n) (M.val x) = (σ ^ (n : ℤ)) (M.val x) := by rw [zpow_natCast]
        _ = (σ ^ (n : ℤ)) ((σ ^ (-(n : ℤ))) (M.val x)) := by rw [← h2]
        _ = M.val x := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
  have hpos1 : 0 < Function.minimalPeriod σ (M.val x) := minimalPeriod_perm_pos σ (M.val x)
  have hpos2 : 0 < Function.minimalPeriod σ x := minimalPeriod_perm_pos σ x
  apply le_antisymm
  · exact ((hper _).mpr (Function.isPeriodicPt_minimalPeriod σ x)).minimalPeriod_le hpos2
  · exact ((hper _).mp (Function.isPeriodicPt_minimalPeriod σ (M.val x))).minimalPeriod_le hpos1

private lemma injOn_pow_lt_minimalPeriod {V : Type*} (σ : Equiv.Perm V) (x : V) {m : ℕ}
    (hm : m ≤ Function.minimalPeriod σ x) :
    Function.Injective (fun i : Fin m ↦ (σ ^ i.1) x) := by
  intro i j hij
  have hij' : (σ ^[i.1]) x = (σ ^[j.1]) x := by
    simpa [Equiv.Perm.iterate_eq_pow] using hij
  have h := Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (lt_of_lt_of_le i.2 hm) (lt_of_lt_of_le j.2 hm)
  exact Fin.ext (h.mp hij')

/-- Given a starting vertex `x` and length `m ≤ minimalPeriod (M* ∘ M) x`, the `2m` vertices
`σ^i x` and `M(σ^i x)` (`i < m`) are all distinct and form an `M`-invariant set of size `2m`. -/
private lemma window_embedding {V : Type*} (M Mstar : TauCeti.PerfectMatching V) (x : V) {m : ℕ}
    (hm : m ≤ Function.minimalPeriod (Mstar.val * M.val) x) :
    Function.Injective (fun p : Fin m ⊕ Fin m ↦
      match p with
      | .inl i => ((Mstar.val * M.val) ^ i.1) x
      | .inr i => M.val (((Mstar.val * M.val) ^ i.1) x)) := by
  let σ : Equiv.Perm V := Mstar.val * M.val
  have hinj := injOn_pow_lt_minimalPeriod σ x hm
  have hdisj : ∀ i j : Fin m, (σ ^ i.1) x ≠ M.val ((σ ^ j.1) x) := by
    intro i j h
    have h1 : M.val ((σ ^ i.1) x) = (σ ^ j.1) x := by
      rw [h, M.apply_apply]
    have h2 : M.val ((σ ^ i.1) x) = (σ ^ (-(i.1 : ℤ))) (M.val x) := by
      simpa using perm_zpow_conj_matching M Mstar (i.1 : ℤ) x
    rw [h2] at h1
    have h3 : M.val x = (σ ^ (i.1 + j.1)) x := by
      calc M.val x = (σ ^ (i.1 : ℤ)) ((σ ^ (-(i.1 : ℤ))) (M.val x)) := by
            rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
        _ = (σ ^ (i.1 : ℤ)) ((σ ^ (j.1 : ℤ)) x) := by rw [h1, ← zpow_natCast]
        _ = (σ ^ (i.1 + j.1)) x := by
            rw [← Equiv.Perm.mul_apply, ← zpow_add, ← Nat.cast_add, zpow_natCast]
    exact perm_pow_ne_matching M Mstar (i.1 + j.1) x h3
  intro p q hpq
  cases p with
  | inl i =>
    cases q with
    | inl j => exact congrArg Sum.inl (hinj hpq)
    | inr j => exact False.elim (hdisj i j hpq)
  | inr i =>
    cases q with
    | inl j => exact False.elim (hdisj j i hpq.symm)
    | inr j => exact congrArg Sum.inr (hinj (M.val.injective hpq))

private def finPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.1 = 0 then n - 1 else i.1 - 1, by have := i.2; split_ifs <;> omega⟩

private def finNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.1 + 1 = n then 0 else i.1 + 1, by have := i.2; split_ifs <;> omega⟩

private lemma finPrev_finNext {n : ℕ} (i : Fin n) : finPrev (finNext i) = i := by
  ext
  dsimp [finPrev, finNext]
  have := i.2
  by_cases h1 : i.1 + 1 = n
  · simp [h1]; omega
  · simp [h1]

private lemma finNext_finPrev {n : ℕ} (i : Fin n) : finNext (finPrev i) = i := by
  ext
  dsimp [finPrev, finNext]
  have := i.2
  by_cases h1 : i.1 = 0
  · have h2 : n - 1 + 1 = n := by omega
    simp [h1, h2]
  · have h2 : i.1 - 1 + 1 ≠ n := by omega
    simp [h1, h2]
    omega

/-- Local inequality on a window of `k` edges of `M` when `k < minimalPeriod (M* ∘ M) x`. -/
private lemma window_long_ineq {V : Type*} [Fintype V] {w : V → V → ℝ}
    (hw_symm : ∀ u v, w u v = w v u) (hw_nonneg : ∀ u v, 0 ≤ w u v) {k : ℕ} (hk : 2 ≤ k)
    {M Mstar : TauCeti.PerfectMatching V} (hM : IsKLocalMaxMatching w k M)
    (x : V) (hL : k < Function.minimalPeriod (Mstar.val * M.val) x) :
    ∑ i ∈ Finset.range (k - 1),
        w (M.val (((Mstar.val * M.val) ^ i) x))
          (Mstar.val (M.val (((Mstar.val * M.val) ^ i) x))) ≤
      ∑ i ∈ Finset.range k,
        w (((Mstar.val * M.val) ^ i) x) (M.val (((Mstar.val * M.val) ^ i) x)) := by
  classical
  let σ : Equiv.Perm V := Mstar.val * M.val
  let f : Fin k ⊕ Fin k → V := fun p ↦ match p with
    | .inl i => (σ ^ i.1) x
    | .inr i => M.val ((σ ^ i.1) x)
  have hf_inj : Function.Injective f := window_embedding M Mstar x (le_of_lt hL)
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = 2 * k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
    omega
  have hSinv : IsMatchingInvariant M S := by
    rw [isMatchingInvariant_iff]
    intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    cases p with
    | inl i =>
      exact Finset.mem_image.mpr ⟨.inr i, Finset.mem_univ _, rfl⟩
    | inr i =>
      exact Finset.mem_image.mpr ⟨.inl i, Finset.mem_univ _, by simp [f, M.apply_apply]⟩
  let e : Fin k ⊕ Fin k ≃ S :=
    Equiv.ofBijective (fun p ↦ ⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p)⟩)
      ⟨fun p q h ↦ hf_inj (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨p, rfl⟩⟩
  have he_val : ∀ p, (e p).1 = f p := fun _ ↦ rfl
  let step : Fin k ⊕ Fin k → Fin k ⊕ Fin k := fun p ↦ match p with
    | .inl i => .inr (finPrev i)
    | .inr i => .inl (finNext i)
  have hstep_inv : Function.Involutive step := by
    intro p
    cases p with
    | inl i => exact congrArg Sum.inl (finNext_finPrev i)
    | inr i => exact congrArg Sum.inr (finPrev_finNext i)
  have hstep_ne : ∀ p, step p ≠ p := by
    intro p
    cases p <;> simp [step]
  let N : TauCeti.PerfectMatching S :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun y ↦ e (step (e.symm y)))
      (fun y ↦ by simp [hstep_inv (e.symm y)])
      (fun y h ↦ hstep_ne (e.symm y) (e.injective (by simpa using h)))
  have hmax : matchingWeight (fun u v : S ↦ w u.1 v.1) N ≤
      matchingWeight (fun u v : S ↦ w u.1 v.1) (restrictMatching M S hSinv) :=
    (isGlobalMaxMatching_iff.mp (hM.local_max hSinv hScard)) N
  have h2max : ∑ y : S, w y.1 (N.val y).1 ≤
      ∑ y : S, w y.1 ((restrictMatching M S hSinv).val y).1 := by
    have h1 := two_mul_matchingWeight (fun u v : S ↦ w u.1 v.1) N
    have h2 := two_mul_matchingWeight (fun u v : S ↦ w u.1 v.1) (restrictMatching M S hSinv)
    linarith
  have hsumM : ∑ y : S, w y.1 ((restrictMatching M S hSinv).val y).1 =
      2 * ∑ i : Fin k, w ((σ ^ i.1) x) (M.val ((σ ^ i.1) x)) := by
    rw [← Fintype.sum_equiv e (fun p ↦ w (f p) (M.val (f p))) _ (fun p ↦ by
      rw [restrictMatching_val, he_val])]
    rw [Fintype.sum_sum_type]
    have hR : ∑ i : Fin k, w (M.val ((σ ^ i.1) x)) (M.val (M.val ((σ ^ i.1) x))) =
        ∑ i : Fin k, w ((σ ^ i.1) x) (M.val ((σ ^ i.1) x)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [M.apply_apply, hw_symm]
    simpa [f, two_mul] using
      congrArg (fun t ↦ (∑ i : Fin k, w ((σ ^ i.1) x) (M.val ((σ ^ i.1) x))) + t) hR
  have hsumN : ∑ y : S, w y.1 (N.val y).1 =
      2 * ∑ i : Fin k, w (f (.inr i)) (f (step (.inr i))) := by
    have hNval : ∀ p, (N.val (e p)).1 = f (step p) := fun p ↦ by
      have h := TauCeti.PerfectMatching.ofInvolutive_apply
        (f := fun y ↦ e (step (e.symm y)))
        (fun y ↦ by simp [hstep_inv (e.symm y)])
        (fun y h ↦ hstep_ne (e.symm y) (e.injective (by simpa using h))) (e p)
      have h' : N.val (e p) = e (step p) := by simpa [N] using h
      rw [h', he_val]
    rw [← Fintype.sum_equiv e (fun p ↦ w (f p) (f (step p))) _ (fun p ↦ by
      rw [he_val, hNval])]
    rw [Fintype.sum_sum_type]
    let rot : Fin k ≃ Fin k :=
      { toFun := finPrev
        invFun := finNext
        left_inv := finNext_finPrev
        right_inv := finPrev_finNext }
    have hLsum : ∑ i : Fin k, w (f (.inl i)) (f (step (.inl i))) =
        ∑ j : Fin k, w (f (.inr j)) (f (step (.inr j))) := by
      refine Fintype.sum_equiv rot _ _ fun i ↦ ?_
      have hstep_rot : step (.inr (rot i)) = .inl i := congrArg Sum.inl (finNext_finPrev i)
      rw [hstep_rot, hw_symm]
      rfl
    rw [hLsum, two_mul]
  have hdrop : ∑ i ∈ Finset.range (k - 1),
      w (M.val ((σ ^ i) x)) (Mstar.val (M.val ((σ ^ i) x))) ≤
      ∑ i : Fin k, w (f (.inr i)) (f (step (.inr i))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hsplit : ∑ i : Fin k, w (f (.inr i)) (f (step (.inr i))) =
        (∑ i : Fin (k - 1), w (f (.inr ⟨i.1, by omega⟩)) (f (step (.inr ⟨i.1, by omega⟩)))) +
          w (f (.inr ⟨k - 1, by omega⟩)) (f (step (.inr ⟨k - 1, by omega⟩))) := by
      have hk1 : (k - 1) + 1 = k := by omega
      let ek : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk1
      rw [← Fintype.sum_equiv ek (fun j ↦ w (f (.inr (ek j))) (f (step (.inr (ek j))))) _
        (fun _ ↦ rfl), Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    have hnonneg_last : 0 ≤ w (f (.inr ⟨k - 1, by omega⟩)) (f (step (.inr ⟨k - 1, by omega⟩))) :=
      hw_nonneg _ _
    have hmatch : ∑ i : Fin (k - 1), w (M.val ((σ ^ i.1) x)) (Mstar.val (M.val ((σ ^ i.1) x))) =
        ∑ i : Fin (k - 1), w (f (.inr ⟨i.1, by omega⟩)) (f (step (.inr ⟨i.1, by omega⟩))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 + 1 ≠ k := by omega
      have hpow : (σ ^ (i.1 + 1)) x = Mstar.val (M.val ((σ ^ i.1) x)) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
      simp [f, step, finNext, hi, hpow]
    linarith
  have hsumM_range : ∑ i ∈ Finset.range k, w ((σ ^ i) x) (M.val ((σ ^ i) x)) =
      ∑ i : Fin k, w ((σ ^ i.1) x) (M.val ((σ ^ i.1) x)) :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ w ((σ ^ i) x) (M.val ((σ ^ i) x))) k).symm
  linarith

/-- Local inequality on a full `σ`-cycle of length `m ≤ k`. -/
private lemma window_short_ineq {V : Type*} [Fintype V] {w : V → V → ℝ}
    (hw_symm : ∀ u v, w u v = w v u) {k m : ℕ} (hmk : m ≤ k)
    {M Mstar : TauCeti.PerfectMatching V} (hM : IsKLocalMaxMatching w k M)
    (x : V) (hL : Function.minimalPeriod (Mstar.val * M.val) x = m) :
    ∑ i ∈ Finset.range m,
        w (M.val (((Mstar.val * M.val) ^ i) x))
          (Mstar.val (M.val (((Mstar.val * M.val) ^ i) x))) ≤
      ∑ i ∈ Finset.range m,
        w (((Mstar.val * M.val) ^ i) x) (M.val (((Mstar.val * M.val) ^ i) x)) := by
  classical
  let σ : Equiv.Perm V := Mstar.val * M.val
  have hm_pos : 0 < m := hL ▸ minimalPeriod_perm_pos σ x
  have hpow_m : (σ ^ m) x = x := by
    have h := Function.isPeriodicPt_minimalPeriod σ x
    rw [hL, Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow] at h
    exact h
  let f : Fin m ⊕ Fin m → V := fun p ↦ match p with
    | .inl i => (σ ^ i.1) x
    | .inr i => M.val ((σ ^ i.1) x)
  have hf_inj : Function.Injective f := window_embedding M Mstar x (le_of_eq hL.symm)
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = 2 * m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
    omega
  have hSinv : IsMatchingInvariant M S := by
    rw [isMatchingInvariant_iff]
    intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    cases p with
    | inl i => exact Finset.mem_image.mpr ⟨.inr i, Finset.mem_univ _, rfl⟩
    | inr i => exact Finset.mem_image.mpr ⟨.inl i, Finset.mem_univ _, by simp [f, M.apply_apply]⟩
  let e : Fin m ⊕ Fin m ≃ S :=
    Equiv.ofBijective (fun p ↦ ⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p)⟩)
      ⟨fun p q h ↦ hf_inj (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨p, rfl⟩⟩
  have he_val : ∀ p, (e p).1 = f p := fun _ ↦ rfl
  let step : Fin m ⊕ Fin m → Fin m ⊕ Fin m := fun p ↦ match p with
    | .inl i => .inr (finPrev i)
    | .inr i => .inl (finNext i)
  have hstep_inv : Function.Involutive step := by
    intro p
    cases p with
    | inl i => exact congrArg Sum.inl (finNext_finPrev i)
    | inr i => exact congrArg Sum.inr (finPrev_finNext i)
  have hstep_ne : ∀ p, step p ≠ p := by
    intro p; cases p <;> simp [step]
  let N : TauCeti.PerfectMatching S :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun y ↦ e (step (e.symm y)))
      (fun y ↦ by simp [hstep_inv (e.symm y)])
      (fun y h ↦ hstep_ne (e.symm y) (e.injective (by simpa using h)))
  have hmax : matchingWeight (fun u v : S ↦ w u.1 v.1) N ≤
      matchingWeight (fun u v : S ↦ w u.1 v.1) (restrictMatching M S hSinv) :=
    (isGlobalMaxMatching_iff.mp ((hM.le hmk).local_max hSinv hScard)) N
  have h2max : ∑ y : S, w y.1 (N.val y).1 ≤
      ∑ y : S, w y.1 ((restrictMatching M S hSinv).val y).1 := by
    have h1 := two_mul_matchingWeight (fun u v : S ↦ w u.1 v.1) N
    have h2 := two_mul_matchingWeight (fun u v : S ↦ w u.1 v.1) (restrictMatching M S hSinv)
    linarith
  have hsumM : ∑ y : S, w y.1 ((restrictMatching M S hSinv).val y).1 =
      2 * ∑ i : Fin m, w ((σ ^ i.1) x) (M.val ((σ ^ i.1) x)) := by
    rw [← Fintype.sum_equiv e (fun p ↦ w (f p) (M.val (f p))) _ (fun p ↦ by
      rw [restrictMatching_val, he_val])]
    rw [Fintype.sum_sum_type]
    have hR : ∑ i : Fin m, w (M.val ((σ ^ i.1) x)) (M.val (M.val ((σ ^ i.1) x))) =
        ∑ i : Fin m, w ((σ ^ i.1) x) (M.val ((σ ^ i.1) x)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [M.apply_apply, hw_symm]
    simpa [f, two_mul] using
      congrArg (fun t ↦ (∑ i : Fin m, w ((σ ^ i.1) x) (M.val ((σ ^ i.1) x))) + t) hR
  have hsumN : ∑ y : S, w y.1 (N.val y).1 =
      2 * ∑ i : Fin m, w (M.val ((σ ^ i.1) x)) (Mstar.val (M.val ((σ ^ i.1) x))) := by
    have hNval : ∀ p, (N.val (e p)).1 = f (step p) := fun p ↦ by
      have h := TauCeti.PerfectMatching.ofInvolutive_apply
        (f := fun y ↦ e (step (e.symm y)))
        (fun y ↦ by simp [hstep_inv (e.symm y)])
        (fun y h ↦ hstep_ne (e.symm y) (e.injective (by simpa using h))) (e p)
      have h' : N.val (e p) = e (step p) := by simpa [N] using h
      rw [h', he_val]
    rw [← Fintype.sum_equiv e (fun p ↦ w (f p) (f (step p))) _ (fun p ↦ by
      rw [he_val, hNval])]
    rw [Fintype.sum_sum_type]
    let rot : Fin m ≃ Fin m :=
      { toFun := finPrev
        invFun := finNext
        left_inv := finNext_finPrev
        right_inv := finPrev_finNext }
    have hLsum : ∑ i : Fin m, w (f (.inl i)) (f (step (.inl i))) =
        ∑ j : Fin m, w (f (.inr j)) (f (step (.inr j))) := by
      refine Fintype.sum_equiv rot _ _ fun i ↦ ?_
      have hstep_rot : step (.inr (rot i)) = .inl i := congrArg Sum.inl (finNext_finPrev i)
      rw [hstep_rot, hw_symm]
      rfl
    rw [hLsum, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep_eq : f (step (.inr i)) = Mstar.val (M.val ((σ ^ i.1) x)) := by
      dsimp [f, step, finNext]
      split_ifs with hi
      · rw [pow_zero]
        have hsucc : (σ ^ (i.1 + 1)) x = Mstar.val (M.val ((σ ^ i.1) x)) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
          rfl
        rw [hi] at hsucc
        exact hpow_m.symm.trans hsucc
      · rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
    rw [hstep_eq]
  have h1 : ∑ i ∈ Finset.range m, w (M.val ((σ ^ i) x)) (Mstar.val (M.val ((σ ^ i) x))) =
      ∑ i : Fin m, w (M.val ((σ ^ i.1) x)) (Mstar.val (M.val ((σ ^ i.1) x))) :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ w (M.val ((σ ^ i) x)) (Mstar.val (M.val ((σ ^ i) x))))
      m).symm
  have h2 : ∑ i ∈ Finset.range m, w ((σ ^ i) x) (M.val ((σ ^ i) x)) =
      ∑ i : Fin m, w ((σ ^ i.1) x) (M.val ((σ ^ i.1) x)) :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ w ((σ ^ i) x) (M.val ((σ ^ i) x))) m).symm
  linarith

private lemma sum_perm_invariant {V : Type*} {S : Finset V} (σ : Equiv.Perm V)
    (hS : ∀ x ∈ S, σ x ∈ S) (g : V → ℝ) :
    ∑ x ∈ S, g (σ x) = ∑ x ∈ S, g x := by
  classical
  have himg : S.image σ = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hS x hx
    · rw [Finset.card_image_of_injective S σ.injective]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]

private lemma sum_perm_pow_invariant {V : Type*} {S : Finset V} (σ : Equiv.Perm V)
    (hS : ∀ x ∈ S, σ x ∈ S) (n : ℕ) (g : V → ℝ) :
    ∑ x ∈ S, g ((σ ^ n) x) = ∑ x ∈ S, g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrew : ∀ x, (σ ^ (n + 1)) x = (σ ^ n) (σ x) := fun x ↦ by
      rw [pow_succ, Equiv.Perm.mul_apply]
    simp_rw [hrew]
    rw [sum_perm_invariant σ hS (fun y ↦ g ((σ ^ n) y)), ih]

end CycleHelpers

/-- **Theorem 1 (`\label{k-local-thr}`, `main.tex:123-126`)**: For any `k ≥ 2`, every `k`-local
maximum matching `M` on a nonnegative symmetric edge-weighted complete graph is a
`(k - 1) / k`-approximation of any global maximum matching `M*` (in fact, of every perfect
matching `M*`). -/
theorem k_local_max_approx {V : Type*} [Fintype V] {w : V → V → ℝ}
    (hw_symm : ∀ u v, w u v = w v u) (hw_nonneg : ∀ u v, 0 ≤ w u v)
    {k : ℕ} (hk : 2 ≤ k) {M Mstar : TauCeti.PerfectMatching V}
    (hM : IsKLocalMaxMatching w k M) :
    ((k - 1 : ℝ) / k) * matchingWeight w Mstar ≤ matchingWeight w M := by
  classical
  let σ : Equiv.Perm V := Mstar.val * M.val
  let Vshort : Finset V := Finset.univ.filter fun x ↦ Function.minimalPeriod σ x ≤ k
  let Vlong : Finset V := Finset.univ.filter fun x ↦ k < Function.minimalPeriod σ x
  have hdisj : Disjoint Vshort Vlong := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : Function.minimalPeriod σ x ≤ k := (Finset.mem_filter.mp hx1).2
    have h2 : k < Function.minimalPeriod σ x := (Finset.mem_filter.mp hx2).2
    omega
  have hunion : Vshort ∪ Vlong = Finset.univ := by
    ext x
    simp only [Vshort, Vlong, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hlong_inv_σ : ∀ x ∈ Vlong, σ x ∈ Vlong := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by rw [minimalPeriod_perm_apply]; exact hx.2⟩
  have hlong_inv_M : ∀ x ∈ Vlong, M.val x ∈ Vlong := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by rw [minimalPeriod_perm_matching]; exact hx.2⟩
  have hlong_ineq : ((k : ℝ) - 1) * ∑ x ∈ Vlong, w x (Mstar.val x) ≤
      (k : ℝ) * ∑ x ∈ Vlong, w x (M.val x) := by
    have hsum : ∑ x ∈ Vlong, ∑ i ∈ Finset.range (k - 1),
        w (M.val ((σ ^ i) x)) (Mstar.val (M.val ((σ ^ i) x))) ≤
        ∑ x ∈ Vlong, ∑ i ∈ Finset.range k, w ((σ ^ i) x) (M.val ((σ ^ i) x)) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      exact window_long_ineq hw_symm hw_nonneg hk hM x (Finset.mem_filter.mp hx).2
    rw [Finset.sum_comm] at hsum
    conv_rhs at hsum => rw [Finset.sum_comm]
    have hLHS : ∑ i ∈ Finset.range (k - 1),
        ∑ x ∈ Vlong, w (M.val ((σ ^ i) x)) (Mstar.val (M.val ((σ ^ i) x))) =
        ((k : ℝ) - 1) * ∑ x ∈ Vlong, w x (Mstar.val x) := by
      have hinner : ∀ i ∈ Finset.range (k - 1),
          ∑ x ∈ Vlong, w (M.val ((σ ^ i) x)) (Mstar.val (M.val ((σ ^ i) x))) =
          ∑ x ∈ Vlong, w x (Mstar.val x) := fun i _ ↦ by
        rw [sum_perm_pow_invariant σ hlong_inv_σ i (fun y ↦ w (M.val y) (Mstar.val (M.val y)))]
        exact sum_perm_invariant M.val hlong_inv_M (fun y ↦ w y (Mstar.val y))
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hk1]
    have hRHS : ∑ i ∈ Finset.range k, ∑ x ∈ Vlong, w ((σ ^ i) x) (M.val ((σ ^ i) x)) =
        (k : ℝ) * ∑ x ∈ Vlong, w x (M.val x) := by
      have hinner : ∀ i ∈ Finset.range k,
          ∑ x ∈ Vlong, w ((σ ^ i) x) (M.val ((σ ^ i) x)) =
          ∑ x ∈ Vlong, w x (M.val x) := fun i _ ↦
        sum_perm_pow_invariant σ hlong_inv_σ i (fun y ↦ w y (M.val y))
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hLHS, hRHS] at hsum
    exact hsum
  have hshort_ineq : ∑ x ∈ Vshort, w x (Mstar.val x) ≤ ∑ x ∈ Vshort, w x (M.val x) := by
    have hmaps : ∀ x ∈ Vshort, Function.minimalPeriod σ x ∈ Finset.Icc 1 k := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨minimalPeriod_perm_pos σ x, (Finset.mem_filter.mp hx).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x ↦ w x (Mstar.val x)),
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun x ↦ w x (M.val x))]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
    let Vm : Finset V := Vshort.filter fun x ↦ Function.minimalPeriod σ x = m
    have hVm_inv_σ : ∀ x ∈ Vm, σ x ∈ Vm := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hx1 : Function.minimalPeriod σ x ≤ k := (Finset.mem_filter.mp hx.1).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [minimalPeriod_perm_apply]; exact hx1
      · rw [minimalPeriod_perm_apply]; exact hx.2
    have hVm_inv_M : ∀ x ∈ Vm, M.val x ∈ Vm := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hx1 : Function.minimalPeriod σ x ≤ k := (Finset.mem_filter.mp hx.1).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [minimalPeriod_perm_matching]; exact hx1
      · rw [minimalPeriod_perm_matching]; exact hx.2
    have hsum_m : ∑ x ∈ Vm, ∑ i ∈ Finset.range m,
        w (M.val ((σ ^ i) x)) (Mstar.val (M.val ((σ ^ i) x))) ≤
        ∑ x ∈ Vm, ∑ i ∈ Finset.range m, w ((σ ^ i) x) (M.val ((σ ^ i) x)) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      exact window_short_ineq hw_symm hmk hM x (Finset.mem_filter.mp hx).2
    rw [Finset.sum_comm] at hsum_m
    conv_rhs at hsum_m => rw [Finset.sum_comm]
    have hLHS : ∑ i ∈ Finset.range m,
        ∑ x ∈ Vm, w (M.val ((σ ^ i) x)) (Mstar.val (M.val ((σ ^ i) x))) =
        (m : ℝ) * ∑ x ∈ Vm, w x (Mstar.val x) := by
      have hinner : ∀ i ∈ Finset.range m,
          ∑ x ∈ Vm, w (M.val ((σ ^ i) x)) (Mstar.val (M.val ((σ ^ i) x))) =
          ∑ x ∈ Vm, w x (Mstar.val x) := fun i _ ↦ by
        rw [sum_perm_pow_invariant σ hVm_inv_σ i (fun y ↦ w (M.val y) (Mstar.val (M.val y)))]
        exact sum_perm_invariant M.val hVm_inv_M (fun y ↦ w y (Mstar.val y))
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hRHS : ∑ i ∈ Finset.range m, ∑ x ∈ Vm, w ((σ ^ i) x) (M.val ((σ ^ i) x)) =
        (m : ℝ) * ∑ x ∈ Vm, w x (M.val x) := by
      have hinner : ∀ i ∈ Finset.range m,
          ∑ x ∈ Vm, w ((σ ^ i) x) (M.val ((σ ^ i) x)) =
          ∑ x ∈ Vm, w x (M.val x) := fun i _ ↦
        sum_perm_pow_invariant σ hVm_inv_σ i (fun y ↦ w y (M.val y))
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hLHS, hRHS] at hsum_m
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    exact le_of_mul_le_mul_left hsum_m hm_pos
  have hshort_nonneg : 0 ≤ ∑ x ∈ Vshort, w x (Mstar.val x) :=
    Finset.sum_nonneg fun x _ ↦ hw_nonneg x (Mstar.val x)
  have hshort_scaled : ((k : ℝ) - 1) * ∑ x ∈ Vshort, w x (Mstar.val x) ≤
      (k : ℝ) * ∑ x ∈ Vshort, w x (M.val x) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    nlinarith
  have htotal_star : ∑ x : V, w x (Mstar.val x) =
      (∑ x ∈ Vshort, w x (Mstar.val x)) + ∑ x ∈ Vlong, w x (Mstar.val x) := by
    rw [← Finset.sum_union hdisj, hunion]
  have htotal_M : ∑ x : V, w x (M.val x) =
      (∑ x ∈ Vshort, w x (M.val x)) + ∑ x ∈ Vlong, w x (M.val x) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hcomb : ((k : ℝ) - 1) * ∑ x : V, w x (Mstar.val x) ≤
      (k : ℝ) * ∑ x : V, w x (M.val x) := by
    rw [htotal_star, htotal_M]
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [matchingWeight_eq, matchingWeight_eq, div_mul_eq_mul_div, div_le_iff₀ hk_pos]
  linarith

/-- Euclidean specialization of Theorem 1: every `k`-local Euclidean
maximum matching (`k ≥ 2`) is a `(k - 1) / k`-approximation of a global Euclidean maximum
matching. -/
theorem k_local_max_approx_euclidean {P : Finset Plane} {k : ℕ} (hk : 2 ≤ k)
    {M Mstar : TauCeti.PerfectMatching P}
    (hM : IsKLocalMaxMatching (euclideanWeight P) k M) :
    ((k - 1 : ℝ) / k) * euclideanMatchingWeight Mstar ≤ euclideanMatchingWeight M := by
  rw [euclideanMatchingWeight_eq, euclideanMatchingWeight_eq]
  exact k_local_max_approx (euclideanWeight_symm P) (euclideanWeight_nonneg P) hk hM

/-- General lower bound on `μ_k`: `((k - 1 : ℝ) / k) ≤ muRatio k` for all `k ≥ 2`
(`main.tex:80, 142`). -/
theorem muRatio_ge_sub_one_div {k : ℕ} (hk : 2 ≤ k) :
    ((k - 1 : ℝ) / k) ≤ muRatio k :=
  le_muRatio_of_forall (by omega) fun _ _ _ hM _ ↦ k_local_max_approx_euclidean hk hM

/-- Implied general lower bound `1 / 2 ≤ μ_2` (`main.tex:142`). -/
theorem muRatio_two_ge_half : (1 / 2 : ℝ) ≤ muRatio 2 := by
  have h := muRatio_ge_sub_one_div (k := 2) le_rfl
  norm_num at h
  linarith

/-- Implied general lower bound `2 / 3 ≤ μ_3` (`main.tex:142`). -/
theorem muRatio_three_ge_two_thirds : (2 / 3 : ℝ) ≤ muRatio 3 := by
  have h := muRatio_ge_sub_one_div (k := 3) (by omega)
  norm_num at h
  linarith

end Papers.arxiv_2405_20424
