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

/-!
# MSO Letter Substitution and Infinite-Output Enforcement for `ω-NBT`

This module provides two reusable building blocks:

## Main definitions

* `OmegaMSOFormula.substLetter`: pulls back an MSO formula over `C` along unary MSO letter
  predicates over `A`.
* `nextNonempty` and `outputGrew`: finite-state tracking of nonempty variables and strict output
  growth along append-only variable updates.
* `OmegaNBT.enforceInfOutput`: augments any `ω-NBT` with a finite `Finset X × Fin 3` monitor so
  that *every* accepting run produces an infinite converged output ω-string, preserving `T.rel`.

## Main results

* `realize_substLetter`: semantic correctness of letter-by-letter MSO substitution.
* `OmegaNBT.enforceInfOutput_acceptsRun_converges` and `OmegaNBT.enforceInfOutput_rel`.
-/

public section

open Filter Set Cslib

namespace Papers.arxiv_1910_09072

universe u

/-! ### Letter-by-Letter MSO Substitution -/

section SubstLetter

/-- Substitute letter predicates `c(x)` in an MSO formula over `C` by unary MSO formulas
`stepF c` over `A`. -/
def OmegaMSOFormula.substLetter {A C : Type u} (stepF : C → OmegaMSOFormula A 1 0) :
    ∀ {m k : ℕ}, OmegaMSOFormula C m k → OmegaMSOFormula A m k
  | _, _, .letter c x => (stepF c).reindex (fun _ => x) Fin.elim0
  | _, _, .lt x y => .lt x y
  | _, _, .mem x X => .mem x X
  | _, _, .not φ => .not (φ.substLetter stepF)
  | _, _, .and φ ψ => .and (φ.substLetter stepF) (ψ.substLetter stepF)
  | _, _, .or φ ψ => .or (φ.substLetter stepF) (ψ.substLetter stepF)
  | _, _, .ex φ => .ex (φ.substLetter stepF)
  | _, _, .exSet φ => .exSet (φ.substLetter stepF)

theorem realize_substLetter {A C : Type u} (stepF : C → OmegaMSOFormula A 1 0)
    (w : ωSequence A) (u : ωSequence C)
    (hstep : ∀ t c, (stepF c).Realize w ![t] Fin.elim0 ↔ u t = c) :
    ∀ {m k : ℕ} (φ : OmegaMSOFormula C m k) (v : Fin m → ℕ) (V : Fin k → Set ℕ),
      (φ.substLetter stepF).Realize w v V ↔ φ.Realize u v V
  | _, _, .letter c x, v, V => by
    simp only [OmegaMSOFormula.substLetter, OmegaMSOFormula.realize_reindex,
      OmegaMSOFormula.realize_letter]
    have hv : v ∘ (fun _ : Fin 1 => x) = ![v x] := by ext i; fin_cases i; rfl
    have hV : V ∘ (Fin.elim0 : Fin 0 → Fin _) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hv, hV, hstep (v x) c]
  | _, _, .lt _ _, _, _ => Iff.rfl
  | _, _, .mem _ _, _, _ => Iff.rfl
  | _, _, .not φ, v, V => by
    simp only [OmegaMSOFormula.substLetter, OmegaMSOFormula.realize_not]
    exact not_congr (realize_substLetter stepF w u hstep φ v V)
  | _, _, .and φ ψ, v, V => by
    simp only [OmegaMSOFormula.substLetter, OmegaMSOFormula.realize_and]
    exact and_congr (realize_substLetter stepF w u hstep φ v V)
      (realize_substLetter stepF w u hstep ψ v V)
  | _, _, .or φ ψ, v, V => by
    simp only [OmegaMSOFormula.substLetter, OmegaMSOFormula.realize_or]
    exact or_congr (realize_substLetter stepF w u hstep φ v V)
      (realize_substLetter stepF w u hstep ψ v V)
  | _, _, .ex φ, v, V => by
    simp only [OmegaMSOFormula.substLetter, OmegaMSOFormula.realize_ex]
    exact exists_congr fun i => realize_substLetter stepF w u hstep φ (Fin.snoc v i) V
  | _, _, .exSet φ, v, V => by
    simp only [OmegaMSOFormula.substLetter, OmegaMSOFormula.realize_exSet]
    exact exists_congr fun S => realize_substLetter stepF w u hstep φ v (Fin.snoc V S)

end SubstLetter

/-! ### Enforcing Infinite Output in an `ω-NBT` -/

section EnforceInfOutput

variable {A B S X : Type u}

/-- Given the set `ne` of variables currently holding nonempty strings and an update `u`, compute
the set of variables holding nonempty strings after applying `u`. -/
noncomputable def nextNonempty [Fintype X] (ne : Finset X) (u : VarUpdate X B) : Finset X :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun y =>
    (∃ b : B, Sum.inr b ∈ u y) ∨ (∃ x ∈ ne, Sum.inl x ∈ u y)

private theorem mem_nextNonempty_iff [Fintype X] (ne : Finset X) (u : VarUpdate X B) (y : X) :
    y ∈ nextNonempty ne u ↔ (∃ b : B, Sum.inr b ∈ u y) ∨ (∃ x ∈ ne, Sum.inl x ∈ u y) := by
  classical
  simp [nextNonempty]

private theorem evalWord_ne_nil_iff {val : Valuation X B} {l : List (X ⊕ B)} :
    val.evalWord l ≠ [] ↔ (∃ b : B, Sum.inr b ∈ l) ∨ (∃ x : X, val x ≠ [] ∧ Sum.inl x ∈ l) := by
  induction l with
  | nil => simp
  | cons s rest ih =>
    cases s with
    | inl x =>
      simp only [Valuation.evalWord_cons_inl, ne_eq, List.append_eq_nil_iff, not_and_or,
        List.mem_cons, reduceCtorEq, false_or, Sum.inl.injEq]
      rw [← ne_eq, ← ne_eq, ih]
      constructor
      · rintro (hx | (⟨b, hb⟩ | ⟨y, hy, hmem⟩))
        · exact Or.inr ⟨x, hx, Or.inl rfl⟩
        · exact Or.inl ⟨b, hb⟩
        · exact Or.inr ⟨y, hy, Or.inr hmem⟩
      · rintro (⟨b, hb⟩ | ⟨y, hy, rfl | hmem⟩)
        · exact Or.inr (Or.inl ⟨b, hb⟩)
        · exact Or.inl hy
        · exact Or.inr (Or.inr ⟨y, hy, hmem⟩)
    | inr b =>
      simp [Valuation.evalWord_cons_inr]

private theorem runVal_ne_nil_iff [Fintype X] (us : ωSequence (VarUpdate X B)) :
    ∀ (t : ℕ) (x : X),
      runVal us t x ≠ [] ↔
        x ∈ Nat.rec (motive := fun _ => Finset X) ∅
          (fun k acc => nextNonempty acc (us k)) t
  | 0, x => by simp [runVal, Valuation.empty]
  | t + 1, x => by
    simp only [runVal_succ, Valuation.apply, mem_nextNonempty_iff]
    rw [evalWord_ne_nil_iff]
    refine or_congr_right ?_
    constructor
    · rintro ⟨y, hy, hmem⟩
      exact ⟨y, (runVal_ne_nil_iff us t y).mp hy, hmem⟩
    · rintro ⟨y, hy, hmem⟩
      exact ⟨y, (runVal_ne_nil_iff us t y).mpr hy, hmem⟩

/-- Whether applying an `f`-append-only update `u` strictly increases the length of `f`, given
that `ne` is the set of currently nonempty variables. -/
def outputGrew (f : X) (ne : Finset X) (u : VarUpdate X B) : Prop :=
  match u f with
  | Sum.inl _ :: tail => (∃ b : B, Sum.inr b ∈ tail) ∨ (∃ x ∈ ne, Sum.inl x ∈ tail)
  | _ => False

private theorem outputGrew_iff_length_lt [Fintype X] (f : X) (us : ωSequence (VarUpdate X B))
    (t : ℕ) (happ : (us t).IsAppendOnly f) :
    outputGrew f (Nat.rec (motive := fun _ => Finset X) ∅ (fun k acc => nextNonempty acc (us k)) t)
        (us t) ↔
      (runVal us t f).length < (runVal us (t + 1) f).length := by
  rcases happ with ⟨tail, htail⟩
  simp only [outputGrew, htail, runVal_succ, Valuation.apply_var, Valuation.evalWord_cons_inl,
    List.length_append]
  have hpos : (runVal us t f).length < (runVal us t f).length + ((runVal us t).evalWord tail).length
      ↔ (runVal us t).evalWord tail ≠ [] := by
    rw [← List.length_pos_iff]; omega
  rw [hpos, evalWord_ne_nil_iff]
  refine or_congr_right ?_
  constructor
  · rintro ⟨x, hx, hmem⟩
    exact ⟨x, (runVal_ne_nil_iff us t x).mpr hx, hmem⟩
  · rintro ⟨x, hx, hmem⟩
    exact ⟨x, (runVal_ne_nil_iff us t x).mp hx, hmem⟩

/-- Augmented `ω-NBT` whose every accepting run visits `T.accept` infinitely often *and* strictly
grows the output variable `T.outVar` infinitely often. -/
noncomputable def OmegaNBT.enforceInfOutput [Fintype X] (T : OmegaNBT A B S X) :
    OmegaNBT A B (S × Finset X × Fin 3) X where
  init := { p | p.1 ∈ T.init ∧ p.2.1 = ∅ ∧ p.2.2 = 0 }
  updates := T.updates
  trans p a :=
    { q | (q.1, q.2.1) ∈ T.trans p.1 a ∧
      q.2.2.1 = nextNonempty p.2.1 q.1 ∧
      q.2.2.2 =
        if p.2.2 = 0 then (@ite _ (p.1 ∈ T.accept) (Classical.propDecidable _) 1 0)
        else if p.2.2 = 1 then
          (@ite _ (outputGrew T.outVar p.2.1 q.1) (Classical.propDecidable _) 2 1)
        else 0 }
  outVar := T.outVar
  trans_mem_updates p a u q hq := T.trans_mem_updates p.1 a u q.1 hq.1
  copyless := T.copyless
  appendOnly := T.appendOnly
  accept := { p | p.2.2 = 2 }

theorem OmegaNBT.enforceInfOutput_updates_subset [Fintype X] (T : OmegaNBT A B S X) :
    T.enforceInfOutput.updates ⊆ T.updates :=
  Set.Subset.rfl

@[simp]
theorem OmegaNBT.enforceInfOutput_outVar [Fintype X] (T : OmegaNBT A B S X) :
    T.enforceInfOutput.outVar = T.outVar := by
  rfl

theorem OmegaNBT.enforceInfOutput_acceptsRun_converges [Finite S] [Fintype X]
    (T : OmegaNBT A B S X) {w : ωSequence A}
    {ss : ωSequence (S × Finset X × Fin 3)} {us : ωSequence (VarUpdate X B)}
    (hacc : T.enforceInfOutput.AcceptsRun w ss us) :
    T.AcceptsRun w (ss.map Prod.fst) us ∧
      ∃ w' : ωSequence B, ConvergesTo (T.outputSeq us) w' := by
  classical
  have hne_eq : ∀ t : ℕ, (ss t).2.1 =
      Nat.rec (motive := fun _ => Finset X) ∅ (fun k acc => nextNonempty acc (us k)) t := by
    intro t
    induction t with
    | zero => exact hacc.1.start.2.1
    | succ k ih =>
      have hst := hacc.1.step k
      dsimp only [OmegaNBT.enforceInfOutput] at hst
      rw [hst.2.1, ih]
  have hph_step : ∀ t : ℕ, (ss (t + 1)).2.2 =
      if (ss t).2.2 = 0 then (if (ss t).1 ∈ T.accept then 1 else 0)
      else if (ss t).2.2 = 1 then (if outputGrew T.outVar (ss t).2.1 (us t) then 2 else 1)
      else 0 := fun t => (hacc.1.step t).2.2
  have hinf2 : ∀ N : ℕ, ∃ t ≥ N, (ss t).2.2 = 2 := by
    rcases hacc.2 with ⟨p, hpinf, hpacc⟩
    intro N
    obtain ⟨t, ht, hst⟩ := exists_ge_of_mem_infOcc hpinf N
    exact ⟨t, ht, hst.symm ▸ hpacc⟩
  have hbetween : ∀ t₁ t₂ : ℕ, t₁ < t₂ → (ss t₁).2.2 = 0 → (ss t₂).2.2 = 2 →
      (∃ r, t₁ ≤ r ∧ r < t₂ ∧ (ss r).1 ∈ T.accept) ∧
      (∃ r, t₁ ≤ r ∧ r < t₂ ∧ outputGrew T.outVar (ss r).2.1 (us r)) := by
    intro t₁ t₂ hlt h0 h2
    constructor
    · have hmin_ex : ∃ d, (ss (t₁ + d)).2.2 ≠ 0 :=
        ⟨t₂ - t₁, by rw [show t₁ + (t₂ - t₁) = t₂ by omega, h2]; decide⟩
      let d := Nat.find hmin_ex
      have hd_ne : (ss (t₁ + d)).2.2 ≠ 0 := Nat.find_spec hmin_ex
      have hd_pos : 0 < d := by
        by_contra hdz
        have : d = 0 := by omega
        rw [this, Nat.add_zero] at hd_ne
        exact hd_ne h0
      have hd_le : d ≤ t₂ - t₁ :=
        Nat.find_min' hmin_ex (by rw [show t₁ + (t₂ - t₁) = t₂ by omega, h2]; decide)
      have hprev : (ss (t₁ + (d - 1))).2.2 = 0 := by
        by_contra hne
        exact Nat.find_min hmin_ex (by omega : d - 1 < d) hne
      have hst := hph_step (t₁ + (d - 1))
      rw [show t₁ + (d - 1) + 1 = t₁ + d by omega, hprev] at hst
      simp only [↓reduceIte] at hst
      split_ifs at hst with hta
      · exact ⟨t₁ + (d - 1), by omega, by omega, hta⟩
      · exact absurd hst hd_ne
    · have hmin2 : ∃ d, (ss (t₁ + d)).2.2 = 2 :=
        ⟨t₂ - t₁, by rw [show t₁ + (t₂ - t₁) = t₂ by omega]; exact h2⟩
      let d := Nat.find hmin2
      have hd_eq : (ss (t₁ + d)).2.2 = 2 := Nat.find_spec hmin2
      have hd_pos : 0 < d := by
        by_contra hdz
        have : d = 0 := by omega
        rw [this, Nat.add_zero, h0] at hd_eq
        exact absurd hd_eq (by decide)
      have hd_le : d ≤ t₂ - t₁ :=
        Nat.find_min' hmin2 (by rw [show t₁ + (t₂ - t₁) = t₂ by omega]; exact h2)
      have hst := hph_step (t₁ + (d - 1))
      rw [show t₁ + (d - 1) + 1 = t₁ + d by omega, hd_eq] at hst
      split_ifs at hst with h0' hta' h1' hgr
      · exact absurd hst (by decide)
      · exact absurd hst (by decide)
      · exact ⟨t₁ + (d - 1), by omega, by omega, hgr⟩
      · exact absurd hst (by decide)
      · exact absurd hst (by decide)
  have hrun : T.Run w (ss.map Prod.fst) us :=
    ⟨hacc.1.start.1, fun k => (hacc.1.step k).1⟩
  have hfreq_acc : ∃ᶠ t in Filter.atTop, (ss.map Prod.fst) t ∈ T.accept := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨t₁, ht₁, hp1⟩ := hinf2 N
    have h0 : (ss (t₁ + 1)).2.2 = 0 := by
      have := hph_step t₁; rw [hp1] at this; simpa using this
    obtain ⟨t₂, ht₂, hp2⟩ := hinf2 (t₁ + 2)
    obtain ⟨⟨r, hr1, hr2, hra⟩, _⟩ := hbetween (t₁ + 1) t₂ (by omega) h0 hp2
    exact ⟨r, by omega, hra⟩
  have hTacc : T.AcceptsRun w (ss.map Prod.fst) us := by
    obtain ⟨s, hsacc, hsinf⟩ := ωSequence.frequently_in_finite_type.mp hfreq_acc
    exact ⟨hrun, ⟨s, hsinf, hsacc⟩⟩
  have hgrow_inf : ∀ N : ℕ, ∃ r ≥ N,
      (runVal us r T.outVar).length < (runVal us (r + 1) T.outVar).length := by
    intro N
    obtain ⟨t₁, ht₁, hp1⟩ := hinf2 N
    have h0 : (ss (t₁ + 1)).2.2 = 0 := by
      have := hph_step t₁; rw [hp1] at this; simpa using this
    obtain ⟨t₂, ht₂, hp2⟩ := hinf2 (t₁ + 2)
    obtain ⟨_, ⟨r, hr1, _, hgr⟩⟩ := hbetween (t₁ + 1) t₂ (by omega) h0 hp2
    rw [hne_eq r, outputGrew_iff_length_lt T.outVar us r
      (T.appendOnly (us r) (T.trans_mem_updates _ _ _ _ (hrun.step r)))] at hgr
    exact ⟨r, by omega, hgr⟩
  have hmono : ∀ n : ℕ, runVal us n T.outVar <+: runVal us (n + 1) T.outVar :=
    fun n => T.outputSeq_prefix_succ hrun n
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → runVal us a T.outVar <+: runVal us b T.outVar := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact List.prefix_rfl
    | succ d ih => exact ih.trans (hmono (a + d))
  have hunb : ∀ k : ℕ, ∃ n : ℕ, k ≤ (runVal us n T.outVar).length := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨r, hr, hlt⟩ := hgrow_inf n
      have hle := (hmono_le hr).length_le
      exact ⟨r + 1, by omega⟩
  have hlen_ex : ∀ j : ℕ, ∃ n : ℕ, j < (runVal us n T.outVar).length := fun j => by
    obtain ⟨n, hn⟩ := hunb (j + 1); exact ⟨n, by omega⟩
  let w' : ωSequence B :=
    ⟨fun j => (runVal us (Nat.find (hlen_ex j)) T.outVar)[j]'(Nat.find_spec (hlen_ex j))⟩
  refine ⟨hTacc, w', fun n => ?_, hunb⟩
  rw [OmegaNSSTBase.outputSeq_at]
  apply List.ext_getElem (by simp)
  intro j hj _
  let m := Nat.find (hlen_ex j)
  have hjm : j < (runVal us m T.outVar).length := Nat.find_spec (hlen_ex j)
  let M := max n m
  rcases hmono_le (le_max_left n m) with ⟨s1, hs1⟩
  rcases hmono_le (le_max_right n m) with ⟨s2, hs2⟩
  have hM1 : runVal us M T.outVar = runVal us n T.outVar ++ s1 := hs1.symm
  have hM2 : runVal us M T.outVar = runVal us m T.outVar ++ s2 := hs2.symm
  have h1 : (runVal us n T.outVar)[j]'hj =
      (runVal us M T.outVar)[j]'(lt_of_lt_of_le hj (by rw [hM1, List.length_append]; omega)) := by
    simp [hM1, List.getElem_append_left hj]
  have h2 : (runVal us m T.outVar)[j]'hjm =
      (runVal us M T.outVar)[j]'(lt_of_lt_of_le hjm (by rw [hM2, List.length_append]; omega)) := by
    simp [hM2, List.getElem_append_left hjm]
  simpa [w', m] using h1.trans h2.symm

theorem OmegaNBT.enforceInfOutput_rel [Finite S] [Fintype X] (T : OmegaNBT A B S X) :
    T.enforceInfOutput.rel = T.rel := by
  classical
  ext ⟨w, w'⟩
  constructor
  · rintro ⟨ss, us, hacc, hconv⟩
    exact ⟨ss.map Prod.fst, us, (T.enforceInfOutput_acceptsRun_converges hacc).1, hconv⟩
  · rintro ⟨ss, us, hacc, hconv⟩
    let neSeq : ℕ → Finset X :=
      fun t => Nat.rec (motive := fun _ => Finset X) ∅ (fun k acc => nextNonempty acc (us k)) t
    let phSeq : ℕ → Fin 3 := fun t =>
      Nat.rec (motive := fun _ => Fin 3) 0 (fun k ph =>
        if ph = 0 then (if ss k ∈ T.accept then 1 else 0)
        else if ph = 1 then (if outputGrew T.outVar (neSeq k) (us k) then 2 else 1)
        else 0) t
    let ss' : ωSequence (S × Finset X × Fin 3) := ⟨fun t => (ss t, neSeq t, phSeq t)⟩
    have hrun' : T.enforceInfOutput.Run w ss' us :=
      ⟨⟨hacc.1.start, rfl, rfl⟩, fun k => ⟨hacc.1.step k, rfl, rfl⟩⟩
    have hacc_inf : ∀ N : ℕ, ∃ t ≥ N, ss t ∈ T.accept := by
      rcases hacc.2 with ⟨s, hsinf, hsacc⟩
      intro N
      obtain ⟨t, ht, hst⟩ := exists_ge_of_mem_infOcc hsinf N
      exact ⟨t, ht, hst ▸ hsacc⟩
    have hgrow_inf : ∀ N : ℕ, ∃ t ≥ N, outputGrew T.outVar (neSeq t) (us t) := by
      intro N
      obtain ⟨M, hM⟩ := hconv.2 ((runVal us N T.outVar).length + 1)
      rw [OmegaNSSTBase.outputSeq_at] at hM
      have hgt : (runVal us N T.outVar).length < (runVal us M T.outVar).length := by omega
      have hNM : N < M := by
        by_contra hle
        have hpref : runVal us M T.outVar <+: runVal us N T.outVar := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show M ≤ N by omega)
          rw [hd]
          clear hd hle hgt hM
          induction d with
          | zero => exact List.prefix_rfl
          | succ d ih =>
            exact ih.trans (T.outputSeq_prefix_succ hacc.1 (M + d))
        have := hpref.length_le; omega
      have hex_step : ∃ t, N ≤ t ∧ t < M ∧
          (runVal us t T.outVar).length < (runVal us (t + 1) T.outVar).length := by
        by_contra hno
        push Not at hno
        have hle_all : ∀ d, N + d ≤ M → (runVal us (N + d) T.outVar).length ≤
            (runVal us N T.outVar).length := by
          intro d hd
          induction d with
          | zero => simp
          | succ d ih =>
            have h1 := ih (by omega)
            have h2 := hno (N + d) (by omega) (by omega)
            rw [Nat.add_assoc] at h2
            omega
        have := hle_all (M - N) (by omega)
        rw [show N + (M - N) = M by omega] at this
        omega
      rcases hex_step with ⟨t, ht, _, hlt⟩
      refine ⟨t, ht, (outputGrew_iff_length_lt T.outVar us t
        (T.appendOnly (us t) (T.trans_mem_updates _ _ _ _ (hacc.1.step t)))).mpr hlt⟩
    have hreach2_from1 : ∀ N : ℕ, phSeq N = 1 → ∃ t ≥ N, phSeq t = 2 := by
      intro N h1
      have hex : ∃ d, outputGrew T.outVar (neSeq (N + d)) (us (N + d)) := by
        obtain ⟨t, ht, hgr⟩ := hgrow_inf N
        exact ⟨t - N, by rw [show N + (t - N) = t by omega]; exact hgr⟩
      let d := Nat.find hex
      have hstay : ∀ k ≤ d, phSeq (N + k) = 1 := by
        intro k hk
        induction k with
        | zero => simpa using h1
        | succ k ih =>
          have hprev := ih (by omega)
          have hnot : ¬ outputGrew T.outVar (neSeq (N + k)) (us (N + k)) :=
            Nat.find_min hex (by omega : k < d)
          change (if phSeq (N + k) = 0 then _ else if phSeq (N + k) = 1 then _ else 0) = 1
          simp [hprev, hnot]
      refine ⟨N + d + 1, by omega, ?_⟩
      change (if phSeq (N + d) = 0 then _ else if phSeq (N + d) = 1 then _ else 0) = 2
      simp only [hstay d le_rfl, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      have hspec : outputGrew T.outVar (neSeq (N + d)) (us (N + d)) := Nat.find_spec hex
      simp [hspec]
    have hreach1_from0 : ∀ N : ℕ, phSeq N = 0 → ∃ t ≥ N, phSeq t = 1 := by
      intro N h0
      have hex : ∃ d, ss (N + d) ∈ T.accept := by
        obtain ⟨t, ht, hta⟩ := hacc_inf N
        exact ⟨t - N, by rw [show N + (t - N) = t by omega]; exact hta⟩
      let d := Nat.find hex
      have hstay : ∀ k ≤ d, phSeq (N + k) = 0 := by
        intro k hk
        induction k with
        | zero => simpa using h0
        | succ k ih =>
          have hprev := ih (by omega)
          have hnot : ss (N + k) ∉ T.accept := Nat.find_min hex (by omega : k < d)
          change (if phSeq (N + k) = 0 then _ else _) = 0
          simp [hprev, hnot]
      refine ⟨N + d + 1, by omega, ?_⟩
      change (if phSeq (N + d) = 0 then _ else _) = 1
      simp only [hstay d le_rfl, ↓reduceIte]
      have hspec : ss (N + d) ∈ T.accept := Nat.find_spec hex
      simp [hspec]
    have hfreq2 : ∃ᶠ t in Filter.atTop, ss' t ∈ T.enforceInfOutput.accept := by
      rw [Filter.frequently_atTop]
      intro N
      match hph : phSeq N with
      | ⟨0, _⟩ =>
        obtain ⟨t₁, ht₁, h1⟩ := hreach1_from0 N hph
        obtain ⟨t₂, ht₂, h2⟩ := hreach2_from1 t₁ h1
        exact ⟨t₂, by omega, h2⟩
      | ⟨1, _⟩ =>
        obtain ⟨t₂, ht₂, h2⟩ := hreach2_from1 N hph
        exact ⟨t₂, by omega, h2⟩
      | ⟨2, _⟩ =>
        exact ⟨N, le_rfl, hph⟩
    obtain ⟨p, hpacc, hpinf⟩ := ωSequence.frequently_in_finite_type.mp hfreq2
    exact ⟨ss', us, ⟨hrun', ⟨p, hpinf, hpacc⟩⟩, hconv⟩

end EnforceInfOutput

end Papers.arxiv_1910_09072
