module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Zhimei Ren, "Confidence on the
   Focal: Conformal Prediction with Selection-Conditional Coverage", arXiv:2403.03868 (v3),
   https://arxiv.org/abs/2403.03868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Fintype.OrderStatistic
public import Mathlib.Data.EReal.Basic

/-!
# Empirical Quantiles, `+\infty`-Augmented Quantiles, and Stopping-Time Infima

Formalization of the empirical quantile and finite-grid threshold operators underlying Sections 3
and 4 of Jin and Ren, *Confidence on the Focal: Conformal Prediction with Selection-Conditional
Coverage* (`arXiv:2403.03868v3`), under standard Lean axioms:

1. **Extended-real empirical quantiles**:
   - `empiricalQuantileEReal` defined in `EReal` and bridged to `Fintype.orderStatistic`, together
     with bijection invariance, strict-rank characterization `le_empiricalQuantileEReal_iff`,
     deterministic lower count bound `card_le_empiricalQuantileEReal_ge` (`appendix.tex:910`), and
     injective upper count bound `card_le_empiricalQuantileEReal_le_add_one` (`appendix.tex:933`).
   - `augmentedQuantile` (`\mathrm{Quantile}(q; \{v_i\}_{i \in R} \cup \{+\infty\})`), its
     strict-rank characterization
     `coe_le_augmentedQuantile_iff`, empty-reference behavior, and the conformal replacement
     identity `coe_le_augmentedQuantile_erase_iff` (`general.tex:48`, `appendix.tex:865-868`).
2. **Extended-real finite-set stopping times**:
   - `finiteThresholdInf` valued in `WithTop ℝ` (`\inf \varnothing = +\infty`) for threshold
     infima over finite score pools `\mathcal{T}` (`appendix.tex:2586-2618`).

## Main declarations

- `Papers.arxiv_2403_03868.empiricalQuantileEReal`
- `Papers.arxiv_2403_03868.empiricalQuantileEReal_comp_equiv`
- `Papers.arxiv_2403_03868.empiricalQuantileEReal_eq_orderStatistic`
- `Papers.arxiv_2403_03868.le_empiricalQuantileEReal_iff`
- `Papers.arxiv_2403_03868.card_le_empiricalQuantileEReal_ge`
- `Papers.arxiv_2403_03868.card_le_empiricalQuantileEReal_le_add_one`
- `Papers.arxiv_2403_03868.augmentedQuantile`
- `Papers.arxiv_2403_03868.coe_le_augmentedQuantile_iff`
- `Papers.arxiv_2403_03868.coe_le_augmentedQuantile_erase_iff`
- `Papers.arxiv_2403_03868.finiteThresholdInf`

## Source correspondence

- `\label{eq:vanilla_conformal}`, `\label{eq:proof_vanilla_CP}` (`general.tex:29-49`):
  `augmentedQuantile`, `coe_le_augmentedQuantile_erase_iff`.
- `\label{eq:PI_cond}` (`general.tex:213-216`, `appendix.tex:865-868, 910, 933`):
  `empiricalQuantileEReal`, `card_le_empiricalQuantileEReal_ge`,
  `card_le_empiricalQuantileEReal_le_add_one`.
- `\label{lem:fixed_pval}`, `\label{lem:bf_ref}` (`appendix.tex:2586-2618`):
  `finiteThresholdInf`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_03868

/-! ### Empirical quantiles and `+\infty`-augmented quantiles in `EReal` -/

section EmpiricalQuantile

variable {κ κ' ι : Type*}

/-- Empirical `q`-quantile of a finite indexed family `w : κ → EReal`, defined in the complete
linear order `EReal` as `\inf \{t : q \cdot |\kappa| \le \#\{i \mid w_i \le t\}\}`. -/
@[expose] noncomputable def empiricalQuantileEReal [Fintype κ] (q : ℝ) (w : κ → EReal) : EReal :=
  sInf {t : EReal | q * (Fintype.card κ : ℝ) ≤
    (#(@Finset.filter κ (fun i ↦ w i ≤ t) (Classical.decPred _) Finset.univ) : ℝ)}

theorem empiricalQuantileEReal_def [Fintype κ] (q : ℝ) (w : κ → EReal) :
    empiricalQuantileEReal q w =
      sInf {t : EReal | q * (Fintype.card κ : ℝ) ≤
        (#(@Finset.filter κ (fun i ↦ w i ≤ t) (Classical.decPred _) Finset.univ) : ℝ)} := rfl

/-- Reindexing a finite family by an equivalence preserves `empiricalQuantileEReal`. -/
theorem empiricalQuantileEReal_comp_equiv [Fintype κ] [Fintype κ'] (e : κ' ≃ κ) (q : ℝ)
    (w : κ → EReal) :
    empiricalQuantileEReal q (w ∘ e) = empiricalQuantileEReal q w := by
  classical
  rw [empiricalQuantileEReal_def, empiricalQuantileEReal_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, Fintype.card_congr e]
  have hcard :
      #(@Finset.filter κ' (fun i ↦ (w ∘ e) i ≤ t) (Classical.decPred _) Finset.univ) =
        #(@Finset.filter κ (fun i ↦ w i ≤ t) (Classical.decPred _) Finset.univ) := by
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact e.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨e.symm j, by simp [hj], e.apply_symm_apply j⟩
  rw [hcard]

/-- For `q ∈ (0, 1]` on a nonempty finite index type `κ`, `empiricalQuantileEReal q w` equals the
1-indexed `⌈q * |κ|⌉₊`-th smallest order statistic of `w`. -/
theorem empiricalQuantileEReal_eq_orderStatistic [Fintype κ] [Nonempty κ] {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) (w : κ → EReal) :
    empiricalQuantileEReal q w =
      Fintype.orderStatistic
        ⟨⌈q * (Fintype.card κ : ℝ)⌉₊ - 1, by
          have hpos : 0 < ⌈q * (Fintype.card κ : ℝ)⌉₊ :=
            Nat.ceil_pos.mpr (mul_pos hq₀ (Nat.cast_pos.mpr Fintype.card_pos))
          have hle : ⌈q * (Fintype.card κ : ℝ)⌉₊ ≤ Fintype.card κ := by
            rw [Nat.ceil_le]
            exact mul_le_of_le_one_left (Nat.cast_nonneg _) hq₁
          omega⟩ w := by
  classical
  have hpos : 0 < ⌈q * (Fintype.card κ : ℝ)⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos hq₀ (Nat.cast_pos.mpr Fintype.card_pos))
  have hle : ⌈q * (Fintype.card κ : ℝ)⌉₊ ≤ Fintype.card κ := by
    rw [Nat.ceil_le]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hq₁
  let idx : Fin (Fintype.card κ) := ⟨⌈q * (Fintype.card κ : ℝ)⌉₊ - 1, by omega⟩
  have hset :
      {t : EReal | q * (Fintype.card κ : ℝ) ≤
          (#(@Finset.filter κ (fun i ↦ w i ≤ t) (Classical.decPred _) Finset.univ) : ℝ)} =
        Set.Ici (Fintype.orderStatistic idx w) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, Fintype.orderStatistic_le_iff, idx]
    rw [← Nat.ceil_le]
    have hcard :
        #(@Finset.filter κ (fun i ↦ w i ≤ t) (Classical.decPred _) Finset.univ) =
          #(Finset.univ.filter fun i : κ ↦ w i ≤ t) := by
      congr!
    rw [hcard]
    omega
  rw [empiricalQuantileEReal_def, hset, csInf_Ici]

/-- Rank characterization of `x ≤ empiricalQuantileEReal q w` for `q ∈ (0, 1]`: `x` lies at or
below the `q`-quantile iff strictly fewer than `q * |κ|` entries are strictly smaller than `x`. -/
theorem le_empiricalQuantileEReal_iff [Fintype κ] [Nonempty κ] {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) (w : κ → EReal) (x : EReal) :
    x ≤ empiricalQuantileEReal q w ↔
      ((by classical exact #(Finset.univ.filter fun i : κ ↦ w i < x) : ℕ) : ℝ) <
        q * (Fintype.card κ : ℝ) := by
  classical
  rw [empiricalQuantileEReal_eq_orderStatistic hq₀ hq₁ w]
  have hpos : 0 < ⌈q * (Fintype.card κ : ℝ)⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos hq₀ (Nat.cast_pos.mpr Fintype.card_pos))
  rw [← not_lt, Fintype.orderStatistic_lt_iff, not_lt]
  have hlt_iff :
      #(Finset.univ.filter fun i : κ ↦ w i < x) ≤ ⌈q * (Fintype.card κ : ℝ)⌉₊ - 1 ↔
        #(Finset.univ.filter fun i : κ ↦ w i < x) < ⌈q * (Fintype.card κ : ℝ)⌉₊ := by
    omega
  rw [hlt_iff, Nat.lt_ceil]

/-- Lower bound on the number of entries at or below `empiricalQuantileEReal q w`
(`appendix.tex:910`): at least `q * |κ|` entries satisfy `w i ≤ empiricalQuantileEReal q w`. -/
theorem card_le_empiricalQuantileEReal_ge [Fintype κ] [Nonempty κ] {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) (w : κ → EReal) :
    q * (Fintype.card κ : ℝ) ≤
      ((by classical exact
        #(Finset.univ.filter fun i : κ ↦ w i ≤ empiricalQuantileEReal q w) : ℕ) : ℝ) := by
  classical
  have hpos : 0 < ⌈q * (Fintype.card κ : ℝ)⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos hq₀ (Nat.cast_pos.mpr Fintype.card_pos))
  have hle_card : ⌈q * (Fintype.card κ : ℝ)⌉₊ ≤ Fintype.card κ :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hq₁)
  let idx : Fin (Fintype.card κ) := ⟨⌈q * (Fintype.card κ : ℝ)⌉₊ - 1, by omega⟩
  have hidx : (idx : ℕ) = ⌈q * (Fintype.card κ : ℝ)⌉₊ - 1 := rfl
  have heq := empiricalQuantileEReal_eq_orderStatistic hq₀ hq₁ w
  have hcard := Fintype.card_filter_le_orderStatistic idx w
  rw [hidx] at hcard
  have hceil : ⌈q * (Fintype.card κ : ℝ)⌉₊ ≤
      #(Finset.univ.filter fun i : κ ↦ w i ≤ empiricalQuantileEReal q w) := by
    rw [heq]
    change ⌈q * (Fintype.card κ : ℝ)⌉₊ ≤
      #(Finset.univ.filter fun i : κ ↦ w i ≤ Fintype.orderStatistic idx w)
    omega
  refine (Nat.le_ceil _).trans ?_
  have hcast :
      (⌈q * (Fintype.card κ : ℝ)⌉₊ : ℝ) ≤
        (#(Finset.univ.filter fun i : κ ↦ w i ≤ empiricalQuantileEReal q w) : ℝ) := by
    exact_mod_cast hceil
  convert hcast using 2

/-- Upper bound on the number of entries at or below `empiricalQuantileEReal q w` when `w` is
injective (`appendix.tex:933`): at most `q * |κ| + 1` entries satisfy
`w i ≤ empiricalQuantileEReal q w`. -/
theorem card_le_empiricalQuantileEReal_le_add_one [Fintype κ] [Nonempty κ] {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) {w : κ → EReal} (hinj : Function.Injective w) :
    ((by classical exact
      #(Finset.univ.filter fun i : κ ↦ w i ≤ empiricalQuantileEReal q w) : ℕ) : ℝ) ≤
        q * (Fintype.card κ : ℝ) + 1 := by
  classical
  have hpos : 0 < ⌈q * (Fintype.card κ : ℝ)⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos hq₀ (Nat.cast_pos.mpr Fintype.card_pos))
  have hle_card : ⌈q * (Fintype.card κ : ℝ)⌉₊ ≤ Fintype.card κ :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hq₁)
  let idx : Fin (Fintype.card κ) := ⟨⌈q * (Fintype.card κ : ℝ)⌉₊ - 1, by omega⟩
  have hidx : (idx : ℕ) = ⌈q * (Fintype.card κ : ℝ)⌉₊ - 1 := rfl
  have heq := empiricalQuantileEReal_eq_orderStatistic hq₀ hq₁ w
  obtain ⟨i₀, hi₀⟩ := Fintype.exists_eq_orderStatistic idx w
  have hlt_le : #(Finset.univ.filter fun i : κ ↦ w i < Fintype.orderStatistic idx w) ≤
      ⌈q * (Fintype.card κ : ℝ)⌉₊ - 1 := by
    rw [← hidx]
    exact (Fintype.orderStatistic_eq_iff idx w (Fintype.orderStatistic idx w)).mp rfl |>.2
  have hfilter_eq :
      (Finset.univ.filter fun i : κ ↦ w i ≤ Fintype.orderStatistic idx w) =
        insert i₀ (Finset.univ.filter fun i : κ ↦ w i < Fintype.orderStatistic idx w) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [le_iff_eq_or_lt, ← hi₀, hinj.eq_iff]
  have hnot_mem : i₀ ∉ Finset.univ.filter fun i : κ ↦ w i < Fintype.orderStatistic idx w := by
    simp [hi₀]
  have hcard_le :
      #(Finset.univ.filter fun i : κ ↦ w i ≤ empiricalQuantileEReal q w) ≤
        ⌈q * (Fintype.card κ : ℝ)⌉₊ := by
    rw [heq]
    change #(Finset.univ.filter fun i : κ ↦ w i ≤ Fintype.orderStatistic idx w) ≤ _
    rw [hfilter_eq, Finset.card_insert_of_notMem hnot_mem]
    omega
  have hceil_lt : (⌈q * (Fintype.card κ : ℝ)⌉₊ : ℝ) < q * (Fintype.card κ : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hq₀.le (Nat.cast_nonneg _))
  have hle_real :
      (#(Finset.univ.filter fun i : κ ↦ w i ≤ empiricalQuantileEReal q w) : ℝ) ≤
        q * (Fintype.card κ : ℝ) + 1 :=
    (Nat.cast_le.mpr hcard_le).trans hceil_lt.le
  convert hle_real using 2

/-- The `+\infty`-augmented empirical `q`-quantile
`\mathrm{Quantile}(q; \{v_i\}_{i \in R} \cup \{+\infty\})` used in split conformal prediction and
JOMI. -/
@[expose] noncomputable def augmentedQuantile (q : ℝ) (R : Finset ι) (v : ι → ℝ) : EReal :=
  empiricalQuantileEReal q fun o : Option R ↦
    match o with
    | some i => (v i.1 : EReal)
    | none => ⊤

theorem augmentedQuantile_def (q : ℝ) (R : Finset ι) (v : ι → ℝ) :
    augmentedQuantile q R v =
      empiricalQuantileEReal q fun o : Option R ↦
        match o with
        | some i => (v i.1 : EReal)
        | none => ⊤ := rfl

/-- Rank characterization of `(x : EReal) ≤ augmentedQuantile q R v` for `q ∈ (0, 1]`: a real
score `x` lies at or below `\mathrm{Quantile}(q; \{v_i\}_{i \in R} \cup \{+\infty\})` iff strictly
fewer than `q * (|R| + 1)` reference scores in `R` are strictly less than `x`. -/
theorem coe_le_augmentedQuantile_iff {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (R : Finset ι)
    (v : ι → ℝ) (x : ℝ) :
    (x : EReal) ≤ augmentedQuantile q R v ↔
      ((by classical exact #(R.filter fun i ↦ v i < x) : ℕ) : ℝ) <
        q * ((#R + 1 : ℕ) : ℝ) := by
  classical
  rw [augmentedQuantile_def, le_empiricalQuantileEReal_iff hq₀ hq₁]
  have hcard_opt : Fintype.card (Option R) = #R + 1 := by
    simp [Fintype.card_option]
  let fOpt : Option R → EReal := fun o ↦
    match o with
    | some i => (v i.1 : EReal)
    | none => ⊤
  have hbij :
      #(Finset.univ.filter fun o : Option R ↦ fOpt o < (x : EReal)) =
        #(R.filter fun i ↦ v i < x) := by
    have himg :
        (Finset.univ.filter fun o : Option R ↦ fOpt o < (x : EReal)) =
          (R.attach.filter fun i : R ↦ v i.1 < x).map
            ⟨Option.some, Option.some_injective R⟩ := by
      ext o
      cases o with
      | none =>
        simp [fOpt]
      | some i =>
        simp [fOpt, EReal.coe_lt_coe_iff]
    rw [himg, Finset.card_map]
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hi
      exact Finset.mem_filter.mpr ⟨i.2, hi⟩
    · intro i₁ _ i₂ _ h
      exact Subtype.ext h
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjR, hjlt⟩
      exact ⟨⟨j, hjR⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hjlt⟩, rfl⟩
  rw [hcard_opt]
  have hconv :
      (by classical exact #(Finset.univ.filter fun o : Option R ↦ fOpt o < (x : EReal)) : ℕ) =
        (by classical exact #(R.filter fun i ↦ v i < x) : ℕ) := by
    convert hbij using 1
  change ((by classical exact #(Finset.univ.filter fun o : Option R ↦ fOpt o < (x : EReal)) : ℕ) :
      ℝ) < q * ((#R + 1 : ℕ) : ℝ) ↔ _
  rw [hconv]

/-- On an empty reference set `R = ∅`, `augmentedQuantile q ∅ v` covers every finite score `x : ℝ`
when `q ∈ (0, 1]`. -/
@[simp]
theorem coe_le_augmentedQuantile_empty {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (v : ι → ℝ) (x : ℝ) :
    (x : EReal) ≤ augmentedQuantile q ∅ v := by
  rw [coe_le_augmentedQuantile_iff hq₀ hq₁]
  simpa using hq₀

/-- Conformal quantile-replacement identity (`general.tex:47`, `appendix.tex:865-868`): for
`i₀ ∈ Rplus` and `q ∈ (0, 1]`, `w i₀ ≤ Quantile(q; {w_i}_{i ∈ Rplus \ {i₀}} ∪ {+∞})` holds if and
only if `w i₀ ≤ Quantile(q; {w_i}_{i ∈ Rplus})`. -/
theorem coe_le_augmentedQuantile_erase_iff [DecidableEq ι] {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    {Rplus : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ Rplus) (w : ι → ℝ) :
    (w i₀ : EReal) ≤ augmentedQuantile q (Rplus.erase i₀) w ↔
      (w i₀ : EReal) ≤ empiricalQuantileEReal q (fun i : Rplus ↦ (w i.1 : EReal)) := by
  classical
  have : Nonempty Rplus := ⟨⟨i₀, hi₀⟩⟩
  rw [coe_le_augmentedQuantile_iff hq₀ hq₁, le_empiricalQuantileEReal_iff hq₀ hq₁]
  have hcard : #(Rplus.erase i₀) + 1 = Fintype.card Rplus := by
    rw [Finset.card_erase_of_mem hi₀, Fintype.card_coe]
    have hpos : 0 < #Rplus := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    omega
  have hfilter :
      #((Rplus.erase i₀).filter fun i ↦ w i < w i₀) =
        #(Finset.univ.filter fun i : Rplus ↦ (w i.1 : EReal) < (w i₀ : EReal)) := by
    refine Finset.card_bij (fun j hj ↦ ⟨j, Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1⟩)
      ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter] at hj
      simp [hj.2]
    · intro j₁ _ j₂ _ h
      exact congrArg Subtype.val h
    · rintro ⟨j, hjR⟩ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, EReal.coe_lt_coe_iff] at hj
      have hjne : j ≠ i₀ := fun h ↦ by subst h; exact lt_irrefl _ hj
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjne, hjR⟩, hj⟩, rfl⟩
  rw [hcard]
  have hconv :
      (by classical exact #((Rplus.erase i₀).filter fun i ↦ w i < w i₀) : ℕ) =
        (by classical exact
          #(Finset.univ.filter fun i : Rplus ↦ (w i.1 : EReal) < (w i₀ : EReal)) : ℕ) := by
    convert hfilter using 1
  rw [hconv]

end EmpiricalQuantile

/-! ### Extended-real stopping times over finite score pools -/

section FiniteThresholdInf

/-- Extended-real stopping time `\inf \{t \in \mathcal{T} : P(t)\}` valued in `WithTop ℝ` (taking
`⊤ = +\infty` when no element of `calT` satisfies `P`), guarding finite-set threshold infima in
Section 4.2 and Appendix E.3 (`implementation.tex:274-281`, `appendix.tex:2586-2618`). -/
@[expose] noncomputable def finiteThresholdInf (calT : Finset ℝ) (P : ℝ → Prop) : WithTop ℝ :=
  (@Finset.filter ℝ P (Classical.decPred _) calT).inf fun t : ℝ ↦ (t : WithTop ℝ)

theorem finiteThresholdInf_def (calT : Finset ℝ) (P : ℝ → Prop) :
    finiteThresholdInf calT P =
      (@Finset.filter ℝ P (Classical.decPred _) calT).inf fun t : ℝ ↦ (t : WithTop ℝ) := rfl

/-- Any `t ∈ calT` satisfying `P t` lies at or above `finiteThresholdInf calT P`. -/
theorem finiteThresholdInf_le_coe_of_mem {calT : Finset ℝ} {P : ℝ → Prop} {t : ℝ}
    (ht : t ∈ calT) (hP : P t) :
    finiteThresholdInf calT P ≤ (t : WithTop ℝ) := by
  rw [finiteThresholdInf_def]
  exact Finset.inf_le (@Finset.mem_filter ℝ P (Classical.decPred _) calT t |>.mpr ⟨ht, hP⟩)

/-- Whenever `finiteThresholdInf calT P < ⊤`, it is attained at the minimum element `t₀ ∈ calT`
satisfying `P t₀`. -/
theorem exists_mem_eq_finiteThresholdInf_of_lt_top {calT : Finset ℝ} {P : ℝ → Prop}
    (h : finiteThresholdInf calT P < ⊤) :
    ∃ t₀ ∈ calT, P t₀ ∧ (t₀ : WithTop ℝ) = finiteThresholdInf calT P := by
  let s := @Finset.filter ℝ P (Classical.decPred _) calT
  have hne : s.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    simp [finiteThresholdInf_def, s, hem] at h
  let t₀ := s.min' hne
  have ht₀_mem := Finset.min'_mem s hne
  have ht₀_pair : t₀ ∈ calT ∧ P t₀ :=
    (@Finset.mem_filter ℝ P (Classical.decPred _) calT t₀).mp ht₀_mem
  refine ⟨t₀, ht₀_pair.1, ht₀_pair.2, ?_⟩
  rw [finiteThresholdInf_def]
  exact le_antisymm
    (Finset.le_inf fun t ht ↦ WithTop.coe_le_coe.mpr (Finset.min'_le s t ht))
    (Finset.inf_le ht₀_mem)

/-- If `finiteThresholdInf calT P ≤ (x : WithTop ℝ)`, there exists `t₀ ∈ calT` with `P t₀`,
`t₀ ≤ x`, and `(t₀ : WithTop ℝ) = finiteThresholdInf calT P`. -/
theorem exists_mem_le_of_finiteThresholdInf_le_coe {calT : Finset ℝ} {P : ℝ → Prop} {x : ℝ}
    (h : finiteThresholdInf calT P ≤ (x : WithTop ℝ)) :
    ∃ t₀ ∈ calT, P t₀ ∧ t₀ ≤ x ∧ (t₀ : WithTop ℝ) = finiteThresholdInf calT P := by
  obtain ⟨t₀, ht₀, hPt₀, heq⟩ :=
    exists_mem_eq_finiteThresholdInf_of_lt_top (h.trans_lt (WithTop.coe_lt_top x))
  exact ⟨t₀, ht₀, hPt₀, WithTop.coe_le_coe.mp (heq.trans_le h), heq⟩

/-- For an upward-closed predicate `P` (`t₁ ≤ t₂ → P t₁ → P t₂`) and `x ∈ calT`,
`finiteThresholdInf calT P ≤ (x : WithTop ℝ)` holds if and only if `P x` holds. -/
theorem finiteThresholdInf_le_coe_iff_of_upward {calT : Finset ℝ} {P : ℝ → Prop}
    (hUp : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ → P t₁ → P t₂) {x : ℝ} (hx : x ∈ calT) :
    finiteThresholdInf calT P ≤ (x : WithTop ℝ) ↔ P x := by
  constructor
  · intro hle
    obtain ⟨t₀, _, hPt₀, hle', _⟩ := exists_mem_le_of_finiteThresholdInf_le_coe hle
    exact hUp hle' hPt₀
  · exact finiteThresholdInf_le_coe_of_mem hx

end FiniteThresholdInf

end Papers.arxiv_2403_03868
